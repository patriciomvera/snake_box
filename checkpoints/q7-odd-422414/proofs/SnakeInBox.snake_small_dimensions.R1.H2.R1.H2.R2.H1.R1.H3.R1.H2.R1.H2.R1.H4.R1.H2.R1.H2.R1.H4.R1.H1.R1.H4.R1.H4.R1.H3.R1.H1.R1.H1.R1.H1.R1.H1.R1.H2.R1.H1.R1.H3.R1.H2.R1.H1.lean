import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 35737416622097) (lf 6241738779) (lf 10469269532)) (node (lf 113811198697607) (lf 549471593488007194) (lf 66528037642313) (lf 133053121708086)) (node (lf 119309428007049) (lf 15638077641) (lf 8121147507) (lf 16241279077)) (node (lf 106113677893777) (lf 133605092909203) (lf 3326245) (lf 106113677893777))) (node (node (lf 10134610055) (lf 133603213598867) (lf 123709890863261) (lf 12214255646)) (node (lf 12013707411) (lf 576496490189815840) (lf 129758144512202) (lf 113262583201856)) (node (lf 102814874558611) (lf 1679437) (lf 4722911483302723125304) (lf 102814874558611)) (node (lf 1368103) (lf 65426915254355) (lf 3277145) (lf 1368103))) (node (node (lf 9597722763) (lf 531455546046595094) (lf 15101304993) (lf 12885426211)) (node (lf 17044108140551) (lf 827465) (lf 7449960527) (lf 15435874371)) (node (lf 990879889489084556) (lf 495439944778072078) (lf 16376496348) (lf 990879889489084556)) (node (lf 15772016811) (lf 66526426882133) (lf 95667175669776) (lf 15772016811))) (node (node (lf 1171471) (lf 35737953443865) (lf 958565) (lf 126455514972206)) (node (lf 819738705199775878) (lf 127008023060679) (lf 134706483716307) (lf 133054732320846)) (node (lf 35736342749201) (lf 62128917192721) (lf 8657969217) (lf 35736342749201)) (node (lf 26941189349391) (lf 123709622509721) (lf 95667712540696) (lf 26941189349391)))) (node (node (node (lf 1204363) (lf 62126769446929) (lf 67076383981642) (lf 105563585773596)) (node (lf 927837190414786694) (lf 12550815898) (lf 15638249672) (lf 13087752250)) (node (lf 7969822186296669536392) (lf 15638012041) (lf 7986896999) (lf 133056342933606)) (node (lf 123708011454617) (lf 7852433429) (lf 3277117) (lf 123708011454617))) (node (node (lf 13355901063) (lf 133053390676114) (lf 1008927826794610844) (lf 1597470)) (node (lf 14161207443) (lf 12953518240) (lf 1941613) (lf 126456722931776)) (node (lf 102265051635850) (lf 14832738507) (lf 136904835801273) (lf 102265051635850)) (node (lf 127005875364007) (lf 531473140380483654) (lf 3211625) (lf 127005875364007))) (node (node (lf 11476787339) (lf 101717107859607) (lf 1013430876934635680) (lf 917539)) (node (lf 30238650327059) (lf 1646787) (lf 7449731119) (lf 917571)) (node (lf 17594266632214) (lf 113813078204559) (lf 16376496348) (lf 17594266632214)) (node (lf 102816082649227) (lf 66526426882121) (lf 13087408144) (lf 102816082649227))) (node (node (lf 25840603750411) (lf 106115288719513) (lf 4353927054535982596134) (lf 136351119769646)) (node (lf 48932092846103) (lf 127008023044231) (lf 134156727894194) (lf 126458199326806)) (node (lf 35736342732825) (lf 123709085524113) (lf 3227907) (lf 35736342732825)) (node (lf 216198623455920142) (lf 136904298930389) (lf 10201096216) (lf 216198623455920142)))) (node (node (node (lf 1105927) (lf 12953460881) (lf 67075712827418) (lf 123155772080156)) (node (lf 7674566190327676371080) (lf 35738222026781) (lf 4501501009324950700106) (lf 12483076154)) (node (lf 32437673631771) (lf 58829174317131) (lf 7986798647) (lf 136355146301546)) (node (lf 1008911880453062800) (lf 14295916693) (lf 3227973) (lf 1008911880453062800))) (node (node (lf 110511187370119) (lf 31339772796967) (lf 15034138830) (lf 15435874334)) (node (lf 7748434236364146507923) (lf 581699) (lf 1941739) (lf 136352327729216)) (node (lf 88521223397517) (lf 15906513101) (lf 136904768684216) (lf 88521223397517)) (node (lf 126455515504774) (lf 14564384979) (lf 3277173) (lf 126455515504774))) (node (node (lf 13624500363) (lf 101167352037526) (lf 106994141370980030466244642) (lf 102266258800686)) (node (lf 47832447049751) (lf 1745101) (lf 4722875450107926020144) (lf 16643981379)) (node (lf 1318945) (lf 1712209) (lf 1007735) (lf 1318945)) (node (lf 1450155) (lf 66526963769417) (lf 126453501706256) (lf 1450155))) (node (node (lf 43433863667727) (lf 105565532897432) (lf 128108608413863) (lf 13087719478)) (node (lf 101715094462613) (lf 1646665) (lf 2007157) (lf 136353804124246)) (node (lf 53330676293661) (lf 1728595) (lf 3244303) (lf 53330676293661)) (node (lf 495421800352890894) (lf 123709622395033) (lf 123155503644696) (lf 495421800352890894)))) (node (node (node (lf 2617434119) (lf 92487031319405306755432466) (lf 6510321693) (lf 10469900316)) (node (lf 7674638256168252833928) (lf 35738222010417) (lf 130307900334283) (lf 133053390143546)) (node (lf 2080595987) (lf 129206375243915) (lf 66528440164409) (lf 2080595987)) (node (lf 811043) (lf 14832803989) (lf 3162439) (lf 811043))) (node (node (lf 109961364447366) (lf 65424633159703) (lf 576514084792041504) (lf 16643981342)) (node (lf 116558434312338) (lf 1630403) (lf 7584211047) (lf 14362894422)) (node (lf 121506572230797) (lf 1695823) (lf 1007723) (lf 121506572230797)) (node (lf 1400875) (lf 14430036119) (lf 3219847) (lf 1400875))) (node (node (lf 10537246859) (lf 35737953558553) (lf 133056612294850) (lf 113261375242286)) (node (lf 118207768879239) (lf 98531217785703672605851654) (lf 64329148424243) (lf 13825253454)) (node (lf 53328528793629) (lf 62127843434513) (lf 8658034801) (lf 53328528793629)) (node (lf 1941681) (lf 136903762043093) (lf 136349106503696) (lf 1941681))) (node (node (lf 96216999387271) (lf 1531963) (lf 127558852591782) (lf 12214640694)) (node (lf 119307280490633) (lf 14564270279) (lf 136905641320661) (lf 133055940280416)) (node (lf 53330676293649) (lf 5839151123) (lf 3178789) (lf 53330676293649)) (node (lf 96768768655502) (lf 9150593986187708924056) (lf 10201464856) (lf 96768768655502))))) (node (node (node (node (lf 1138823) (lf 62126769446959) (lf 8255152155) (lf 95667980976156)) (node (lf 783705509597364358) (lf 102816351084699) (lf 108807456308923179341512744) (lf 136351656640566)) (node (lf 6789122479188201341064) (lf 14027399305) (lf 8121147495) (lf 16643981413)) (node (lf 123708011454621) (lf 963886882651390098) (lf 3162407) (lf 123708011454621))) (node (node (lf 11208351879) (lf 102266796662930) (lf 15101304989) (lf 12482723870)) (node (lf 14161191059) (lf 106115288670369) (lf 129758144512170) (lf 117660629778496)) (node (lf 102814874558603) (lf 6241755211) (lf 136905641238745) (lf 102814874558603)) (node (lf 56628540203047) (lf 48934106587159) (lf 3318163) (lf 56628540203047))) (node (node (lf 10403029131) (lf 531454995955236886) (lf 15101272273) (lf 13825064995)) (node (lf 30238650343447) (lf 827469) (lf 7449960495) (lf 15436636262)) (node (lf 990878240020267148) (lf 495439944778039310) (lf 1999084) (lf 990878240020267148)) (node (lf 12550758539) (lf 53332287348809) (lf 100065222246416) (lf 12550758539))) (node (node (lf 25840603766799) (lf 66524816023593) (lf 1892455) (lf 128654538260526)) (node (lf 963853893275631750) (lf 118210990497927) (lf 134706483716275) (lf 136353267253326)) (node (lf 53328528793617) (lf 114912858316945) (lf 8657838145) (lf 53328528793617)) (node (lf 61026184060967) (lf 136903762043081) (lf 100065759117336) (lf 61026184060967)))) (node (node (node (lf 1597579) (lf 12953460911) (lf 50583038410778) (lf 13087506460)) (node (lf 927837190347636870) (lf 12550750362) (lf 16644907208) (lf 113262180548666)) (node (lf 7969822190145161576584) (lf 8560262142083443769480) (lf 7986896983) (lf 136354877866086)) (node (lf 123708011454609) (lf 14564368595) (lf 3350935) (lf 123708011454609))) (node (node (lf 13356032135) (lf 7852171315) (lf 1843415) (lf 13825064990)) (node (lf 12013756563) (lf 12953452704) (lf 62129722712141) (lf 128655746220096)) (node (lf 102264984453258) (lf 15906480331) (lf 136905574121688) (lf 102264984453258)) (node (lf 127005338427527) (lf 531473140380483606) (lf 3244397) (lf 127005338427527))) (node (node (lf 13624270987) (lf 100617327796375) (lf 1859683) (lf 16241279011)) (node (lf 47830836371475) (lf 1745091) (lf 62129856716849) (lf 1597552)) (node (lf 17594266632206) (lf 13893197967) (lf 1056891) (lf 17594266632206)) (node (lf 129205167055019) (lf 66526426882073) (lf 113259361976336) (lf 129205167055019))) (node (node (lf 43432789794827) (lf 136902151184567) (lf 4353927054535982366758) (lf 102266795671606)) (node (lf 3246879176145877778452) (lf 7896134315035445444742) (lf 134156727763122) (lf 128657222615126)) (node (lf 53328528777241) (lf 1008921229322191048) (lf 3293443) (lf 53328528777241)) (node (lf 495422350444281894) (lf 123709622493337) (lf 13087473688) (lf 495422350444281894)))) (node (node (node (lf 2617319431) (lf 105564995960976) (lf 1810525) (lf 10469810204)) (node (lf 7674638247921714299016) (lf 35738221977629) (lf 4501501009324950700074) (lf 126456320278586)) (node (lf 2080612379) (lf 7181295691) (lf 7986667575) (lf 16241279088)) (node (lf 1008911880453030032) (lf 14832836821) (lf 3260741) (lf 1008911880453030032))) (node (node (lf 110511187435657) (lf 65424767508519) (lf 1843297) (lf 15704342558)) (node (lf 10182981059645553156114) (lf 614467) (lf 15906726093) (lf 13825065027)) (node (lf 121506840682651) (lf 15906611405) (lf 8255332459) (lf 121506840682651)) (node (lf 126456052375686) (lf 14564384919) (lf 3309941) (lf 126456052375686))) (node (node (lf 7453250302387237781643) (lf 100617260679318) (lf 133606435250403) (lf 105564793733166)) (node (lf 100615582834835) (lf 116561924391106) (lf 4722875450107657584688) (lf 16644595832)) (node (lf 18144022470681) (lf 53331750412365) (lf 1007727) (lf 18144022470681)) (node (lf 1400973) (lf 53332287234073) (lf 128652524994576) (lf 1400973))) (node (node (lf 81605370723237347941498886) (lf 136352328261814) (lf 127008828350631) (lf 113261912113206)) (node (lf 101715631349911) (lf 5973286983) (lf 13724904574675183108148) (lf 126458870415456)) (node (lf 35736342700049) (lf 5839167571) (lf 3178773) (lf 35736342700049)) (node (lf 97318524510375) (lf 136904298930329) (lf 10201374744) (lf 97318524510375)))) (node (node (node (lf 4764917767) (lf 102816619585683) (lf 15101305045) (lf 133051376877596)) (node (lf 3422724115) (lf 576496490458316848) (lf 130307900334251) (lf 136351925076026)) (node (lf 32437673615371) (lf 129206509461643) (lf 4722911483303528562776) (lf 32437673615371)) (node (lf 827433) (lf 16443416725) (lf 3211591) (lf 827433))) (node (node (lf 1138699) (lf 252231819058266134) (lf 576514084523606048) (lf 11677319203)) (node (lf 116558702747794) (lf 1663171) (lf 7584211023) (lf 15033172035)) (node (lf 121506572181645) (lf 43435743043599) (lf 8255266875) (lf 121506572181645)) (node (lf 58827831894059) (lf 972895731106496662) (lf 83572547584016) (lf 58827831894059))) (node (node (lf 10537279629) (lf 66524816023607) (lf 827491) (lf 117659421818926)) (node (lf 118209782161559) (lf 98531217821732469624815622) (lf 4501537042520553046098) (lf 126457662455886)) (node (lf 18144022437905) (lf 62128917192781) (lf 8658034785) (lf 18144022437905)) (node (lf 1941645) (lf 119311441764505) (lf 85772107743256) (lf 1941645))) (node (node (lf 113809185431687) (lf 549472143847866410) (lf 127008761233574) (lf 126456051843126)) (node (lf 119309428007061) (lf 15638012103) (lf 16443662549) (lf 136354475212896)) (node (lf 88521223381137) (lf 7718199315) (lf 3195173) (lf 88521223381137)) (node (lf 96218677297294) (lf 6241804363) (lf 133051108442136) (lf 96218677297294))))) (node (node (node (node (lf 1204359) (lf 62125695688721) (lf 8255070235) (lf 100066027552796)) (node (lf 927820697673220230) (lf 102816283967642) (lf 136904835915977) (lf 105565599039546)) (node (lf 7969714099905612644488) (lf 15638143177) (lf 8121147479) (lf 128658296356966)) (node (lf 106113677861009) (lf 1089987672217763986) (lf 3162419) (lf 106113677861009))) (node (node (lf 13355835527) (lf 133053390700723) (lf 14832803997) (lf 12885426206)) (node (lf 10403111059) (lf 106115221553312) (lf 129758144315562) (lf 123158187999296)) (node (lf 85772310036618) (lf 7315628109) (lf 136905641238713) (lf 85772310036618)) (node (lf 88859811120682653817520134) (lf 65426915254295) (lf 3309923) (lf 88859811120682653817520134))) (node (node (lf 13624254603) (lf 101717107957927) (lf 15101272225) (lf 14362001443)) (node (lf 47830836387863) (lf 827477) (lf 7449927759) (lf 15704342595)) (node (lf 990879889489035404) (lf 495439394686681102) (lf 1999068) (lf 990879889489035404)) (node (lf 15772115115) (lf 66526963769431) (lf 102264245534736) (lf 15772115115))) (node (node (lf 43432789811215) (lf 66524816023577) (lf 61029808136231) (lf 11677859886)) (node (lf 963870385950048390) (lf 127008023109831) (lf 134706483585203) (lf 123159664394326)) (node (lf 53330676293663) (lf 114912858284177) (lf 3162371) (lf 53330676293663)) (node (lf 61026184060943) (lf 119311441666201) (lf 102264782405656) (lf 61026184060943)))) (node (node (node (lf 1597587) (lf 11879702673) (lf 67076383981594) (lf 113260167282716)) (node (lf 97317584773257) (lf 102816283967642) (lf 1925227) (lf 117660227125306)) (node (lf 7969822190145161560200) (lf 1663051) (lf 7986896951) (lf 15704391786)) (node (lf 1008894837687255184) (lf 14832804051) (lf 3178821) (lf 1008894837687255184))) (node (node (lf 7305658333200028598407) (lf 4094107701) (lf 1843407) (lf 14362001438)) (node (lf 14161240211) (lf 106115221553312) (lf 1639370194860933196) (lf 12885819456)) (node (lf 1286173) (lf 13758980237) (lf 136905574121656) (lf 1286173)) (node (lf 127005875298439) (lf 531473140380385302) (lf 3285391) (lf 127005875298439))) (node (node (lf 11476885643) (lf 101167352135846) (lf 63229100089443) (lf 16643981347)) (node (lf 30238650327047) (lf 1679561) (lf 4722875450107926216784) (lf 16241279043)) (node (lf 17594266599438) (lf 13893165199) (lf 1056887) (lf 17594266599438)) (node (lf 129204361715851) (lf 66526963769429) (lf 117657408552976) (lf 129204361715851))) (node (node (lf 25840603750407) (lf 136901614297241) (lf 128108608643271) (lf 105565330604086)) (node (lf 3246879176145877778440) (lf 8486430125394151096454) (lf 1099011914909499570) (lf 14362214486)) (node (lf 35736342732817) (lf 1008921229322190992) (lf 3326211) (lf 35736342732817)) (node (lf 495422350444281870) (lf 136903762026649) (lf 113259898847256) (lf 495422350444281870)))) (node (node (node (lf 2617368583) (lf 1466419) (lf 6510321749) (lf 126454307012636)) (node (lf 7674638256168252850316) (lf 1423171021246464028) (lf 4501501009324950503466) (lf 128655343566906)) (node (lf 3959660571) (lf 5302214667) (lf 2039929) (lf 16643981424)) (node (lf 319523) (lf 16443449557) (lf 3293509) (lf 319523))) (node (node (lf 83572548509830) (lf 65424767508503) (lf 576514084792107088) (lf 917534)) (node (lf 86321931657363) (lf 680003) (lf 1941709) (lf 13826023502)) (node (lf 86322065875085) (lf 14832738445) (lf 1007731) (lf 86322065875085)) (node (lf 3825541159) (lf 14430134471) (lf 3252619) (lf 3825541159))) (node (node (lf 86321394720907) (lf 1515577) (lf 128658297348290) (lf 11677491246)) (node (lf 118207768879251) (lf 1630279) (lf 1990771) (lf 117661569302606)) (node (lf 18144022470673) (lf 62128917192783) (lf 974959) (lf 18144022470673)) (node (lf 1941675) (lf 66526963769369) (lf 9664593936) (lf 1941675))) (node (node (lf 96216999387275) (lf 136351858475160) (lf 127558852821190) (lf 117659958689846)) (node (lf 119307817394327) (lf 7047028745) (lf 13724918087123332661300) (lf 128657893703776)) (node (lf 53328528744465) (lf 7718215763) (lf 3277077) (lf 53328528744465)) (node (lf 96768768688294) (lf 136903761928345) (lf 126454038577176) (lf 96768768688294)))) (node (node (node (lf 10134560903) (lf 133603213631667) (lf 123709890928797) (lf 136349911810076)) (node (lf 10134659219) (lf 576496490458316832) (lf 130307900137643) (lf 12885450816)) (node (lf 2080595979) (lf 927853687049044106) (lf 4722911483303528562744) (lf 2080595979)) (node (lf 827445) (lf 9003002018649834406036) (lf 3342663) (lf 827445))) (node (node (lf 2885804043) (lf 531455546046693414) (lf 15101305049) (lf 12214255651)) (node (lf 1237015) (lf 1728707) (lf 7584210991) (lf 15033983072)) (node (lf 720662262378037388) (lf 61028197556239) (lf 1007675) (lf 720662262378037388)) (node (lf 12550791339) (lf 1777753) (lf 85771570872336) (lf 12550791339))) (node (node (lf 112710479126669) (lf 66524279136281) (lf 860261) (lf 123156980039726)) (node (lf 118209782145171) (lf 127007486189767) (lf 4501537042520552914994) (lf 128656685744206)) (node (lf 35736342749209) (lf 62128917192777) (lf 8658034753) (lf 35736342749209)) (node (lf 129754184630412) (lf 123709622509769) (lf 10200793112) (lf 129754184630412))) (node (node (lf 113811198713999) (lf 549472143847866394) (lf 1908841) (lf 128655075131446)) (node (lf 101715631349897) (lf 13490512009) (lf 16712114389) (lf 15435874405)) (node (lf 106113677893785) (lf 133605092925651) (lf 3260709) (lf 106113677893785)) (node (lf 1450033) (lf 6241804315) (lf 136349643374616) (lf 1450033))))) (node (node (node (node (lf 1597575) (lf 62126769446953) (lf 8255004699) (lf 102265050841116)) (node (lf 927837190414786698) (lf 12550815914) (lf 16644907238) (lf 12482797626)) (node (lf 7969822190145161576596) (lf 14564270217) (lf 8121147447) (lf 15435956326)) (node (lf 123705863905425) (lf 6241853525) (lf 3211577) (lf 123705863905425))) (node (node (lf 11208417415) (lf 133053122240658) (lf 14832738461) (lf 548894)) (node (lf 12013723795) (lf 12953518256) (lf 129207784521898) (lf 12885729344)) (node (lf 102265051635858) (lf 14027432139) (lf 136905641107641) (lf 102265051635858)) (node (lf 100617059360903) (lf 65426781003799) (lf 3178857) (lf 100617059360903))) (node (node (lf 10403045515) (lf 101717107957911) (lf 15101206689) (lf 15435874339)) (node (lf 47832447000599) (lf 11953940565911115726914) (lf 7449927727) (lf 15705071722)) (node (lf 144132232251097102) (lf 14027448519) (lf 1933532) (lf 144132232251097102)) (node (lf 15771984011) (lf 53332287348761) (lf 105562780467216) (lf 15771984011))) (node (node (lf 43433863553039) (lf 94300641405253634983526424) (lf 4353927054535982596166) (lf 133052584837166)) (node (lf 1253401) (lf 127007486173319) (lf 134156727894226) (lf 14362124374)) (node (lf 18143888220177) (lf 123709085556881) (lf 3187075) (lf 18143888220177)) (node (lf 61026049810447) (lf 136903762043033) (lf 105563317338136) (lf 61026049810447)))) (node (node (node (lf 106662426919046) (lf 106114751783057) (lf 67076383916058) (lf 117658213859356)) (node (lf 6493974569610265067656) (lf 35738222026805) (lf 61030076604459) (lf 123157785346106)) (node (lf 1269787) (lf 5302231115) (lf 7986798679) (lf 133056611369066)) (node (lf 1008911880453062808) (lf 16443416787) (lf 3195205) (lf 1008911880453062808))) (node (node (lf 84122371432583) (lf 1499191) (lf 1761487) (lf 15033171998)) (node (lf 14161436819) (lf 1597507) (lf 15906726093) (lf 133053792796736)) (node (lf 51131384569883) (lf 14832771277) (lf 136905573990584) (lf 51131384569883)) (node (lf 100067236438150) (lf 531472590289027094) (lf 3195253) (lf 100067236438150))) (node (node (lf 13624369291) (lf 101167352135830) (lf 106993846205060452603936802) (lf 100067235512366)) (node (lf 47830836371463) (lf 1745097) (lf 4722875450107926216752) (lf 16241942642)) (node (lf 17044175241230) (lf 936862535504150670) (lf 1056879) (lf 17044175241230)) (node (lf 129205167022219) (lf 53332287332377) (lf 123154966773776) (lf 129205167022219))) (node (node (lf 43432789794823) (lf 136902151184537) (lf 128108608643239) (lf 12214362166)) (node (lf 84122774184073) (lf 8486466157489704943750) (lf 133605831098546) (lf 133055269191766)) (node (lf 53328528777233) (lf 1008921229322158224) (lf 3350935) (lf 53328528777233)) (node (lf 495422350444249102) (lf 136904298930377) (lf 117657945423896) (lf 495422350444249102)))) (node (node (node (lf 4764852231) (lf 63225878470707) (lf 6510321741) (lf 128653330300956)) (node (lf 7674638256168252850312) (lf 1581121) (lf 4501501008774590709802) (lf 12483166266)) (node (lf 32437673615379) (lf 129206509478091) (lf 66528440295513) (lf 136355683172466)) (node (lf 417827) (lf 16443482325) (lf 3342661) (lf 417827))) (node (node (lf 109960827576454) (lf 65424633258023) (lf 576514084792107040) (lf 16241279006)) (node (lf 117108525703317) (lf 811075) (lf 7584211051) (lf 14362001475)) (node (lf 121506572230805) (lf 8707854109071898132620) (lf 8255332411) (lf 121506572230805)) (node (lf 7046897705) (lf 14430134423) (lf 3187075) (lf 7046897705))) (node (node (lf 9731940491) (lf 35737953558569) (lf 133056343859394) (lf 13087653934)) (node (lf 100615582834823) (lf 56630687948871) (lf 67627817787443) (lf 123159127523406)) (node (lf 35736342749213) (lf 53331750412305) (lf 70376932425838) (lf 35736342749213)) (node (lf 1450125) (lf 103972048106303450790821912) (lf 133050571571216) (lf 1450125))) (node (node (lf 113809185431691) (lf 136352328261784) (lf 127558852821158) (lf 123157516910646)) (node (lf 119307280507017) (lf 14027399367) (lf 16712114419) (lf 15033303136)) (node (lf 53330676293657) (lf 7718232147) (lf 3293461) (lf 53330676293657)) (node (lf 96768768688270) (lf 8265118743802991411352) (lf 128653061865496) (lf 96768768688270)))) (node (node (node (lf 11208302727) (lf 133602945163411) (lf 15101305037) (lf 11677319198)) (node (lf 10403094675) (lf 576496490458251296) (lf 129207851638955) (lf 13087801408)) (node (lf 3959676955) (lf 1053954476615417994) (lf 4722911483303528431672) (lf 3959676955)) (node (lf 1315106070263562274) (lf 1761367) (lf 3211609) (lf 1315106070263562274))) (node (node (lf 5033287691) (lf 531455546046693398) (lf 15101305041) (lf 12482723875)) (node (lf 17044108140563) (lf 1859779) (lf 7449960551) (lf 1597541)) (node (lf 8117288054694580748428) (lf 495439944778072134) (lf 16443613405) (lf 8117288054694580748428)) (node (lf 11745452171) (lf 53332287348821) (lf 9663922192) (lf 11745452171))) (node (node (lf 13758505101) (lf 66524816023605) (lf 893029) (lf 11677769774)) (node (lf 118209782145159) (lf 113812943986823) (lf 4501537041969656250418) (lf 13825343566)) (node (lf 53328528793625) (lf 53331750363153) (lf 8657969249) (lf 53328528793625)) (node (lf 1433647) (lf 136904298930391) (lf 10200834072) (lf 1433647))) (node (node (lf 113811198697611) (lf 549472143847800858) (lf 66528037642343) (lf 12214730806)) (node (lf 119309428072601) (lf 14564335817) (lf 136355885498580) (lf 917605)) (node (lf 123705863938201) (lf 133604958691475) (lf 3309861) (lf 123705863938201)) (node (lf 35737416622121) (lf 8255152203) (lf 10469228572) (lf 35737416622121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c662e782050cb9 0x1c6e10282090ca5 0x1c6c2e082030b8d 0xd5425d833e8e37) (w 0x12e425d86da8e3b 0x1c8617f82d28e3f 0x134a391c50308cd 0x12f433047258e36)) (q (w 0x131c33247278e0e 0x1c9e39387298972 0xa82395c06303d9 0x47c0a4472d8402) (w 0x18e434d81650e5f 0x1bdc1ea85f88e63 0x114c23a47338e2a 0xf961f282d28e6b))) (q (q (w 0x134a39bc1650875 0x14f42ab47398412 0x18d41b085be8e77 0x1cfe25c85568e7b) (w 0x96c11e47418a06 0x1d160d084688e87 0x954127474784a6 0xd8c1b282d28e93)) (q (w 0x16442da85aa8e97 0x7ea256c2c7095a 0x69c12845918396 0x80c15045ab81ae) (w 0x1d3e20c86188e9b 0x18623a8c0d10e5d 0xf1428f47538522 0xd840ba843a8eab)))) (q (q (q (w 0x140c28286e88eaf 0x12dc25f87068eb3 0x1c2c28786f08eb7 0x47c0a5475d8eb2) (w 0x196a3b0c1650ebf 0x1a0a3b1c6690a0a 0x19d23b2c5050a26 0x1d9e3b286f10a0e)) (q (w 0x1da628185070cf5 0x1da434185110e15 0x1c9623f87248ed3 0x173a3b5c1bb03d9) (w 0x3a3b6c16502c2 0x16dc2c2476f8442 0x1dc610181ea8b0b 0x6c23b9c01f0071))) (q (q (w 0x14823bac02b05c2 0x30c0a6477788fe 0x7542a1477982be 0x1df60d484768ef7) (w 0x13aa3bfc3e70a61 0x1ae4007478189ee 0x18bc2b186248f07 0x3a3c2c17f02fa)) (q (w 0x1af400747878d3e 0x1e2e344800e8f13 0x1604163856f0b2d 0x1e3e20d82d28f1b) (w 0x7641554791883e 0xf6c1f247938a8e 0x1e560d481f487cb 0x49a3cbc42d0da9))))) (q (q (q (q (w 0x9f2093c1290012 0x141c3394129842a 0x29407247998dc6 0x1a8c289866c8f37) (w 0x1884289862c8f3b 0x1e86338800e8f3f 0x1bc23d1c20b0555 0x1e96351867504b6)) (q (w 0x1a0a3d3c1a904a5 0x1ea633b8675078a 0x19dc352825b0df5 0x161c2dc857a8f57) (w 0x141437d457b833e 0x9b412745878dca 0x1ebe2c682c68f5b 0x1ec634685050d35))) (q (q (w 0x1ece31685050c71 0x1ed631085070c71 0x1ede31a84bb0c55 0x15be0cf856f0b01) (w 0x3c2c0c04703f5 0xa2c14380ab048a 0x13dc29747b9837a 0x1ef60e882868f77)) (q (w 0x13414347bf854e 0x72c25247c18512 0x1ac428086ae8f87 0x19b428386b08f8b) (w 0x19dc28386fa8f8f 0x1a8c28586ae8f93 0x1f3627b84e88f97 0x14aa3e7c4530945)))) (q (q (q (w 0x158435847d189ee 0x157c31a47d38ab2 0x156c31c47d58c5e 0x157c37d47d78c5e) (w 0x156c35847d98ab2 0x157437d47db8d4a 0x1a0a3edc7db0ac6 0xaa23eec6770ab6)) (q (w 0x1f8613487df8312 0x1a523f1c14d0c3d 0x1b2a3f2c5390a7a 0x18ca3f3c6c30972) (w 0x11e23f4c635096e 0x6a40fd47eb8352 0x18c4262862a8fdb 0x18ac26086328fdf))) (q (q (w 0x186c14886988fe3 0x1fd61bb86ae8fe7 0x1fde32984c90d41 0x1fe615c82bf08f5) (w 0x99a3fdc1d503e9 0x15ee38182678af6 0x16060e485810515 0x2ea3fec657001d)) (q (w 0x1ffe04f8399026e 0x200636a84c50dd1 0x1bd2401c6b5001d 0x44c3084805889a) (w 0x1bcc2ad870a900f 0x202e0e481f69013 0x203625f84b90e19 0x203e28785090ddd)))))) (q (q (q (q (q (w 0x1f6437b855b0e29 0x34c10d824e8fb3 0x1c3426186649023 0x12f425b86629027) (w 0x129422c48139026 0x19a240ac00b009e 0x1bd240bc65b078a 0x147a40cc65d0986)) (q (w 0xf5428f481b8796 0x6e410a8286903b 0x208610b8242903f 0x1592411c1b903e1) (w 0xc1c01b48258b6e 0x20a610081ec904f 0x15962b385650001 0x159e376836109a1))) (q (q (w 0x90240ec25d1039 0x1e9414e482b84ba 0x20be0fe829e905b 0xa82418c1a10481) (w 0x96c2fe483383fa 0x6ec334483584b2 0x13c25348378d36 0x96c1504839809a)) (q (w 0x20f610284d29077 0x10a241fc2910539 0x13c42a24841872e 0x211612d86249087) (w 0x7ba423c39509fd 0x30c11f48498346 0x213610b823e9097 0x213e31780630b9d)))) (q (q (q (w 0x8f2428c4f10a85 0xe5c2a3423d842a 0x199410085d490a7 0x215e0ef820310ab) (w 0x1ac242ac71b10a9 0x11fc28e485984ba 0x216e1c982d28a3b 0x1aaa42ec3ef05a5)) (q (w 0x85c26e485f889a 0x218e12a823e90c3 0x14aa432c47f099d 0x7f426948678912) (w 0x21ae0d8825290d3 0x147a436c5eb001d 0x20942c6486f89e2 0xaa22c6c2c70002))) (q (q (w 0x874129482584ea 0x173410281ee90e3 0x1e363c6819e90e7 0x139a43ac3610875) (w 0xa4414f4877872e 0x21ee1e3843690f3 0x21f632780630b85 0xcd619783350125)) (q (w 0x207243fc10f0291 0x3140a4481d8a0e 0x220e10e84ee9103 0x1032442c5010aad) (w 0x222629e888786ee 0x222e18783150b19 0x223618082f708f1 0x2202447c45309cd))))) (q (q (q (q (w 0x139427f48918222 0x22562b085569127 0xd0244bc4f10a35 0xaa244cc4bb06aa) (w 0x47c207489b82fa 0xde41b9858c913b 0xfc41f582d286e7 0xfae1f4885c86f3)) (q (w 0x14e41898113081d 0x21760df800e8b1b 0x1940a5489f8356 0x228e08881489143) (w 0x229623f83d50a41 0x229e2dd81550bb5 0x155a454c1650295 0x140c2ab48ab8992))) (q (q (w 0x22be10e84e8915b 0x1332458c4b10945 0x85427548b386aa 0x22de06383ac916b) (w 0x52245ac4f11169 0xd5c1a048b98226 0x1940a648bb80ca 0x22fe0b1814c917b)) (q (w 0x522460c419086d 0x57c30f48c381a2 0x231e2198430918b 0x114c464c4fb09cd) (w 0x23361ea84369197 0x180a467c413086d 0x9a415448d182b2 0x23140b285e10ca6)))) (q (q (q (w 0x57c2f048c582a2 0x165e2cb82c691a7 0x11da468c8d1086d 0x5440a448d58056) (w 0x1c9c23f872291af 0x10e246cc6610cca 0x58c21d48db86a2 0x237e23f88b291bb)) (q (w 0x2362470c1cf0edd 0xb5c32c48e38896 0xd5426848e591b2 0x23a6287855691cf) (w 0x93412780270361 0x23b606283ac91d7 0x47c20648ef8bc2 0x23ce13685e091e3))) (q (q (w 0x10e2459c55f1165 0xc3420448f582b2 0x594155865291ef 0x205c21b48f982a2) (w 0x23f61aa843491f7 0x129a47fc0a9049d 0x23cc3274901861a 0xbaa479c513078e)) (q (w 0x240e23a84770056 0x11d2482c2e708f5 0x43c20649078916 0x242e20984349213) (w 0x187a486c4f70a81 0x47c14048d391a6 0x24460618148921f 0x12c4489c4f70a85))))))) (q (q (q (q (q (q (w 0x245e2ca82c6922b 0x11fc28185590a35 0xd5448585469233 0x1292485c6650ab2) (w 0x3540078319039e 0x1c8c16a83bb01b2 0x16542d185a508a2 0xf441e685e1058e)) (q (w 0x194448583bd07aa 0x18ec32a85570a7a 0x156426a86570cbe 0x1994393847f0a06) (w 0x196424686610642 0x19a4215842f0cba 0x156444b85428633 0x198440b847f0a06))) (q (q (w 0x225e18c86690cca 0x168c2d284510e45 0xf241e082c70b2a 0x1e442a084f11232) (w 0x1974216865905ae 0x197c31d8655112e 0x1c9c190848d09aa 0x1984332866908fe)) (q (w 0xb4c48a83190cb6 0x10da18cc4b10cae 0x1941a0459582be 0x1c8e22282a88c77) (w 0x10da1ffc3ff0681 0x34411f4897877a 0x227629e889c9217 0x14f448dc115081d)))) (q (q (q (w 0x247e2588542923b 0xe72490c31909f2 0x14418e439d816e 0x1502491c4a30942) (w 0x197427d89258836 0x238c27349278ab6 0x19a432c866105ae 0x109446848e38cb6)) (q (w 0x205c49385410826 0x238c216861f0cba 0x12c418c89210cd2 0x180a468c31909f6) (w 0x1504212841311ea 0x238e493866506aa 0x19a247ac4130871 0x196427d861f11c6))) (q (q (w 0x2344215842f0cba 0xc6625883191242 0x151a468c7910a81 0x232c18c48e38652) (w 0x232c47182d29197 0x12c422984a10cae 0x43c14643198632 0x248612c82a09197)) (q (w 0x249e12780270499 0x115a494c26b0a5d 0x28405d4457857e 0xe0e15e83829257) (w 0xbaa177c2b905dd 0xaf41c242eb8572 0xc7615d831c870b 0xc7a176c2b905d9))))) (q (q (q (q (w 0xa5c42a431f8576 0x120e22e848290ab 0x1cda279c46109e5 0xac416d47378ac6) (w 0x118623084f485b7 0x6920cbc1970431 0xac416c4195832a 0x8660cc844e834b)) (q (w 0x20720ccc19908a1 0x157c3ab42d98ab6 0x11462af8874889f 0x1c9227ac64d0af5) (w 0xacc445457b8972 0x1d5e2b184368e4b 0x22921b9c2b506e5 0xf1c45b481d8ab6))) (q (q (w 0x24b628985569117 0x22b5c56b0001 0x15a4000456d8ada 0x15a62bc819e8003) (w 0x67a2bcc57d033d 0x163c163419f8afe 0xb1e2c982c68afb 0x160a2bfc5b70b31)) (q (w 0x16e42d745838b6e 0x15f62dc857c8b1f 0x15e2000c5b50001 0x16b416345798b5a) (w 0x15de2d18576858f 0x245a2b5c5a30ad5 0x162c2b645938b46 0x86615b82188adb)))) (q (q (q (w 0x8620ccc2b70331 0x116c0cc421988b6 0x115615f84548333 0x3a2c5c38f1125) (w 0xabc0074599857e 0x168e314800e855f 0x3a2d6c6c3001d 0x1b2c00745af8d9e)) (q (w 0x16de363800e8b6b 0x1d0a2dcc5c9001d 0x15642bd45c98a0e 0x1d0e02688148af7) (w 0x228240ac1531121 0x140c40e489182c6 0x222e289888a903b 0xc64169838f11a1))) (q (q (w 0x2342449c6570962 0x164a48bc4b10cae 0x23921e0c3c90782 0x1984215865b085a) (w 0xf242d281988793 0x197c33289190782 0x1984215865b0caa 0x245c27884f70cd2)) (q (w 0x224c190848d09aa 0xf260d682228783 0x14421688e30639 0xf0422987cf0942) (w 0x91c11143c18962 0x239600f81b09127 0x102248bc5390aad 0x134092492f8626)))))) (q (q (q (q (q (w 0x24ce05682889263 0x104249ac11f04f9 0x31c1d549378626 0x24ee08988c29273) (w 0x13ba43bc38d10ed 0x151249ec4e9071e 0x130448b493f89f6 0x250e40985569283)) (q (w 0x155a4a2c4c10aad 0x14142ab49478ec6 0x252e132829c9293 0x253640989170cc5) (w 0x198a4a7c0cf06e5 0x1e4449f4945928a 0xe0a49fc65705a6 0xd6431d4951815e))) (q (q (w 0x25560d6825092a7 0x155a4abc539128d 0xdc427549598a0e 0x257625a854692b7) (w 0x22024afc277049d 0x10ac4ab49618226 0x198c21686590982 0x54c44043c18782)) (q (w 0x258e0ae888092af 0xf044b2c4f70a89 0x1d221e0c93f083e 0x3440a64749842a) (w 0x259e29d8556927f 0x1e424b4c2e90ff9 0x1564332496b8cae 0x25921e0c3c112db)))) (q (q (q (w 0xf061e0866912d6 0x136a1bdc37b0e49 0x14342ab47258896 0x25be215865a92d7) (w 0x10323c7c6570f1d 0x14d42ab4971822a 0x25d625484cc92e7 0xeaa4bbc21509b9)) (q (w 0x22124bcc3cb018a 0x25ee25d88858a6a 0x1994334842d0cb2 0x155a4bec3c10cce) (w 0x8c007497f8976 0x198413287769303 0x260e27884da8eef 0x1944c2c1130295))) (q (q (w 0x12462268490930f 0xa824c4c5330aad 0xdc084498b84aa 0x263e29b8556931b) (w 0xcfa0a3c113028d 0x19924c8c4c10626 0x12c42a0499392fe 0x14d44c9499589fa)) (q (w 0x2666062814c932f 0xb4c4be878f1329 0x142c2ab478f8cae 0x1304215865b12fb) (w 0x199c29a878f0cc6 0x14ba3c7c6590782 0x10b43c749959316 0x266e27e85448f1f))))) (q (q (q (q (w 0x5224cec10f1185 0x14d4204499f817a 0x2686134889a8813 0x15124d1c4ff0a81) (w 0x234c21d49a58826 0x269e209854691a7 0x241a4d4c1710ead 0x1f3c22981cf12d2)) (q (w 0x25a618c83810962 0x128a4d5c8fd0cc9 0xb6a4d6c4b1038a 0xd0438e8017802e) (w 0x19a24d7c3550976 0x6dc241497b92f6 0x109421382d2836f 0x180c4d8c5470907))) (q (q (w 0x26d632b81591367 0x26ce32b81131365 0x102a4dbc40f0c3e 0x238c250433b8676) (w 0x114c25889230817 0x1304330866311c7 0x26e632c8657098a 0xe7627d837d0739)) (q (w 0x166e2be859b135d 0x12062cd84810999 0x22122cdc53d12fd 0x25ec332497f8982) (w 0x26be170847492f7 0x193c30f88c50871 0x19a44c98507118b 0x155a4c9c66506aa)))) (q (q (q (w 0x25ec33383391372 0xba40d6847a9373 0xd0400b833e9377 0xcfe2708542802f) (w 0x139a4dec4530941 0x12024dfc4fb06fa 0x12a425886630626 0x105420b86550cbe)) (q (w 0x141428185551326 0x19941aa86691372 0x12064c984130a8e 0x6de28d81b70a3d) (w 0xa724c9c32d0121 0xbec23b49b982ca 0x6b443849c188f6 0x27161aa843a9387))) (q (q (w 0x248a4e3c2550539 0x272622989bd0652 0x10cc4e5c3390861 0x273e12e881c939b) (w 0x195c22984b11245 0x12c42a349d1859a 0x120429c866313a7 0x275e091828a93ab)) (q (w 0x66446c49d9839e 0xf3419085930b4a 0xdf44d582d307a2 0x197c32b831912d2) (w 0x14f432886690caa 0x14d433385390cc6 0xdc419d814a8333 0x12c40cc89b51366)))))))) (q (q (q (q (q (q (q (w 0x198c29a86670632 0x275420984810a72 0xa220ccc9cd0c3e 0x3543fe431990fe) (w 0x2d4058432181b2 0xb8c3fe876f0242 0xf542f083210776 0x19941aa8435077a)) (q (w 0x199c20986690cae 0x10a44ec89cd0a6a 0x6641678433059a 0x194429c866313aa) (w 0x248a058c4810a7a 0x237c3324321867e 0x198405883210952 0x198c0cc82cd13a2))) (q (q (w 0x154c29a85390cce 0x19a419c86570902 0xef41f888ee8163 0xc8605789328333) (w 0xb5c33187350cc1 0x1941a083430626 0xda418082f70b82 0x714145433b86a2)) (q (w 0x31403287e2867f 0x17021e6c5e10b82 0x25ec33343d1930e 0x120610e824c87e3) (w 0x199232fc8690555 0x10ac4a347778eee 0xcee19d83c08fc7 0x12ec05887e30cb9)))) (q (q (q (w 0x12ec19d47e38cca 0x198416b81988677 0xf0417c83050e6a 0xcee19d84488333) (w 0x139c27482210705 0x21a64e484530a7e 0x42c086809d0175 0x17841e58776813b)) (q (w 0x17041ac857a821b 0x41449582888af7 0xc0028029024a 0xb3c019830b05de) (w 0x194c2bd810d0eef 0x21a43308487087e 0x108c32b8339059e 0x194433181990676))) (q (q (w 0x14e4334861f0a7a 0x196c3b186650fc6 0x19741f883c10856 0xd6432f410d8162) (w 0x15ee33284bb0b82 0x15ec3bb89570bc1 0x198423f8487021a 0x10fc301811310d2)) (q (w 0x198c0cc833b0846 0x1f8c29e85390ca2 0x196c3b1861f0cca 0x19a419c86570856) (w 0x19741f883c1059e 0xc4c1a0410d8162 0x61c1e886028333 0x544058865d02fe))))) (q (q (q (q (w 0x1014440433b821a 0x154408681510756 0x178406286690796 0x25bc3f1861f0676) (w 0x1992058c0b10cba 0xd5421c410d8976 0xa9a1e8c6650677 0xac0d743f184d6)) (q (w 0x94a2bdc47708ea 0x43c0a5465f8452 0xf8c1ec82d28fc7 0x21fe242847490d3) (w 0xb4a46cc485135d 0xab246fc3f507da 0xcbc39048ef84de 0x9bc29847218726))) (q (q (w 0xa2c05582269247 0x94a4abc287128f 0x11c41dd49698436 0x14c42978251071e) (w 0x274a4bdc26d01b6 0x265c33349af8826 0x26cc28688c49367 0x199c3328355135e)) (q (w 0xb443c748c58cba 0x142c4cb49b5859e 0x23144b7c96f0cce 0x198c2608974918b) (w 0x104c2a3866506aa 0x1304266499788fa 0x12a44db44cd86aa 0x12143328997099a)))) (q (q (q (w 0x11f44d985090cc2 0x198c18986670a6a 0x1336058865d118a 0x13f446c895d05a5) (w 0x1424295865b0cc2 0x199c20989b30a16 0x2c432b88c508b2 0x5dc1e84997899a)) (q (w 0x9b413585e10ca6 0x14c44d9850d0c9e 0x1334058865d0cce 0xdea1e8c96f132e) (w 0x11bc128437586ea 0x13361de875686f7 0x196c1f383bd11a5 0xd5433248d38a16))) (q (q (w 0xf44333865d11a6 0x14a41bd48d38162 0x234e46989b286f7 0x196c28588c51289) (w 0x14d41e888d307be 0x26aa1e8c0b10cce 0x2c427b83bd134a 0x2552462c65d07a2)) (q (w 0x87414448d381ae 0x255602d808e928b 0x14ac23e89751225 0x43432e835509ee) (w 0x199405883d1118a 0x139c4a884e8918b 0x143c233844b12a3 0x26d4215865b05ae)))))) (q (q (q (q (q (w 0x1214330810d08fa 0xf041f784f70a56 0x2c605883d1118a 0xb4a1e8c3770751) (w 0x8ac23048c5862e 0xb4a230c4db09be 0x864230496f89fa 0xb1c2c985b10b4a)) (q (w 0x164e1e389388433 0x6922d2c99b05a5 0x6e1d583a90036 0x10a20d2c11f029d) (w 0x81c2b745b1859e 0x265e1bf82d29273 0x216a4d5c26b0551 0x84415549b38652))) (q (q (w 0x26de2918950936b 0x58c2e0821111f1 0x14aa2e0c1650ca6 0xcfc32848f9890a) (w 0x14d4206810f023e 0x142c4a1465186ee 0x196c32889cd8a6a 0x274610a84de8ca3)) (q (w 0x187c21786510ccd 0x205a328c0b10cb2 0x19642178437122a 0x205e32e86510162) (w 0xef429788f31285 0x198c29c84f7086e 0x1974328881711f6 0x2c432c842f0cb6)))) (q (q (q (w 0x170632e861f0b82 0x11e2328c1ad1209 0xe1240bc1ad05ce 0x10bc32c48f38716) (w 0x241a47dc65b0162 0x8624eac475060a 0x26bc2e042198a16 0x199c4e688fa93b7)) (q (w 0xb7443f48fb93b6 0x269627b89a490ff 0x170447d894d0ec6 0x276c0588659085e) (w 0x1d8e1bb83aa8b83 0xa2247dc75d0aad 0x3143b1494d8ede 0x19624edc50b139b))) (q (q (w 0x2c62e080b1085a 0x170632e855f0cc9 0x15024eec1151111 0x85c42549df895e) (w 0x17844e6866693c3 0x15341f783f30782 0x187c215865b077a 0x194a1e0c0b10b82)) (q (w 0xf04334855d0f26 0x2c42e0843d088a 0x6240c583cc8783 0x19642b0865302a2) (w 0x187c215865b085a 0x1e4c058855f0cba 0xf3605885610ca6 0x14942e0c1d90a85))))) (q (q (q (q (w 0x230a4f1c2ab0552 0x9ac2f0864f02a6 0x44c4f185311246 0xf3422084230c06) (w 0x1974215865b0c3e 0x2c42b0855f0ca6 0x19a21e0c6650782 0x2c605883c112da)) (q (w 0x122a1e0c1fd054d 0xd8421c43cd860a 0x9c054800e8c07 0x25b646086048153) (w 0x12924f1c5390cf9 0x72414549e5839a 0x27a60dc81ec93cf 0x10ea4f5c2650d05))) (q (q (w 0x114c25349ed877a 0x27c60dc81f693df 0x52a466c8cd0bc5 0x80c14f49f380e2) (w 0x45c08d856c93eb 0x46408e856a822f 0x108420e82d28237 0x26a620c89a8883b)) (q (w 0x263a0ffc1ff033d 0x12ec33f49f78a12 0x170c0b1845093f3 0x19cc03e862113f7) (w 0x8624fec4bd0c9e 0xddc20a84170a2a 0x10bc24c86751346 0x19e433789fd069e)))) (q (q (q (w 0x12e420986730aa6 0x11d434084b70cfa 0x12dc33d867d0e6a 0xb3c1de867f0972) (w 0xbfc17c830505e2 0xd8421a421993f2 0x12f4327807d0b86 0x268e339867f0a9e)) (q (w 0x19b4327820f012d 0x58c0b284bd0b86 0x188421b867f02a2 0xbfc2a783bd1346) (w 0x86610c89f9060e 0x268e33e84b70cfd 0x19fa4fec1650ead 0x10b433b49ff8972))) (q (q (w 0x8664fc86730432 0x28061ca838b09cd 0x19dc2e1836111b9 0xd3c216807d0c42) (w 0x12f4327854f062e 0x274a327c4bb0ce6 0xef432782d30726 0x19fc4d186710432)) (q (w 0x2376030814a8c9f 0xa2a501c07903f1 0x10b43394a058396 0x115c2534a0793f2) (w 0x28062298a009413 0xe5433887210a89 0x27ec33f43958c9e 0xef433882d306c6))))))) (q (q (q (q (q (q (w 0x27e4339864f0432 0x281c33b83950c42 0x193e397866a872b 0x7ea1c5c38b0705) (w 0xf4434049fb8366 0xb541de83d0940f 0x282e33a8555072a 0x281a4ffc9ff0cf5)) (q (w 0xb9433a82d5137a 0x27fc18b85550966 0x1a021cac395077a 0x27fa503c42f1416) (w 0x8641698a071402 0x7ea10cc3950ce2 0x268a1cac1f903a2 0x27e433942198432))) (q (q (w 0xcac18e42198432 0xa224fcc4a70946 0x158c2ab4a018442 0x50404f8144940f) (w 0x28360ec85469417 0xa1a188c3110929 0x1d8a24ac28b0156 0xc4c20747638a16)) (q (w 0x8ac2d984f2941f 0x5be0b785fe89e7 0x7ba2d9c1bb0925 0x112c24b4a118342) (w 0x28564c1852a9427 0x134a418c83108f5 0x27441294a1788fa 0x286e053800e9433)))) (q (q (q (w 0x94250ec22309dd 0x6bc23d4a1f8352 0x288e0dd86f49443 0x1bda512c0b5020d) (w 0x288c3474a278406 0x28a6174847a9447 0x28ae25381d50941 0x11ea516c3610b99)) (q (w 0x1e941504a2f85ca 0x28ce10281ea9463 0x15142a183330851 0x28de23e84ce946b) (w 0x9ea235c1a308d5 0x76c0294a398376 0x9423d405383aa 0x6840f84a3b8046))) (q (q (w 0x28fe12a874c947b 0x7aa43cc8790c1d 0x68c3794a418342 0x20ae063882a9487) (w 0x6c251bca3708ed 0x24944a84a4588e2 0x13dc457492589ee 0x128c19584a6915f)) (q (w 0x15841ac87388657 0x1c42df47398976 0x18c2e54a4780ce 0x134a524ca470c56) (w 0x1c40a64a4b86b2 0x19da527c0c3149b 0x158414f4a439486 0x27162af89c494a3))))) (q (q (q (q (w 0x294e06885130755 0x171a52ac1450249 0x295e352862502c6 0x18322c9c5130b25) (w 0x1a2c52cc62b0222 0x22ce25d88b294b7 0x1a5c31a81110c31 0x1a84038862494bb)) (q (w 0x175c10786ae94bf 0x11c24a85a294c3 0xa2c0fb81f50046 0x11c4c04a63837a) (w 0x12544c0c1f703ea 0x299e0de8a658516 0xe12534c37709b9 0xe5c27f4a6b871a))) (q (q (w 0x29be2a38a6d8a86 0x29c60d380d704a5 0x10e2539c24504e5 0xb9c0164a7586ae) (w 0x29e64e082ea94ef 0x1a8a53dc45308f5 0x274a53ec6a905ae 0x13fa536c4b114da)) (q (w 0x704458485390a6 0x2a060de828a94ff 0x2a0e1ab83610dbd 0x2a1630e83d50bb5) (w 0x181a543c3590685 0x94a544c68f0832 0x23043044a8b834e 0xc541878372951b)))) (q (q (q (w 0x2a3e0e589f886e7 0x124a548c1cb094d 0x6ac0fc44938896 0xb4a54aca3b1527) (w 0xdaa1b4c36706d2 0x7e2198c3310602 0x286c1b5c021004e 0x2a66128824d152f)) (q (w 0x120c19787910851 0x8741434a9b872e 0x14bc1828488953b 0x12f42694a9f8a5a) (w 0xdb4166836e9543 0x7540ec81f486db 0x144c136862086df 0x412551c62d0f66))) (q (q (w 0x152c21d4aa58066 0x2aa62b182a0954f 0x2a6e2a18a9b0a8d 0x119a4b8c53d12e1) (w 0x14a41e64aab8a12 0xc1417c87348a53 0x168c18b8996955b 0x18a40ea81c7137a)) (q (w 0x168a4cbc2dd05ce 0xcac18d82d306fe 0x114c3148997094e 0x26f2195c2dd05ce) (w 0xb4c4cbc3170966 0x18a419584e709f2 0x155a195c2dd08a6 0x18d42ac84f9897a)))))) (q (q (q (q (q (w 0x188c30f853d155f 0xc6c25388e1039a 0x24f4314837f0b46 0x265c16988c908a6) (w 0xb7419586390f66 0x114c31482e505ce 0xcae2ac873a85bb 0xb7431489c90a8d)) (q (w 0xb7622988b1093a 0x114c25381d51379 0x14c216ec2dd06ff 0x127624289c1048a) (w 0x28821e4c3c90b45 0x11ec1e48005043e 0x18e4557861e8793 0x13a427b83810f66))) (q (q (w 0x7041e484ef0a7a 0x114c0e28623038e 0x28cc2df48c985ba 0xc242d18a3b0126) (w 0x122c46484bd0602 0xf2427484f70c6a 0x74c0e081c50c3e 0x6840dc81c703a2)) (q (w 0xb7439a845308f6 0x4aa0e3c4531162 0x14c431c42dd809e 0x15221e4c3bd078a) (w 0x9ac12648c98906 0x1a6c1e585e491c3 0x28ce180848a932f 0x17c2557c26b0a61)))) (q (q (q (w 0x1bea558c3c50796 0x2ac655885fd078e 0x2ace37283d50bdd 0x2ad627280af0451) (w 0x2ac65588ab30de1 0x1b52559c41912e1 0x17da55bc5ed078e 0x1be255cc6f5078e)) (q (w 0x13ba55dc5fb078e 0x82c1534abd88aa 0x2b0602481f4957f 0x8a2561c26b157d) (w 0x2b16128824d014e 0x18da560cac103f1 0x2b263188ac7838e 0x2442565c5030a02))) (q (q (w 0x9bc3ef491182a6 0xa2c0e48a1a959b 0x9bc1544acf8512 0x16fc0bc862e95a3) (w 0x14044c7476d8eda 0x2b563b3855695a7 0x1daa56bc4c30aad 0xafc22c476b8986)) (q (w 0x2a615e80a888b3 0x295a535c0ad14d5 0xaec4d94a578eda 0x2b660be8ad09367) (w 0x13ca086c4c90219 0x37c54544d789ae 0xe761ed839c89e7 0xcea1edc15312c1))))) (q (q (q (q (w 0x12ec52549618abe 0x16ce29d85b29497 0x25ea476c3c711d9 0x156c4a543d987b2) (w 0x20c628388309297 0x2224bdc50d1429 0xc72043c0870006 0x14625084a300a2)) (q (w 0x16ca044c4250739 0x12ec4a9439d8986 0x254e28289788b67 0x1d324a5c1771295) (w 0x142c4c449798ac2 0x42b880729517 0x1ce027831e8003 0x1cd422988d505d5))) (q (q (w 0x235613a82a68ae3 0x2b6e005800d0f0d 0x2a7a56ec02104a1 0x2b42774adf89ee) (w 0x2b6c10f885c95c3 0x2b6e0b5860890bb 0x122a571c04d1301 0x2542572c4771382)) (q (w 0xd6436b4ae790ee 0xddc2084ae98b9e 0x2bb620989dc95d7 0x1b9253cca7908f5) (w 0x120c0a14aef8ec6 0x2bce052812495e3 0xe257ac1c103e9 0x4cc0c64af78612)))) (q (q (q (w 0x2bee023828a95f3 0x93a57ec0a50511 0x70c0924aff81b6 0x13ac14482870642) (w 0x7541434b01843a 0x2c1600281249607 0x1b82583c1a915c9 0x1622584c5d706b2)) (q (w 0x13c09245798af2 0x255a2c4c4950516 0x11cc1a74b0b837a 0x2c3e060856c961b) (w 0x128a588c31b094d 0x258431a4b1388ae 0x2c5e03c81fa962b 0x8742408027049d))) (q (q (w 0x2c6e55884369633 0x16fa58ec7c308b1 0x2a745364b1f9496 0x108c0924b21838a) (w 0x13f41c9852e9647 0x2c9e108818c964b 0x14c256ec02315b9 0xd3a17fc30105fe)) (q (w 0xfcc07142df85be 0x2cae0d381fa9653 0x18aa596c0a5049d 0x29ba58fc47f163e) (w 0x12a42674b2f83b2 0x2cce10285be9663 0x93259ac0dd049d 0x12e43184b378352))))))))) (q (q (q (q (q (q (q (q (w 0x2cee16b862a9673 0x18ca59ec3c5086d 0x2d0631b8b3f838e 0x13aa5a1c2710a5d) (w 0x1943af43218642 0x2d1e0de8494968b 0x2d2626384c30e09 0x14b25a5c06303dd)) (q (w 0xc4c36b4b4d89ee 0x2d4629d827e969f 0x212a5a9c3131139 0x1bbc2f786750a1a) (w 0x14dc299869496ab 0x2d66288870896af 0x2d6e06880c30bdd 0x2d7610b850d047d))) (q (q (w 0x2d7e33581bb0cf9 0x155a5b0c55b1109 0x47c2ff4b638ab6 0x44c3034b65822a) (w 0x188c062868c96cf 0x31433a4b698bca 0x173a5adcb5b0bc6 0x26125b5c15b02be)) (q (w 0xf2c4ed4b6d80c6 0x130c0dd872a96df 0x2c006812a96e3 0x2dd6068824096e7) (w 0x7aa5bbc1111221 0x71454e4b798372 0x9640ae829c96f7 0x2dfe03886d696fb)))) (q (q (q (w 0x2e06264807103dd 0x5325c1c4c70aad 0xddc4304b8580c6 0x143428986ee90c3) (w 0xb5c1898704970f 0x1ab25c4c3430682 0x1b7238dc8570e36 0x1c525c5c4c90986)) (q (w 0xde25c6c5610aba 0x1ae41bc4b8f8c16 0xf861f0860f0842 0x62c210c20f0555) (w 0x2e4e12281f49723 0x12f44244b95850e 0x2e6610e84ea972f 0x2e6e16b84c50685))) (q (q (w 0x5225cec53d081d 0x12dc3764b9f96b6 0x2e8e4e986eb1743 0x2525d2c1a906dd) (w 0x23d25d3c1db03b2 0x18c0a54ba98ac6 0x1d7a5d6c11f1757 0x18c3164baf80c2)) (q (w 0x200640085569763 0x25d60dc89750945 0x24125d9c4d51589 0x540ca49058356) (w 0x259a00ac1eb03da 0x4843c14195896e 0x2ede186889c976b 0x562b485830029))))) (q (q (q (q (w 0x1ba22c1c25512f1 0x2ee62888b8708a6 0x1d7428084530ddd 0xc942564bbb8de2) (w 0x12b60e087ce864b 0x29e25dec07f03ed 0x47c3164bbf9476 0x2f0e04083949783)) (q (w 0x41a5e2c3f30a5d 0x4b40bf813f07c2 0x2f1e2168800827f 0xe0a5e4c9350c59) (w 0x27c25e5c4ef127a 0x27c60a5827f00c2 0xaaa5e6c7790bdd 0x22842e64bcf82fa))) (q (q (w 0x2f4e0c182aa97a3 0xa9c5e7825516a9 0x1a3433a86ef042e 0x2f561058bce96ab) (w 0x5640af860f0bde 0x2f660d085c897af 0x1cba5edc2350539 0x154c4f84bdd96b6)) (q (w 0x12b625884ac93e3 0x12dc25c86eb0dd2 0xd3423d4bdf8dda 0xccc46f4be183f2) (w 0x13dc29789130a8a 0x2f8e15082550f4a 0x1a8c2b186b903fa 0x1bb41048be297cb)))) (q (q (q (w 0x5ec37285cd0ac6 0x2f8e35186b902fe 0xd841ac87970dc9 0x108c5f286e497cf) (w 0x2f9e5f384d097cb 0x7f42a284f71461 0x1bb45f286a30ac2 0x504505898097cb)) (q (w 0x151c35c81d503b6 0x15844898ad497d3 0x2ebc0fb4beb8d46 0x2fac29f877b17db) (w 0x2f943768be90a7a 0x18b43468be317be 0x2f8e2ae883a97bf 0x1a8c1488a510dd9))) (q (q (w 0x7f43468bdf0c1e 0x2f962ae855694a3 0x2b525f5c0230365 0x2fbe2a2853d09ee) (w 0x1d9c4b884f712b5 0x2fbc209853d0aae 0x2944376856113e2 0x2f7c30782910222)) (q (w 0x256e31686a30d1a 0x18b45ad872f0d19 0x1584150495b92b6 0x14dc5c3855693e3) (w 0x15843764a518dde 0x2fbe25f86e897bf 0x2f2610b85371791 0x1bba528ca510ce9)))))) (q (q (q (q (q (w 0x2f2634686751792 0x1a343518bdf14a1 0x151a528c95b1746 0x20b43514ba383aa) (w 0x1a8c5ef8bc912ca 0x2840ed8142905b 0x138c55a8a1d0156 0x183c11285450a8e)) (q (w 0x1a34528882d0522 0x256c377482d8d46 0x19d43468215042e 0x18b429e893492b7) (w 0x159401e8280926b 0x5240a580c9019a 0x15a401ec11f0a7a 0x191437386b704ae))) (q (q (w 0x1bb2064c6a30cea 0x1adc01e8569040e 0x32415086450dce 0x183c21186e50ac6) (w 0x19d449a8291051e 0x256c416862d0d46 0xda4224403d8d1a 0x2fa2064c3f309fa)) (q (w 0x55c3078423041a 0x59437281610b9a 0xf40a886a30c5a 0x33625f89f6807b) (w 0x10e2103c9670dd5 0x6543754257945a 0x1b942ad87670962 0x1a342a386ed0de2)))) (q (q (q (w 0x156c2098b1a832b 0x1bb2416c6f10dca 0x180e0c285cd0c06 0x2f4249acb770bdd) (w 0x47c1558b9102a2 0x654216862d0daa 0x65601e868d0416 0x2f5c41686030555)) (q (w 0xf40ca820b0826 0x18b437886e50ab6 0x20b622082aa8c07 0xf40ca820b0c06) (w 0x4445aa860e832b 0xa9c4b2826f173e 0x1a34105862d17ae 0x180e01e81950dca))) (q (q (w 0xaac5668151173d 0x2f4c307862d0222 0x1a340ca820b0c06 0x83c12b4603807a) (w 0x2f5c376855f0826 0x2f724adc62d0dca 0x2f5c4ad82a704de 0xf40ca868d0dca)) (q (w 0x24d24adc6030c5a 0x256c211860f159a 0xf433a868d0c5a 0x1bba01ec603032a) (w 0x2e0a0cac6eb122a 0x8dc13d46038a22 0x1c40f6423783d6 0x196c264879684f7))))) (q (q (q (q (w 0x24d650386e48f2f 0x1bb24adc07103e1 0xf432d8967897a 0x18b2528c557145b) (w 0x80c3764b1b82ca 0x2ee437581bb046e 0x1baa11bc2150f9a 0x155c11b89151472)) (q (w 0xe7437542378cea 0x10944a8844b08a6 0x13dc48989650952 0x12a41ce44258dd2) (w 0x2d5622589131473 0xb3c16888770b49 0x1b4034856a96ef 0x2e4605782228ad7))) (q (q (w 0x155a5dcc7cd09ce 0x156c5284bc98abe 0x2f4637286f10ece 0x13dc3758b551771) (w 0xf432d868d122a 0x29425dccbd116ab 0x294637286ed0abe 0x19d45288bb9170d)) (q (w 0x151a528c68d0a7a 0x2d6c3164a399472 0x2f462ac85569773 0x28b43b386f10dda) (w 0x2594211860e945b 0x2f7c11b8bd38522 0x2f7c2ab42378d46 0x1a343cb8237170e)))) (q (q (q (w 0x294401e865b0cea 0x28b201ec6a3145a 0x235c154423796aa 0x2b345ad884d04aa) (w 0x2e1c33a862d023e 0x28b401e82370dde 0x14f452886750d1a 0x704252403d8d1a)) (q (w 0x15f42cf83d6846f 0x21360ec84a48f2f 0x158c14f48d783a2 0x287c05e872e945b) (w 0xf434684b90dd2 0x1840dc87ec96ab 0x9345608a9697af 0x2a6254bc1a9143e))) (q (q (w 0x158c4194a999582 0x2fa612a86e517bb 0x2bd25f8c99f049d 0x12e43748bf38352) (w 0x1cec3464bf5807a 0x1b945fbc5630eba 0x1bba5facbe917ea 0x2fcc5fa4bf98a02)) (q (w 0x1e0a5f9c03d17d2 0x138c1298a7101a6 0x2b9422c82770a86 0xf40d48ac10ff6) (w 0x2fd62b188fa94e3 0x2fee25b868d0a76 0x1bac5fd8be914e1 0x1bb437286a317e6))))))) (q (q (q (q (q (q (w 0x2d543164a718cb6 0x2fa629e8a0696ab 0x2eec37785371269 0x2d545fb8b0708a6) (w 0xf432d86e50d1a 0x2eee5fd86e4926b 0x1734150851908a1 0x2a5c0fe8207041a)) (q (w 0x1bc42b1868d0d72 0x2eec01e86eb096e 0x1a8c53889350dd6 0x81e32d86ed0dca) (w 0x6a449ac83303e9 0x704251891508ae 0xf42b182550962 0x14dc5aa8a0694e3))) (q (q (w 0x1a3456f86ef101e 0xc142414b558dd2 0x2eee3dd8b4d12ca 0x2b125aaca7116a9) (w 0x29c45aa81a9122a 0x2e4a538c03d0dca 0x2d5627b87cd0ef6 0x2d544fbc9f70ddd)) (q (w 0x12dc12a803d1066 0x1ba422a868d0ac6 0xd845d44b558dd6 0x29e42a4807d0b9a) (w 0x11643be8a3b0a4a 0x2f740fc87fb1226 0xf412a8b550352 0x1a3456f89f68a93)))) (q (q (q (w 0x17325aac6e9096e 0x1eec10683bd08a2 0x2d540d48a97158a 0x81c53886eb0a92) (w 0xf435c865b0dda 0x81e35186e50ac6 0x21e22a4c74d0dd9 0x2fa243cc6b90906)) (q (w 0x1bb434684bd0eba 0x29c610386a30dca 0x1f3c5aac1a116f1 0x12f422984b115ca) (w 0x1bba5c9c6ed0406 0x12f45388b9315a6 0x1b942b1868d0dda 0x29c637882070d46))) (q (q (w 0x1a3429d8bf50dc9 0x151a569c6eb0986 0x130c00a4b93919e 0x98c15040158376) (w 0x27d41478203002a 0x1bc4376856308c6 0x1914346803d045e 0x29c43758ad30dce)) (q (w 0x29c610386e50d46 0x27da569c8f50a8d 0x1a3437484b11226 0x1bb425e86e50ac6) (w 0x80c2b1898a9753 0x2f7444b853097bb 0x151c2098879090a 0x158c3468ba90962))))) (q (q (q (q (w 0x29c437682030dca 0x254243cc2070d46 0x2ea627b8b7796ee 0x1ae4374845513ee) (w 0x28b24fbc6ed097a 0x290423b4bdd8406 0x11de3768203097a 0x23242928a411589)) (q (w 0xf435c8477090a 0x10943768203097a 0x28da23bc68d08c6 0x11dc25481eb0342) (w 0xa44307842508b2 0x6ec4fb846317ba 0x12f410188790dd6 0x1a341038a710dda))) (q (q (w 0x81e35186e50ac6 0x14c2212c47f1541 0x11de136848507ea 0x1a8c3728b1b040d) (w 0x21e62098960840f 0x1ba2464c0710ebd 0x3340a58b5117ae 0x336377803d0d1a)) (q (w 0x1cea4fbc80f0dd1 0x28de34686eb1742 0x7e2400c75d1001 0x196c40081a9041a) (w 0x228403080710b9a 0x14f436a803d0ebe 0x1a8c378855d0d1a 0x10b43468bc10c5a)))) (q (q (q (w 0x27cc32d4801840e 0x1ba44078bc694e3 0x1fb4025831c96a3 0x151c20f81c1094a) (w 0x10b401e891516a2 0x23e25a8c68d0a7a 0x24344688455087a 0x33435c84f7124a)) (q (w 0x18b45e08b510dd6 0x336400868d040e 0x1ae45bb490d8962 0x20bc3fd492589ee) (w 0x1bba417c03d0352 0x1ba422a89250922 0x24343758313105e 0x33425486ed0976))) (q (q (w 0x14f421686d50d46 0x336400868d040e 0x12c45d289f7146d 0x2f4c30784230a8e) (w 0xf434680cd0522 0x2f7c40082070d46 0x68456240cd8d46 0x334538449183de)) (q (w 0x10b45e0862d0daa 0x1baa066c2070d1a 0x2ac3c148018ed6 0x3e403a824f027e) (w 0x254080802f01ee 0xde402e820d0132 0x51207bc6b90892 0x200207cc09101f2)))))) (q (q (q (q (q (w 0x3dc32d807113a6 0x1b540a88207007a 0x17340ab860f0d1a 0x18b40ae85ef02c2) (w 0x512080c6a3019a 0x1ae41b480b700b6 0x196c1018100827f 0x17342f7813f01ee)) (q (w 0x55c0b0815d0c1e 0x1a8c01e842d0c5a 0x1bb40668151040e 0x4060ab862c81ef) (w 0x1a8c07b84230c1e 0x1c12066c0cd040e 0xa7207bc75b101a 0x142c38b413f84b6))) (q (q (w 0x7c08442078a0a 0x2006100883a8eb7 0x2a62406c063127d 0x275a417c007034e) (w 0x744145490d8392 0x1a0c4618638924b 0x27de12a883293af 0x1a0a51bc1d30285)) (q (w 0x29c630e86391276 0x2a2a54cc1d50515 0x8745f84b518986 0x2e860a8899e96ef) (w 0x2f0615882b5075d 0x230a549c0811525 0x71c59c4bc782a2 0x19f259cc7e90c6a)))) (q (q (q (w 0x6f40e280b10986 0x28de51b828a97a7 0x2f5e21b83a50291 0x16ba14ac5790529) (w 0x143c285870911a6 0x12ce25984a48af3 0x1a025eec9610cfd 0x4225efc5130a16)) (q (w 0x71c3f74bf1933e 0x72c58b47ef8fe2 0x2c5e289890a8fe3 0x2f5a5f9c4bd0c69) (w 0x2040fd4bf58226 0x2fee49d861097ef 0x155c5fec4bd0ded 0x87437c850b17ff))) (q (q (w 0x300e49d86189803 0x24ec49f80630b79 0x301e3d48436980b 0x302621b83c50bb1) (w 0x302e26084b70dbd 0x2a0c2e583550ba9 0x303649282a69507 0x8fa607c8b90c39)) (q (w 0xa22608c0d104b6 0x143c33d4c138266 0xc141fb4c158a26 0x14b6297852d0726) (w 0x1ec24482e7069d 0x7da60bc1c3001e 0x306e0de8c19841a 0x307633989c50cfd))))) (q (q (q (q (w 0x178a60fc39f0861 0x179a4f5c83513d6 0x177241ac83510b2 0x21661cf8b5b018e) (w 0x2c4610cb8b0aad 0x4cc4b282269847 0x13dc3874c258242 0x14d429c877b038a)) (q (w 0x236e46d8092984f 0x10c20980fd03b2 0x25943dd891300ee 0x30941138191024a) (w 0x18ca614c1510156 0x309c2ab4c2b922e 0x30be0e28813185b 0x20342e34c318516))) (q (q (w 0x30c261ac66d1867 0x19fa618c3bd1852 0x2f7c3dd82550e9a 0xef461885130f3a) (w 0x30c6058842f02a2 0x18dc61bc4f71469 0xb544b688c307a2 0x1dc46f8363069e)) (q (w 0x6442c483ed0016 0x2ac6128c29024a 0xa0e0a8810f0506 0x2e4a1e8c4f712a1) (w 0xa0c0a8828b03aa 0x23042ff42839862 0x5440bd8c329727 0x30a449d86089853)))) (q (q (q (w 0x30a60a886250cda 0x170c43e81b91051 0x2c40bd8c250516 0x1554289862112da) (w 0x5446188c290506 0x20342e742838162 0x2fec33b815102f6 0xa0c31788298cee)) (q (w 0xa1a141c0b102a2 0x30a66098bfb9746 0x1c3a617cc2f050d 0x155c618c5350a72) (w 0x128415d88c49867 0x30e63bd8286918b 0xa0c6178bdf09ee 0x4c459881dc8507))) (q (q (w 0x4c625e8c2d0516 0x13761bb853509b9 0x84c38d81310e26 0x13c410e82150162) (w 0x4c6298847d0a5e 0x30c4598cb490aad 0x30c44ec85ae985b 0x30ee2ab8c2f8a6a)) (q (w 0x4c6136817b0261 0x4c226ec4dd0c6d 0x14d46004131877a 0x4c41414c018df2) (w 0x30f60e1828a8263 0x31062bc8c3f8246 0x87413688110262 0x4cc4e941318506)))))))) (q (q (q (q (q (q (q (w 0x310e6138c310516 0x155c21b89af1025 0x310e10e8c4302a2 0x3102600c21d1801) (w 0x874620c26d1022 0x2c46218c00988b 0x4c61418c450262 0x137629784f109b9)) (q (w 0x1292098c1311851 0x7142588c018b12 0x87461889429887 0x250e14181311886) (w 0x1be430d841917e9 0x4c40a889430a16 0x13724a1c283043a 0x18dc20c850b112e))) (q (q (w 0x8744a1862f0bfe 0xa0c1368151042a 0x49414444dd8262 0x4c426e89438f82) (w 0x4c6141826d1022 0x158c141c55f0d59 0x31162b086f689bb 0x4c4623c4dd0d4a)) (q (w 0x212626388488263 0x3094624c9e90515 0x312e4b380630402 0x120c2a384a90acd) (w 0x155c40786e908ee 0x312c10e86ef0a6a 0x5ec2e6820112ce 0x159e2b186b90162)))) (q (q (q (w 0x312e3dd83ed186d 0x313621785350dde 0x31342ab8c4b170d 0x3136217867512ce) (w 0x54462682550a91 0x313621786e50ac6 0x305c0ee808d17e1 0x12d402f85470652)) (q (w 0x13f449582d306c6 0x1ae40a8852f0a62 0x9b4316860f0226 0x225c23b842f0436) (w 0x25cc40786e90832 0x158c30789670dde 0x3134217821d02a2 0x18b405885670322))) (q (q (w 0x10bc09886e50d46 0x155c4898b8680bf 0x19d41438c2703aa 0x23621780b112ce) (w 0x204449387c10f05 0x158c02f808d04da 0x10bc09886e50d46 0x2365e9828a80bf)) (q (w 0x1762098c4bd0cfd 0x20366088567901a 0x225e3d484510cfd 0x10bc0a8880d0b86) (w 0x30d43b282150162 0x16fa5e9c0b102a2 0x189431086391002 0x1f6c0a8817b17a6))))) (q (q (q (q (w 0x18725e9c0b100be 0x1d9410a8c111276 0x305e3d4896c97e3 0x2fc63ed842f17e2) (w 0x30d6304893b0cd9 0xf144604bf197e2 0x2f4c5f886390bfe 0x2f4e02f87db02a2)) (q (w 0x14d42ab84bd0e29 0xad400d4bf18e2e 0x169c2d4857f0afa 0x13c428d81b708ba) (w 0x105c20a835f0a8a 0x175421b87370826 0x6e1e284bd098e 0x155c0dbca6d1861))) (q (q (w 0x2c45f8801b06bf 0x12f4356445d840e 0x14d42bec5570a37 0x155a2d3c2070d5e) (w 0x18dc29a85a997e6 0x5ec2d3845d17e3 0x117610380b102a2 0x18622d3c8c10c2d)) (q (w 0x1c541e28c4d9182 0x25cc38b4c4f897a 0x25cc460861a98a3 0x8741038c51078a) (w 0x11740588151189e 0x17c3ed8bd3043a 0xf14228445d8672 0x18d4601867e97a7)))) (q (q (q (w 0x314e12d874c989f 0x29c41e2896d189e 0x30d4312496d8162 0x1f6c0a88c2912da) (w 0x2fca4b6c45d00be 0x310c388401b8036 0x2f5c2ab4a718986 0x14e45bd8710986b)) (q (w 0x2f5c5388c51186a 0x18e430e84190226 0x185a538c0b102a2 0x314628288b9122e) (w 0x310c05884c30b4d 0x21be43785428b4f 0x314405e824f04aa 0x314662183c50a0a))) (q (q (w 0x2c0c5c983c50b4e 0x30a40a88a71078a 0x17c3ed845d12da 0x169e29c86f488bb) (w 0x2ffa414c1511051 0x2c410e86f90a6a 0x310c40c496d9852 0x14e462186f494e3)) (q (w 0x20a44b68a710aae 0x10bc22e862f0b0e 0x117602f87db0162 0x5442a4c7a50a91) (w 0x17c3ed845d0d46 0x30a2414c42f0162 0x259c44286ef043a 0x1f6c22e86f10322)))))) (q (q (q (q (q (w 0x20a421780b100be 0x2e4e217896694e3 0x5ec30781131741 0x7c25d0c42f0c5a) (w 0x744214833500c2 0x151c54e84fb0372 0x2c0c58080fd0342 0x8745d0824f10e2)) (q (w 0x5ec5c988850dde 0x1174378882914e2 0x10bc058805f0fb6 0x11760ea894680bf) (w 0x18d4414c20311cd 0x251e02f843091cf 0x12f436f4a71873e 0x2a0c21c4b938992))) (q (q (w 0x30a629c86dc9743 0x1bd262ac9170d55 0x20042e54c579282 0x262431b4c598dc6) (w 0x1c4c4c4870c98b7 0x317e3e5855698bb 0x29ba630c50b12e5 0x318e144821d1532)) (q (w 0x18ca62ec20718b9 0x25ac3704c659282 0xe6c05d4c678ce6 0x138c253409f813e) (w 0xa1c24a8589044e 0x31ae038898498d3 0x1822636c39b1255 0x189452f8c6f930a)))) (q (q (q (w 0x31ce023812498e3 0xeea63ac1130c31 0x201c4f94c7785da 0x1a8263cc62f0dae) (w 0x118262cc67318b2 0x1c04286853507f6 0x167c163858f08b6 0xe1c17983d70b42)) (q (w 0xd0c21d82b30646 0xe1e26483570682 0x2c0a1ebcba30515 0x104c2a383d7184a) (w 0x17c0a881911742 0x20a441d871487f7 0x116e25484c90402 0x176412d874d0ba9))) (q (q (w 0x104c2a3845b08c3 0x1324414867e88b7 0x104c2a3845b0952 0xffe1ff855688b7) (w 0x116c2e387c706ae 0x292462c8ba10992 0x1bc222dc0b102a2 0xfec22d458f9002)) (q (w 0x71425243fb80be 0xfee26e83fa88b7 0x2d3c254845b0de9 0x2ba41a084d1061a) (w 0x1b5c03384c90dee 0x17c62285cf0402 0xfee1fd86a50162 0xa7c19d812f0295))))) (q (q (q (q (w 0x2c0a097c20300e2 0x14d4633433b88ba 0x11b4433445b8dc2 0xb3c43b837d0776) (w 0x13dc2958c3712ca 0x2e4c22d87bb01e6 0x150a22dc3e702f6 0x117625881c518d2)) (q (w 0x104c2cfc33b0a8d 0x1d3412a87bb12c2 0x31d44f945a187ce 0x31c2414c6351003) (w 0x10c422d88290b42 0x31e426e817b02a2 0x30a222dc17b02a2 0x5ec5c9855708ba))) (q (q (w 0x1f6c33986e30a0e 0x96c097861c984b 0x2614302412f8e9a 0x2c44008071025e) (w 0x30de3a68634825f 0x4bc310863904b6 0x2c43ed8c710162 0x1c44c2861c825f)) (q (w 0x1844635862e98b3 0x5ec22d8c25025e 0x17c0a880b107f6 0x2dc3ad81b0825f) (w 0x36c12883e707b2 0x11c424443fb84da 0xfec1c283bb0eea 0x1dfc0c8821d04a2)))) (q (q (q (w 0x10c457f83e701b6 0x4bc136881100be 0x11c41c283ba87f7 0xbc0d883d908b7) (w 0x14bc1288c6d0212 0xf9c06d877f043a 0xfec0bd894715fe 0xfee097826d1022)) (q (w 0x2a7443881b91479 0x1b8410e8afe8eb7 0x2e4c150888504aa 0x2c437185cb0402) (w 0xc8c20a8796947b 0xd0421c843b05e6 0x1bec2ec83570686 0xbce26486d10e06))) (q (q (w 0x26323cbc0db0eb5 0xeec16780b70056 0x9442c5884709fe 0xa82015c0db15fe) (w 0xac2c5c25510aa 0x1e5c5d084130a8a 0x2c451e84c91492 0x1e5c28086f88057)) (q (w 0x1324179802b12da 0x4bc0a880e7147a 0x29240c883fb0fb6 0x29c4058805f128e) (w 0x87444286ae8057 0x10e420985471606 0x1fdc35885c706ae 0x54401586a50d42))))))) (q (q (q (q (q (q (w 0x4bc1fd87db00be 0x74419a88408057 0x2a742a3854300c2 0x2bfc58180fd0f2e) (w 0x2e4c44286e1043a 0x3f60bd80b10dc6 0x186a423cc590161 0x1c44c284c9110a)) (q (w 0x215626480710f2e 0x211a4b6c8850df1 0x20a2423c0b110aa 0x87457f82550e9a) (w 0x21545b0863690ab 0x1324423862f0c72 0x2c402f815101fa 0x4bc4a383fb0fb6))) (q (q (w 0x5ec638802b02f6 0x54402f80b10056 0x17e49f82188057 0x3f608f853d1869) (w 0x18c068872f0b89 0x24fc335412f90fa 0x4be058812f0ebe 0x33210cc73b0b89)) (q (w 0xac0a8812f825e 0x211e29e85a887f7 0x1e1431086230a26 0x334058819107f6) (w 0x1d4433f43fb8056 0x215625e86970f0b 0x19ac4a3c93b0c0d 0x10644968604931b)))) (q (q (q (w 0x21544c680fd0a7a 0x1a3a42ac0b10ac6 0x33442a86770ea2 0x14f42b185a890ab) (w 0x188431185130b53 0xfec0bd88550c5e 0xac06680b102a2 0x11ae16b846a87f7)) (q (w 0x52a4c6c2030c69 0x26a43024a3d8222 0x2d863a8894694e3 0x29c2612c1e50295) (w 0x3345b086770f52 0x19b43a8862494e3 0xfec066868502a2 0x12f434b43fb8056))) (q (q (w 0xafc24189d296c3 0x1eec1fa83ed12a2 0x14d43f2869909ee 0x31661368b610aae) (w 0x3d41f6837b12a1 0x1a6427b87bb169a 0x3164287850b0d26 0xfec13680cd0322)) (q (w 0x1a6207ac02b0162 0x2f5c5b089731896 0x3340a88a890226 0x99a62cc60704da) (w 0xa840f78293036a 0x31643114267853e 0xac05880f502f6 0x2eb42ea40f587f6))))) (q (q (q (q (w 0xa4e0588151097a 0x14f44b2897d0bad 0x54403180fd0826 0x142c4c74c598162) (w 0xfb415f8950931f 0x31a63dd84f71776 0x5441498c590ebd 0x316607a802b019a)) (q (w 0x47c3a98c25053d 0x186a612c0b1097a 0x106429e896512fa 0x3094638c0fd0826) (w 0x3340a88c5902f6 0x52a62cc0f50056 0xef42284a5b94b6 0x25f431b4c798f76))) (q (q (w 0x16fc31a8c7918f7 0x1eec31b4c7982a2 0x26a42ab83bd0a16 0x2fcc63c817b0bfe) (w 0x2d043184c798a7a 0x31641368c789683 0x2c406683fb01ea 0x31a437c40f58056)) (q (w 0x263e1368191131e 0x18441488a27053d 0x5445fe898f02f6 0x1a3c1fd80cd0162) (w 0x10da07ac02b01ea 0x130c34a83fb935e 0x263e1e280b102a2 0x155c21b89af0fc9)))) (q (q (q (w 0x2a2421b4c5982a2 0xf144c78c5898f3 0xac06687b10d36 0xa4e149898f81ea) (w 0x1c5430c83c51351 0xa4c0bd80b1097a 0xa4e01580cd01ea 0x176262cc7e50aad)) (q (w 0x31f629e8949175a 0x3f420c89490c39 0xa4c63e817b0a7a 0x3340588151131e) (w 0x2c2149c0f50056 0x14f44c7c55717fa 0xac14985870d1e 0xd5c39b429381ea))) (q (q (w 0x1ecc4234c7d8b8a 0x3d401580b10c46 0x158c62240f58526 0x2eb42e340f581ea) (w 0x146c07e429382a2 0xa4c0bd86090832 0x1a9406680b102a2 0x189401580f50d0a)) (q (w 0xa0c352429381ea 0x3d614980f5108f 0x29d42098965070d 0xa4e28a856301ce) (w 0x9b41c3ca1104a1 0xe7c149866b01b6 0x10bc34582010992 0x145c26986968527)))))) (q (q (q (q (q (w 0x1a6c63e843907fe 0x132410083570526 0x29240a8868b0b8a 0x1d82149c563085e) (w 0x94253ac42f1492 0x7bc15081a104aa 0x2c453a8292975b 0x1b5a149c0f50056)) (q (w 0xa4c63ec68f1192 0x10bc01580b102a2 0x31ac303429381ea 0x10bc5c94c7f8d16) (w 0xa7c0f0827e9903 0x2964306853d0522 0x7862b1842f00e2 0x1d7a52cc47105d9))) (q (q (w 0x141c30e41e183c2 0x78463f4c838c0a 0x10bc01580b102a2 0x31f4149817b01ea) (w 0x10bc01580b102a2 0x95461b41e181ea 0x155c28686370f76 0x2962149c4c90ac6)) (q (w 0x8a41dd80050eea 0x14bc57f87bb156a 0x36c13682510efe 0x14f41f382930c42) (w 0x188c058842f0c56 0x13242b18bac8527 0x20ec31080db0402 0x292410082930c72)))) (q (q (q (w 0x18bc2b181510b7e 0x784058842f0c56 0x2c52149c0f50056 0x18ac2ff87758832) (w 0x4a457f483b885e 0x5ec41d412984aa 0x5440f0862f0526 0x297c3af41e181ea)) (q (w 0x10bc0f086850c4a 0x54401580b101ea 0x3d60b288c28057 0x3d40f0c10f067d) (w 0x21f403185cd0ba6 0x22a4149c0b10986 0x22a60b2893e9077 0x43c04680b112ce))) (q (q (w 0x1662046c2931076 0x2c645e582938f82 0x234c2da483b843a 0x2044393881313b2) (w 0x12f4046826d14b3 0x43c624408d8162 0x18c0b2814b0402 0x14d463485d6975b)) (q (w 0x170c2898a06986f 0x31260588bad0b9a 0x14d42e989150bad 0x2c45d68c490a72) (w 0x31263f1833e975b 0x30c2516c1651459 0x1bb2624c1651892 0x120c2a384a917ce))))) (q (q (q (q (w 0x310435c86e908ee 0x20ec6248557101e 0x20442b1820100c6 0x31042ab4be784da) (w 0x204441d8c371893 0x2eb45f385cd04da 0x2362b180b1011a 0x12f42aa801b0e29)) (q (w 0x259c0b280b10ac6 0x203200dc0b1011a 0x8040b281ef0462 0x158c150889700c6) (w 0x28c4100876702ca 0x8c60b285630402 0x158c11884610b85 0x81c1af423182ca))) (q (q (w 0xa8412a88111076 0x80411881650ac6 0x204441d435f8162 0x221437782a104aa) (w 0x158c100835f0de2 0xd7e058823102ca 0x14d42e98b7b0bad 0x176428285570a72)) (q (w 0x6c118835f0b9a 0x6e2b180b1011a 0x1400e80bb020d 0x13f404e8309006e) (w 0x1cb2046c5310a5e 0x232118c1650ac6 0xac118825500be 0x17e058806302ca)))) (q (q (q (w 0x1812118c0631151 0x158c33c863d04ce 0x18c02f823102ca 0x6c05880e70402) (w 0x30142e1405f8a2a 0x6c0b280b100be 0x17345b6860e80bf 0x6c0b280b100be)) (q (w 0x163c0b28c0480bf 0x16f2118c1650ac6 0x305c11885cd1276 0x5942b180b100be) (w 0xef4626405f8036 0x158c05884bd011a 0x3182046c26d02ca 0x1c0413342318ac6))) (q (q (w 0x20ec118864b0c36 0x80411780e7011a 0x594058856300c6 0x23613688110a2a) (w 0x234133c9850c1d 0x2360b280b100c6 0xd7e2618c430c2d 0x1c2c38884531105)) (q (w 0xdc41bb83c50e2e 0x44c20c840d086e 0x154c26384c306be 0x31421afc1650ac6) (w 0x187430d821d1606 0xd7c11881650ac6 0x2c403189850162 0x18c046826702ca)))))))))) (q (q (q (q (w 0x1752046c1650162 0xe2c5cc4231897a 0x175c133c4f70f76 0x9b4408823112e6) (w 0x10642e6811317ae 0x17342de84191812 0x5942b180b1011a 0x6e015801b00be)) (q (w 0x267414581c51025 0x2c425e81650cfe 0xafc15c847480bf 0x8c64b2859e811b) (w 0x24541afc1c512ad 0x163e51f8c6888c3 0x1c3a2cfc4030291 0x20ee2c7880d88c2))) (q (q (w 0x20ea2cfc59f086d 0x158c50385390a6a 0x281a41dc0b102ca 0x12c4386489780be) (w 0x14e429a880d1226 0x17e02f883b112e 0x5942b1858f0161 0x144c33f805f17be)) (q (w 0x12f4503405f80be 0x14e429a81948b1f 0x6542c786ec832b 0x3c017808e832b) (w 0xa2c50081c303a2 0x5222c7c6b900b6 0x2e1c2c7810f02ca 0x18433a80b1032a)))) (q (q (w 0x163c11a874c8b1f 0x158c05881950dda 0xa822c7c67502ca 0x1bb4101814d046a) (w 0x17c33a858f032a 0x17e0b285630162 0x2c425e81651805 0x230c0f08616832b)) (w 0x59450385391276 0x195832a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1582191371073917348503010435743750),(10,17780493497008663775869606343720894498),(11,807170154837630486127003123784),(13,304928561504733795832515784213013448892447),(21,1008911881325519001),(30,117660227911766),(40,1062978719843991756),(41,1067464172697141387),(47,2776734089997543135317691203816021475644153887),(57,128656552321179),(67,113261375783055),(68,1094492921246490777),(70,15571148995),(78,65289816507427531120648328),(79,134700644655253),(84,116009685147786),(88,1425454),(100,616568194572596504687400919185),(102,117660630597718),(122,3579060199205053390874),(123,15705358447),(124,4462667441650463633521269512716428),(126,316945899096179481974566813727),(128,963817603619627037),(134,11677851727),(139,123615100291544634567647238),(141,14942159955973921529862),(147,12483526811),(148,532369530894214046190336942106),(151,529896372116492806076521250847),(152,100063007653935),(159,4722911454162711928864),(163,144132232452423694),(183,702614870398582801),(202,3793241446168994515082731126710303),(203,11289920815357093109778),(204,495454788252196878),(207,1819509228529057826),(210,32437673574414),(219,16644980859),(227,133606435250206),(255,122105197422654854925770786),(259,136355683164247),(268,6862837384142958477328),(280,136903963140278),(283,129758144315567),(286,806209208243904550),(299,529881862866524327267141337120),(307,75264598352503625911558290),(317,4058639506978097152031),(321,105561774104640),(329,1022419931696873606),(330,30225396254380090307395612),(343,80273610948675),(355,14794739153262386675778),(364,544999333096251417),(365,12027736550504451858438),(366,111612913737874),(367,7674777890850203615367),(373,963883583378350214),(374,1035941177416278150),(375,1035945575865442438),(377,337597329290436865246954299798544793665550),(383,136903225057464),(392,36876296268389994860224554),(396,842270989000892438),(398,113263389532298),(399,128656552321162),(400,1099011912291991699),(402,32947139744653367101161538),(405,545000433682071611),(408,1067481219825541326),(410,8154384215269987958920),(413,133056813293750),(415,15772115098),(431,133056679076022),(436,1013426478418247825),(437,96768768532615),(438,123159329751184),(439,15906234534),(441,247614305056168015007240699910),(442,284756435243643170799032221702),(444,1013429226861772953),(445,75264229494205337832972438),(447,133606435250378),(449,117661972979858),(450,133055135768722),(451,55617339886204340199088142),(453,119311374639250),(458,11745411214),(462,486447590205251631),(480,12953518129),(484,8560117965864955469854),(486,16644907225),(488,1121529913046384852),(491,14765482138),(492,9187518998433074962585),(493,47830836420633),(496,8302030247994227081244),(498,977399330331181209),(501,1121520016837673154),(504,136902151168176),(509,1058416287686524960),(511,38689980154716620715581454),(516,63228093284426),(517,129758144512205),(526,1013431425616593053),(528,106114617442449),(530,38690090848697359412887599),(551,508960090112598033),(552,508960090112655377),(554,15705358563),(555,16242229475),(556,16242262243),(557,4908920073965447274378494494294162),(558,129205167112348),(560,136904969773238),(565,292187098568775833105761493039),(571,1121523314298642585),(576,1094477526137757862),(577,121509458231453),(584,599219200853962171641084895246),(585,8375371309099063795754),(586,12550750355),(590,75264155684704996470218931),(598,133606435250351),(601,129206375235754),(614,977334451627892768),(619,1819521877275213875),(622,12885958753),(633,968374537145409671),(634,74957828291419568188227608),(636,576527830432489519),(653,105560565874735),(654,38690090871222506590363704),(660,15638143161),(662,75264635291046463315312792),(676,5030567478077582940749641472663584),(690,14351864145614343323654),(691,614061785242665164097852801055),(692,1747451634491129890),(693,122406174417886809864421391),(694,15089733908562725388294),(695,1842027226665910306),(696,73450914556265487358607560),(699,3318037),(700,599218596354023787987507011671),(701,1044962122311057582),(702,7084126252134899908655),(703,3187015),(704,102816082608267),(705,833228057832972320),(706,3186995),(707,1117015867252465760),(708,111612980969628),(709,6826079012781124231200),(710,481935742965375005),(712,1058448728514674830),(713,436896998114123801),(714,4722803382616940863513),(715,15052993570294320398402),(716,124804368777350),(717,576525631073411131),(719,38690164563607810654593046),(720,2776735451127010767068390377205846271951495200),(721,80273610948638),(722,1121517267186155714),(723,128657893843040),(724,4353868486297396830238),(725,828762948495417479),(726,1035908187906162790),(727,1089951383434608754),(728,1008927826257715356),(729,508950193568473105),(730,80273610948720),(731,1053922586415644778),(732,657604719695413264),(736,1999025),(740,544971292731129894),(769,576527829425381423),(797,4058644027621966602257),(807,6863008480241096318998),(808,1040455772629557383),(815,8929061901822569136274),(908,8264925050529462878257),(909,864786795630829615),(910,508960089509019718),(911,126457662546031),(912,121510599205058),(913,123709622329528),(914,8375371313497647243346),(915,15436464239),(916,11677851751),(917,4058499894839557218321),(918,4722659247634904252433),(919,32437740757014),(920,9150422796067836272662),(921,1117015863091658841),(922,1094503917638443206),(923,436897547735801887),(924,508963937799643153),(925,70376663924795),(926,79171347423262),(927,576527830432489575),(928,576527830633816167),(929,1090000867430719627),(930,6161744005855139651682),(931,453139857111976738960368787554),(932,100615380738099),(933,954878033860771985),(934,4722875425365424463904),(935,85769423954013),(936,391845606865502239),(937,702623118883528763),(938,38690090871222505516490808),(939,436899747295928352),(940,126458199482487),(941,73449143448113492298948622),(942,136354878636151),(943,32437740757006),(944,436884901942517774),(945,63227824889878),(946,136351656632407),(947,136353804632183),(948,136354878374007),(949,481917598943272974),(950,123154966519841),(951,8965991420966902775942),(952,4169459592354651783206),(953,109962371203209),(954,436892596711964701),(955,2587199538700616384697763089001288994284314769),(956,436879402505281550),(957,1999019),(958,1044962122311065775),(959,1121523864993988761),(960,136905506832562),(961,963850593868234838),(962,6715119293821257777183),(963,864771402066083904),(964,1008886590141939808),(965,837749804301860922),(966,247613398103517356856889901090),(967,8301953677456122576942),(968,123709890822338),(969,14765531296),(970,1040432131049119914),(971,601703845755405626338317819918),(972,1117005969500332110),(973,963870386218524806),(974,963875885588340800),(975,117659958960158),(976,819735405792378934),(977,12953444512),(978,9150548936445525671993),(979,1040432131183337622),(980,9150593984536427307062),(981,9150593972441799458873),(982,1121496924475826326),(983,14315123807345938333762),(984,1117010367815278650),(985,136353804115998),(986,136351656632350),(987,13825335326),(988,7158178975446732234886),(989,136905506881720),(990,12550815921),(991,106115422945458),(992,12550815883),(993,1062978718233223343),(994,1117025761380720704),(995,1116998272918937664),(996,1117015865104982112),(997,1089988770453708864),(998,136905506963634),(999,1094504467595583658),(1000,136905507012824),(1001,136352327802993),(1002,15033442334),(1003,136354475286558),(1004,16644833409),(1005,136354475802753),(1006,1117015865105063990),(1007,123708011643033),(1008,123708011634841),(1009,85214298890254),(1010,15704998011),(1011,15436636271),(1012,15704383518),(1013,1044962120432017583),(1014,1040432130981970062),(1015,133604488110110),(1016,8670811983992216232071),(1017,8929061886975671803965),(1018,1089976668779077696),(1019,927847088032440384),(1020,15503745190),(1021,130303940485286),(1022,783706608773414958),(1023,14832328853),(1024,5755888597589509275679),(1025,927821796849270862),(1026,8634085096041432768608),(1027,1008892084880662555),(1028,1117019166458519654),(1029,842269899086741643),(1031,133055269232743),(1032,842274297670213779),(1033,15704899695),(1034,391845605254864921),(1035,1044962121035997319),(1036,1053965469784858720),(1037,38690090871222504845148185),(1038,4464621029226963206169),(1039,12549775403),(1040,4353949547791886106646),(1041,770176012574310414),(1042,1116998822675087512),(1043,119306676412550),(1044,702623119822938144),(1045,4464643538426188316697),(1046,123709890764976),(1047,828762948562706567),(1048,69823804902845401987997718),(1049,797207507151290400),(1050,1116998270905163831),(1051,9150422825756194070571),(1052,129207784136843),(1054,38689795687281930933755921),(1055,4722659249284775673885),(1056,1103505068840812700),(1057,1802357),(1058,864757652734271518),(1059,123158188269632),(1060,463901001410535438),(1061,4353683833214512390169),(1062,129206173704362),(1063,1008885487811026959),(1064,1933429),(1065,136355885498604),(1066,37222724793058022750373983149220954143),(1067,79169199677487),(1068,819738700904062999),(1069,995414828352340162),(1070,601696894284350887331099623488),(1071,8633940980853356912704),(1072,36876591452328369815248951),(1073,833230805940977686),(1074,38690090848701209583083568),(1075,1121530463070650568),(1076,1121515618656944322),(1077,8486326530506415587462),(1078,684627416971264024),(1079,8707439730071584833592),(1080,1094477526070509718),(1081,529881862313108488206638432270),(1082,4722875442959757869073),(1083,133605831188693),(1084,995357646566055968),(1085,4722803382616873762841),(1086,6715398548333900587023),(1087,1121523315976560841),(1088,391830761847865369),(1089,1094498968359362743),(1090,70376865292398),(1091,549502382632525850),(1092,517964540521439258),(1093,436896997308817433),(1094,127007620407462),(1095,1099011915513651410),(1096,436892596644823057),(1097,837771247530205330),(1098,549504033309442113),(1100,508960089509019662),(1101,106115221397657),(1102,50582501416991),(1103,8523269556600267137170),(1104,355801964828901393),(1105,265729972281516054),(1106,316949224417041257691416559641),(1107,5756068777307792465944),(1109,576527830432210991),(1110,576527830633791591),(1111,1121529913046163639),(1112,15772434602),(1113,508966138500882511),(1114,133604756594739),(1115,4353827965996116664345),(1116,17594266656790),(1117,4058720588815631900689),(1118,355801964828868625),(1119,436866207761702926),(1120,576514084523212829),(1121,391843406298734618),(1122,8707921672962383143112),(1123,14362984545),(1124,355816809309667359),(1125,102816283967515),(1126,450656118203935247728965500960),(1127,995365892903338016),(1128,1099008066551611586),(1129,1040432681274515591),(1130,1116998822675218584),(1131,15772238001),(1132,1121523315976626377),(1133,3570063135776119052114335925764128),(1134,78617229123610),(1135,1121515617918664857),(1136,1121502422369714342),(1137,1094503917571129538),(1138,126455515504777),(1139,316945899502030365196670066718),(1140,576527829895536727),(1141,1035929081647349934),(1142,4353868498392762802201),(1143,1121502421899804825),(1144,549489737577488415),(1145,133055471313042),(1146,995365892903272480),(1147,111608618254418),(1148,1121530463137759433),(1149,9150621006130567921774),(1150,4722875442960026763343),(1151,950360688727310483),(1152,129207784259659),(1153,70126220951341723301773506),(1154,1040455772629491847),(1155,1117019716349132998),(1156,85220339187794),(1157,4353823445353052389407),(1158,102816082534539),(1159,549471593488007199),(1160,247715023881977881),(1161,16712098028),(1162,16712098027),(1163,70376663924843),(1164,544999334170386520),(1165,549489737040617501),(1166,50582501416989),(1167,1999083),(1168,4722659247085215547417),(1169,1121523865061171353),(1170,12550807706),(1171,101167352135815),(1172,1121530462130938039),(1173,116560246309013),(1174,576527829895405623),(1175,549497984585973839),(1176,94018714427538),(1177,116011027546259),(1178,52896777248792998891159584),(1179,549497983914860570),(1180,123616834470152191827386402),(1181,391843406298734621),(1182,133605831123122),(1183,391843406298734606),(1184,70376663900239),(1185,102816283852946),(1186,133603213631642),(1187,56220806388076311113629727),(1188,576527830633791575),(1189,544988885588344857),(1190,8965991420965225054342),(1191,2028456387020017684943183752126474),(1192,1099011914909532372),(1193,544983389170819097),(1194,6493974576207536177288),(1195,133053457809578),(1196,576527830633791543),(1197,4058639506428005761055),(1198,1802445),(1199,9150449852305653301398),(1200,508960090381475872),(1201,391848903789723673),(1202,16712098012),(1203,117655193960495),(1204,842273746773524627),(1205,576527830231138359),(1206,8929233008368819224672),(1207,1121531011081502914),(1208,50583038287901),(1209,70376663965806),(1210,581900127495812405858616868907),(1211,6604483882421530288210),(1212,508942495779250208),(1213,616564265231199967617458257975),(1214,576527830231138391),(1215,576527280475299919),(1216,7158129430352400441490),(1217,9039454100151123853394),(1218,17594266656782),(1219,355801964828925969),(1220,576525631207882859),(1221,833236304170188832),(1222,35737416622110),(1223,8264925041733974016096),(1224,58829241442374),(1225,62871706699349633019265160),(1226,75264635254966529005322272),(1227,9150422813659485626426),(1228,391830761847857166),(1229,16711909589),(1230,698105774689484831),(1231,83015275634714),(1232,106115154288793),(1233,128655075172406),(1234,16712097885),(1235,1933405),(1236,53332220059677),(1237,136902151168160),(1238,15772434619),(1239,1925213),(1240,129755795439773),(1241,121510599155912),(1242,12953321617),(1243,75264598438093461523185876),(1244,4722803367771655045151),(1245,1040455773166428295),(1246,1094504467595583690),(1247,133605831139541),(1248,127008761258150),(1249,8966158054153384018055),(1250,508960090113040416),(1251,833236304170287136),(1252,73450951463264434129584322),(1253,15034138703),(1254,4353949563736952135705),(1255,4464621029226963197977),(1256,6604483882421463040082),(1257,1925340),(1258,1117019716349272262),(1259,9150404781668655431706),(1260,129205166907531),(1261,517962341497954329),(1262,517964540521439261),(1263,134156190974157),(1264,35667554695511681882382361),(1265,128655075270710),(1266,1062978718233125003),(1267,102816082509963),(1268,770176012641493006),(1269,1116992773347090489),(1270,977351494393790496),(1271,1094503917571096746),(1272,508942495779258400),(1273,355810211233259546),(1274,4722875425365692899360),(1275,833263246433067040),(1276,1058470171071824010),(1277,8486322025257252274310),(1278,436899747295928351),(1279,126456051916854),(1280,133603213394067),(1281,792729752825897095),(1282,129205167055002),(1283,549504033108009025),(1284,1090000317876617386),(1285,990879889489027212),(1286,1802417),(1287,549497984585949210),(1288,752161614132011022),(1289,8375371309098996416554),(1290,616564265231199969267866681426),(1291,8596759261230744076336),(1292,453136230334535913870138818642),(1293,873796744135131270),(1294,8966135548799832473746),(1295,1040432681274695830),(1296,8523413684433464967302),(1297,8634085135073625366571),(1298,65288783381671362860073107),(1299,1008859097451601967),(1300,1040455773166289031),(1301,15772434634),(1302,436884902009765919),(1303,1040455773166624934),(1305,16644907217),(1306,134155452711068),(1307,990894732896059540),(1308,990850748470747183),(1309,127008760782983),(1310,265729972281516046),(1311,6825871830151606951968),(1312,752161614132011050),(1313,8486511180284925698087),(1314,1049448126262599814),(1315,79170139185167),(1316,113259361722383),(1317,4722875446807444717585),(1318,355810211233259542),(1319,2914833287466285522969),(1320,1008923976758902870),(1321,396364601467789343),(1322,66496823735047507567280266),(1323,123158188392481),(1324,463045192032726539389098655855),(1325,62266542601553247421587470),(1326,102265051283483),(1327,927847080649941007),(1328,8929021365024385925136),(1329,102816149790750),(1330,873801143859667114),(1331,106665178693807),(1332,4501537042520552955954),(1333,133055739748507),(1334,16644980971),(1335,16644980972),(1336,41210611658979982150685779228593750047),(1337,1116998273120755879),(1338,64985075903464448433971231),(1339,69823103782471361639809159),(1340,8523413693231168536710),(1341,1094503917571063974),(1342,8486466149785069477952),(1343,15772434607),(1344,12550791322),(1345,113259362132049),(1346,9150287705671201398812),(1347,4169459600052776476686),(1348,1008908581582118970),(1349,576523981604872279),(1350,58034195302167282289475616),(1351,8670987641421523443850),(1352,1058470170803527855),(1353,1040445325188653191),(1354,1040455770549117063),(1355,8523269561548874842287),(1356,15906332826),(1357,129756399468738),(1358,133603213631658),(1359,136905574105272),(1360,4722875446807511826479),(1361,963872035351486494),(1362,65289410570967669760229521),(1363,553996086386753568),(1364,436884901741330464),(1365,4243246590093725286470),(1366,1094503917571219657),(1367,1121523865061171383),(1368,1117015867252736089),(1369,53331817357341),(1370,134704335896755),(1371,7896134288640320413774),(1372,8634085116382599127127),(1373,8929233021562488823895),(1374,1094503367748239538),(1375,12953518255),(1376,96768768655499),(1377,136902151168175),(1378,1089973376754573478),(1379,129208119345182),(1380,129200267509790),(1381,129200737411102),(1382,136904298733721),(1383,7158178969947227742342),(1384,136902150979737),(1385,1062919887313829920),(1386,9150548930944343949422),(1387,576527830432440367),(1388,136902150955161),(1389,7084252339176946802713),(1390,101167351849095),(1391,136905506996408),(1392,1094498966211616915),(1393,7158129430351393734795),(1394,136354945843366),(1395,1099011914909589718),(1396,8265069165717538734161),(1397,549502382296875034),(1398,995358745406431261),(1399,8265105178570498179094),(1400,7379571414133529280652),(1401,85772310077578),(1402,129204428857510),(1403,128103306305670),(1404,8265136729060617158800),(1405,102815746875531),(1406,102816283811987),(1407,968375087236792473),(1408,1099011912292032668),(1409,15906332850),(1410,85772309971079),(1411,1117019716348993711),(1412,8929151952371149840465),(1413,133053457809583),(1414,69823841841416834479612046),(1415,1012654900665982928595003260938),(1416,1058470171138932875),(1417,1090000867968204970),(1418,436899746691678238),(1419,391843957598208031),(1420,1094477526137757831),(1421,963823652343128097),(1422,8929287105995609694383),(1423,510074822237994280462605221918),(1424,136355213959351),(1425,1013431422596300938),(1426,136904030462136),(1427,8265010637067546493080),(1428,75263934283242612441890950),(1429,824254950485901447),(1430,828762948696760467),(1431,16644980913),(1432,8634112124787297796143),(1433,648580472037040158),(1434,968375087236792467),(1435,1040432681274720431),(1436,16308363294),(1437,927798153926205470),(1438,4722911471757045719072),(1439,133606165790750),(1440,62679277158430),(1441,9187577545776577298584),(1442,355816808303026193),(1443,12550791315),(1444,128658296397871),(1445,4058499894839288782865),(1446,136905507012792),(1447,1008919573410086987),(1448,576523981403381807),(1449,481935742965604383),(1450,770207352883642415),(1451,128655343706227),(1452,1089997561647743031),(1453,963870386016215063),(1454,517946396499173398),(1455,8633913996085943459883),(1456,102262030942255),(1457,549505682912428129),(1458,10469466139),(1459,837755296490446875),(1460,963872585039691799),(1461,1008885483583037465),(1462,211686776753070097),(1463,544998782669152281),(1464,3947868970543292342289),(1465,13087752347),(1466,4353823445353052291103),(1467,73449143452635228633554970),(1468,770176012641493030),(1469,133606434889911),(1470,4722659249834464370713),(1471,8265069139324829949967),(1472,355810761995763743),(1473,576527830432407599),(1474,211686776753012753),(1475,133055269232695),(1476,70730646445173506249973774),(1477,128656685785135),(1478,16644055105),(1479,8302012226449093894172),(1480,116010960470195),(1481,13825335343),(1482,6899915550115562381482),(1483,4169428061659769200654),(1484,1099011913835569335),(1485,463918595744325646),(1486,50582501416986),(1487,7896026202244900970522),(1488,7600707147089931108384),(1489,1802411),(1490,130307631538351),(1491,1067467471634702478),(1492,1121529913046384834),(1493,211686776753045521),(1495,78619041071135),(1496,963817602411536399),(1497,837770698042949747),(1498,64684431138816591129526358),(1499,111606604718111),(1500,963870386016665623),(1501,1121529910898655389),(1502,932341891634380939),(1503,8523413693231168536719),(1504,64877025058838),(1505,113811198886023),(1506,1121530462734844057),(1507,725127372453699610),(1508,549504033309442145),(1509,1094498968627724434),(1510,64683139596477515096645646),(1511,106114684526745),(1512,549505682912452718),(1513,4464621025927757037585),(1514,106114617417881),(1515,316948619179273614888397955098),(1516,752167662586880050),(1517,38690016845524641283047447),(1518,6715051742576968646688),(1519,133053121749079),(1520,8523413689380864647334),(1521,544971292731113504),(1522,549505682912428097),(1524,531485235679338555),(1525,126456052375695),(1526,6494042137343000051743),(1527,1035945569489346646),(1528,1089941486487068702),(1529,7449468958),(1530,316948619179273614888397955101),(1531,932341341542989959),(1532,1089988765688979542),(1533,14765482162),(1534,123152752181295),(1535,8264717872852311474223),(1536,1062978717226451100),(1539,5030592243527460656241649041981472),(1541,13825335403),(1542,106115422945434),(1543,9150287688074652803094),(1544,36574359866792833389576223),(1545,995398333932773533),(1546,126456051982423),(1548,96218677125262),(1549,102816082436238),(1550,7600878266832736665632),(1551,15034073175),(1552,8634004038396240904239),(1553,8634004063685411029110),(1554,430850286501143724369079697439),(1555,136901748416635),(1556,128656685883470),(1557,1053912689468620830),(1558,8929278100440655773743),(1559,8929066391127203037307),(1560,16242262139),(1561,1089999761275011182),(1562,2596450519886038569183922129985562),(1564,16376094898),(1565,599219502089126275331358900334),(1566,12550619275),(1567,12550643851),(1568,616567286476112590585946103895),(1569,15772115100),(1570,123153960140865),(1571,15033958529),(1572,41377130174974479090319942347771461719),(1573,9187573046574459355289),(1575,819740901605302304),(1577,38690090848676467014230048),(1578,8633940988001189216320),(1579,8634085103189264957519),(1580,1053944575976980590),(1581,8928800657306295296030),(1582,74962330094151373320732759),(1583,73147908157910118145310784),(1584,70376462598231),(1585,136351992701082),(1586,1053912689468366878),(1587,73147612964968942518779982),(1588,9187573041076901224601),(1589,355810211233259549),(1590,134702188167317),(1591,7084252321032857444366),(1592,5050706267291207922469980359360543),(1593,85772310036623),(1594,85769423413275),(1595,569517707998579937309006938246),(1596,554653358406423108493335019552),(1597,8928800659505318387742),(1599,62266542601542253311950879),(1600,14429315119),(1601,1116992773615968284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19f20f0c1310161 0x78461a85391886 0x65430281130832 0x2fd20cac1650ac6) (w 0x144c5ef8605134a 0x17c2b18165032a 0x1baa0cac01b0056 0x158c2ab85391886)) (q (w 0x28fc3dd423592ce 0x10642b18757077a 0x8d45c386ed0c1e 0xac02f81950cea) (w 0x17e00d81650162 0x1c520cac1651551 0x12f40f2819504b6 0xd6c3d742358162))) (q (q (w 0x46420185650872 0xf0c0b285631186 0x100c21b43bf877e 0x1c0c32683bf1186) (w 0x158c5038c530da2 0xefe034806d02ca 0xefe1df83c50e29 0x8d41df859f0aad)) (q (w 0x3440b285630162 0x1eba11ac165127e 0x105c20a8aa706ba 0x32c2b2867f0eae) (w 0x1a40f085570b3e 0x5942b180b100da 0x1a6337863d0cf2 0x155c4fe84030295)))) (q (q (q (w 0x8d43d480690262 0x1d9c0b285630162 0x245c375406980be 0x2c4034854880db) (w 0x17e02f81650ac6 0x9b405884bd14b1 0x2c642cc8bca80d3 0xd8c0484131843a)) (q (w 0x35c085805b11be 0x1ec003826d005e 0x1e0c6208c3a83c3 0x8d613688110246) (w 0x30bc03485631891 0xefe136881103c2 0xa2c1df81c30f05 0x1a463481e1046a))) (q (q (w 0x1a613688110ac6 0x1a40f0cc431025 0x8d6015801b00be 0x30d21dfc16516ed) (w 0xf0e4be861b0226 0x281c28584190c35 0x30c40b285630786 0x267c08345499886)) (q (w 0x44c0b2852f013e 0x193620c89fc8b1f 0x9b432683bd0b1d 0x30f43c1458f8c1e) (w 0x203c374858f11a6 0x99c2a486ef12e6 0x9b44088069046a 0x17c00d85630056))))) (q (q (q (q (w 0x6b45bd8b4880d3 0x2f2c2cc80d704a6 0x8d610e81230242 0x35c03d81ad14ed) (w 0x48c5da4267805e 0x8d453688128a93 0x2dec22a423598c6 0x2f2c2cc82670b1f)) (q (w 0x19360908123043a 0x4d421d83510121 0x1ec0858103077a 0x48461d802f01ae) (w 0x1d3462e4757840e 0x158c3ab825514da 0x2214377475782ca 0x158c32687570de2))) (q (q (w 0x203602d81408eaf 0x2c411a875718c5 0x1d5e0018b04846b 0x17c034823503c1) (w 0x23ea0f0c02b0036 0x2e9c1a38365120e 0x310c22c8c3114de 0x204409283bf00ee)) (q (w 0x2c321a3c10f0ac6 0x220c1b1832900c2 0x2b4214875b0362 0x4942a380d312d2) (w 0x2c043e08b0309f6 0xefe3ab80b1043a 0x2c0c1228ae511f5 0xefc22c8c3114de)))) (q (q (q (w 0x158c0f083471886 0x6c02f8069046a 0x99c2db401b8056 0x318a0f0c4c31692) (w 0x6e02f80690036 0xa2c02d81d1011d 0x10c202fc02f15ba 0x74c09e401b8036)) (q (w 0x39408340698516 0xa244ec876e846b 0x17c61e800e868f 0x6a02fc8110da6) (w 0x14095401b9396 0x114c40943bf8006 0x233c07c475b8e4e 0x158c1de88df06c6))) (q (q (w 0xcda07cc05b02ca 0xb4c16e8363174e 0xcc05b80b50ffe 0x16c07c810b020e) (w 0x23741df879b16e6 0x25207cc10f02ca 0x47c33542dd9066 0x20ee07e878a866f)) (q (w 0x1e1625e81650f09 0x2c425e80cd0d2e 0x1dc16e48978036 0x1de0b285630256) (w 0x109c24188df1549 0xb7602d80b51416 0xd941b184830b49 0xb7402d8b7300ee)))))) (q (q (q (q (q (w 0x59409780f904aa 0x1de1df879b16e6 0x42c048802101c9 0x109c24188df0066) (w 0x1c005883a81f3 0x3e44fb809885bb 0xb7424183650066 0x4f40a080b50826)) (q (w 0x1dc0b2856300b6 0x10c40b280cd025e 0x1de00d802b112e 0xc24475824b0215) (w 0x14bc27e82d308ee 0x3e613688df0a62 0x2dc2097c42712b9 0x16e43c586c70402))) (q (q (w 0x2c00682bb1456 0x2b12100c2bf000e 0x9b40978c6901f2 0x155a100c20105bb) (w 0x28ac3c5853703c2 0x3415d85790b5e 0x31a415f80070016 0x80413680b105ba)) (q (w 0x2b120f0c5630162 0x9b409780f91776 0xac0f084308403 0x1de03b801b019a) (w 0x6c03b816510a9 0x2c46128b6083c3 0x1eea16ec1650ac6 0x30d429a8699099a)))) (q (q (q (w 0x158c3038a890226 0x158c16e8c7102ca 0x1dc0f0826d02ca 0x281a03bc01b019a) (w 0x3441e2859f16c2 0x5942b1866b0d36 0x3343b3878503c3 0x2c40f08be90162)) (q (w 0xfea0f0c767019a 0xb7634d8695078a 0x8542a981e70501 0x1cbc05e824f0ec2) (w 0x59408f8aa904aa 0x2c426182dd0162 0x6c066807703c2 0x1d820f3c56302ca))) (q (q (w 0x130c16e81e703ca 0x3340b285630162 0xa520f2c01b00ee 0x31e4348863f025a) (w 0x158c554825f04c6 0x158c14f83c502ca 0x80c34b41e782ca 0x2c434d81e705bb)) (q (w 0x274c41b871083cf 0x8bc27a81b503d6 0x3f4209828f0542 0x28b405881650ac6) (w 0x80c38a41b581ce 0x6d605881b5099b 0x79c0da850517d1 0x1dc0f080cd03ca))))) (q (q (q (q (w 0x2e4c058401b8036 0x6c0dac42f00ef 0x7964c587ba83c3 0x158c503850d0dc2) (w 0x19cc1f381e102ca 0x1b820f3c01b085e 0x13d66148535122a 0x79c2bcc2030dbd)) (q (w 0x6c21784f50162 0x13d661f880283cf 0x2044297801f18da 0x944127810b020e) (w 0xac0f380db04da 0x79e00d83e7085e 0xa84119c2331701 0x20ee0b285630f0b))) (q (q (w 0x158c41d85a10cfd 0xffc4b045a182ca 0x5942b1885586aa 0x1eec389489780e2) (w 0xa8412a88970a6a 0x281c1f381650ac6 0x208a2d0c0b10b42 0x43c08d828b0032)) (q (w 0x660ff814d0296 0x6e4058823903e1 0x52c087867f0516 0x281c0588071029a) (w 0x79c2d0820302ca 0x46e058801b03c2 0x52c0878c270515 0x46c058807102ca)))) (q (q (q (w 0x116c0d8411b83ce 0x41c00f821d0736 0x20443bf852f0216 0x36c1368251049e) (w 0x6c01583e70236 0x133441d8a068237 0x6c21786e303c2 0x79e08d86830162)) (q (w 0x1c542a8807110a9 0x1b8c0f081650ac6 0x6c0f380b1085e 0x95402f41e78236) (w 0x18740a5810f0542 0x10bc3718071130a 0xbcc26681650ac6 0xe7c21786e300e2))) (q (q (w 0x79c07381650ac6 0x46c058802b0036 0x46e2838a0680bf 0x6562bc825b0329) (w 0x79e54e8b5510e1 0x10bc50385010dc2 0x1404370423981b6 0x14d45bd86e085e7)) (q (w 0x8e222dc42f1852 0x654339845b0af2 0x106414a4195885e 0x9e45038519086e) (w 0x18f433c826304be 0x158c0b282a104b6 0xffe1ff84388473 0x15441ff83550cfd))))))) (q (q (q (q (q (q (w 0x158c150825b0472 0x8e6058807102ca 0x68c38384531451 0x6e42da81f10342) (w 0x52c087828b1402 0x2004386871313b2 0x14e429a807102ca 0x65411c82030236)) (q (w 0x78402f80b10036 0x65411c82030cfe 0x2c400d81e100be 0x5942b1813e8473) (w 0x59412f8018827f 0xa7c33c89b900e2 0x158c0b2863d0cde 0x17c0ca8239027e))) (q (q (w 0x66058801b03c2 0x20444698c3d0b5d 0x52c12a8709021e 0x281c15088850a06) (w 0x1c4a09fc1650ac6 0x4fc1018a070a02 0x6dc05880710f2e 0x2c403885150f2e)) (q (w 0x17c05881950032 0xeea00cc01b03c2 0x42c55a801f148a 0x1dfc57f852f04a2) (w 0xcc45d3401f84da 0x1b8427b89130a56 0x1d840308a070a1a 0x29d41f3853d0ce6)))) (q (q (q (w 0x10bc058868b0dc6 0x80c464869680bf 0x4fe0b280b11076 0x281c09f88c90cd5) (w 0x640da805f02ca 0x17e058802b0036 0x14d434d89150d31 0x7a09fc7e50a7a)) (q (w 0x1b8a00fc0db07ce 0x17c00f869b1192 0x594058802b027e 0x17e00c801b085e) (w 0x19cc2838b93140d 0x46c3354195885e 0x5940ca88c90992 0x158c3a686968237))) (q (q (w 0x14f4335825b032b 0x46e0b280b10236 0xe1a0dac4c9140d 0x1a2c26480db04aa) (w 0x5942b182a1085e 0xb74217868b00e2 0x27220dbc0b10236 0x238c36e41e18962)) (q (w 0x190c1178263002a 0x140c36d86b50db2 0x281c15085010dc2 0x594217828f0ac6) (w 0x2c42178c810af2 0x46c0b281b71192 0x2c400d801900be 0x6de4fa8696802b))))) (q (q (q (q (w 0x8e605881650ac6 0x47c2b181291371 0x17c08d80150472 0xa5200ac01b0032) (w 0x1a4431f825f04c6 0x4b40b285630542 0x46c14c81948237 0x158c63f81b702ca)) (q (w 0x5429e842f02ca 0x2c400d801900be 0x8743e08788802b 0x142c37986f911a6) (w 0x206200cc8110a1e 0x311437d855708c2 0x5437286770a26 0x2c400a8bfe8037))) (q (q (w 0x6c1368019188a 0x6600a86e50df6 0x263a00dc3bd0ec5 0x19dc62286e50a26) (w 0x46e2ae8c5280bf 0xa22094c5051821 0x15745ff4195933a 0x6405886e50a0a)) (q (w 0x249c0074019802a 0x4843c441b78f82 0x1d3437b42398246 0x2dec2a580b10f56) (w 0x1bd429a86f9122a 0xa5600c80150a72 0x151c241836505bd 0x2f2c03d849b093e)))) (q (q (q (w 0xa2414381210472 0x1eac48542998d7a 0xa6410e82150cee 0x14e437c86f5122a) (w 0x10c42a886e50a6a 0xa540ab876d0c22 0x1bda00cc0150032 0x5402f4295912a)) (q (w 0xa6635e820080bf 0xa643ed858717fd 0x5400c80b10056 0x15844fa405f80be) (w 0xa4405886f70533 0x17c30881570d1e 0x1a3c29e80150032 0x155a00cc0150032))) (q (q (w 0xa5202fc4c90f0a 0xa5621786d70992 0x8c429584850905 0x55c1f384f70c22) (w 0x17c37d86f30df2 0x153428385110a1a 0x10bc36b86bd052a 0x6451386770d1e)) (q (w 0xb4a02fc0150162 0x25fc37a4231825e 0x9b437d8a6f0962 0x68454e82510df2) (w 0x13240f681ef0372 0x2c421786d700e2 0x17c62280db0d1e 0x2c451380150032)))))) (q (q (q (q (q (w 0xf9c0f2405f802a 0x7943d582a083cb 0x12c418e84a483cb 0x2764217812f038a) (w 0x7940ab8611052b 0x14d437c854b0d1e 0x6402f85390dea 0x1bd45138b7b002a)) (q (w 0x17c29a85390df2 0x17e00a80b10d1e 0x79648a876b0de9 0xb7633b89590df5) (w 0xb740f2896b0df1 0x10bc36b80710992 0x79662286770a7a 0x132416ec8ad0de5))) (q (q (w 0x1c43b543658df6 0x238c1b243ff8dae 0x25b421786d70d7a 0x1b5c26483ff0dea) (w 0x311437d853d085e 0x2c401581e5003e 0x5400c805f04f2 0x560588015144e)) (q (w 0x30aa00cc5330c6d 0x18da02fcbf30a26 0x17c0f2c91512e6 0x17e316851317e6) (w 0xd9628984c3122d 0xa1a11ec25b0479 0x131c0d1823d16f2 0x18b428981c70c62)))) (q (q (q (w 0x2fcc442423d8c66 0x18e41b2823d0c6e 0x17e2b1862d00be 0x187a11ecb8b1865) (w 0x54310801500be 0x18da02fc0150c46 0x18a428581b7043a 0xd9613688110c5a)) (q (w 0xffe1038bf90de1 0x20440db821d18b5 0x18a42b1826d06ca 0x17fa22dc6330986) (w 0x10dc0b8876d0c9a 0x2c0c2a384310826 0x11862b1821d0512 0xf142308b510c6d))) (q (q (w 0x158c319845b0c72 0x8745f8445b8c5a 0x18a41368811036e 0x2dec5f841b786ca) (w 0x158c22d81b70f66 0x17c31180150c3e 0x14e40da405f802a 0x6de217862b0c66)) (q (w 0x18dc48984a911cd 0x158c0db850d0f6a 0x1884217862b0992 0x14442868ac8836f) (w 0x18ac26481e486cb 0x7963108365085e 0xdd620783750819 0x172222dc3650369))))) (q (q (q (q (w 0x18c40d181eb103e 0x116c29a8637038e 0x18840db81e50c72 0x18ac26486230ac6) (w 0x79c31b41b7885e 0x4bc07c41e58a02 0x41c57f825118da 0x18a41f3826d0a5e)) (q (w 0x7940da40f981b6 0x18cc29c80f90c72 0x10bc31584c90c46 0x2b2c2ab41b581b6) (w 0x18dc29a80f90c72 0x13240db81b516f6 0x17c21786230c56 0xac00a861f0ac6))) (q (q (w 0x3e61e2852080bf 0x1baa0dac5390e19 0x263430f41b78a72 0x1b8a02fc05f002a) (w 0x19d20f2c67304b6 0x79e60a86e90a22 0x18ca0f5c41912c1 0x142c384445b8a72)) (q (w 0x18c2230c80f0dd2 0x41a24dc6390a06 0x26c2266c3ed016e 0x16c0488ba70066) (w 0x15761bb84de8a33 0x1b243c645a1842e 0x17a2e4c6490dfe 0x16a600a861f0b52)))) (q (q (q (w 0x19362738b9109d1 0x9e44d482010bfd 0x1eec1de879f0c52 0x142c31b87b31546) (w 0x9e40158015019a 0x1932100c5a900be 0x6ec18984f71426 0xd9428686330c6e)) (q (w 0x155413c86210f6a 0x1d36217862b0aa2 0x6ec06d8a4104a1 0x23c27085c08ed7) (w 0xbdc01984750776 0x16c1f282d31466 0x17fc044812f0a32 0x1dac12a829b0522))) (q (q (w 0x26340f68061148e 0x36c31485550ac6 0x18cc0dd85030c62 0x18dc217862b1596) (w 0x7c3a686390a02 0x9e42d482010e9a 0x54015861f00be 0x226205805080bf)) (q (w 0xa1c100c4e30a85 0x5402f862e8537 0x17e48a86ae802b 0x180c329440b8a6a) (w 0x146635486ab0a72 0x16a616984af1189 0x180e33686030d51 0x85427789331795)))))))) (q (q (q (q (q (q (q (w 0xe7c0d185110486 0x1a14336862501a2 0x1d3629a86af0a7a 0xa6a3b5c1591275) (w 0x1ab224cc49f0932 0x2454358846908fe 0x1abc3a684698896 0x68c28884c70a6a)) (q (w 0x127e301866d0d52 0xd5423f897503e1 0x131c48a86b10d5a 0x1a8433686a90346) (w 0x1abc23485350d5e 0x1a8c2178a5f0a6a 0x144426386a5093e 0x180c33686a90346))) (q (q (w 0x5433686530a32 0x7c600a86a50506 0xc4c35088990d59 0x297c35086ab0d4a) (w 0x245a234c0150ca6 0x130c234842f0f3a 0x127e00a86530d56 0x17a28cc7f70aad)) (q (w 0x102c33685190a1a 0x146202fc015093e 0x26b4342440b8f8e 0x14d435784530a7a) (w 0x5402f840b0a33 0x15f202fc49f03e2 0x102e329842f0f3a 0x102a301c57d0ca5)))) (q (q (q (w 0x7c424f805f0a32 0x3443b1405f802a 0x1a94141805e83e3 0x14244c4405f802a) (w 0x102e00a8653098e 0x127e3298b830d51 0x9b428cc3e70f75 0x14ec45786848e9b)) (q (w 0x1d34351850f093e 0x1aa402f840b0d5e 0x102e00a84550d56 0x245a24fc4c71159) (w 0x1ac42818653098e 0x5435486ab0816 0x131c28489728817 0x1abc35480150ca6))) (q (q (w 0x2e0c329474d802a 0x307c28c86a28edb 0x146602f801504da 0x1e1629e8b210d09) (w 0x1e14329849f0d51 0x17c3a685190d62 0x1aba24fc40b002a 0x143c32984c712e6)) (q (w 0x1466354842f0d46 0x1aa4351850f0ed9 0x1d3600a849f085e 0x1a123b6c1590c11) (w 0x14643a6853d16f6 0x5402f840b093e 0x13dc1f689508817 0x6ec487449f8f76))))) (q (q (q (q (w 0x1a94141840a8a33 0x4bc05d4283802a 0x7c16981071022 0x9b41ec83e701b6) (w 0x1a7c62f801f88ee 0x1aac29c86530986 0x102e0ac88b887b3 0xdec05e812f0c12)) (q (w 0x1eec5a68ba911be 0x1a7c00f826d07b2 0xac02f82830d4a 0x25ca1bdc0150c4a) (w 0x12f400f86af0f96 0xf66329869f0d5a 0x9b41ec8453093d 0x211c1bd869f003e))) (q (q (w 0xa0c02f80150056 0xae1aa86ac803f 0x245a02fc4190b19 0x11a421786a30a0a) (w 0x1f6c32986ab0986 0xdee00a801f0d62 0x1abc3ed87f712e5 0xf6600a801f0f8a)) (q (w 0xf6422984b10111 0x180a044c37b0506 0x10bc35186b10a0a 0x1e1a1ecc6af0a6a) (w 0x1f6c1ec44698246 0xf6600a801f0112 0x26b4342853d0af9 0x10bc35185050ca6)))) (q (q (q (w 0xdec04483d908a6 0xa0c00f87db0d62 0x14343104015802a 0x142433d401f8c6e) (w 0x2d6434040898a1a 0x14ec38742838112 0x255a1bdcb570d32 0x29240f743d983a2)) (q (w 0x15f619d8a6e893f 0xaac301c26f165d 0x308a3a6c17d1136 0xf040f6478586f6) (w 0x180c15443c180e2 0x16cc33f46038556 0x1e3633e85c30626 0x319c11e850d003e))) (q (q (w 0x180c0c28b8b1862 0xaaa11ec0b1002a 0xf023cbc17d07b2 0x141c38b863704de) (w 0x5434c81bb0f0a 0x1b8434080b11716 0x18da1e0c23d0e1e 0xf043cb861b00be)) (q (w 0x5411e86e10e1e 0x1be4299896a847b 0x2e2c11e86f50cee 0x247434b423d8162) (w 0x2e721e0c6190e9e 0x1d341e047858832 0x542af870d0626 0xf0611e855f0dbe)))))) (q (q (q (q (q (w 0x85c2a585190c5d 0x1bd433b868f0df2 0xf0611e80b10782 0x54428cc8290dbd) (w 0x8f4058855f0c06 0x8f600a83c10f2e 0x1bdc1e0c3130b65 0x173c317874d8dae)) (q (w 0x8f437a8603030a 0xfd4244423d802a 0x180e13787bb169a 0x1da40588b8b18b1) (w 0x1e7600a823d0c06 0x1a6a3d5c7691841 0x147634986970a3a 0x1b8c41b895b0fad))) (q (q (w 0x156c3ee81a30e22 0x54301879d1012 0x180e11e80b11716 0x2b940d08211093d) (w 0xaa4155826f03fa 0x180c0588b8b002a 0x1ed44c28c828f3b 0x1eea3e2ca491842)) (q (w 0x2a0c3e2826f13da 0x1f760a8817d030a 0x4f4404c10f029d 0xb841dd80bd01e2) (w 0x207e097848307ca 0x207c64181590f89 0x764524854309c2 0xaac3c9821103ae)))) (q (q (q (w 0x308c3da87670552 0x1f743ce82bf15a2 0x180c11e80b1002a 0x5640b185bc8c07) (w 0x180e3f286028f3b 0x14623e2cad10fb1 0x157c3e2815102fa 0x146605880150c06)) (q (w 0x174a301c5390e21 0x30a429c86331122 0x9c08245d38f56 0x14a424581af0612) (w 0x138c2e9857b15ca 0xa1c2a1810f0ffe 0x8440e881d90516 0xaa4155826f0f26))) (q (q (w 0x14e438245d38162 0x6d43018aa108fe 0x2c45c585570f57 0x2b7c3b481fd1506) (w 0x14642e98185054e 0x2b923e2c015047a 0x150c2718757035e 0x312c3df8c0d03b2)) (q (w 0x174c0be82a70f8a 0x1f1600a823d0a32 0x8142df89850b79 0x2e2c2ab87ab036a) (w 0x18d23d5ca831492 0x1da43d547dd9666 0x138c47a85448f57 0x2a643ab81af15ca))))) (q (q (q (q (w 0x18320d7cad31606 0x1eaa40fc62b130a 0x2a0c3e2826f035e 0x174c0a8817d030a) (w 0x5428c823d0162 0x14660c282aa835f 0x1f641378ad91895 0x6be11e8015035e)) (q (w 0x1c32088c1111141 0xd0211ec6970376 0x173c5748067169e 0x1b5c15586f70422) (w 0x1bd40588b8b002a 0x1d3437a45d3835e 0x6140d7862f0b9e 0x155a0d7c0150ba6))) (q (q (w 0x52c31a45d387fe 0x1e740b785be8e9b 0xe1c06d843082df 0xaa40fe81851492) (w 0x9a40588b8b054e 0x1c120d7c015035e 0x44431743878a12 0x173c0a8817d0c22)) (q (w 0x1e7615480148223 0x18823d5ca5b0c55 0x2614303436586ca 0x208e1b287c58ebe) (w 0x155a414c53d0c45 0x5f40a881af1046 0x540c280b11492 0x208c3e288289047)))) (q (q (q (w 0x2c4524817d02a2 0x2282411c015030a 0x1b7c2ea863514ba 0x5f40a888230abe) (w 0x208e00a879d030a 0x54441184c90f55 0x1e740c28a4902fa 0x1a3a3d5c0150162)) (q (w 0x1eac088c6d70222 0x1e7600a879d030a 0x523d5c50716c5 0x1f645d045198a32) (w 0x12c42a384130222 0x9bc0d782ab02a2 0x44628c80150f3a 0x146633987ab0dc5))) (q (q (w 0x21023d5cb930aad 0x1472411c5430652 0x114c3b487ab0a7a 0x9542a184f110a6) (w 0x7640e884a30fb2 0x2c43ce826f0222 0x1cea088c015035e 0x19dc34786fb0a0e)) (q (w 0x255c24c89f88a3b 0x27645e781c511ae 0x117400a81af0222 0x18b2088c111035e) (w 0x18d431c85bf17a6 0x1e760aa861088bb 0x3a3d5c5050dc5 0x20de127892701a6))))))) (q (q (q (q (q (q (w 0x76446b88230a8d 0x9a4153889b035e 0x7a2088c0150222 0x22b431c41af8342) (w 0x1f642ab41e98c62 0x226c13787671047 0x9bc56a483b8fca 0x2f7a42ac2a7108f)) (q (w 0x211c2ab87651896 0x204c00a8111085e 0x7f439585d4908f 0x9bc15482a7030a) (w 0x157c3ec823d0c6a 0x54058883b108e 0x4443f2842f14a2 0x9bc411483b9026))) (q (q (w 0x8442e748479136 0x22460a881550556 0x144c42386110ea2 0x20ec33b868f0c5e) (w 0x1f942178a51002a 0x155a41dc8130222 0x18c5cb48979052 0x19ac2e286930d2e)) (q (w 0x150c42987cf0a7a 0x155c0e881d90422 0x1d9c15581fd112e 0x1cec3474899885e) (w 0x22663ec88989153 0x7440ec87cf14dd 0xaac13788990e4e 0x2c4088817d1136)))) (q (q (q (w 0x2102462c83b002a 0x235c2a38543062e 0x251a18bc2a703b2 0x151c2098c070a7a) (w 0x294442a88290962 0xa8c0a887d9085e 0xc5c058826f1132 0x54088883b118a)) (q (w 0x1f6421787671152 0x20ec462831704de 0x313a41dc0150222 0x2ff430c863502b2) (w 0x2c4462883b097a 0x20ee088842f14a2 0x6da420c42f15a9 0x13c442086030eaa))) (q (q (w 0x1f6412a81d90a86 0x2b6444d8bcf0ece 0xf641534855885e 0x21021ecc26f1896) (w 0x204c42a83d90fb2 0x210600a883b0222 0x14e433e876b0c2d 0x215442081b708b6)) (q (w 0x54088842f1026 0x235c24c89ac836f 0x310c56c8bcf0afa 0x211c1ec88228933) (w 0x1b9437a85130a72 0x126440981b70cee 0x20ec00a8111085e 0xf6620c85fe836f))))) (q (q (q (q (w 0x18ba22ec42f08b9 0xf0c63d44999186 0x10da1e1cc4b1862 0x2d9c61a43c98792) (w 0x2a743f283c901fa 0x5441e188530916 0x10a416684130552 0x226c2a38543072e)) (q (w 0x2db430c43c384d2 0xf0c2af86350baa 0x226c154818502a2 0x204c0e880b104d2) (w 0x226c15381d9062e 0x540db82690222 0x18b45b685cc862f 0x61418b865b0c1e))) (q (q (w 0x226c21782a902a2 0x44400a81b704d2 0x6145b685ce8223 0x184431782a91122) (w 0x540db82691136 0x261200ac1110cba 0x14f434c411182aa 0x57c2f341b78a6a)) (q (w 0x1cec2f2431782ca 0x5940bb85dc8787 0x179446485dc8793 0x14f42f2483b8bda) (w 0x19fc28387149083 0x13dc2968964908f 0x224629a85fa90ab 0x167a44cc53d0cd5)))) (q (q (q (w 0x167e0628557078e 0x3f408789450d09 0x259435848a997ae 0x1f2c45485050826) (w 0xc5c28d86a30b3e 0x77c00a86250bce 0x175a28dc42f0866 0xf1c2858713089e)) (q (w 0x23165c285cc9153 0x6845a548a99152 0x31412885cd119f 0x5442a88a9017a) (w 0x22a60fe843303be 0x2316217859f1189 0x231406289730ddd 0x5421788551152))) (q (q (w 0x17ea454c43303be 0x22a444885ef12fa 0xfc415488550302 0x10cc0ef801504d6) (w 0x6044da48a9885e 0x23145c285d8918b 0x1bb2471c0c50a0a 0x113e46285cd089e)) (q (w 0x77c00a8ab111c6 0x167c22748e38866 0x77c00a8ab111c6 0x2c842fb444f8866) (w 0x14142ab85391082 0x77c00a85ef0bfa 0x10bc454844f0866 0x9ac42a8636889f)))))) (q (q (q (q (q (w 0x215631687b30a16 0x18d40c088750b7d 0x18b41e3826b0552 0x117243ac42f0bba) (w 0x542278875118a 0x16ea227c43303be 0x11760b1815f0422 0x155c44b8b2108b5)) (q (w 0xaa4135845d10aa 0x5422781510556 0x113e217843303be 0xfc442acb270551) (w 0x225e219887584d6 0x303c28288b90c1d 0x141406285fc9153 0x239e460860e91c7))) (q (q (w 0x225c55888a911c6 0x225e21981df002a 0x2ac4473859f0785 0x215415343c38866) (w 0x30c410e8b0290ab 0x21be607855710de 0x1b2454c9170bed 0x2c8443788a9018a)) (q (w 0x2ac41e1885504aa 0x5444b88750866 0x10cc227842f03be 0x17741ec887a80db) (w 0x77c00a806d0c5a 0x1b6219844f085e 0xf0e0af81590bb5 0xf0c2ee816b0bfd)))) (q (q (q (w 0x54227806d0787 0xfea036c43303be 0x259c2fc870d078e 0x5425e84c3085e) (w 0xf66036843303be 0x544155845d0c69 0x146c03684bd07b2 0x1b621981df002a)) (q (w 0x18321ecc0711331 0x113e4f983fb9182 0x146e2f683d50dc5 0x43c2278a8518d6) (w 0x10cc0ef801518c6 0x21be03887c4889f 0x21bc28d43fb87f6 0x77c00a844f07f6))) (q (q (w 0x5442a43fb8866 0x5443a83fa889f 0x18ca1fdc43303be 0x14e450740198032) (w 0x18e41ea88c090ab 0x113a437c5dd04d6 0xfec2ff886f0866 0xf0c21981df002a)) (q (w 0xfee21981df002a 0x140c37089c30db5 0x37c61485570a02 0x113e37188031642) (w 0x21be3c981811505 0x48c08789f3089d 0x113e1358c630242 0x10dc21d841310dd))))) (q (q (q (q (w 0x21d61ea869a90df 0x21bc28d883b1192 0x5413588c7089e 0x113e1fd843303be) (w 0x2b4a41dc1330a8d 0x16ea437c1d91506 0x146c1ab85d907aa 0x21ba1abc4370872)) (q (w 0x21be15382a90302 0x113e5c983fb089e 0x113c0a8845d0555 0x113e21981df002a) (w 0xf542df84510c69 0xfec1358639118a 0x10cc0ef80150bba 0xfee1fd886f089e))) (q (q (w 0x5d415582110b7d 0x113c2ee83fb02a2 0xfee21981df002a 0x104c4e981990d55) (w 0x5418b802b0872 0x1fdc350843303be 0x1b41fd862514be 0x10bc345402b83be)) (q (w 0x21d42f2406d8d1a 0xc7e18f82de87f7 0x1cca227c0c50e5d 0x10dc21c851b06aa) (w 0x5d42ee445d8866 0x57c2dd417582c6 0x1b520bac1750b7e 0xf1c2fa47338f56)))) (q (q (q (w 0x1874282860e8f57 0x1bb428287148fef 0x17e40b5861890df 0x21d64b086ac82d7) (w 0xc34189837f0d55 0x5041cc80b886ff 0x844152487b827a 0x16602c8142854b)) (q (w 0x225e34985030d35 0x230628085030e11 0x1c5a463c5030bb1 0x238e460870b0a12) (w 0x1c52473c9610e25 0x1b8a47ac7130a02 0x142438342f385e6 0x1b82487c7131217))) (q (q (w 0x1c3a493c6db0a12 0x14f43454387870e 0x24fe29e86969267 0x129a4a3c9af12c1) (w 0x142c31645898b12 0x25ae14b802a92b7 0x25b615d831b001d 0x25d62fc83c70dd9)) (q (w 0x183a4becab90dd5 0x1a324bfc6150a1e 0x1c424c5c5e5078e 0xc0c01c498d8a06) (w 0x1ca181c08f012a 0x77c38d40738652 0x216611788588e37 0x2dd24c7c0a715f9))))))))) (q (q (q (q (q (q (q (q (w 0x141440d499f8a26 0x21962ac88649037 0x2182415c5071055 0x88419048618a6a) (w 0xc9622f83248643 0x168222fc4c508d5 0x156c28f446b8a6a 0x7b626481ec8a3f)) (q (w 0x21921bac53506e9 0x144c43045a18972 0x117e287845e90c3 0x2612235c51308d5) (w 0x14142ec486582b2 0x2cec31849a98b9a 0x26e629e85c49363 0x139a4e1c72f0d1d))) (q (q (w 0x142c31b49cb857a 0x56c2de49d98c5a 0x229e45385dc93db 0x27b24f9c1531145) (w 0x1ada4f6c8a702a6 0x74415549f79782 0x3a507ca9d13fb 0xf143474a138436)) (q (w 0x131436f4a298d1a 0x155c516c71f0e0e 0x6a43fc8a969463 0x29065f786ea947f) (w 0x291637984c50dad 0x18ba528c0651331 0x5be0b785cf0f3a 0x16823cec1530c21)))) (q (q (q (w 0x22842ea45a183fa 0x296e3a086f294b3 0x29763038b6d0b89 0x49252fc4c10db5) (w 0x2c7c3184a758306 0x1a4a53bc6350c72 0x1f7453b4a858a7a 0x2a9645085d094ef)) (q (w 0x229c2ff81670b7d 0x229e108816793da 0x27b634b84b90d25 0x1bd2553ca290d35) (w 0x9f2554c68f0a76 0x29743114ac996ca 0x19e03381ec94bb 0x2cba0f6c8c90c5d))) (q (q (w 0x2cd2565c2ab141e 0x2945674ad18436 0x7d2567c0e3001a 0xc0a569c245037a) (w 0x1bda56cc1f703a6 0xf243124adf94b6 0x12e42d64317862e 0xd544c84ae98b6a)) (q (w 0x2bfe0d8896895fb 0x1aaa580c1c91539 0x4842344b058a72 0x11a631281590c12) (w 0xa22586c9e90519 0x8745e54b1f9426 0x2cbe29a86e0964f 0x2a82599c73b0d15))))) (q (q (q (q (w 0x145e10185570a2e 0x18923c5c53d0f15 0x2c44516476d8eda 0x7f44c04aa181ee) (w 0xdf42754b118542 0x2c045048c3086fb 0x1d82504c04d009e 0x132c150476180c2)) (q (w 0x14f434244cb8876 0x132e26585569603 0x1db40b881650bfd 0x2cd60b285a28edb) (w 0x2cee35081650c55 0x2d4635481650c61 0x2d5635589370d41 0x209e08388270205))) (q (q (w 0x1db423481211669 0x2cd659a878688d3 0x2d5e41481651601 0x1aaa5acc1650c71) (w 0x4125b0c6a9097e 0x12fc2db4b6d8322 0x279c58f4b718b5a 0x23fe05788fe93cf)) (q (w 0x1c125baca7d0d41 0x131436e4a5f94be 0x18ca262ca5f097e 0x2b8252fc631097e) (w 0x21543154ae18156 0x48c2344b778c66 0x1d2413e44698eda 0x69c5e14749853a)))) (q (q (q (w 0x2e06495810496f3 0x23425c5c1bd03f5 0xdf2468c2cd095e 0xe04277437d89f6) (w 0x9425cbc21f1723 0xd41854ba184ee 0x2e9e17d82ec806b 0x2ea616482b9120d)) (q (w 0x2ee25d6c44d1555 0x5cc2fc4bb590b2 0x27ac15041738baa 0xe341cb84ec9773) (w 0x27ee0e489fa89db 0x28725ddc6cb05a5 0x2f0615f82bd001a 0x19f25e7c0bb0209))) (q (q (w 0x20d43364bd38a0e 0x302c25d870c97af 0x5840ab85bc97bf 0x2fa6632862a97cf) (w 0x1b6a5f7c5071281 0x23c25f8c6e30a06 0x14444a04bf586e2 0x2ff644e862e97f3)) (q (w 0x22f25ffc6f5169e 0x2dac3174c038186 0x1b5a0bac1750be2 0x5943554b3b9676) (w 0x5742f84b6b8dea 0x301e5a98634980b 0x18925b5cb6b0c65 0x302630485e702a6)))))) (q (q (q (q (q (w 0x303e31981570c2d 0x1c42608c15d0bb5 0x9744184bd397a6 0x305e061872e982b) (w 0x307e35084c10d55 0x1bea13dc1bb04f5 0x8544254c2185ba 0x1ac428186a89847)) (q (w 0x302c5ef86dc984b 0x2f4a605c55717bf 0x30be3da8c2796a6 0x88a619c8f117d1) (w 0x6045524c358702 0x25ac05887a302a2 0x29c4494aa58de6 0x14ac23684e69127))) (q (q (w 0x30ee0af8960986f 0x24a42738c3509d1 0x18d44b0862e9253 0x21244b58620986b) (w 0x3106318862f0fba 0x1c1a608c1571821 0xc5c21b4c458a06 0xc4c2098bfc9893)) (q (w 0x312e36b8bfd8dea 0x31362f685950c55 0x1c32627cb450b9d 0x9e462c4c07980e) (w 0x314e5a987b498a3 0x172a382c98d0e09 0x2636350862b02c2 0x1f4e3e98b8d0d59)))) (q (q (q (w 0x320a5c6c8c90161 0x316e3e487c702e2 0x211c64181eb0f91 0x18445a7891c98bb) (w 0x25843e4491d8dea 0x16343174c5f908e 0x18ba632c6f50c22 0x1db4352861102ae)) (q (w 0x31a63ed8c5098cf 0x31ae24d8b530e09 0x30ce13c87e51865 0x36c4e3c9c7143d) (w 0xa444a585ed002a 0x1a84371860d0f32 0x150a4a5c42b0fb6 0x94c2718c71974a))) (q (q (w 0x5406d81a9160e 0x31ee22e8c798856 0x31445ff894b18ba 0x10ac3ed841317be) (w 0x1c1442a8bf09297 0x2d944a584c518a2 0x252e21587db0826 0x31765ef842b18d1)) (q (w 0x1e6421b8c790a35 0x10ac20986d717e2 0x2c5463d8c2698d3 0x1f6c6348bfd0826) (w 0x311438a4b158856 0x31a458a8c6a984f 0x10ac3ed841318ba 0x1d4106808e962b))))) (q (q (q (q (w 0x35406c8b3500aa 0xb8461983710776 0xcc00a8c6702a2 0x295c3ed8bff062e) (w 0x35408240d98856 0x2b040074c45816a 0xeec53982e3041a 0x311450e80db0216)) (q (w 0x1154619837109de 0x120c00a803301b2 0x9e42098bff062e 0x319c52b81510fb6) (w 0x17c206cc42b162a 0x140c0ae86f318f2 0x1bec3e486a50c5e 0x31e461742e38856))) (q (q (w 0x126c0b28c2494e7 0x364171831714e6 0x10ac2098b151676 0xb8e52282dc81b3) (w 0x114c19989bf0851 0x2fd44474a459392 0x14f420989c90a7e 0x1bec31782e3111f)) (q (w 0x36429e842b0fb6 0x16c616685b085c7 0x29ce31583550c69 0x10cc522853d1461) (w 0x1c1a58ac4330fb6 0x1c525fac50312c2 0x2fc45facbf512c2 0x10cc2098a45162a)))) (q (q (q (w 0x30be29e88f0962b 0x28c20f0c1e101b1 0x28c629e84330fb6 0x104c5188bf518d1) (w 0x78417184330fb6 0x28c64b8861083c3 0x7a25fac0751669 0x30942ab41e982ca)) (q (w 0x14fc3264c258a7a 0x27242298c791867 0x28b40f48c24988b 0xb8c18b8b57188a) (w 0x3640f0842b0fb6 0x1cbc31740d984f2 0xedc449878083c3 0xb8e1c68a3483d3))) (q (q (w 0xb8c612cc370775 0x9e43dd81e909ee 0x26fc51a42e38856 0x10ac27b82e308aa) (w 0x301e60386de85c7 0xac603831712f1 0x7d40588bff09ba 0x914136877b0b82)) (q (w 0x121422a84e90c9a 0x9e420982e30906 0x13dc29587bb04aa 0x36448a842b01b2) (w 0xb8e629879881b3 0x137637185590dbd 0x301e38885590e19 0x30de36b855b0dc5))))))) (q (q (q (q (q (q (w 0x311631c85590c69 0x314e3ec8b930e75 0x31762ac83590bb1 0x320c3cc805f0f69) (w 0x2f7c62887c917a6 0x1f6439d4c6b8fb2 0x31ac5228a2d0ed2 0x14fc2754c7b8856)) (q (w 0x544210817498fb 0x32063ec845d18ff 0x31465ef87d918a1 0x104c62882e317a5) (w 0x166c37b42e38856 0x1f642098c810dae 0x2f4c64087c897a7 0x1f262158bd50826))) (q (q (w 0x1da44e484531865 0x9e43e480b118a6 0x31ec17187c98856 0x14f456442e381b2) (w 0x2f4e1e1845c9593 0x104c21587d917fe 0x314e1348abe9867 0xac5ff4c339866)) (q (w 0x104c6198c838162 0x30ce21587d9052e 0x14f451687d91841 0x104c6298bd31843) (w 0xb8c6198a450fb2 0x30825e9c42b01b2 0xa5c5e980b10056 0xb8c6198a450fb2)))) (q (q (q (w 0x2ff25e9c42b01b2 0x31fc6288c691902 0x1f6417189a10826 0x320c06c8bd30856) (w 0xb8c06c82970826 0x10825fec42b0fb2 0x114c5834c218302 0x2a9445088c69867)) (q (w 0x155c5f8849b023e 0x31fc6108c33145a 0x231e29e87d91342 0x47c44788ad1549) (w 0xac37d86d70c5e 0x2ff446380b11726 0xb8c5e982970a7a 0xb8e21587d901b2))) (q (q (w 0xb4c1c681e90775 0x1154199848508da 0x14ac494891f1226 0x36417184f70f76) (w 0xf743c840d984f2 0xf763a986ac85c7 0xdc448c88b504f9 0x28c437981150522)) (q (w 0x1bec35286110dee 0x2ab452d427d8a7a 0x1e6447e884688db 0x291458a827c8ea7) (w 0x319c1de84131296 0x2b7a13ec0d9087a 0x1f6c37d8bff155a 0xef42098c490a7a))))) (q (q (q (q (w 0xf94241843d0fb6 0x9f606c827d084e 0x36420982e31239 0xb8c2118c4a85c7) (w 0x14f452282dc85c7 0x1bdc25d87d90df6 0xb76171842b0dae 0x1bdc16e846d0905)) (q (w 0xb8c21586fb0fb2 0x31aa16ec53d01b2 0x16c41fc801518a6 0x10cc13e80d90726) (w 0x1d4c2ab42e385ba 0x10cc3ec8bdf0a7a 0xac64080b088db 0x109c1f287d908da))) (q (q (w 0x3641de841305c6 0xb74219827d052e 0x546298c7a85c7 0x3641c985b107f2) (w 0x11b616e843304fa 0x1f2401588c70161 0x10cc171846d0fb2 0x9f613e829705ba)) (q (w 0x13dc1ef83931469 0xf8c24180d904fa 0x1b1a06cc0d904fa 0x47c29f84a110aa) (w 0xaec35a84e70c52 0x104c06c82bf057a 0x17740b485fe81b3 0x188a13ecc091822)))) (q (q (q (w 0x1a2c20982dd8b1a 0xb8e06c86070d2a 0x19e38d80670b8d 0x25321f1c3c10b8d) (w 0x6ac501446d921a 0x1f26090800e8ea7 0x2fbc335488f8246 0x21c245ac68b0d2a)) (q (w 0x1f22463c1ad01be 0x23f654e8945009a 0x1a1434781650c45 0x24a63b48556923b) (w 0x17c42e78c030c5d 0x8e24a5c1750cee 0x2714423423988d2 0xba40d5847a88d3))) (q (q (w 0x24343e4846c9407 0x1f26209890888db 0x242609181211005 0x2992518c1330555) (w 0xca43e14a5b83fa 0xe5c5cc4aa58666 0x68c33f4aad871a 0x313436b4adf8e0e)) (q (w 0xe5e1cb8b42962b 0x188a5e9c9610d2d 0x2fe43494bfd80be 0x2ff43454bf98d2a) (w 0x1a6c2ad88b497fb 0x22d606c842b0d1e 0x1a525ffcc3b0bc9 0x2ff606c860717fa)))))) (q (q (q (q (q (w 0x120c43488f917f1 0x1a5c2af8bfd084e 0x19ac34588b509ee 0x22d606c842b0d1e) (w 0x1a14311816517a5 0x1a3c345841317f3 0x2f4a5fec0d90856 0x104c303862302b2)) (q (w 0x364215868f0d16 0x22842038b6297a7 0x2ffa203c8bb02c6 0x101c2e28c21002a) (w 0x2f4c31186970976 0x104c34d850717fa 0x10ac347866b0d16 0x101e45a891501b2))) (q (q (w 0x102a45ac9410d55 0x2f4e2f688bb8186 0x2f7c36b8c290a31 0x1c344b086f48a33) (w 0x2ffe3ed84131282 0x250430b81710de9 0x155a0b8c7db17fe 0x5c445a4bff8c06)) (q (w 0x316c62f41718fb6 0x10ac209851902e2 0x14662158a4482e3 0x2f9c2ff816d0b7d) (w 0x46c4b086fa82db 0x29165ee8676916b 0x2f642c88061103d 0x2a94214837d042a)))) (q (q (q (w 0x19cc3158bd3002a 0x207e36b86e30c1a 0x96c52dca5b0541 0x306c2ec4bd38396) (w 0x44c43288a100c2 0x2f4c30e86390df6 0x18d445d85f897a7 0x5445a86190dee)) (q (w 0x1f6c2098bd30162 0x101c209881f148a 0x10ac633842b02e2 0x1a84209887482e3) (w 0x10ac0b88c670d4a 0x1bec08d86f682e3 0x25844a0870c8237 0x21d65ac86fa903f))) (q (q (w 0x22d633b81650c41 0x280c0de836f0535 0x46a14dc46d0356 0x233433b411b88ba) (w 0x2c400a811b0d06 0x1b8a08dc7db0536 0xa6e36b8c2916c6 0x207c3b487db18ad)) (q (w 0x1da4262829b0fb6 0x101c0b884230236 0x1e460d411b8826 0x3014317429b88da) (w 0x295c14d80150792 0x5c420384230236 0x46e0b88407052a 0x1f1c3ed8c1f18a9))))) (q (q (q (q (w 0x5c4211811b052a 0x14e42fb411b880e 0xa6e3ec845c82e3 0x250a262cc650dad) (w 0x2c523e3c38109ca 0x146e36b8c370a36 0x2094262815108b9 0x10ac08d84130fb2)) (q (w 0x13161058a6688bb 0x101c08d845d002a 0xd5c4a5445d8856 0x20940a881810a36) (w 0x117421584130fb2 0x1e8c00a43578236 0x46c22e835702fa 0x82c53243578856))) (q (q (w 0x263c63b445d8396 0x250c1fc87570702 0x12821bec37d0512 0x26fc21483290666) (w 0xdf4271891e8a37 0x54215851b0b62 0x101c08d851908ba 0xd5c14a83570856)) (q (w 0xf04317411b880e 0xd5e37a86f70b9e 0x13dc51a8393072d 0x764532437d8856) (w 0x541cbc1bd1226 0x46c203842b06fa 0x30943ab80e086fb 0x16c451a8867071a)))) (q (q (q (w 0x75414584950856 0xccc43487bb04de 0x13dc203837d0a86 0x299400a437d8236) (w 0x21a42e081d51686 0x1176213842309ee 0x7542e08a310515 0x13dc1be891308ba)) (q (w 0x1a3a08dc4070236 0x1a2c171842317f2 0x18aa171c0d90826 0x14e4497437d829a) (w 0x25144988a9c880f 0x13454e445d972e 0x8744af404d928a 0x146406e81248a33))) (q (q (w 0x231c63c804d129a 0x146422a845c8a33 0x9da22ec11b05c6 0x13cc58c8519802a) (w 0x87422e842311fa 0x46a171c11b05c6 0xb8e1718bfd16f6 0x314c2f283fb0b29)) (q (w 0x188c2ad802b0162 0xa5c209842b0d1e 0x36408d82e30d36 0x146e1fc83ba88bb) (w 0x25a4134845508e6 0x1f1c56880dd172e 0x87451a85b11286 0x304c5074595955a)))))))) (q (q (q (q (q (q (w 0x874171842b0b2a 0x11745bd811b08ba 0xb7434542e38236 0xeec1b8840685bb) (w 0x1eec29581e905f6 0x181c213848310d2 0x13dc209869505ba 0x7a606c868b05c6)) (q (w 0x7a60f4891505c5 0x22bc463804d0b31 0x163c27b8b990702 0x46c17181e9115e) (w 0x7a62ad8bee8237 0x1af40f484a10d8d 0x14fc27b86d30856 0x1a2444184e70f42))) (q (q (w 0x2c00682bb0d6a 0x46c15f8007057a 0x143438b40d981b2 0x1404341411b8a0e) (w 0x3a0f4c11b0d02 0x840fd42dd81ba 0xb8e10d824b001e 0x1be217dc0211655)) (q (w 0x1b8402f83818856 0x101e2ab8709101e 0x2c2213c55f0e25 0x7dc058445d9716) (w 0x165615f89ca8b1f 0x1e865ad8bb50c41 0x188201ac2ef0069 0x205434547c7847e)))) (q (q (q (w 0x1f6e306862b0bda 0x7da407c4450a5d 0x1baa40ac1f517d6 0x2d9a40fc3131712) (w 0x1732433c1490e5e 0x72c2c448af9762 0x7c06188b88b13 0x61430d822f0bf6)) (q (w 0x2e1a45cc1510302 0x23bc35748bb885e 0x20f2463c1fd0406 0x15542a685d71612) (w 0xd541c0483d9176 0x15542a684d2919b 0x20f40c288cd118e 0x248c23e88bb0dc2))) (q (q (w 0x46c5c383e70e26 0x46c10588ee89a7 0x186c0328864907b 0x5f42eb86f9003e) (w 0x2c441e81850312 0x22ec370822f09a6 0x1fcc5ed88a289a7 0x20f634c854d0c36)) (q (w 0xa542528bb70d31 0x14fc00a85b10382 0x121422c852b003e 0x10ac117828311b2) (w 0x104c5c3811b07ce 0x7c585883c852b 0x8bc26986af002a 0xa542418b870856))))) (q (q (q (q (w 0x20f62a382958d9e 0x1b3c41e84b50b49 0x116241ec11b052a 0xa5441e88d913a6) (w 0x46c5c3822f0506 0x7c0b283808237 0x8bc26986af0236 0x10ac5c3411b970e)) (q (w 0x22ec52686e0852b 0x46c2fd815d0186 0xf3c1e985968703 0x20f62a6843a89a7) (w 0x574463c54d0541 0xa3c5858698919b 0x134c5be893911df 0xe04058854d0c96))) (q (q (w 0x96414a86f9119a 0x1b34117811b0bf6 0xc8c00b49318e02 0xd542aa859d12c2) (w 0x15344778b7c802f 0x5c49c83810162 0x2334325851302ba 0x96414a86f90e26)) (q (w 0x22ec370811b0bf6 0x24c4380822f0a22 0x17ec14a86f907a6 0xd5421d87130236) (w 0x22ec370854d0e26 0x1be408d85fb02ba 0x5e117801f052a 0x19414ac15b0299)))) (q (q (q (w 0xe0608989108647 0x2c4530875315b1 0x16762eb806100e2 0x22e600b88b90d5d) (w 0x10ac2ce87790df1 0x1b841418b871172 0x5c08d85fb1176 0xc8c2eb822f003e)) (q (w 0x7c06188bb0dc2 0x5e08d85fb045e 0x2c200fc42b08c1 0x9540fe8283952e) (w 0x7f410282828b3b 0x22e6030814c8507 0xa7c4fa859d0539 0x22ee45c87ec8b3b))) (q (q (w 0xfcc298847d0e71 0x175c1ec85fb04da 0x1b8438980170d02 0x17ea39cc637085a) (w 0x54439c818707b2 0x1bbc31b842d0dc2 0xb4c20f8448919b 0x2f4083839b06d2)) (q (w 0x9b41f98bc5149a 0x1b3c1ec85fb08ee 0x10b437080170d02 0xe6e46686ef0c6e) (w 0x34c5628c3f0b5d 0xda40f784cd0342 0xfcc20e88d30892 0x17ec30d847704da)))))) (q (q (q (q (q (w 0x1b3c1cd815d02ae 0x1c400b86810aaa 0x80c31b842d0dc2 0x1ce21cdc8cd0e26) (w 0x1bbc1cd85d702c2 0x11621cdc42b0c6e 0x1d4c0fa8a790382 0x1a040d483d9841a)) (q (w 0x2c7453c441d802e 0x1fb417d82e30096 0x93456281d103b2 0x13360d48a1f152e) (w 0x9b445e80c50bf5 0x1bbc20e85d7099a 0x5c34086cf0856 0x2c421686e10c6e))) (q (q (w 0x83454b441d8736 0x5842fd85d704da 0xe6c058841d02ba 0x18dc00b86810d9e) (w 0x2f41918a608737 0x9ac3678a1f152e 0xc8e00b86810d5e 0x186a20ec18b1355)) (q (w 0x1c44d58183028e 0x2abc1ef86ef018a 0xa0c0ad8a4b08fa 0x199c20e85d70d9e) (w 0x10b4370826b0646 0x1f842fd854d0e26 0x5c340839b0d5e 0xe1200fc01f0c6e)))) (q (q (q (w 0x10ac1ff4147871e 0x80c357401f803e 0x5c340854d12d6 0x14c2141c01f0df2) (w 0x16c0c743238612 0x104c1eb43858126 0x43c08f86990872 0xd840b1854d0292)) (q (w 0x175c00f86f90e26 0x29e40e68458871f 0x287c12680d71436 0x1c405881a90fda) (w 0x5c34086cf0dc2 0x13f4118439b88c2 0x106430d852f08ee 0x9b400f86f90d9e))) (q (q (w 0x2b12118c0170d02 0x5423887ed0392 0xf7e1368531069e 0x25ba20ec55111ed) (w 0x11dc20e83df06c6 0x9b400f86cf0a5e 0x1a0413385af0462 0xe3c23083a1002e)) (q (w 0x7c1038abb074a 0x8c61de8637073e 0x564357889b0c35 0x9b400f86f902ca) (w 0xd8e0a680170d02 0xd8c03082310735 0x9b41cf83a50c6e 0x5c340801f1576))))) (q (q (q (q (w 0x5ec5124231840e 0x204434c88a30c36 0x199c4b586af02ca 0x153413680d3143e) (w 0x7c37c80170d02 0x175c03188be86c7 0x34c50f866706c6 0xe94230826d0462)) (q (w 0x1a041cf82071576 0xef400f86f9002e 0x77c00a42078c6e 0x10bc3704231803e) (w 0x1bbc31b807106c7 0x53407482a0871f 0x81c11885fb071e 0x15344b586af02ca))) (q (q (w 0x1be431b80170d02 0x542fd40e9803e 0xd4c20b8438840f 0x25ac55f80b08463) (w 0x9ac00f86f90a9a 0xe3e00b86810d5e 0x2b9422c820b15e9 0x2c41c788e30352)) (q (w 0x1a042a686af12d6 0xe3e00f86f9002e 0xe6e11486cf14c9 0xc421d0c0dd0b5d) (w 0x1bc08b85970956 0x15442aa814d0292 0x1c041b183cf07a6 0x7c37c864b0d9a)))) (q (q (q (w 0x45e0dc871308c2 0x2a5c188c42f08c1 0xd8e36780170d02 0x1b841d2c3550e6d) (w 0x1a64387811706c6 0x22e40fb81c9039a 0xc5c06f80dd0b5e 0x7c37c838f052e)) (q (w 0x118431b80db0bf6 0x1b3c00b8681152e 0x93a08bc713017a 0x5c34081170452) (w 0xe6a1b1c80b0012 0x93c00483630092 0xd8e00b8681022e 0xe3c00f87610df1))) (q (q (w 0xd8c0078ad10d32 0x118408b8251034e 0x1b3c00b8681152e 0x151c2098b528737) (w 0x1c3c21786990dc2 0xe6c0fb81d50382 0x69c1b1800f15a2 0x2a5c230811704a2)) (w 0x18dc00b86810d9e 0x22f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1582191371073917348503010435743750),(10,15033811097),(11,133048893849655),(12,133056611442718),(13,119304729845782),(15,133056007430258),(21,824229107063062575),(26,38552277366826182375814960730726334598),(30,117660227911766),(38,133603213631627),(40,1062978719843991756),(41,1067464172697141387),(44,990878240020267147),(47,481938491744444445),(51,7084198286085813821482),(52,842261101785858196),(54,102260353384506),(57,128657693171867),(59,13825851503),(67,113261375783055),(68,126456051982451),(70,15571148995),(78,65289816507427531120648328),(79,134700644655253),(84,116009685147786),(88,1425454),(100,616568194572596504687400919185),(102,117660630597718),(108,133605495595214),(116,8928760122709215936559),(122,3579060199205053390874),(123,15705358447),(124,38690090871215908446724152),(126,316945899096179481974566813727),(128,963817603619627037),(134,11677851727),(136,17044376526862),(139,8929052890775627423858),(141,1089955230450073655),(147,12483526811),(148,4464503914743112024095),(151,1679517),(152,73450139590326567721648266),(159,12483256440),(163,134706416476306),(179,85772108693537),(181,702645112270495777),(182,85771571175457),(183,123155772473377),(184,128653062004760),(185,684626315714240545),(186,123155504037921),(202,6899883972133491310623),(203,11289920815357093109778),(204,495454788252196878),(207,1819509228529057826),(210,32437673574414),(215,752127529204400142),(218,15704481904),(219,16241868923),(227,133606435250206),(240,1008859097048809494),(242,9150512902143969075257),(243,126458199982199),(244,136355683680375),(245,508960089508675613),(246,8264573734020775796768),(248,517962341498150943),(255,122105197422654854925770786),(256,133606502326451),(259,1089994266803847192),(268,6862837384142958477328),(280,576514083919601696),(281,35968457975834282608156703),(282,4381530368342877992106098368331910),(283,129758144315567),(284,67706930290402990635401249),(286,1053944574902657067),(299,529881862866524327267141337120),(307,8523328107792261324935),(317,33249407998450885525364767),(318,105563586494497),(321,8928760122710826557487),(329,1022419931696873606),(330,139625333820366862),(332,508942496047685664),(333,74961665885277123343253536),(338,106115221422225),(343,80273610948675),(355,14794739153262386675778),(364,544999333096251417),(365,12027736550504451858438),(366,7932973750638265581702),(367,7674777890850203615367),(369,480377259277109102104450097290),(373,963883583378350214),(374,1035941177416278150),(375,1035945575865442438),(377,1117025762320244814),(381,824254950485975175),(383,136903225057464),(385,53198639705774138227523718),(392,133056343695479),(395,105563317608481),(396,842270989000892438),(398,113263389532298),(399,579418810166048820720061988999),(400,134156727574675),(401,1121515067961442441),(402,4021867640762111950914),(405,545000433682071611),(408,1067481219825541326),(410,8154384215269987958920),(411,837769589873172507),(413,133056813293750),(415,15772115098),(419,73450914385104508437086342),(427,1053965467771469903),(431,133056679076022),(434,129204831051806),(436,1013426478418247825),(437,96768768532615),(438,123159329751184),(439,15906234534),(441,247614305056168015007240699910),(442,284756435575684562473986506758),(444,1013429226861772953),(445,133056611958907),(446,927784406339469326),(447,8966158056895183151168),(448,30238650376217),(449,117661972979858),(450,4543774792309250213737801094119560),(451,1089999768120123498),(453,119311374639250),(455,133048893849664),(458,11745411214),(459,1121529910898679983),(462,486447590205251631),(464,73147945010878514375737458),(466,4169401058206027358239),(479,12483518599),(480,508965587066806289),(481,85772108308513),(484,83569393803297),(486,16644907225),(488,1121529913046384852),(491,14765482138),(492,73148535446330700582928529),(493,47830836420633),(494,864776897878794299),(496,8302030247994227081244),(497,58033752512761015803838495),(498,977399330331181209),(501,1121520016837673154),(504,136902151168176),(509,9150422813660022513722),(511,136355683942519),(515,40213812336772531352861037656277245981),(516,63228093284426),(517,53328394559510),(528,106114617442449),(530,38690090848697359412887599),(531,133049564938337),(551,391845605321990169),(552,508960090112655377),(554,15705358563),(555,16242229475),(556,16242262243),(557,15704481822),(558,102815478431790),(559,3837386685927263756335),(560,133056343752823),(564,74960115966931526985834528),(565,517967839056322615),(566,8965991420966634496134),(571,1121523314298642585),(576,1094477526137757862),(577,121509458231453),(584,599219200853962171641084895246),(585,8375371309099063795754),(586,12550750355),(588,8264573738418553749530),(589,136354877857822),(590,75264155684704996470218931),(591,7600707137191037755430),(598,133606435250351),(601,129206375235754),(610,106665581437103),(613,2596450522304480526742089292513312),(617,123314123386405014953541657),(619,1819521877275213875),(622,136353267327054),(630,1094498969097773234),(633,968374537145409671),(634,7600900817820115320910),(636,576527830432489519),(651,2596450523211174950000407091879983),(652,1117015865776611502),(653,5030592243830799285141530316308630),(654,74961665795221625550782560),(655,4464643554371925901368),(660,15638143161),(662,75264635291046463315312792),(676,7896048723000072126550),(686,4501537041969656291378),(690,14351864145614343323654),(691,614061785242665164097852801055),(692,1747451634491129890),(693,122406174417886809864421391),(694,15089733908562725388294),(695,1842027226665910306),(696,73450914556265487358607560),(699,3318037),(700,927784408554283055),(701,1044962122311057582),(702,136355683721398),(703,3187015),(704,102816082608267),(705,833228057832972320),(706,3186995),(707,1117015867252465760),(708,1058470169796796572),(709,6826079012781124231200),(710,481935742965375005),(711,96768432914478),(712,1058448728514674830),(713,436896998114123801),(714,16376553667),(715,15052993570294320398402),(716,124804368777350),(717,576525631073411131),(718,571986937804181850375137493024),(719,316948317427456575145689473049),(720,797203662082244711),(721,80273610948638),(722,1121517267186155714),(723,128657893843040),(724,8670987644721400709314),(725,828762948495417479),(726,1035908187906162790),(727,1089951383434608754),(728,123160135016604),(729,508950193568473105),(730,80273610948720),(731,1053922586415644778),(732,657604719695413264),(736,1999025),(740,4132449016665912803368),(745,9150675049326096367726),(769,136355146326136),(797,4058644027621966602257),(806,1099011914909302966),(807,6863008480241096318998),(808,1040455772629557383),(815,8929061901822569136274),(898,1117021365884346474),(908,8264925050529462878257),(909,105562780344367),(910,508960089509019718),(911,126457662546031),(912,121510599205058),(913,123709622329528),(914,8375371313497647243346),(915,15436464239),(916,11677851751),(917,4058499894839557218321),(918,4722659247634904252433),(919,32437740757014),(920,9150422796067836272662),(921,1117010369157455950),(922,1094503917638443206),(925,70376663924795),(926,79171347423262),(927,576527830432489575),(928,576527830633816167),(929,1090000867430719627),(930,6161744005855139651682),(931,453139857111976738960368787554),(932,3712052378170168827653900531400730),(933,954878033860771985),(934,61574798852110),(935,85769423954013),(936,391845606865502239),(937,1040428282691068039),(938,38690090871222505516490808),(939,10470252679),(940,126458199482487),(941,133605897912431),(942,136354878636151),(943,32437740757006),(945,63227824889878),(946,136351656632407),(947,136353804632183),(948,136354878374007),(949,436896996301987869),(950,105563586043937),(951,8965991420966902775942),(952,4169459592354651783206),(953,109962371203209),(954,436892596711964701),(955,2587199538700616384697763089001288994284314769),(956,436879402505281550),(957,1999019),(958,1044962122311065775),(959,1121523864993988761),(960,136905506832562),(961,963850593868234838),(962,436889849744826394),(963,864771402066083904),(964,1008886590141939808),(965,837749804301860987),(966,8633895960798390829087),(967,8301953677456122576942),(968,123709890822338),(969,14765531296),(970,1040432131049119914),(971,8929093429220057784473),(972,1117005969500332110),(973,963870386218524806),(974,8264843959342521901081),(975,117659958960158),(976,117659959230487),(977,12953444512),(978,9150548936445525671993),(979,1040432131183337622),(980,9150593984536427307062),(981,8486186877131357364311),(982,1121496924475826326),(983,14315123807345938333762),(984,1117010367815278650),(985,136353804115998),(986,136351656632350),(987,13825335326),(988,7158178975446732234886),(989,136905506881720),(990,12550815921),(991,106115422945458),(992,12550815883),(993,1062978718233223343),(994,837755294745616398),(995,6715146298375987773462),(996,121506437742674),(997,1089988770453708864),(998,136905506963634),(999,1094504467595583658),(1000,136905507012824),(1001,16644571265),(1002,15033442334),(1003,136354475286558),(1004,16644833409),(1005,7600896313671134404686),(1006,79168125919262),(1007,123708011643033),(1008,123708011634841),(1009,85214298890254),(1010,15704998011),(1011,15436636271),(1012,15704383518),(1013,1044962120432017583),(1014,1040432130981970062),(1015,133604488110110),(1016,8670811983992216232071),(1017,8929061886975671803965),(1018,1089976668779077696),(1019,1117010365802012700),(1020,15503745190),(1021,130303940485286),(1022,783706608773414958),(1023,14832328853),(1024,5755888597589509275679),(1025,927821796849270862),(1026,8634085096041432768608),(1027,1008892084880662555),(1028,85214231707662),(1030,990879889489084561),(1031,1121530462734844065),(1032,842274297670213779),(1033,15704899695),(1034,1035927981665935530),(1035,1044962121035997319),(1036,1053965469784858720),(1037,4722911482202070384665),(1038,4464621029226963206169),(1039,579425459515887713322801913870),(1040,4353949547791886106646),(1041,1117015861078442094),(1042,1116998822675087512),(1043,55616491349509745386061958),(1044,12483256350),(1045,544983387358937113),(1046,123709890764976),(1047,828762948562706567),(1048,69823804902845401987997718),(1049,797207507151290400),(1050,1116998270905163831),(1051,7158165463548002771082),(1052,129207784136843),(1053,129753177890971),(1054,535981687877271584),(1055,4722659249284775673885),(1056,102264782938136),(1057,1802357),(1058,864757652734271518),(1059,136351656632432),(1060,463901001410535438),(1061,4353683833214512390169),(1062,129206173704362),(1063,1008885487811026959),(1064,1933429),(1065,136355885498604),(1066,58830046748698),(1067,79169199677487),(1068,83568722632727),(1069,995414828352340162),(1070,601696894284350887331099623488),(1071,8633940980853356912704),(1072,522480784532529207),(1073,833230805940977686),(1074,53328394559502),(1075,837755294745616406),(1076,1121515618656944322),(1077,8486326530506415587462),(1078,684627416971264024),(1079,136353804116080),(1080,1094477526070509718),(1081,529881862313108488206638432270),(1082,1117015860943790113),(1083,133605831188693),(1084,995357646566055968),(1085,5903665253401150767244),(1086,6715398548333900587023),(1087,1121523315976560841),(1088,391830761847865369),(1089,1094498968359362743),(1090,70376865292398),(1091,549502382632525850),(1092,517964540521439258),(1093,436896997308817433),(1094,127007620407462),(1095,873801142584434822),(1096,133051108515864),(1097,102266997989527),(1098,549504033309442113),(1099,1117019163908300858),(1100,102266796204086),(1102,50582501416991),(1103,8523269556600267137170),(1104,355801964828901393),(1106,316949224417041257691416559641),(1107,869292045331791905),(1108,8633760844016094396440),(1109,576527830432210991),(1110,576527830633791591),(1111,963849490866233359),(1112,15772434602),(1113,508966138500882511),(1114,1008906376451637281),(1115,4353827965996116664345),(1116,78617229123606),(1117,69822218379299207961108502),(1120,133056342990967),(1121,391843406298734618),(1122,12953297041),(1123,535964093543481376),(1124,355816809309667359),(1125,102816283967515),(1127,6161707942969434431505),(1128,1099007516795838658),(1129,1040432681274515591),(1130,1116998822675218584),(1131,15772238001),(1132,1121523315976626377),(1133,3570063135776119052114335925764128),(1134,78617229123610),(1135,1121515617918664857),(1136,1121502422369714342),(1137,136355684073591),(1138,126455515504777),(1139,8928737595365431828512),(1140,576527829895536727),(1141,1035929081647349934),(1142,4353868498392762802201),(1144,549489737577488415),(1145,133055471313042),(1146,136355683164272),(1148,1121530463137759433),(1149,9150621006130567921774),(1150,8965991420967171367046),(1151,116010826260627),(1152,129207784259659),(1153,70126220951341723301773506),(1154,1040455772629491847),(1155,1117019716349132998),(1156,7600900817820719300686),(1157,126451824091248),(1158,102816082534539),(1159,133056342974576),(1160,247715023881977881),(1161,16712098028),(1162,16712098027),(1163,70376663924843),(1164,544999334170386520),(1165,549489737040617501),(1166,1008911882129981473),(1167,1999083),(1168,4722659247085215547417),(1169,1121523865061171353),(1170,12550807706),(1171,1089997567486255182),(1172,9150620988538381877358),(1173,116560246309013),(1174,576527829895405623),(1175,549497984585973839),(1177,113262180917326),(1178,52896777248792998891159584),(1179,549497983914860570),(1181,391843406298734621),(1182,133605831123122),(1183,12483256432),(1184,70376663900239),(1185,102816283852946),(1186,133603213631642),(1187,1058408041349242912),(1188,576527830633791575),(1190,8965991420965225054342),(1191,2028456387020017684943183752126474),(1192,1099011914909532372),(1193,544983389170819097),(1194,6493974576207536177288),(1195,133053457809578),(1196,576527830633791543),(1197,117655731068958),(1198,1802445),(1199,9150449852305653301398),(1200,508960090381475872),(1201,391848903789723673),(1202,16712098012),(1203,117655193960495),(1205,869295341987176495),(1206,1058459725509836934),(1208,50583038287901),(1209,70376663965806),(1210,963853890657984601),(1211,6604483882421530288210),(1212,508942495779250208),(1213,616564265231199967617458257975),(1214,8634085150470546735193),(1215,1035945572509343772),(1216,7158129430352400441490),(1217,9039454100151123853394),(1218,17594266656782),(1219,355801964828925969),(1220,576525631207882859),(1221,7896044216647773003834),(1222,927847086018904097),(1223,12550594707),(1224,58829241442374),(1225,62871706699349633019265160),(1226,75264635254966529005322272),(1227,9150422813659485626426),(1228,391830761847857166),(1229,16711909589),(1230,698105774689484831),(1231,391843957598109727),(1232,106115154288793),(1233,128655075172406),(1234,16712097885),(1235,1933405),(1236,1117010364996706320),(1237,136902151168160),(1238,15772434619),(1239,1925213),(1240,1035941169831927838),(1241,121510599155912),(1242,12953321617),(1243,75264598438093461523185876),(1244,102264246067216),(1245,1040455773166428295),(1246,1094504467595583690),(1247,133605831139541),(1248,127008761258150),(1249,8264979067331275907094),(1250,508960090113040416),(1251,571983612963129092403693584416),(1252,73450951463264434129584322),(1254,4353949563736952135705),(1255,4464621029226963197977),(1256,6604483882421463040082),(1257,1925340),(1258,1117019716349272262),(1259,9150404781668655431706),(1260,133055269232670),(1261,517962341497954329),(1262,517964540521439261),(1263,134156190974157),(1264,35667554695511681882382361),(1265,128655075270710),(1266,1062978718233125003),(1267,7158178974346683564166),(1268,770176012641493006),(1269,1116992773347090489),(1270,126456320352314),(1271,1094503917571096746),(1272,508942495779258400),(1273,265729422391451670),(1274,4722875425365692899360),(1275,117655663566870),(1276,1058470171071824010),(1277,69520134529876093897367686),(1278,12953411744),(1279,126456051916854),(1280,133603213394067),(1281,1040455773166362759),(1282,129205167055002),(1283,549504033108009025),(1284,69520134534379694397153403),(1285,990879889489027212),(1286,1802417),(1288,752161614132011022),(1289,7158178974346951868550),(1290,616564265231199969267866681426),(1291,8596759261230744076336),(1292,453136230334535913870138818642),(1293,873796744135131270),(1294,8966135548799832473746),(1295,1040432681274695830),(1296,8523413684433464967302),(1297,8634085135073625366571),(1299,1008859097451601967),(1300,8265105217604838694970),(1301,15772434634),(1302,15436726383),(1303,1040455773166624934),(1305,16644907217),(1307,990894732896059540),(1308,990850748470747183),(1309,127008760782983),(1310,265729972281516046),(1311,1040432681274704047),(1312,1053968771004096598),(1313,8486511180284925698087),(1315,79170139185167),(1316,113259361722383),(1317,4722875446807444717585),(1318,355810211233259542),(1319,2914833287466285522969),(1320,3210089270790290874385),(1321,396364601467789343),(1322,66496823735047507567280266),(1323,123158188392481),(1324,5313166739819473395738),(1325,480377258981920638682880475168),(1326,6862891436130552897568),(1327,128658296397854),(1329,102816149790750),(1331,106665178693807),(1332,4501537042520552955954),(1333,133055739748507),(1334,16644980971),(1335,16644980972),(1336,41210611658979982150685779228593750047),(1337,113256207884318),(1338,8301904116418469838986),(1339,74961887246201611891367966),(1340,8523413693231168536710),(1341,1094503917571063974),(1342,8486466149785069477952),(1343,15772434607),(1344,12550791322),(1345,113259362132049),(1346,126456320450662),(1347,4169459600052776476686),(1348,1008908581582118970),(1349,576523981604872279),(1350,58034195302167282289475616),(1351,8670987641421523443850),(1352,1058470170803527855),(1353,1040445325188653191),(1354,1040455770549117063),(1356,15906332826),(1357,129756399468738),(1358,133603213631658),(1359,136905574105272),(1360,1035952170518798447),(1361,963872035351486494),(1362,1058467422225785007),(1363,9150593984536695742522),(1364,1053965470590263392),(1365,4243246590093725286470),(1368,1117015867252736089),(1369,53331817357341),(1370,134704335896755),(1371,7896134288640320413774),(1372,8634085116382599127127),(1374,1094503367748239538),(1375,12953518255),(1376,96768768655499),(1377,136902151168175),(1378,1089973376754573478),(1379,129208119345182),(1380,85765933981746),(1381,1116998823010820256),(1382,136904298733721),(1383,7896048732895475589254),(1384,968376736571383955),(1385,6899915550115763716271),(1386,9150548930944343949422),(1387,576527830432440367),(1388,53199193144128995025076358),(1389,7084252339176946802713),(1390,101167351849095),(1391,1035927977369919527),(1392,133605830647955),(1393,7158129430351393734795),(1394,136354945843366),(1395,1099011914909589718),(1396,1035908187906162799),(1397,549502382296875034),(1398,995358745406431261),(1399,8265105178570498179094),(1400,7379571414133529280652),(1401,85772310077578),(1402,129204428857510),(1403,128103306305670),(1404,8265136729060617158800),(1405,102815746875531),(1406,508965588275159110),(1407,69520134534379144305860742),(1408,105565599522880),(1409,15906332850),(1410,128655746359360),(1411,1117019716348993711),(1413,133053457809583),(1414,56523849801488973494083598),(1415,1012654900665982928595003260938),(1416,3935220793507240427222490031783968),(1417,1090000867968204970),(1419,391843957598208031),(1420,1094477526137757831),(1421,963823652343128097),(1423,7158178974345274146950),(1424,136355213959351),(1425,1013431422596300938),(1426,136904030462136),(1427,8966135550998922846354),(1428,75263934283242612441890950),(1430,828762948696760467),(1431,133054732394574),(1432,8634112124787297796143),(1433,7600896298275690102862),(1434,7084207325725359611937),(1435,1040432681274720431),(1436,16308363294),(1437,1008919579114192929),(1438,4722911471757045719072),(1439,133606165790750),(1440,62679277158430),(1442,355816808303026193),(1443,12550791315),(1444,128658296397871),(1445,4058499894839288782865),(1446,136905507012792),(1447,1008919573410086987),(1448,1035933474257379361),(1449,481935742965604383),(1450,70729761370772379223457818),(1451,864793391291703329),(1454,517946396499173398),(1455,8633913996085943459883),(1456,1053968769527701568),(1457,549505682912428129),(1458,10469466139),(1460,963872585039691799),(1461,1053965470992777249),(1462,4543794599349140874029354768793736),(1463,544998782669152281),(1464,8634112134683976319087),(1465,13087752347),(1466,8486466157489234174016),(1467,1053955568676618266),(1468,113811735830663),(1469,133606434889911),(1471,8265069139324829949967),(1472,534854176644378894203255701640),(1473,576527830432407599),(1474,211686776753012753),(1475,133055269232695),(1477,102816082608270),(1478,783669769831448607),(1479,8302012226449093894172),(1480,1094498968694833299),(1481,13825335343),(1482,6899915550115562381482),(1483,1094498968694874259),(1484,1099011913835569335),(1485,463918595744325646),(1486,50582501416986),(1487,7896026202244900970522),(1488,9150449852304847995030),(1489,1802411),(1490,130307631538351),(1491,1049465170840576134),(1492,136354945843395),(1493,211686776753045521),(1494,4243246591743059877958),(1495,78619041071135),(1497,837770698042949747),(1498,963870386016411671),(1500,74960116115567355575533600),(1501,116561924391024),(1502,932341891634380939),(1503,8523413693231168536719),(1504,133603750527158),(1505,113811198886023),(1506,1121530462734844057),(1507,725127372453699610),(1508,549504033309442145),(1509,1094498968627724434),(1510,64683139596477515096645646),(1511,534854175943384603354314457224),(1512,549505682912452718),(1514,106114617417881),(1515,9150449851754151936057),(1519,15705161839),(1520,8523413689380864647334),(1521,544971292731113504),(1522,549505682912428097),(1524,1053955571093258270),(1526,6494042137343000051743),(1528,1117019165250478158),(1529,7449468958),(1530,475421870977296535680889659425),(1531,932341341542989959),(1533,14765482162),(1535,9150638973249540505710),(1536,1062978717226451100),(1539,136355146375274),(1541,1053955571093291126),(1542,106115422945434),(1543,1053928081825734689),(1545,995398333932773533),(1546,69823804902845401920643094),(1547,265742616732360729),(1548,96218677125262),(1549,102816082436238),(1550,7600878266832736665632),(1552,106114617417873),(1553,6604465833934066016281),(1555,136354877857904),(1556,128656685883470),(1557,1053912689468620830),(1558,8929278100440655773743),(1559,50583038287903),(1560,16242262139),(1562,1008856899367731230),(1564,16376094898),(1566,12550619275),(1567,12550643851),(1568,569520125038265146857507504142),(1569,15772115100),(1570,16644055070),(1571,15033958529),(1575,67705158993101461030961183),(1580,1053944575976980590),(1582,9150233649832362909775),(1584,70376462598231),(1585,136351992701082),(1587,123158188490785),(1590,134702188167317),(1591,7084252321032857444366),(1592,134155922235567),(1593,85772310036623),(1594,85769423413275),(1595,569517707998579937309006938246),(1598,1094505016411701426),(1599,1008912431148367905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a041b1c1d10fd9 0xc4403f8117002e 0xe6e06f83a08623 0x286c1d0c1d105f5) (w 0xe6c23081a9049a 0x5c34086cf0622 0x285c2984311822e 0x15341aa83a5077a)) (q (w 0x18dc08b81fd0aaa 0x1b8400f86f9071e 0x101a188c7130622 0x48c387861b085e) (w 0x241148c3d1072 0x118422b824f0aa2 0x5c3408311143e 0xe962a686370aaa))) (q (q (w 0xf9c08483230905 0x1fcc09e81430326 0x3c56880ab0142 0x8340eb829f074a) (w 0x287c12781a708c2 0x18dc0b2831104a2 0x1534367811703fa 0xe3c14b801f0df2)) (q (w 0x18da08bc0170d02 0xe5414fc0610ebe 0x1be413685fb02ee 0x91434c838f003e) (w 0xc4600b8681022e 0x2f41ca88b90c6d 0x9b42fd817704a6 0x1be400b8681022e)))) (q (q (q (w 0x1c3a191c38f003e 0x227418683130942 0x151c37086370826 0x118422b8699085e) (w 0xe9600b86810352 0xe940ea829f03ed 0x1be413685fb02ee 0x45c34c838f003e)) (q (w 0x153441980170d02 0x9b42fd817704aa 0x45c1c7801f0df2 0xc4419180170d02) (w 0x7dc03c85d6853f 0x1c4c15081fd0412 0xa7c0de8b470b5e 0x17ec0bb82550a9a))) (q (q (w 0x5c340811704da 0xa7e1c7801f0df2 0x9542a686cf1621 0x1be413685fb02ee) (w 0x6fc004838f003e 0x5c3408117053e 0x219443d861a8623 0x18403a80410326)) (q (w 0xe3c14b801f0df2 0x5c340811704da 0x20ca020c6370012 0x17ec0bb82550a9a) (w 0x5c340811704da 0x45e1c7801f0df2 0x45c0df804103ed 0x15b2020c29f0622))))) (q (q (q (q (w 0xc5c0a64117817e 0x287c05e80db0c6e 0xe3c14b801f0df2 0x238c3f6806107fe) (w 0xa7e00b86810082 0x8342eb81790541 0x7d40fe829f04aa 0xe3c00f86f90a9a)) (q (w 0x1a0402088e30352 0x27045784179802e 0x1fcc22c80a10156 0x6f40e081d30cbe) (w 0xe3c2a686cf053a 0x944129825502f2 0x1a0402088e30352 0x59431b429f802e))) (q (q (w 0x7c37c829f0623 0x1164583429f871e 0x5e414f839b039a 0x1a0402088e307fe) (w 0x240714017802e 0x3a433340418006 0x20f437c40e9802e 0x10bc3774179803e)) (q (w 0xc8e1c28096853f 0x10ea1c2c8650c35 0x15442aa854d0a2e 0x165c20a84368737) (w 0x98410343a58ade 0x192c3668701074a 0xe3c00f86f90a9a 0xd6c1ae822d002e)))) (q (q (q (w 0x1c4c00f86f902f2 0x5c333838f12f2 0xe3c2a689f50e26 0x5e600b86670e26) (w 0x199c389828301d1 0xe3c1888179002e 0x1c4a00bc01f0df2 0x5c2ab401f89f2)) (q (w 0x414390809881d3 0x81e0af863682f3 0x155a116c071029d 0x245714283896e) (w 0xd6e03883448623 0xd760c383790891 0x22521c7c42d0df1 0x12f42cf43a5897a))) (q (q (w 0x167c2fd43df8abe 0x5c21780150dde 0x1d0c18e44078df2 0x26b419f87c3154a) (w 0x1fb220ec4b113a6 0x10743e184570696 0x30c40e584b1135a 0x12c4618441d836e)) (q (w 0x108c0e28c008877 0x10ec61881b70a8e 0x12ae0d385908877 0x306a266c0811715) (w 0x1fc007451780ea 0x294146456f97ee 0x56c2f345978436 0x1b361bb83ae8c97)))))) (q (q (q (q (q (w 0x94412781a71425 0x1c86278881a8e03 0xd0239bc2d5075d 0x6a423d473986b2) (w 0x1fce01586a48ec3 0x1622405c8870d5d 0x16262168a8f121a 0x26b21a3c88f068d)) (q (w 0x1c422e483388ae 0x2664372483980c2 0x22561bb8ab2907b 0x226e16a847514f9) (w 0x12143548b751759 0x259435585a50d5e 0x10b42a784b1096a 0x11f4623842b0d3e))) (q (q (w 0x2641f148a38fa6 0x76425881db0d56 0x22f61ed85e687c7 0x110421f830907c5) (w 0x189434f88a30f22 0x1ab4623842d0d42 0x14442f8aaa87c7 0x2dd448986af08ae)) (q (w 0x1e4420f84850d52 0x10b4215869f0a9e 0x1f4c1f1847d188e 0x28521f1c3e30a8e) (w 0x277a42fc54d0a96 0x217c21e83eb0a4e 0x112c34f84d508b2 0x10b41f186a11136)))) (q (q (q (w 0x2d5242fcc470856 0x152c42f86af0e6a 0x10b45ba82d507c6 0x9c239acc470856) (w 0x13ac295824507e6 0xdc41bb86af09ee 0xb545ba84790e6a 0x311c21586a3085a)) (q (w 0x9f40a444eb87c6 0x1cd6623862507e6 0x14ac27b86cd0d5d 0x1a8c2a684eb0e6a) (w 0x13ae1f18c470856 0x3442f3826d0cd9 0x189427586cd818a 0x1f4c623842b0d46))) (q (q (w 0xddc44d83ae89d7 0x1a8c2a686af08b2 0x311c21686a10856 0xfcc45e43af87c6) (w 0x182427587d30a62 0x311c21586a30c4a 0x4bc1f544eb87c6 0x217e34f85310e6b)) (q (w 0xeba39ac69f0e69 0x14ac27b89d30d9a 0x1a8c312885f0e6a 0x311c21183e30856) (w 0xf5a1d7c7d309d6 0x44c34286090846 0x18941d7810f023e 0x29a438943af988e))))) (q (q (q (q (w 0x8543e986ed12ca 0x10ac2a6854b1606 0x151427883af0ac2 0xf5e62384230a8e) (w 0x1c4c1f1c31315d5 0x1b7c4e989650e1a 0x1584216854b0fa6 0xf5c0668423075e)) (q (w 0x1a5c08f8c470856 0xf5c1d785610c6a 0x1ad44c385b887af 0x13ae003800b001a) (w 0x7640ed809914b1 0x14fc3c8852b0612 0x18d421e8441087e 0x1b3621686df0d96))) (q (q (w 0xddc25889370e19 0x1b342a284f70e26 0x1bb421686df0a96 0x9b408546cd8856) (w 0x19fc2ea81870066 0x24ec45080bd0bf2 0x112239ac14907b6 0x1e445dd818706ce)) (q (w 0x228439a85f90baa 0x1c321b3c6cb07b6 0xc34189844b0942 0x15342a5841109b6) (w 0x13c427b871306ee 0x106c21e836689b7 0x55c36684db0a82 0x18643e986df0dda)))) (q (q (q (w 0x10ac1eb863518ea 0xebc2b08c47085a 0xebe194831c86cf 0xbaa1cec39d0161) (w 0x27ac5eb43d7800a 0x1b3639c85c689b7 0xa2a39ac1510fc5 0x57435247398fc6)) (q (w 0xd9c2ab47d3862e 0x248244dcb4910bf 0x23a436d48a382ba 0x22fe6148556917b) (w 0x267a466c1cb14b5 0x7960d4867303ca 0x197a474c9d31851 0x6a43f5888d07ae))) (q (q (w 0x1b5405e80d10ce6 0x240c17b847487af 0xbac0128590911b 0x255a175c47305ee) (w 0x19640e582eb0fd6 0x28cc44684531726 0x28b45ef842b0d6a 0x11ac33942eb885a)) (q (w 0xf5c39b86e10fd6 0x1b841bb82eb0d16 0x28cc446844b08a6 0x1ccc31586d50d6a) (w 0x19645168bdf0856 0x155a175c42d1726 0x10fc17583d791d2 0x10b426e842b0e66))))))) (q (q (q (q (q (q (w 0x10ac399855685d7 0x114c4d6488d885a 0x7960d081e491df 0x6840d4899f0ce5) (w 0x106c29f895091ef 0x114c215842d1392 0x1e44019809c9207 0xcfc02783ae9263)) (q (w 0x17b2027c8d713a6 0x1e44306877707b6 0x1b5435a843d0846 0x121c216862b0856) (w 0x24de231844105d6 0x25cc3708903117d 0x1ccc35a89370db6 0x2ccc21684dd0856))) (q (q (w 0x10b426e842b0e66 0x114c48c86da917f 0x24665cc888309e2 0x17b4339825d0e41) (w 0x10b447447218dc6 0x10ac39988bf0aae 0x30a245fc42d09ba 0x23a62ab89331642)) (q (w 0x18ac36a8a530ce6 0x24de216842b0e66 0x10b4215873311d1 0x24e649d867291d3) (w 0x5440bf860d11d2 0x1b5449b83bd0892 0x24de216842b0c56 0x23a43718be30ce5)))) (q (q (q (w 0x30a2474c42d0412 0x1a841558557009e 0x2ccc22085cb11d2 0x23a6216842b0e66) (w 0x23a40aa84230c19 0x10b42e5862b126e 0x24e45bd8c2891d3 0x108c3068155111a)) (q (w 0xddc37085cb0c56 0x137417588bf11d2 0x10b421586d50dbe 0xbac2168b3285d7) (w 0x10ac26e85ed0e66 0x10ac39983d7085a 0x1c82175c42d09ba 0x13ec00283831232))) (q (q (w 0x1b842118545068e 0x1b5435a8c290a6a 0x155c216842b0dc6 0xf2c59983db0c1a) (w 0x1b5436f82eb01ce 0x10ac39986e30c56 0x1622175c42d09ba 0x2424145434788a6)) (q (w 0xdf21ebc1cb0fe2 0x1844d083d7131a 0x1834089814e86fb 0xdf6030862b06fa) (w 0x112c1be80bd1431 0x72c3f681a9177e 0x17b44ab86d506ee 0x72c1a386e116de))))) (q (q (q (q (w 0x1ccc371862b0daa 0x28b45ef85530856 0x10b41758b930cb2 0x112c5df81fa868f) (w 0xa0426f81a10372 0x47c1bb82170486 0x18ac21586d501a2 0x7cc4fc437d885a)) (q (w 0x2f2c0c48009055a 0x95412e82150bda 0x79447b82430d42 0x1b5406887330dc6) (w 0x114c216862b0856 0x1b842298ae50342 0x10ac399867306fa 0x19645168bdf0aa6))) (q (q (w 0xd1c34582eb1726 0x26bc47841e5885a 0x114c37083770c56 0x2b94216842b0daa) (w 0xd1c34581e50352 0x2e4c5ef8a2d0cb2 0x79621682eb0aa6 0x1040fd82fb0109)) (q (w 0x2cdc13681c107b2 0x19ca0f9c45904a6 0x137c10a81f3042e 0x1b841bb850b0896) (w 0xdf433941f38daa 0x29e400280290cbe 0x24cc0f281f308f6 0x1b54370850b0d16)))) (q (q (q (w 0x20820f9c42d0856 0x6a433982ad81a2 0x18ac34581f30342 0x10ac36a86e10a16) (w 0x142c15641f3885a 0xbae135885e855b 0xd1e2ab8abf06cd 0x684156867305d6)) (q (w 0x18ac345893303ca 0x1c7c21586d50a16 0x1a2a156c42d0dbe 0x10b421586d510c2) (w 0x13c400d852e86fb 0x10ac36a81e506fa 0x2b1433980d1085a 0xab4315842b0daa))) (q (q (w 0x6e21686e103e6 0x544209879306cd 0x19cc46188890aae 0x1c7c00d82ad85d6) (w 0x24cc0f286df03e6 0x142c315868b023e 0x10b421586d50dc2 0x1b842858b328037)) (q (w 0x2c45c9842b0daa 0x28320f9c42d0036 0xaa41f883d78882 0xf660f981e506ce) (w 0x13c41b3880f0551 0xf64339837d03e6 0xab421686e103ca 0x142c00d80b11726)))))) (q (q (q (q (q (w 0x79421586d50dc2 0x18ac345811f1266 0x1704416401b885a 0x7941b384f712ca) (w 0x172c524829483e7 0x18ac10582110162 0x17b45da8bc70556 0x1b54135826f0ce6)) (q (w 0x1a2c08f81e50856 0x17b214ac42d0c56 0x230c440867304da 0xdf60e08c18855b) (w 0x155c5c98bdf0cb2 0x344289814f00c2 0x5742f6826d0ce6 0xa5435082ad131a))) (q (q (w 0x24cc0f2842b0daa 0x10b4315868b023e 0x7e214ac01b03e6 0x60c15442ad8416) (w 0x10ac36a80e70fb6 0x2b342f68295085a 0x22f21ecc1e5085a 0x10ac36a86df0e3e)) (q (w 0x79427b801a89bb 0x2f144b185ec8037 0x79421586d50036 0xa54315868b023e) (w 0x6e21683d90d42 0xfaa14ac42d09b9 0x13dc3e883d991a2 0x137621686b51852)))) (q (q (q (w 0x79426e81f30529 0x16263918530852b 0x75415584410a8d 0x1624135895703a2) (w 0x3142f6458986ce 0x19661de83f30ec6 0x1b8429a85890aad 0x1c7c36d850f052a)) (q (w 0x10b421586d50dbe 0x25ea14ac01b03ca 0x34439b84750896 0x18ac1f9826d0ce6) (w 0x1b841bb850b0a6a 0x1626216842b0daa 0x1b84285873708e9 0x142c27887250daa))) (q (q (w 0x14aa32fc6d50dc2 0x17b4062865f0cb2 0x1b8429a83770b12 0x10b4315842b0daa) (w 0xe2a2c4c29503ca 0x294c3398b990642 0x19ca190c3bd0daa 0xc841b88b99125a)) (q (w 0xfbc293857117be 0x10b4315842b0daa 0x79426e82950036 0x16243e8858903e6) (w 0x2d3437041f383ca 0x1b540f985310cb2 0x794216862b0856 0x155c154836683e7))))) (q (q (q (q (w 0x10b4222845317be 0x7940f983ef0912 0x19cc2378480852b 0xc8628785130db6) (w 0xc840f282950f75 0x10ac36a801b03e6 0xf643dd4295885a 0x10b435a8c2909ee)) (q (w 0x10ac1f489b68643 0x79419082950f76 0x25742d2429583e6 0x1ad424287910643) (w 0xe2e0f981e5085a 0xd9c15383d70551 0x1b8428585350aae 0x2f7c21586d5052a))) (q (q (w 0x196429743d9885a 0x6c4d683d887d3 0x7941f4862a87b3 0x10ac36a82950dc2) (w 0x142c29a8983085a 0x10ac36a86e106ee 0xf6414a844b085a 0xa54292891e852b)) (q (w 0x255a1ecc1f303ca 0x122416789510ef6 0x6c215838b08aa 0x7cc0f282950a4a) (w 0xe2c36d401b87b2 0x2f7c00d82eb0a1e 0x79414a83d91852 0x6e215842d0daa)))) (q (q (q (w 0x4c610e8b2d0261 0x21c40388203035d 0x2bcc386866306fe 0x2ddc42a840f1596) (w 0x110421181b9037a 0x151c48982870826 0x6c21687c11606 0x115410e8289021e)) (q (w 0x6bc5708bca835f 0x6be215821d0512 0x1c6c03388c70aad 0x25413e83670162) (w 0x74c045826d04d6 0x10fc22081b903a2 0x151c24a8b4714de 0x10b45ef801b1606))) (q (q (w 0x9540908009000a 0x19e14480a5049e 0x1f045818b230a8d 0x19e14481af00ce) (w 0x79621181830f25 0x151c3c987351531 0xa564d58aca83e7 0x1e3a0f9c07103e5)) (q (w 0x6c0f986690ab2 0x10b42438035096a 0xfc45728447088a 0x764153824508b2) (w 0x2a643ab818b0856 0x79414a84410a8e 0x200433240358fc2 0x5440f2801b006a)))))))) (q (q (q (q (q (q (q (w 0x29dc30f4035852a 0x2b4c5728035188a 0x76415383f1048a 0xa54220818b0a8e) (w 0x19c0d78459085a 0xd9c4ec8be8806b 0xffc47c846083e7 0x494005879110be)) (q (w 0x1514145843d0846 0x10b45ef842b0ef6 0x1ae424e8790852b 0x10ac00b84610a16) (w 0x106c27f8557087a 0x10b45ef845906ce 0x6bc033821b052a 0x6be40f834080cf))) (q (q (w 0x127414ac4610aad 0xb2416784ff07d6 0xbae22c83670856 0x2f7c21585a50ba5) (w 0xdfe2a384b5085a 0x1ae4367850b14d1 0x15141b384f106fe 0x26d21bfc42b006a)) (q (w 0x29442ed438b8316 0x5440c581890b7a 0xfa63ef843087b3 0xd9c39688cd0161) (w 0xbc04b4445852e 0x5444da444780f2 0x122408086a28913 0x127658d86e48203)))) (q (q (q (w 0x5443c180b500d1 0x17bc080860f019a 0x1224351862d02ba 0x40430780cd187e) (w 0x212437444dd8912 0x2b7423c86750ae3 0x249404c43cd879a 0x137401780cd02a2)) (q (w 0x5742f780b706d2 0x183c24486a30c5a 0xd7226ec6b90202 0xda426e805d0276) (w 0x40430786b9016e 0x1a8c316815d0bde 0x3340a880690912 0x4ee080860f0912))) (q (q (w 0x9c010822d08b9 0x5442218105017a 0x17bc017801b021e 0x1524351862d02ba) (w 0x334080860f0276 0x1740a2422d8912 0x54435c822d06ba 0x1a8c316815d0bde)) (q (w 0x17624481010c1e 0x4e408280210121 0x54402e83e1087e 0x18b40ae85ef005e) (w 0x183c09d85490d46 0x17624480cd0202 0xfcc07d83cd0cb5 0x1e4012802303fa))))) (q (q (q (q (w 0x24404c844900c2 0x2dc09a813706d2 0x5742f7802f00ba 0x1ae409d85490c5a) (w 0x122435180cd02a2 0x1a8c24e81010c1e 0x58c31640238912 0x9601185cd0dca)) (q (w 0x18b40b081e50d45 0x9601280230b9a 0x9430781550c59 0x244a011c0230b9a) (w 0x1764ab802583b2 0x156437880fb83a2 0xe6405d4101807a 0x1d45a38782826b))) (q (q (w 0x1b5425d86ec8273 0x18ac3ba862e8277 0x144c33e422d8bfe 0x12a448943cd8dd6) (w 0x110e011899487c3 0x17ba119c233118d 0x1b5421680151242 0x19d42a680230466)) (q (w 0x16c43d423383be 0x107c1f5844288bb 0x122635c896509ee 0x95a119c2330c59) (w 0x6f45a38981041a 0x2c4540854d0046 0x1b9401e86b90466 0x2e1c3b389a50dda)))) (q (q (q (w 0xf8426742338cea 0x153412bc47d0dda 0x17ba1f0cb870aaa 0x95412c853107e6) (w 0x8c11983e10542 0x8ce33a87670a9a 0x293212cc6b90989 0xce421883f30f42)) (q (w 0x17321f0c7670046 0x102c3078451118a 0x1b9400a87a10dda 0x8c1f086d5085a) (w 0x1a8c12c83bd0162 0xc621f0c03d0466 0x248c3d0857b09c6 0x96401183e10a56))) (q (q (w 0x19d45c382330d46 0x18b401e81e70ece 0x1d9c2aa854d04ae 0xfda119c675170e) (w 0x4e460d4257802a 0x1bb410485cd0ea6 0xf40f382590d46 0x1b9209cc23303fa)) (q (w 0x1e844da818b0816 0x1d9c0fe82a704de 0x1a8c31688c50c1e 0x8cc10285cd0406) (w 0x4e637681390162 0x17bc33a89110c59 0x9bc099810f0c1e 0x1dec15382ab0516)))))) (q (q (q (q (q (w 0xf427b89650b82 0x1eec46f852c83cf 0x9c2104c4f70d72 0xccc104844311be) (w 0x13dc4b289130912 0x79c1b386a30406 0x1ae41cb86b90cb6 0x4e448b41e7807a)) (q (w 0x1bac25b86f10ab2 0x2b41c141e783ce 0xf447781e68413 0x8c3d28a5a83cf) (w 0x13143518367037a 0x2052119c03d0d72 0xf40de8233004a 0x80c451423383ce))) (q (q (w 0x96415386a284b3 0x1b9400a855f0bde 0x19d431680710036 0x84435142598cb6) (w 0x17bc12c81fd1146 0x6c37280150abe 0x19d431688af00e2 0x4e44b942598cb6)) (q (w 0x183c3d0840a8633 0x18b41548181030a 0xf8646f87ba872f 0xaa21fbc02312f1) (w 0x80c42444438316 0x122632d86750d46 0x1b940c28bcd0c59 0x19d424484430552)))) (q (q (q (w 0x68c12c887304b2 0x68e32d84bd0cea 0x22bc10289e912ad 0x79c32d84bd0b9a) (w 0x9660d186e9007a 0x96422183970dc9 0xe5e057822684b3 0x12f40f383190ddd)) (q (w 0x9641b381a30dd2 0xfdc32d41a38cb6 0x26d212cc1a304aa 0x60422e4319830a) (w 0x43c0898a010c1e 0xc643d080230292 0xfde01e82590d46 0x4e415581010aad))) (q (q (w 0x964351865b097a 0x62c5e486e48203 0xfdc37785350202 0x1a8c32d84bd0272) (w 0x8c0a6410184b2 0x15c209cc65b115e 0x1e84137857d03ce 0x173445782050272)) (q (w 0x68c32d86750202 0x18b401e82590d46 0x4e625488b28203 0x68e08082330ddd) (w 0x14bc27e89310191 0x1842c840c9830e 0x6ac5fb41878296 0xf4585810083cf))))) (q (q (q (q (w 0xf637681a309aa 0xa242778ae10705 0x68e1c682088203 0x82661887f516a9) (w 0x18ac31983e30c6d 0x9660a8814a8467 0x19921c6c29710bd 0x19403885d50842)) (q (w 0x18d21f1c01b06ce 0x19400d43f798ea 0x18d41f1818b0baa 0x7941b343e386ce) (w 0x5544da85d48887 0x110c30c8c750296 0x1bdc31a83e306ce 0xf8c0a8874c8887))) (q (q (w 0xd9c221818307ee 0x308400a43e38dee 0x110e189863a87ef 0x115c5508a09068d) (w 0x2a742da8245121e 0x279c0d48495050e 0xd1e0de81a70d96 0x16d222ec0f70aad)) (q (w 0x942090c1210246 0xd1c2c04489868e 0x133e36584c4893b 0x58412a83671269) (w 0x2e2c03c85d50c6a 0x86c2da8489068e 0x137626786ad093a 0x72c3868bdf1311)))) (q (q (q (w 0x1c4c5c5808109ba 0xd9c24e821b0b6a 0xd1c43888f5099e 0x15c651d87ec89bb) (w 0x14cc2b8890f0aad 0x1c4c386845917be 0x2fdc267836710e2 0x127410d85b5037a)) (q (w 0x5cc2224533868e 0x9b429987f10baa 0x1ab4244825509ba 0x1b2c10d85b5099e) (w 0xd1c129849d068e 0x4840238af282e7 0x9245c582fb050a 0x4860de8173048e))) (q (q (w 0x92c0fd804705c5 0x94e36582870516 0x6a405484551105 0x2a60e481cb0902) (w 0x2c6405485970b69 0x1c4a054c12102e6 0xb8e38680a91312 0xd1e06e80df0b69)) (q (w 0x11ec12682e71435 0xb8c5ef80f70352 0x2a409086cb08b2 0xbec2da42e382e6) (w 0xbee0b981cb0b2e 0x142c17d836705c5 0x1c4c0b983470dda 0x48455f40a98152))))))) (q (q (q (q (q (q (w 0x72412940a98152 0x181a054c1730152 0x155a090c5ff113a 0x18720b9c3670f66) (w 0x217a129c6b102ae 0x1a5a129c2530a0a 0x6f45ca42e3823e 0x22da17dcabf0416)) (q (w 0x53462043478796 0x111628480168797 0xa7a240cb830e11 0x734253429f81a2) (w 0xc9c4c944898636 0x2cbc29a88e6864f 0x133e4e98c30893b 0x154c2a584070939))) (q (q (w 0x133c209843b0df2 0x79c2d744078c6e 0x1f0c3a18457075e 0x125425881cb0946) (w 0x6dc20381cb140a 0x2242203c4cf1862 0x10ec37c8015040e 0x10744ab4207880e)) (q (w 0x30c40db82070396 0x81e0558c72836f 0x40c083830710b5 0x41e29a81b68207) (w 0x7742528045075d 0x1160e284b113a6 0x20a0dbc42d0029 0x2afc0e8821115f6)))) (q (q (q (w 0x20e1238021054e 0x2622183c14d0b45 0x2a4432b440786ce 0x1e2459a8306883b) (w 0x16da183c061085a 0x22c5488407880e 0x16bc2cc80bd060e 0x1072045c5ad088a)) (q (w 0x16b40458b71098e 0x92c10e80830ff2 0x86c00782bb0b32 0x131c2c886568107) (w 0x95a045c5ad16e2 0x1e0a183c3b31652 0x16bc215810714d2 0x57c52688028767))) (q (q (w 0x54071886d085e 0x14bc27883b30f12 0x2f410a87fd060e 0x168c16582c9048e) (w 0x1fe410e85ad088a 0xece10d824b001e 0xecc54882ad080d 0x1fe42d684450116)) (q (w 0x8742d785990496 0x20c10d800f0576 0x22e08385568107 0x91c04183a1105d) (w 0x25ac42783ca8743 0x173c1ef85d48767 0x5d403188af0b76 0xecc3ea8175029a))))) (q (q (q (q (w 0xece0ba84610162 0x151c0488133031d 0x7440ec81d70516 0x84415343238646) (w 0x20ec0c643238646 0x303415382a903b2 0x1cc16f84308797 0x1cc03485b080e7)) (q (w 0x217c0a4801880d3 0x1a42a38a99021e 0xf2c0c980b11692 0x11844d6832302ea) (w 0x874182847908ae 0x37c56e824b017a 0xbfc1d08029003a 0x35c16780b9048e))) (q (q (w 0x2a6200cc21b0106 0x1a42a381db14aa 0x26b419183cb0326 0x64298848508ae) (w 0x7406f8add043a 0xb3c05c824705fe 0x6610d808301ae 0x7cc05881511499)) (q (w 0x26b401a80670892 0x41c242801b08ae 0x641f5842d0a62 0x2f410e82cd05fe) (w 0x91c04180df000e 0x274c1bf40198742 0x8543c8801d820e 0x64041821d000e)))) (q (q (q (w 0x1bcc0af85f480d3 0x1f4c31740738c62 0xa94167c3170be2 0x30b216fc15102ea) (w 0x87404180df08c2 0xdfe40286f285ff 0xd9c15382110765 0x20c06f80d7017a)) (q (w 0x87403483a1048e 0x2c944cd42ff85fe 0x1c21884570b52 0x87417f82470032) (w 0x1a6034808301be 0x1ba4379859f0be9 0x1a405842ff8c62 0x120c09240698742))) (q (q (w 0x18b21d0c9d3067e 0x5244ec43b38292 0xe8422c43df8aae 0x87400c806908f6) (w 0xa4003824b0436 0x142c00b40198106 0x22a034c5570053 0x262437a408386ce)) (q (w 0x107c4ae408b8df2 0x101e263885e8743 0x107643488df01c5 0xa52183c2d1060d) (w 0x1d8c376429586ce 0x12764ba86f68877 0x95c29682d10b49 0x249c42f44a38a46)))))) (q (q (q (q (q (w 0x92c0fd44cf820e 0x30f20e4c0190392 0x2c400c81c9008e 0x11417582d28393) (w 0x324297821309fa 0x48c20e810704fa 0x86c10e8c3d0742 0x77c00c800b0006)) (q (w 0x54415481c91726 0x5416f40c9848e 0x7240ef82470192 0x107416683068193) (w 0x1852091c00b0006 0x11141c3863100be 0x41c267835710be 0xc2402383f10126))) (q (q (w 0xa2c0ec81db090a 0x2c25a81d505a6 0xcc429784fd1726 0x77c61f81230a62) (w 0x87410d80190392 0x17e2a389d3048e 0x18ba049c1cf1801 0x73e3a689610296)) (q (w 0x73e0e780711869 0x1b5216fcaf70645 0xb7c2ab80db0052 0x91c10e83670426) (w 0xc1e2af896a85bf 0x73c36f86d705be 0x41c214832f03ba 0xa2c08780470086)))) (q (q (q (w 0x13f40648b930006 0x14bc29f84130a62 0x77c61f805f0246 0x6410d82470392) (w 0x17e00c81c3043a 0x48e53c83b908f5 0x36c3f0836707bd 0x10ac07141cf817a)) (q (w 0xa2c0878107039e 0xc10d821d1746 0x3240e48b930032 0xd403340c980be) (w 0xfbc297853f0126 0x3242118791020e 0x64005821d00be 0x51c2974035848e))) (q (q (w 0x23c52b405f91e6 0x10bc071409382a2 0x10b40018581002a 0x86c1258019006a) (w 0xc02b83028033 0x19944528660806b 0x54334865d0bc2 0x25ac045405791c6)) (q (w 0x204c57288e300ae 0x9ac53687d908b2 0x87417d8255048a 0xa9c10883ca80af) (w 0x15e17d801500ae 0x22e02b826b0f7d 0x20f2064c0570f7d 0xcd423980610776))))) (q (q (q (q (w 0x2b4570887115fe 0x6343ab83f90072 0x16c4214894315e6 0x29bc2a384fb1826) (w 0x7440ea87c10a86 0x18bc13485f102a2 0xbec143828913fa 0x15e04580c900ae)) (q (w 0x156c02b40c992d6 0x1f644b540578192 0x2c404580570df6 0x10bc06c405785f6) (w 0x31fc2ad84368117 0x2afc134808b1562 0x150c2a3841310a6 0x23041bd8b628193))) (q (q (w 0x2e402c414781ee 0x51c274893d0a7e 0x115400580090622 0x1e8c105818d0962) (w 0x10bc3f288fa80b3 0x3dc2ad8059010a 0x82c0ea81f70962 0x1d645cb88c080b3)) (q (w 0x11542ad87e50aae 0x20742da414781ee 0x1d40a385ad10da 0x9140d381f700b2) (w 0x12c40ea825504d2 0x2afc105836f174a 0x187202cc0570192 0x32603088c5147a)))) (q (q (q (w 0x10bc378875d0b3d 0x3242ec83c10dc6 0x3dc38881f70c72 0x12c40ea87d90e2a) (w 0x82c02b869b174a 0x9a42fe87a302a2 0x10da02cc059157e 0x104c3d181510fb2)) (q (w 0x150c429808b1562 0x2afc13480590a8e 0x12741aa8ab680b3 0x16656180588193) (w 0x1bcc281853d0e7d 0x18ba0a3c6fb0d1e 0x6a415680610ebe 0x1bdc1558151028e))) (q (q (w 0x164347820b0fb2 0x1b9202ccac300ae 0x1cbc36b80c5085e 0x54400a85f11192) (w 0x1a3c13582a90c5e 0x51e02b80590162 0x12f42e787191695 0x17544678ac48393)) (q (w 0x7f40ec82111226 0x25ac2a7830707e2 0x15c02c80b1028e 0xc1c31a41cf84d6) (w 0x51c0e780590162 0x18bc3eb896a828f 0x18440a98a3c839f 0x1b5c03885f10d1e))))))))) (q (q (q (q (q (q (q (q (w 0x23140ba81ec82a7 0x5434786d702a6 0x161c39d41538162 0x12f43478153085e) (w 0x1f644b586f70162 0x1640588147039e 0x306c2e1405780ae 0x18403880650162)) (q (w 0x51e03f8a1a80b3 0x54e13683f30a61 0x18ba0e7c3eb0a61 0xe2c3ec41c98392) (w 0x9a610883f0848b 0xab62ea8bab0161 0x94216fc01b00ad 0x9ac47080198032))) (q (q (w 0x166415e888285f7 0xc1e4c78303801e 0x2a7200cc0190499 0x1aaa191cc31037a) (w 0xcc62fb810f12c6 0x25ac4fe8a750de9 0x37c06b86eb0662 0x152c4c783070c66)) (q (w 0x30c454e804d128a 0x27f40388258860f 0x1dc4386425985be 0x43c12c86ab0aa6) (w 0x21c40d081b9128a 0xc8c0588a9d060e 0x147a12cc6331862 0x6dc13b4307878a)))) (q (q (q (w 0x96629c8258836f 0xc8e342853b0d55 0x171a12cc2590fc9 0x5b4304862502aa) (w 0x10cc29c8b6a82db 0x1f942118bfa8663 0xcc42d386ab181e 0x27f414343318a72)) (q (w 0x1f940a88331066b 0x46e286811a8663 0x139a1abc05706cd 0x39c3e9437b89ee) (w 0xe2e0458ae6870f 0xc42122c24506cd 0x13241ad43118016 0xee61ab87f286b7))) (q (q (w 0x2bfa1e5c4bb150d 0x229c13e43df800a 0x10760af859e87f3 0x1672212c5590849) (w 0x13b408044298ac2 0x11162b184ca8203 0x1dda17fc07305fd 0x15643a040d981b2)) (q (w 0x133e1068ad88997 0x1376301881b02e1 0x275a274c5390d8d 0xa6405844ed860e) (w 0x14ce42286208533 0x278c3f283310329 0x185a0cac45b04b2 0x2fec3f243318a72))))) (q (q (q (q (w 0x30c40ca803d0116 0x5f44fe419584b2 0x156e03887788a77 0x17521f1cc5d07c5) (w 0x30aa2acc5d90ab2 0xb7c19c87b70962 0x10ac3d984410a8e 0x183a2b0c057188a)) (q (w 0x2614215818307b2 0xb7c02b856102a2 0x10ac44085cc87b3 0x44c0c485bb02a2) (w 0xf6403281830b7a 0x15c0c5856105be 0x15863d180b087b3 0xf6416f83391492))) (q (q (w 0x2b2a2b1c3d9136a 0xc344f7457187b2 0x1a340118b448afb 0x13fc2e045898b9a) (w 0xf643c9841b0556 0x1f94455459780ae 0x301a2cec2df0ae2 0x156462283e30886)) (q (w 0xf644da4245848a 0x14141e0871087c7 0x21bc1f185891352 0x10cc122859d0f66) (w 0x132402b842b0ae2 0x6e42be424585be 0x26a4102872b0b66 0x1d743d9886f07c6)))) (q (q (q (w 0xb7c26480570856 0x442102c2450b2e 0x6e448041118ac6 0x186419586068783) (w 0x13242b881110c3a 0x18c2088c20505be 0x2cfc3ee8359084a 0xb7c08886390c6a)) (q (w 0x446122848d0b2e 0x15c408885590431 0xf8c10282df0992 0x15c0f283d90ac2) (w 0x81650880188223 0x12442a7811104d6 0x2c40ec81fd1226 0x9ac2a78abf054e))) (q (q (w 0x291c05842198222 0x9ac16f8abf04d2 0xa9a10cc2190222 0xbec1358ac5004a) (w 0x11f452542458222 0xce40c5849e84d3 0xb7c05884c903fa 0x91408881a11356)) (q (w 0xfc4088826b157e 0x18b202bc0570222 0x18c2088c6310a1e 0x37c16e42459736) (w 0x2d94189878481bf 0x18bc31985ff0c46 0x319c21787c50c56 0x17c2135c42b00ae)))))) (q (q (q (q (q (w 0x2f7a16ec3c30f3a 0x12b451642df885e 0x10bc03b82df085e 0x544412831680ef) (w 0x10ac217829a85bf 0x271214dc21d05be 0x180c0da8c2907aa 0x27541dd41b582e2)) (q (w 0x151416984e505c2 0x256460e42fb8116 0x293c371432b87aa 0xf6619586830c72) (w 0x17dc2f68afd0bf1 0x1064236861c87c7 0xf8c1ec80b10656 0xbec166890705aa))) (q (q (w 0x10ac21787d9036a 0x88410e80e100ee 0x87416f89bf135a 0xae428d41b58536) (w 0x10ac0da82c9057a 0x88410e80e1137e 0xa6e29183ba836b 0xaf415c808d0b2a)) (q (w 0xa6e14d84e685bf 0xa6c1d884e50a5d 0x288426282710537 0x87407082df08ea) (w 0xed41bd40e18442 0x2db2070c1b501c2 0x30fc28b892b006e 0xaf41db876f098a)))) (q (q (q (w 0x26fc46c83e706f6 0xde21580e1002a 0x2c2a381d914cd 0x6d621580150116) (w 0x3840da8ba90edd 0x6d43c44037806e 0x386110842b006e 0x30fc40382dd0291)) (q (w 0x17c406182210f12 0x18bc10e867701c2 0xe1a01bc42b006e 0x29343088175118a) (w 0x18bc2f880c30702 0xa6a070c6d70cee 0x90c11d879904aa 0x30c2ad8215085e))) (q (q (w 0x11ec0d08475043a 0x18140878a36836b 0x19cc02c89850296 0x22c217815f036a) (w 0x5d439c4059843a 0x5120dac05b03a6 0x6d60da81430e6a 0x6d41e189850bb5)) (q (w 0x22c02c85ed00e2 0x9c11089bf0172 0x2c4174847b01c2 0x87401b8a03002a) (w 0x1ed201bc42f0856 0x116c3ea855712ca 0x10ac10e8037038e 0x22c5fd80770116))))) (q (q (q (q (w 0x18ac08f868a806f 0x3865a7841080b3 0x15c3d38519049d 0x1bd408f80e0836b) (w 0x208a070c62f0d1e 0x4e42a341c78856 0x3840e38799108e 0x11f41b8842f032a)) (q (w 0xedc1da8475036a 0x13bc3e689d30856 0x38601b80770116 0x4e652e8a490ebd) (w 0xdc0458ab50a89 0x2ea417d41c781c2 0x151c25a8ae50496 0x3844df808b09ee))) (q (q (w 0x2712110c1c709ce 0x8ee345869707f6 0x22c27b895d05f5 0x29c5e084e7137e) (w 0xdc0e38221143a 0x144439d403781c2 0x38637986770d1e 0x4aa0e3c1c11029)) (q (w 0xedc2774221808e 0x2b84110424b8496 0x1400480848443 0x2e40508b908537) (w 0xb7e4fe828a8173 0x9ea174c01502e9 0x2fc4382849b0406 0xee42ab8c27112e)))) (q (q (q (w 0x9ee02b83570fca 0x18bc3198a730331 0xd540cc42fb8c56 0x1a3c34a868b0d2e) (w 0x5440a08c668657 0x9ee13d80b086af 0x9ac0c7808f1491 0x239405c83bf0286)) (q (w 0x7dc00a80b10362 0x15c01b89bf0856 0x151c0ec81db03aa 0xbea047c42f0116) (w 0xd5c21780770ebe 0xcac215808b00ae 0x151c0ed80610442 0x10bc215808b00ee))) (q (q (w 0x23c00a8ba08173 0x15c21580b903ee 0x25942a381d903aa 0x1fec13d408f8116) (w 0x151c0ec808f0496 0x1dc045842b12ca 0x24a2047c42f006e 0x1f6403b87e5006e)) (q (w 0x23c215864d09ee 0x2e643a86b0811f 0x1420d8c5330c71 0x151a110c42f0962) (w 0x23c0458221095e 0x8860458964811f 0x18e42ee89cf0c69 0x92e31786310c42))))))) (q (q (q (q (q (q (w 0x95433b884b0be1 0x9ee4f1855684d7 0x22a413d884b1855 0xa9c3b4836709b6) (w 0x85410e827513a6 0x9ee00a8a0d17f6 0x8742a381d91029 0x88413d8bfb037a)) (q (w 0x22c2158037011e 0xcb418e403780ee 0x10e0ed8043094a 0xdc04584e30a89) (w 0x71a047c08b17f6 0x7b4347422188a6 0x1e8c174427b8dae 0xeea174c151118a))) (q (q (w 0x9d407f82e101e6 0x13ec22a82a705a6 0x12c425a81d909c2 0x1e4c2a3854512ca) (w 0xdc15f808b00ae 0x50c0a6822c81e7 0xd5c1b6830b01de 0x3542cc898100ea)) (q (w 0x6ac1dd8061017a 0xb4c0fb846f08e6 0xdbc27084fb07ca 0x151425a81d503b6) (w 0x3cc15f842f0a8e 0xdc22a842b002a 0x3be0458a0d0116 0x540778a0d0441)))) (q (q (q (w 0x3be01b808b0856 0x22c07fc9d308a9 0x1a2c3cc873a8287 0x1ed45f286388443) (w 0x1a0a116c8290c4a 0x11a2170c69b182e 0x1f9442f82e107aa 0x17f4283838c85c3)) (q (w 0x1f9417085e70bc6 0xb3c110814308a6 0x2594116842f06ce 0x23c07980ef006e) (w 0x1474215808b00ee 0x1dc045842b12ca 0x3be0798367011e 0x2c40a1cba50a8d))) (q (q (w 0x1cec28186f304f6 0xb3c1b3868f0df6 0x50c5c6422192ca 0x10ac04582cf08aa) (w 0x1b7451c80b0845b 0x274c22a822d0286 0x8ec217808b0896 0x1dc1108965059e)) (q (w 0x8b6217842b0116 0x29cc31a839b0161 0x189431c849b0286 0x8844b282cf045a) (w 0x10bc215808b00ee 0xd9c2588c588287 0x50c04580770a8e 0x1e9c271854080ef))))) (q (q (q (q (w 0x10ac00a808b174a 0x3bc03b80ff01b6 0xdc045808f01e6 0x1de5bf862e806f) (w 0x7ea045c037020d 0x286c0e6808f8ade 0x287c59b81a901a6 0x1284194805081df)) (q (w 0x12e435440f38892 0x34431840ff8d5a 0x14dc35741438cf6 0x15c01e42218d0a) (w 0x24543f240cd819a 0x99431c422d820e 0xa44564423b8bba 0x2a8c2ab427b8bfe))) (q (q (w 0xbee1068a6285c3 0xc7603c802f12a9 0x1e42194c4850fa1 0xfbc194432b8c52) (w 0xcb608887b30656 0x2c21b6cb651111 0x25c43114387874a 0x66459f438d86ee)) (q (w 0xe6e2168a2c8333 0x76c1858913090d 0x834223809905de 0x10ac0118c610d5e) (w 0x1e441b483790066 0x1e8c1b3827d0d3e 0x107c20d842302ae 0x121a1d8c42d0736)))) (q (q (q (w 0x76c18585430a4a 0x111c04e809905de 0x1e441b480330856 0x2e3c106841b0846) (w 0x26620f84230c16 0xec404c87a304f9 0x217a04cc42d0846 0x44417d88290f46)) (q (w 0x2661cd80990856 0x108c04c87a302d9 0x17445cd85ca8133 0xbee5cd861485df) (w 0x91617d81550489 0x91430681550c55 0x18d2122ca4905de 0xbbe1ac861902aa))) (q (q (w 0x17542ec847f08bd 0x6c17785c30ba2 0x8c122816d00ae 0x2c4154826f0856) (w 0x108c0b3842d02da 0x46c2ab40998132 0x46e1b38bdf0f1a 0x59e34b84b70d29)) (q (w 0x2882122c42b0d71 0x2a2c1b382190f46 0x1b1c25b83d7048a 0xb4c00382b90d9e) (w 0x107c20d84851776 0x7644898459141a 0x41c497801a848b 0x7644898a0d0826)))))) (q (q (q (q (q (w 0xa2c34a42b986ee 0x185c206810f022a 0x108c0e883770572 0x104c0ec8913020e) (w 0x255c34c42b9941a 0x103c1b38219022a 0x104c0e883130aae 0x108c30d8029020e)) (q (w 0x1c3c1cd801b141a 0x91415c81d91226 0xae621586ee8433 0x113429287450031) (w 0x1bac230803d0a86 0x11f448980cd0dd2 0xe6c10c82b90856 0x8660ec8913048a))) (q (q (w 0xaec3c884851625 0x244c0e88219094a 0x1c3a10cca0d03b2 0x9161868313094a) (w 0xae60e8805712ad 0xbbe0ec891310be 0x914177891b0d31 0x10b438986e10976)) (q (w 0x108c20981d10c36 0x244c0148a0d020e 0x2184302424583b2 0x104c29584f113ba) (w 0xbbe10c8a0d0846 0x176c1fc844f0bfd 0xbbc0a98a0d0846 0x28341228aed0432)))) (q (q (q (w 0x44c145862282a7 0x7441bb840d021e 0x244c50681070826 0xddc4bb42ef83b2) (w 0x7441778607050e 0x14ac27881070846 0x244c0148a0d0432 0x54e122815303b2)) (q (w 0x1a8c1b380230541 0x14c412a803d00ae 0x10ac10c81fd02a6 0x8660c4879282a7) (w 0x25c444e82f106e5 0xbbe63e84a4848b 0x18404881d7012d 0xbee220843f012f))) (q (q (w 0xc3431b81b905dd 0xddc5bb827f042a 0xa4413d840f06e2 0x18944148971022a) (w 0x45620985ff0c46 0xc3c178894f029d 0x1e446178b65062a 0x182c30686070242)) (q (w 0x104c21686130c02 0x48621580cd0846 0x1a1406782450f21 0x1a7c35386410d42) (w 0x4840898157029e 0x33417d81150f8a 0x108c209842b085a 0x254429f8050848b))))) (q (q (q (q (w 0x143c028c4670896 0x3643548b7508fa 0x108c21689030736 0x110421f841f0836) (w 0x1e4421586a3087a 0x41c405427b8d3e 0x44c2c686ab04f6 0x10b430486a30d42)) (q (w 0x9ee21184130856 0x108c30684bb0c31 0xcf4370427f885a 0x1034207898506ee) (w 0x155c13f811302ae 0x104c21681070052 0x1fdc23b860484ff 0x13042ab851312fe))) (q (q (w 0x183430b83310f22 0x108c215842d0c16 0x25c4c242ef86ce 0xb5c028409782ae) (w 0x3644bf861508fa 0xbbc3c889030736 0x9fc04b860b0c1a 0x106c211842b085a)) (q (w 0x10f4220843f083e 0xbbe122827b06ce 0x9ec17780970c1d 0x110421f84230856) (w 0x11f40284097848a 0x3644d886310222 0x107c20d84231206 0x18a421e8441087e)))) (q (q (q (w 0x1fbc195842b0c5a 0xcb42ab4051885a 0x10b43f7805108b6 0x155a028c3670856) (w 0x41c01480d98f6e 0x25c316805104f7 0xd9c215842d048a 0x27454e827280a3)) (q (w 0x250a04bc15303a2 0x81c1434245931e 0x224c5c042ef8516 0x12e02583ae85f7) (w 0x3435a88a10b71 0x170a185c0070016 0x144c4d485d108ee 0x26e2187c5cd0a1e))) (q (q (w 0x175c1878557012e 0x17342ea84bb18c2 0x106c215898500ca 0x1e441b3843d0882) (w 0x10b4211816d09d6 0x31ba18ac01b00a2 0x25c090432d80ca 0x10f4220841b04fe)) (q (w 0x1824215860f06ce 0x183402885bd00ca 0x19618a8423085a 0x91412380fb04e5) (w 0x2f3c0e88494812f 0x18b408a809d012e 0x108c215842d00ca 0x19621e84410836)))))))) (q (q (q (q (q (w 0x41449587ff0511 0x85412387c6812f 0x95404b80bd048a 0x18b408a809d1546) (w 0x110420d842b085a 0x219a04bc423087a 0x11040858121817a 0x108c028816d087a)) (q (w 0x1e041394315812e 0x214a08dc7e50236 0x46c13687a7157a 0x7543bd81c10036) (w 0x28c078842d03ee 0x28e20d84230176 0x108c0b6842d0271 0x2ec05180b08177))) (q (q (w 0x28c09081048147 0x110420d831505f6 0x108c028816d087a 0x31ba051c09700ca) (w 0x2c4524842302da 0x215c15040bb885a 0x2c412a816d06ce 0x7da05dc4230176)) (q (w 0x10f404e80bb037a 0x28c211841b0882 0x1960288065012e 0x25e04e82470519) (w 0x106c220843d0139 0x534170409d8846 0x7d446b8bdf0fca 0x12404b809d0492)))) (q (q (q (w 0x840728085008e 0xa6c0258bcf017a 0x5b40328061010e 0x108c215842d00a2) (w 0xd9c21e84410836 0x155c3f5839a8043 0x103452483a70162 0x104c21687c510ce)) (q (w 0x2d9429e842b019a 0x2d9430340478846 0x1f4413940498226 0x2f043c8830900a3) (w 0x221c34c4065887a 0xddc13f86ae810f 0x25e1b3841312e2 0x21c04b836d0c35))) (q (q (w 0x4540248065020e 0x3342118413085a 0x1e42032c0210856 0x182c3c840878d3e) (w 0x27641f80978846 0x272051c6890f21 0x21c04b80a302ae 0x11a04ec3670656)) (q (w 0x3340b6811506ce 0x11e21684230856 0x1a2c078c8a10b89 0x5b408a8049008e) (w 0x274184803305fa 0x108c216825500ca 0x11e21580cd0042 0x28c089803301e1))))) (q (q (q (q (w 0x10b4303868b0c46 0x155a032c0210846 0xc3c3af8b9d067a 0xd9c209842b1142) (w 0xcc2118b650a7a 0x10b408a801b0042 0x19421580cd0846 0x1eec63085ae813b)) (q (w 0x1ad45dd848b0976 0x1e44003800b001a 0x10f420f841b085a 0x1e4404688fa8147) (w 0x10f4298853d0856 0xe6c046879081e3 0xd9c04e80a301e2 0x194023842b019a))) (q (q (w 0x21c0ab8096808f 0x108c0b680330656 0xf44139823480cb 0x281405840878606) (w 0x31844a084c90d8e 0x24ac04380290b5e 0x1ae435a81250512 0x1e4415f800b001a)) (q (w 0x108c215842d005e 0xd9c21e84410836 0x21e0108065008e 0x25c089842d0615) (w 0x19404387910656 0x1ffc4a640878042 0x754081853114de 0x263c5a384950176)))) (q (q (q (w 0xc2421e8441083e 0xb24018800f0066 0x840328047010e 0x41c5368066812f) (w 0x40c29880e5153a 0x70c09a8309087a 0x110416480310012 0x21c211842b083e)) (q (w 0x2760108065008e 0xcc16487b90175 0x19402380870062 0x1444ab40a38042) (w 0x70c04e80a300a3 0x194023843d012e 0x25e01080870612 0x9b454e8b2103e5))) (q (q (w 0x10ac04e81c300a2 0xc240328047087a 0x1462168021010e 0x2765a3872d0161) (w 0x194023836704aa 0x1442d180330b7e 0x840438031012e 0x20440d8809c8147)) (q (w 0x168c05183670a62 0x10f404b85bf00a2 0xcc1848065008e 0xc601080870062) (w 0x171c350832d0c49 0x19404380330062 0x86211842d0042 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1582191371073917348503010435743750),(10,15033811097),(11,16241320050),(12,1121499123901980838),(13,1843278),(14,73148314112420116103094322),(15,8928800659505855479855),(16,123709890756761),(17,14362001441),(18,16712097969),(20,16241320023),(21,824229107063062575),(26,6493974573458757107851),(27,1990871),(30,14362787926),(32,117657945956491),(33,1058459173539504269),(34,129206442221744),(36,102265050619931),(37,121509860958351),(38,133603213631627),(39,129206442221745),(41,1067464172697141387),(43,1581239),(44,113262180548635),(46,1121499123767713962),(47,1121529362283692178),(51,70730462477690059334541434),(52,1089941486756020311),(54,102260353384506),(57,1035951069798907937),(59,1008919572671488015),(65,133053792829550),(68,126456051982451),(69,1761403),(70,15571148995),(71,7637825841062141542546),(73,67706930240855147390500897),(76,8486515705329325572129),(79,134700644655253),(84,102816619552880),(88,1425454),(92,1117015865776078881),(100,67707742032707874103959633),(102,14362820694),(108,927811900170747934),(111,968380584794710154),(112,69521499606955794264604768),(116,1089941486756053102),(119,4766938247725361725835215040094342),(121,584378731273543599210492444832),(122,3579060199205053390874),(123,15705358447),(124,38690090871215908446724152),(125,136901748506801),(126,316945899096179481974566813727),(127,126456723005504),(128,8966135554849025515698),(129,547231159739103878495264227476),(131,1982587),(134,11677851727),(136,126458199466014),(138,66800752457060023743995934),(139,1012654900665982928595003195398),(145,8523413688830437548166),(147,12483526811),(148,4464503914743112024095),(151,1679517),(152,73450139590326567721721994),(157,117661569507414),(159,12483256440),(161,1035927976699158551),(163,62569069307998209798430854),(169,136904298922161),(179,128655343607866),(181,702645112270495777),(182,105563586428961),(183,123155772473377),(184,128653062004760),(185,9150548936441499336734),(186,123155504037921),(188,36723858606824665919647665611294736520),(195,71031291772864227788972058),(202,15704932475),(203,11289920815357093109778),(204,73450766432790720953958414),(207,1819509228529057826),(209,121510397894811),(210,32437673574414),(215,70730646913560511880224782),(218,9150625515231444877462),(219,1117006519927775406),(227,1058472368484516015),(228,67706266013937359898664998),(231,9187523507529656582328),(240,1008859097048809494),(242,15101075613),(243,1040445325121503367),(244,136355683680375),(245,508960089508675613),(246,8264573734020775796768),(248,517962341498150943),(255,122105197422654854925770786),(256,133606502326451),(258,616550663635412399146966310926),(259,98416760938639),(260,73148646090758643333464090),(268,123709823656089),(272,1089976675423182912),(278,16711630971),(280,576514083919601696),(281,73148646090720160426213402),(283,129758144315567),(284,67706930290402990635401249),(285,1116976274834137118),(286,1053944574902657067),(290,102816283852951),(293,9150621011631750184990),(297,614076293680823769181249085471),(299,8265118743802991411374),(300,15704973435),(307,8523328107792261324935),(308,8596759261228663439377),(309,554653057134306994605403815967),(317,1089984368111968286),(318,105563586494497),(321,576527830432489579),(329,1022419931696873606),(330,8929260077250348269678),(332,783688461932003360),(333,113259563843727),(335,8929156439474142699543),(338,106115221422225),(342,6420115517572064206874),(343,80273610948675),(348,133053860503729),(355,14794739153262386675778),(359,123158188458017),(364,544999333096251417),(365,12027736550504451858438),(366,1008892088638775327),(367,106115422748826),(369,102262097829915),(372,123158255607841),(373,333516933476033169834065012029532666806382),(374,1035941177416278150),(375,102815746982031),(377,1117025762320244814),(383,569520125813064426755093020774),(385,8965959893568273334406),(387,4464643554371925893176),(392,96768768565387),(395,105563317608481),(396,12953264273),(398,53199193144131744341041287),(399,579418810166048820720061988999),(400,136903963246786),(401,1053947878404218944),(402,4021867640762111950914),(403,7564079388915934544008),(404,1121529913381945545),(405,123709890822174),(410,106115422896288),(411,837769589873172507),(413,133056813293750),(415,15772115098),(419,4464643538427195088921),(427,8265132242503352811553),(429,355825057190502431),(430,68010194857576208979402897),(431,133056679076022),(433,1040432131116228750),(434,129204831051806),(435,1572993),(436,1013426478418247825),(437,96768768532615),(439,15906234534),(442,284756435575684562473986506758),(444,1013429226861772953),(445,136905506963666),(446,129204361502862),(447,8634112177563386011744),(448,30238650376217),(449,117661972979858),(450,8928926755895965376526),(451,783693413291532353),(453,134156727894237),(454,6862706759960474402845),(455,133054799429728),(458,11745411214),(459,133055068422323),(462,783685715971817531),(464,1843405),(466,549504033309073455),(471,121509860958346),(473,963817601404977174),(476,1008911881928704047),(479,12483518599),(480,129207783481387),(481,85772108308513),(484,83569393803297),(485,508950193299922958),(486,1053959972763656298),(488,1121529913046384852),(493,47830836420633),(494,864776897878794299),(495,8486344547653704138899),(496,9187573035580014395545),(500,963883582908465305),(501,1121520016837673154),(507,1008912429940416657),(511,136355683942519),(515,864758206584119343),(516,63228093284426),(517,53328394559510),(526,38689980154718820208205849),(528,106114617442449),(531,133049564938337),(532,69822624243666292723646496),(541,963833549692796950),(546,302093037066712476841127903264),(547,62870636662092568835793031),(551,391845605321990169),(552,508960090112655377),(554,15705358563),(555,16242229475),(556,16242262243),(557,15704481822),(558,1053968765232824438),(560,133056343752823),(565,517967839056322615),(566,8965991420966634496134),(576,73148498165486801895964719),(577,121509458231453),(580,1058470171138973835),(585,8375371309099063795754),(586,12550750355),(588,8264573738418553749530),(590,1008923974476628057),(593,41376947724905887105011521386450370712),(597,8670811988390866698375),(598,133606435250351),(601,129206375235754),(610,106665581437103),(613,67078330392679),(614,932347938948300935),(615,6457081085311338004614),(617,123314123386405014953541657),(619,1819521877275213875),(621,1116998272919207993),(622,614088987254382798944443490360),(628,15705071739),(630,5030488227547505903712639239061530),(633,968374537145409671),(634,7600900817820115320910),(636,576527830432489519),(655,4464643554371925901368),(660,15638143161),(662,75264635291046463315312792),(669,106114348982425),(676,7896048723000072126550),(686,4501537041969656291378),(690,14351864145614343323654),(691,614061785242665164097852801055),(692,1747451634491129890),(693,122406174417886809864421391),(694,15089733908562725388294),(699,3318037),(700,927784408554283055),(701,1044962122311057582),(703,3187015),(704,102816082608267),(705,833228057832972320),(706,3186995),(707,1117015867252465760),(709,6826079012781124231200),(711,96768432914478),(712,1058448728514674830),(713,436896998114123801),(714,16376553667),(716,124804368777350),(717,576525631073411131),(720,797203662082244711),(722,1121517267186155714),(723,128657893843040),(725,828762948495417479),(728,123160135016604),(736,1999025),(740,4132449016665912803368),(805,7084234306634415071249),(806,1099011914909302966),(807,6863008480241096318998),(808,1040455772629557383),(870,475412500584551752264598421518),(896,58639802162356030840946826),(909,105562780344367),(910,508960089509019718),(915,15436464239),(916,11677851751),(919,32437740757014),(920,9150422796067836272662),(925,70376663924795),(926,79171347423262),(929,1090000867430719627),(931,453139857111976738960368787554),(932,3712052378170168827653900531400730),(933,954878033860771985),(935,85769423954013),(936,391845606865502239),(937,1040428282691068039),(938,38690090871222505516490808),(939,10470252679),(941,133605897912431),(942,136354878636151),(943,32437740757006),(944,1040455772025577647),(945,63227824889878),(946,136351656632407),(947,136353804632183),(949,436896996301987869),(950,105563586043937),(953,109962371203209),(957,1999019),(958,1044962122311065775),(959,1121523864993988761),(963,864771402066083904),(964,1008886590141939808),(965,837749804301860987),(966,8633895960798390829087),(968,123709890822338),(969,14765531296),(970,1040432131049119914),(971,8929093429220057784473),(973,963870386218524806),(975,117659958960158),(976,117659959230487),(977,12953444512),(979,1040432131183337622),(980,9150593984536427307062),(981,8486186877131357364311),(982,1121496924475826326),(983,14315123807345938333762),(984,1117010367815278650),(985,136353804115998),(987,13825335326),(988,7158178975446732234886),(989,136905506881720),(990,12550815921),(994,837755294745616398),(996,121506437742674),(997,1089988770453708864),(999,1094504467595583658),(1000,136905507012824),(1002,15033442334),(1004,16644833409),(1009,85214298890254),(1010,15704998011),(1011,15436636271),(1012,15704383518),(1013,1044962120432017583),(1014,1040432130981970062),(1015,133604488110110),(1016,8670811983992216232071),(1020,15503745190),(1021,130303940485286),(1025,927821796849270862),(1027,1008892084880662555),(1028,85214231707662),(1030,990879889489084561),(1033,15704899695),(1034,1035927981665935530),(1035,1044962121035997319),(1036,1053965469784858720),(1037,4722911482202070384665),(1042,1116998822675087512),(1043,55616491349509745386061958),(1044,12483256350),(1045,544983387358937113),(1048,69823804902845401987997718),(1049,133056679428283),(1050,1116998270905163831),(1051,7158165463548002771082),(1052,842264395085242383),(1056,102264782938136),(1057,1802357),(1061,4353683833214512390169),(1062,129206173704362),(1064,1933429),(1065,136355885498604),(1068,83568722632727),(1070,601696894284350887331099623488),(1071,105561304514670),(1072,522480784532529207),(1073,833230805940977686),(1074,53328394559502),(1075,837755294745616406),(1076,1121515618656944322),(1077,8486326530506415587462),(1078,684627416971264024),(1079,136353804116080),(1080,1094477526070509718),(1083,133605831188693),(1084,995357646566055968),(1086,6715398548333900587023),(1087,1121523315976560841),(1088,391830761847865369),(1089,1094498968359362743),(1090,70376865292398),(1093,436896997308817433),(1095,873801142584434822),(1098,517967289300508701),(1100,102266796204086),(1101,8634112159971669884975),(1103,8523269556600267137170),(1104,355801964828901393),(1110,576527830633791591),(1112,15772434602),(1114,1008906376451637281),(1116,78617229123606),(1117,69822218379299207961108502),(1121,391843406298734618),(1122,12953297041),(1125,102816283967515),(1126,581890458266250522592830488608),(1129,1040432681274515591),(1130,1116998822675218584),(1131,15772238001),(1132,1121523315976626377),(1133,3570063135776119052114335925764128),(1134,78617229123610),(1135,1121515617918664857),(1137,136355684073591),(1141,1035929081647349934),(1142,4353868498392762802201),(1150,8965991420967171367046),(1151,116010826260627),(1154,1040455772629491847),(1157,126451824091248),(1158,102816082534539),(1161,16712098028),(1162,16712098027),(1166,1008911882129981473),(1167,1999083),(1170,12550807706),(1171,1089997567486255182),(1174,576527829895405623),(1182,133605831123122),(1183,12483256432),(1184,70376663900239),(1186,133603213631642),(1187,1058408041349242912),(1188,576527830633791575),(1192,1099011914909532372),(1193,544983389170819097),(1195,133053457809578),(1197,117655731068958),(1199,9150449852305653301398),(1201,391848903789723673),(1202,16712098012),(1203,117655193960495),(1206,1058459725509836934),(1209,70376663965806),(1211,6604483882421530288210),(1212,508942495779250208),(1214,8634085150470546735193),(1216,7158129430352400441490),(1221,7896044216647773003834),(1223,12550594707),(1224,58829241442374),(1227,9150422813659485626426),(1230,698105774689484831),(1233,128655075172406),(1235,1933405),(1238,15772434619),(1239,1925213),(1241,121510599155912),(1242,12953321617),(1245,1040455773166428295),(1246,1094504467595583690),(1249,8264979067331275907094),(1250,508960090113040416),(1251,571983612963129092403693584416),(1254,4353949563736952135705),(1256,6604483882421463040082),(1257,1925340),(1260,133055269232670),(1261,517962341497954329),(1264,35667554695511681882382361),(1265,128655075270710),(1266,1062978718233125003),(1269,1116992773347090489),(1270,126456320352314),(1272,508942495779258400),(1273,265729422391451670),(1275,117655663566870),(1277,69520134529876093897367686),(1278,12953411744),(1279,126456051916854),(1281,1040455773166362759),(1283,549504033108009025),(1285,990879889489027212),(1288,752161614132011022),(1289,7158178974346951868550),(1295,1040432681274695830),(1297,8634085135073625366571),(1299,1008859097451601967),(1300,8265105217604838694970),(1301,15772434634),(1302,15436726383),(1303,1040455773166624934),(1311,1040432681274704047),(1312,1053968771004096598),(1313,8486511180284925698087),(1316,113259361722383),(1318,355810211233259542),(1319,2914833287466285522969),(1321,396364601467789343),(1323,123158188392481),(1327,128658296397854),(1331,106665178693807),(1333,133055739748507),(1334,16644980971),(1335,16644980972),(1336,41210611658979982150685779228593750047),(1337,113256207884318),(1341,1094503917571063974),(1343,15772434607),(1344,12550791322),(1345,113259362132049),(1346,126456320450662),(1348,1008908581582118970),(1350,58034195302167282289475616),(1353,1040445325188653191),(1354,1040455770549117063),(1357,129756399468738),(1358,133603213631658),(1359,136905574105272),(1363,9150593984536695742522),(1364,1053965470590263392),(1368,1117015867252736089),(1372,8634085116382599127127),(1376,96768768655499),(1378,1089973376754573478),(1379,129208119345182),(1383,7896048732895475589254),(1384,968376736571383955),(1386,9150548930944343949422),(1387,576527830432440367),(1389,7084252339176946802713),(1391,1035927977369919527),(1392,133605830647955),(1394,136354945843366),(1396,1035908187906162799),(1397,549502382296875034),(1399,8265105178570498179094),(1401,85772310077578),(1402,129204428857510),(1404,8265136729060617158800),(1408,105565599522880),(1410,128655746359360),(1411,1117019716348993711),(1413,133053457809583),(1414,56523849801488973494083598),(1415,1012654900665982928595003260938),(1419,391843957598208031),(1420,1094477526137757831),(1423,7158178974345274146950),(1427,8966135550998922846354),(1432,8634112124787297796143),(1434,7084207325725359611937),(1435,1040432681274720431),(1436,16308363294),(1437,1008919579114192929),(1438,4722911471757045719072),(1440,62679277158430),(1443,12550791315),(1445,4058499894839288782865),(1446,136905507012792),(1448,1035933474257379361),(1449,481935742965604383),(1451,864793391291703329),(1454,517946396499173398),(1455,8633913996085943459883),(1456,1053968769527701568),(1458,10469466139),(1460,963872585039691799),(1461,1053965470992777249),(1465,13087752347),(1468,113811735830663),(1469,133606434889911),(1473,576527830432407599),(1474,211686776753012753),(1481,13825335343),(1484,1099011913835569335),(1485,463918595744325646),(1487,7896026202244900970522),(1488,9150449852304847995030),(1490,130307631538351),(1491,1049465170840576134),(1493,211686776753045521),(1495,78619041071135),(1497,837770698042949747),(1500,74960116115567355575533600),(1501,116561924391024),(1502,932341891634380939),(1504,133603750527158),(1505,113811198886023),(1509,1094498968627724434),(1512,549505682912452718),(1514,106114617417881),(1519,15705161839),(1520,8523413689380864647334),(1522,549505682912428097),(1526,6494042137343000051743),(1529,7449468958),(1530,475421870977296535680889659425),(1531,932341341542989959),(1533,14765482162),(1535,9150638973249540505710),(1541,1053955571093291126),(1546,69823804902845401920643094),(1547,265742616732360729),(1549,102816082436238),(1553,6604465833934066016281),(1557,1053912689468620830),(1559,50583038287903),(1560,16242262139),(1564,16376094898),(1567,12550643851),(1569,15772115100),(1575,67705158993101461030961183),(1584,70376462598231),(1585,136351992701082),(1587,123158188490785),(1590,134702188167317),(1592,134155922235567),(1595,569517707998579937309006938246),(1599,1008912431148367905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2083891 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcd2018c8a10035 0x1d7c58b85c5042a 0x26d405885c31492 0xf415482550f46) (w 0x10ac216803100ae 0x122018c4410042 0xc4023c10f05be 0xc601084410846)) (q (w 0x1f3c3c680d1029d 0x29240ec854310a6 0x26413782ab13fa 0x26d41f480b10036) (w 0x10b401880470f46 0x15c01e84410846 0x214a018c42b0042 0x2e6c2a186310332))) (q (q (w 0xaac524835903b2 0x4342df863504de 0x1e8c4da83e90162 0x15c01e80310c56) (w 0x1104215842d0042 0xaac0a988248043 0x8421e844100ae 0xc413e88668063)) (q (w 0x185a023c4230042 0x44c3068941067e 0x1460148149021e 0xffc0a9804500cd) (w 0x14401e813b0aae 0x10f4215842d008e 0x84018827d06ce 0xdd2022c1070846)))) (q (q (q (w 0x1e4408980c105e2 0x191436a86ef0bde 0x10b435c860f0dce 0x108c01084130856) (w 0x12ec2fc4047808a 0x1962f6855700a3 0x1140238029018a 0xc41b38021085a)) (q (w 0x9ec3164045820e 0xd9c215842d008a 0x10c0ee40458062 0x12c419f81c5009e) (w 0x4546158043885a 0x18b421183670a0a 0x10b43f780310856 0x11545bd8114808f))) (q (q (w 0x1eec1e8848504e2 0xcac02386390fa2 0x10f420d842d0c5a 0x11421180210062) (w 0x130456a40478856 0x13a4363888307a2 0xd9c15f82bd0d6a 0xd9c26e8c0a809f)) (q (w 0xf44278821d0ece 0x11402189510202 0x10ac20d80210062 0x308c0b84087885a) (w 0x1d9c605819513c6 0x318c0268130812f 0xd9c13b8097009b 0x10f404384550652))))) (q (q (q (q (w 0x11c021804f0f22 0x10b420d80210062 0x136a027c42b008a 0x13612a87bb009a) (w 0x13c01e825900cd 0x8421e8043009a 0x10e022842b0062 0x14143d88b530e21)) (q (w 0x12143c8404d819a 0x13dc1e8859508aa 0x2f7c42f804d0fa2 0x104c21687e50036) (w 0x114018843d0836 0x13602380430856 0x1040e083af0949 0x9dc271824f11d6))) (q (q (w 0x114c25889130a86 0x13425880f3173e 0x10f4220843f085a 0x114010803104fa) (w 0x11c02180490856 0x220406640218846 0x9f402480318856 0x10e02885ec8083)) (q (w 0x1414022c9650bf9 0x2104066804310be 0xa4028885e8087 0x1042f688410086) (w 0x10ac0668021085a 0x151c2588c0a8083 0xd9c010842d0087 0x10ac0668029020e)))) (q (q (q (w 0x13625680b0808f 0x13e03080710b1d 0xd72028c1570d3d 0x144305406786d2) (w 0x94a028c16d00ce 0x14425787e517be 0x10ac066842d0f8a 0x13ec4b285470082)) (q (w 0x10602380210a8a 0x11e0ea81d9009d 0x8400d85470082 0x1464b287b28083) (w 0x21e020842d0f6d 0x217a028c05113b1 0x8402080511052 0x8ca020c0870856))) (q (q (w 0x10ac0668829085a 0xa041e08410810f 0x85c21580cd06ee 0x25c225846a812f) (w 0x10ac0668829010e 0x15c31086230c6e 0x21e020862316ca 0x86404bc1d911a9)) (q (w 0x151427b85470133 0x10402b8021010e 0x151c02b8098810f 0x10427b80998042) (w 0x181a04ec0210a8a 0x33404385e507b6 0x8410c40a38856 0x210c43040bb8082)))))) (q (q (q (q (q (w 0x28e05d80a281e3 0x3c42fd89f30c35 0x33404e80870042 0x10ac02080570f42) (w 0x181204ec0a30176 0x28c04e85e313e6 0x15c04380bb0f42 0x822020c42b0082)) (q (w 0x5240a8879313a6 0x84216811f12c6 0x133a043c42b019a 0x16ec058880d077e) (w 0x5440b0806100e2 0x179c08f872f029e 0x21c2f685e300ae 0x21e0208021085a))) (q (q (w 0x31402b836700c9 0x41c21680870f42 0x19621580cd0052 0x188402b836701b1) (w 0x10b4083802900ca 0x217a032c42b019a 0x18843f7808780ae 0x10ac216882900a2)) (q (w 0x2092028c02100ca 0x11c2a3409d80ae 0x151427b809d0d42 0x258c440814f02a2) (w 0x33421680c5023e 0x14401080650856 0x60c4b2809c808f 0x11c42040518042)))) (q (q (q (w 0x141402380448147 0x8421580cd0aae 0x104032805106ce 0x274c5ef40458146) (w 0x116010842d008a 0x10b44e987e51815 0x33402285130042 0x10402883670856)) (q (w 0x1465ae85fa808f 0x12ec389851313c1 0x1640ae803080cb 0x20c02880650d42) (w 0x144c42c8047106a 0x10b4022842b019a 0x144c21680830f6e 0x11c21580cd008a))) (q (q (w 0xc40c188248063 0xc6022822f0082 0x2eea028c22f04e1 0x144c257801b0b36) (w 0xd9c21580cd008a 0xc427e804103ca 0x20a032c0210a8e 0x1945ef80a38a26)) (q (w 0x11421580cd085a 0x19602081e5008e 0x73c2428a2d0145 0x14403282c9059a) (w 0x11421580cd085a 0xc402081e5008e 0x155a018c0210a8a 0xa2022c367045a))))) (q (q (q (q (w 0x334010804512ca 0x12ec34b40458856 0xc43458045008f 0x13434a4045885a) (w 0x10b434584c10992 0x2f942028962809b 0x1a6416b8693009a 0x1ec41d58763075a)) (q (w 0x1a1402289970d36 0x1a2c31185e5019a 0x10ac0188b69085a 0x102018c04103ca) (w 0x76c0a2404583ca 0x11e2026c4ff016e 0xd4418081af1422 0x112417b8a490e36))) (q (q (w 0xde416980670162 0x5045058b731302 0x76c0ea801b17be 0x10b409789d303b2) (w 0x104018817f0856 0x151427d8547008a 0x151c2a2804d0042 0x104018817f0042)) (q (w 0x259401480428063 0xd9c21580cd085a 0x84018822d008a 0x1b4c27489488063) (w 0x217a020c3670d72 0x1163b380438a72 0x1c4431981290cf9 0x72022c03d008a)))) (q (q (q (w 0xc45fd8215043a 0x10c355401d8042 0x259404c8767008a 0x10b45ef842b0676) (w 0x151c5fd821513a6 0xbaa021c0310042 0x15c10e801d020e 0x2fec1d08bdf0086)) (q (w 0x84018854513a6 0x244109401d885a 0x64066402183ae 0x234a021c02907fe) (w 0x74c54e404584da 0x238c01b875c809b 0xafc15d84a680a3 0x1842032c8cd0396))) (q (q (w 0x126433b406782d2 0x26600e84308123 0xf843dd83eb0a59 0xf1c22840a389ee) (w 0x179c356842d0d4a 0x1aa428286b1008a 0x179c0ad80570a1e 0x1ac428786a9008a)) (q (w 0x11602b85c70a0a 0x10b41dc83950161 0x6b4312804500f6 0x1e1c351850f0d52) (w 0x7440fc404580ae 0x20e02b80828177 0x104206cc057059d 0x10b41dc40f1823e))))))) (q (q (q (q (q (q (w 0xd9c56b40f380ae 0x416325814c8203 0x15c19181010d55 0x4045bc80b08203) (w 0x2fda080c0570f0e 0x15c3c381a70382 0x3cc05841018202 0x12aa080c10101e7)) (q (w 0x69c266410d8102 0x11408080f3022b 0x9da022c0570f0e 0x15c0168251005e) (w 0xb34180831e805b 0x15c44d40f38006 0x46e1e283a88203 0x295a090cb830dd1))) (q (q (w 0x404058412980ae 0x2c9c230410184b2 0x40600284550202 0x68c1c8814515e5) (w 0x13443882890706 0x149422c8b99043a 0x6b440b86510032 0x45400a81930202)) (q (w 0x10b4001800500ae 0x116413b8b18809b 0x10b400a80570ca2 0x4043ae8b308203) (w 0x96402b83670162 0x18da026c115009a 0x71402641158292 0x18dc44085fa8263)))) (q (q (q (w 0xa2c08783b30ec6 0x2e8209ac0151562 0x4c409a413980ae 0x540948139017a) (w 0xb9c53d842d021a 0x62098c04d035a 0xd9c0d681310b16 0xc002804500ae)) (q (w 0x10b4026810d0252 0x4345bd8832821b 0x6dc58c404d809a 0x107431c410d80ae) (w 0x15c20385f48253 0x18c2098c1070eba 0x12041bb89531706 0x1d7402b83670242))) (q (q (w 0x4a2090c131020e 0x1bc438586fb098e 0xd9c098842d0242 0x4343ae80b100ae) (w 0x1c4a086c42d002a 0x41c1ff83a50876 0x10b40808ab114f6 0xb9c133802d017a)) (q (w 0x114058810d035a 0x13403d8003000a 0x3ce079848a805b 0x3cc40b875d08b9) (w 0xb40d387f104b2 0x13403d805706ce 0x5ec636852e805b 0x95a079c10b0212))))) (q (q (q (q (w 0x3cc1f983f507da 0xc380804d005e 0x9b406b824f000e 0x1184041402f805a) (w 0x10b406c4083843a 0x20e393808281af 0x96422a8bcb0529 0x1402b8287038a)) (q (w 0x1072041c0830e4e 0x1bb431a86f70052 0x276a079c9790bf2 0x1c4c3768635093a) (w 0x87407984bd0bf2 0x149412a842d1872 0x20c0d688170032 0x11402b836701ae))) (q (q (w 0xbc0168003000a 0x13403d8c1b0162 0x1365bc8014805f 0x18d417189630bf1) (w 0xbc116808680f7 0xbc22780cc8107 0x114026807a810f 0xbc0668003000a)) (q (w 0x2f0c25140d7885a 0x1c294842d11a6 0x6b42178817090a 0x934271852e81e7) (w 0x160c0798651035a 0x2c40018005008a 0x10bc02680d916f2 0x35e216842f01ae)))) (q (q (q (w 0x3340148b79070d 0x14022822d01ae 0x1ec217802f0006 0xc0028045009a) (w 0x10b4217802f019a 0x1a4c0438630808b 0x20c066850f0bea 0x10b4022842f009a)) (q (w 0x1ec217802e80f7 0x1165bc80450e4e 0x114026c04d01b1 0x16ac00a4045885a) (w 0x4fc12a82651082 0x20e29e868e80f7 0x11f423f88171509 0x332043c13f127e))) (q (q (w 0xdc03d808301f2 0x4fc5808087085a 0x154402b8367020e 0x1ec217802c80f7) (w 0x2b44a2402d808a 0x1ee10e88831796 0x2941ef81cb050d 0xdc03d8453043a)) (q (w 0xa4c10e8195128a 0xb410e803700f6 0x7040ca4087820e 0x10b40da40a5843e) (w 0x21c116802d10d6 0x1e2c083821f014a 0x1d1a052c087005a 0x21c54285510aa6)))))) (q (q (q (q (q (w 0x112c09f893f08fe 0x87c0ca8453150a 0x2b6043802d0f16 0x22c206bc851060d) (w 0x1e2c10f8195015a 0x41c0168087014a 0x2b620e8840814b 0x20a42a88553002a)) (q (w 0xdc066842d0106 0x21340fb40f3820e 0x3cc07cc07f039a 0xd9c05282590636) (w 0x7da052c08700ae 0x40603f81cd0b42 0x2b63c580d30159 0x15442a984a90202))) (q (q (w 0x20a409f80a5005a 0x3cc0838037019a 0x21c12c842d0106 0x2b2080c05706ce) (w 0x15c2a8855306ce 0x2792056c0cd0106 0x40405681098636 0x41c01b80a5005a)) (q (w 0x96421680f31052 0x24fc02b8367010e 0x2b2079c087150a 0x29401689bd0636) (w 0x3cc2168829006e 0x12c4043810704b2 0x1fc4fd402d84b2 0xb5444540038006)))) (q (q (q (w 0x144c01b803c810f 0x2962868017045e 0x5a056c1b90501 0x1bca079c50d006e) (w 0x109c2ab41018f56 0x3a608380e88217 0x532085c10b0df1 0x30c5c2410d853e)) (q (w 0x15c08686808243 0x293c2fd410d80c6 0x54402b86810312 0x17ec0be83848253) (w 0x15c3408a4d0186 0x4a437c815100c6 0x18dc333810d0dc2 0xe3a031c1510bae))) (q (q (w 0xa2a086c10d02c6 0x56c30d85fb0a76 0x293c340412982aa 0x30c45e8413180ae) (w 0x9bc19f87170e26 0x4a409885fb104e 0x18c08686e10992 0x18dc33380170bae)) (q (w 0x28405380ab000a 0x5c43182a480c7 0x15c34085fb0186 0x1a041c085fa8143) (w 0x2840c0861b00ae 0x18dc10a80630632 0x2eaa031c057044e 0xc642eb40a182aa))))) (q (q (q (q (w 0x186a050c6670142 0x28602b80a10f2e 0x186a053c53b0509 0x28408780a70226) (w 0x3a2050c63700c6 0x29e3338713097a 0x1a0406188090511 0x18c31b85fb00ae)) (q (w 0x109c1c740638142 0x18dc03886e1014e 0x1be2031c66700c6 0xc603184270062) (w 0x7e3338017003d 0x42a018c031014d 0xd9c00f4017802e 0x111200fc1070062))) (q (q (w 0x7400b403187aa 0x1abc5ea861a802f 0x57c0b281590bf6 0x41c00b4063803e) (w 0xa2c08f8698802f 0x1a62050c10f03a2 0x1b3c050811f14ce 0x12e438940a1803e)) (q (w 0x129a053c0170e12 0x1fb2055c1f70696 0x34403086810382 0x18c00f81150296) (w 0x1c3c21786f90dde 0x12ec25b86e10036 0x5c05080a70e26 0x45c26940178c6e)))) (q (q (q (w 0x7e0d587f08037 0x235c106830d0d99 0x12ec0fa859100c2 0x86c34f808f0d42) (w 0x15c0e586ad0352 0x1892031c1cb050e 0x2f40318685034a 0x15c3d387ed00c2)) (q (w 0x3140d240a18382 0x6a41ca80610c4a 0x15c03186a30d0a 0x2b94225855c814f) (w 0x8540d48ac504da 0x18c11080170142 0x1f2c35180570ca6 0x15c32980a70bce))) (q (q (w 0x7d454a885c814f 0x1f3a074c1a900ae 0x114c07481d103b2 0x10bc04240e98142) (w 0x83411480050012 0x18c07480a10fda 0x3a40538af503a2 0x18e02b86530352)) (q (w 0x1aac35083130689 0x194c3b082d500c6 0xa0c356408580ae 0x18c61886ab06ce) (w 0x28bc04240a180ae 0x18405085550f96 0x194c03184590352 0x194c0d4839500ae)))))))) (q (q (q (q (q (q (q (w 0x34c13b406380ae 0x412042c057001e 0x87c3d380bd01a6 0x20403f86250f0e) (w 0x20603180570ca6 0x2a543d387fb0401 0x6a4560878706d6 0x28602b80630ca6)) (q (w 0x171c356836704d1 0x1fac16a83ca814f 0x1ab432981fd014e 0x15c2e380810d42) (w 0x171c040829b0142 0x2ec3f6408180ae 0x194c0d480810143 0x184050408180ae))) (q (q (w 0x15c32981a90102 0x15c10686528103 0x75448940a78102 0x87c3d38a3f010a) (w 0x7d456080630f0e 0x29c3a981a90d3e 0x18e02b86530102 0x62040c037002d)) (q (w 0x105c3d740858352 0xf242f840a7882a 0x3a62af85f88177 0x10842fc84bd0bc1) (w 0x42e00e8676820b 0x2a0408788c30c51 0x131402b867102a2 0x82c02b803d0556)))) (q (q (q (w 0x456135862e821b 0x2c42af8a430391 0x19fc56f8242822f 0x19da08bc0b1022e) (w 0x17c2094c67f0abe 0x230c3ea40e981d2 0x25dc14441318252 0x13c42a383770f92)) (q (w 0x7143bd81d51862 0xf400b802912ae 0x13dc46a402980ae 0x4d602b877b03a2) (w 0x15c15580fb1049 0x151c4b2809681f7 0x13b4048409780ae 0x17640b186fa8273))) (q (q (w 0x2c5c33b413f8c72 0xf1421a414f8eaa 0x4fc0a7862f0e7a 0x150c10a84f10272) (w 0x104c14387670fb2 0x95413781d9021e 0xb7c4da879313fa 0x7401e82a90556)) (q (w 0x21f40a5413f80ae 0x7409c803c829f 0x1d9c12a813f02a2 0x18ba09cc05704de) (w 0x8541838677162e 0xf409c810f0512 0x9bc3b38255003a 0x2cf4048413980ae))))) (q (q (q (q (w 0x104c3ec828b021e 0x4e427885450ef6 0x54402b801d007a 0x18e209cc26f027e) (w 0x9bc09c86830ace 0x43402b80b1007a 0x4e609f818502a2 0x53e02b88c3029d)) (q (w 0x53c317873d0871 0x244c08784130fb2 0x7440ec828b0a8e 0x5440c28139054e) (w 0x43402b803d027e 0x25a09cc01d0052 0x74153821115f2 0x4e409a828b01f6))) (q (q (w 0xe446d40978052 0xa8c2d88757040e 0x63448981db0826 0x9d44b281310266) (w 0x25c00e828b021e 0x4d414380fb02a2 0x15c01e80290272 0xa2c0a8810f0122)) (q (w 0x7409c813501f6 0xa602b803d0052 0x24611e855f1445 0x1bd204bc55f0e19) (w 0xaaa07dc097003a 0x7404887d900ba 0x1760dc836700ae 0x15c014803712ad)))) (q (q (q (w 0x4d60dc813186ce 0x17942e281210c45 0x2d7c04881890316 0x6ec1b38057026a) (w 0x17602e815101f6 0xd9a048c0970de9 0x9411280250572 0xd9c02b801d0fb2)) (q (w 0x2bc249837a812f 0x12a40ea81310446 0x2442a7854b1226 0x2461b387d900ae) (w 0x60431a80c3022d 0xbb408a85b10abe 0x14941dd842f0af6 0x7543bd85470a4e))) (q (q (w 0xa44ab8005131e 0x11641128227072e 0x4a413780e90122 0x77c02b854d0fb2) (w 0xa9c155821500ba 0x24600e809706ce 0x25e1b380370051 0x2be34b855f0d1d)) (q (w 0xd9a07dc025002d 0x47c3ea41158422 0xa0404887bd015e 0x1742a580af042e) (w 0x2443de8025002e 0x1d5c63b4025803a 0x29ac2bd82450b62 0x2fec29385250266)))))) (q (q (q (q (q (w 0xa243bd8459085e 0x15c0148287012e 0x305c3ea405d86ce 0x9bc0748151012f) (w 0x7402e80af06ce 0xd9c01282ab054e 0x1b0a012c09103be 0x74094405d811a)) (q (w 0x96012836700ae 0x94046c01d0fb1 0x29240ba814c804b 0x4a43ea80c3022a) (w 0x74074836700ae 0x10bc00e81df002a 0x25c1af80ae8123 0x3a404882ab02a2))) (q (q (w 0x940ef8015006e 0x741b380570252 0x13dc43080168123 0x94094891f09e2) (w 0xa40578057007a 0x1f6400e83670122 0x82c0584025803a 0x2ba048c367004a)) (q (w 0x2c426a8c171616 0xd9c02b8129004a 0x4c460b80ae804b 0x9400b84f70ef6) (w 0x9bc02b812901d2 0xaac0a8808d054e 0x1f5400e83670122 0x193c3104025803a)))) (q (q (q (w 0x2460128ad4811b 0x2ffa04bc0250aad 0x7463340af804a 0x4563b5866c81d3) (w 0x3a435280251519 0x179c13687ba822f 0xef41e283c70d62 0xdc35286a3022e)) (q (w 0x743528115003a 0xdc35186090c4a 0x28c00a8270822b 0x150c0ec84b514ce) (w 0xdc01482bf0a8a 0x2ec2f34037803a 0x10cc17483c2822f 0x5403e84308243))) (q (q (w 0x4c6012892c8253 0x5a09acbaf03f1 0x114c00b41398f9e 0x53e26a8458827f) (w 0xa820a9c4e3002d 0x9421b4155804a 0x56e27b801682af 0x13420aec0250a41)) (q (w 0x9421c4161804a 0x5b610e801682d3 0xa720bec21f002d 0x13543a1417f804a) (w 0x60e26a84568303 0x5a0c2c871002d 0x24f400b418990ee 0x63601288848317))))) (q (q (q (q (w 0x5a0c9c4d514d9 0x244c00b4199953a 0x69626a8a6e8347 0x5a0d7c0251035) (w 0x2d3400b41b19732 0x6ee4b28016836f 0x5a0e1c7bb002d 0x9439d41c9922a)) (q (w 0x74e59c8016839f 0x5a07ec02501f9 0x13541ff41d78eb6 0x776012841c83b7) (w 0x11820f2c4d512ad 0x9401541f389aa 0x80632680168057 0x249a103c0251159))) (q (q (w 0x1354179420989aa 0x84e01287488423 0x271a10ccae1002d 0x13540f4421d804a) (w 0x87e236801683d3 0x5a110c0251771 0x2dec00b422391fa 0x89e5e08016844b)) (q (w 0x3182114c0250461 0xf4400b4231804a 0x8d63e880168467 0x233211ec02512e5) (w 0x9459e4243804a 0x13540128068848b 0x91e1c5801680d3 0x17a083c4d5020d)))) (q (q (q (w 0xc0c00b405f89aa 0x9364a280168493 0xbfa129c4d51861 0x13540214257804a) (w 0x19601280648087 0x5a070c02501c1 0x9427c40a38146 0x1ee03d8016804b)) (q (w 0x5a08ac115002d 0xf7434b4017806e 0x9662848096806f 0x25a133c253012d) (w 0x130c05842698a1a 0x296052809684d7 0x502137c4190489 0x55a095ca0b0256))) (q (q (w 0x2a240ab41418826 0x10640ab42758d1e 0x9ee0de81e484ef 0x56631081590215) (w 0x7445a83f70cd9 0x9fc0ac860484ff 0x18840af810a82b3 0x42a0acc1590bc6)) (q (w 0x5642e1862102c6 0xb441cc81028217 0x3459a86bc82b3 0x188a003c0070016) (w 0xf4303868f0ed6 0x28a413a422f845e 0x6fc5de42758d36 0x8040e48454837f))))))) (q (q (q (q (q (q (w 0xa0e5a886f284ff 0x1e8a11ac4850469 0x294085428582a2 0x2963f4845b00ae) (w 0x20a426581c90c71 0x2b1c31880810052 0xa1430f428d8c6a 0xd941468107004a)) (q (w 0x29602b8635014a 0x1bda146c01d05b9 0x1434083815f004a 0x15c63f80b10216) (w 0xa4e1468423059e 0x41c14980250bf1 0x31fc058810b0a1a 0xa3421182cf00ae))) (q (q (w 0x108c16780a5004b 0x19e0bb8066814b 0x45c0338adb0d49 0x5de052827c80cf) (w 0x10ac01180290719 0x29401284130bfe 0xf0c317417782ee 0x416082809684fb)) (q (w 0x94052817704f9 0xb24245805c804b 0x2960e5814e80bb 0x25a031c3b900c5) (w 0x2944824177896e 0xf1422240a583ce 0xb404b425b84b6 0x18e411d8030851b)))) (q (q (q (w 0x8ee39886b08063 0x1bda149c1310079 0x20401e429582ee 0xa6e02b850d0a26) (w 0xa6c08682670101 0x1bdc25b80570cee 0xa4c33b410d8dea 0x1bd437b84b700ae)) (q (w 0x1bd2133c10d1552 0x19dc0798aa9052a 0x3ce133810d00ae 0x43658b82150511) (w 0x4c433b87eb0739 0x8cc169844b05f2 0x14ac43483930dca 0x169c37a815b0d7a))) (q (q (w 0x6ec0d183330952 0x1fec14882988467 0x15c13686a500ce 0x19da033c6110d1e) (w 0x62423780670262 0x120c16986e50146 0x121437b80fb0102 0x1a3c2d386bd0466)) (q (w 0x19e0dd81a30666 0x1bd403384b70ded 0x802098c27900cf 0x56c13c813108aa) (w 0x9ac2638b408263 0xa441441898162 0x1adc06889f68347 0x144c04086b68467))))) (q (q (q (q (w 0xd6c31342678a1a 0x189a135c2b30562 0xa4e21782338466 0x3c615a82b301e1) (w 0x46e15a82b10235 0x3c6313853d01e1 0x1aca119c08b0465 0x8cc04b84bb0526)) (q (w 0x1aca119c2670d92 0xce404c42678e3a 0xb420842938102 0x93408782930d66) (w 0x8cc33782b50566 0x9340788686849b 0x28ac1a4839481e3 0x9360d4813f0ec2))) (q (q (w 0x3c415a82b709bd 0xa5608380f08527 0x287c32a84bd0d91 0xf1c36885e904da) (w 0x27dc1d4811b017a 0x19bc15a82b10d6e 0x1b2208dc5550466 0x3c214cc6c10972)) (q (w 0xa64360829504b2 0x5447685e8852b 0x77c31386bb0562 0x10bc35b80f10a16) (w 0x1b22135c26b0d66 0x1adc172826784ce 0x1aec15982b10a16 0x3c4246814f0ec2)))) (q (q (q (w 0x9ac32a82330cde 0x2f445c4299852a 0x8540dc87a70fda 0xacc14c8293092e) (w 0x1a743138165056e 0x1aec119866f00ae 0xa4e1358655052a 0x13043598a2f0235)) (q (w 0x3c4246814f0526 0x9ac32a81a90d76 0xa4e119866f052a 0x3c415a82b713a1) (w 0x73445d42998aaa 0x46c27980dd055e 0x59414c87a7017a 0x1aec02b869d0c4e))) (q (q (w 0x9ac32a82330cde 0x37614986c5052a 0x99a08dc71d0d91 0x25c28586b7085e) (w 0x1aec07882b30562 0xac408d40dd81ba 0xb435986bb0566 0x74119866f01ba)) (q (w 0x62c0be800e81bb 0x4740a540f18596 0x2fc587411b80d6 0x204218418b81ba) (w 0x99e05486968467 0x2aa0c3c1a9030d 0x52055c13f0382 0x74167426b803a)))))) (q (q (q (q (q (w 0x2f412887a08527 0xc144d984b2852b 0x70c3bd80a308aa 0x56c0dd8247036e) (w 0x7040ec81388147 0x40437440ab8156 0x1bf411484d28203 0x2714383413981ba)) (q (w 0x442fa856d0272 0xa240de8a13002a 0x191c361828b187e 0x1a4c30a80dd0de6) (w 0x47c089811d0232 0x15c31886f316a2 0x43c0f980890856 0x230c0878a808023))) (q (q (w 0x6de0e281e48273 0x25a0bfc25502fd 0x5ac0ab41c381ee 0xab431a416b8e9e) (w 0x5f40bf824e8453 0x18d402b86ad02ca 0x5fe069801d0dee 0xa66069817d0f59)) (q (w 0xa6e069817d049d 0x104c10c81d701f9 0x5ec02d812b027a 0x1ab40b280090452) (w 0x7437b863500ae 0x141118697016a 0x95406b417b801a 0x7540ec8bec81af)))) (q (q (q (w 0x1bb4437817b01ae 0x18d402b86ad02ca 0x1a5c38a801d0dee 0x3414c80050446) (w 0x52002c0810536 0x5fc00280370152 0x1bb2002c057003a 0x142fc808112c6)) (q (w 0x1631a80570d5a 0x230c0b183190ba9 0x1433f801d0dee 0x1ab201bc6350dda) (w 0x230a054c67f01ea 0x2a401b85f902be 0x7437b86350dda 0x1604080050cfe))) (q (q (w 0xb1a01bc0dd0ad9 0x3742b240d781ba 0x5ee06e856a81eb 0x134a0bfc0dd0649) (w 0x374000421981ba 0x29e06e80a68003 0x6ea00dc0dd0035 0x85411f40dd8282)) (q (w 0x85613c80cc8283 0xee2114c5490199 0x15c031423f80ae 0x9f616e827c80c7) (w 0x25a14cc505068d 0x141412d429b8a0a 0xa76287809684b7 0x268a14fc1f3012d))))) (q (q (q (q (w 0x12dc30b42a19186 0x1a6034803c8547 0x60a12cc10704b1 0x734244807f0fda) (w 0xa960fe8154839b 0x47420b84d90819 0x3d406b84d7032e 0x15cc2ba85770b0a)) (q (w 0x4c04d83890166 0x57c07680eb05ea 0xb640ae82410456 0x4e1ea80c31096) (w 0x293436f842f0875 0x99c05883d502be 0x77204dc635023e 0x1ec376886f03ae))) (q (q (w 0xb8c133809b0102 0x52428a8635023e 0x1eda040c63502be 0x26e10781f900fa) (w 0x1f407381ab099d 0x12e431a40b38f6e 0x26c05980730187 0x10cc0a882cf02ea)) (q (w 0x2c2039c15f01ce 0x57c039809b97e6 0x17540b1863480e7 0x12f414280b08167) (w 0x2ce2198a570166 0x2cd203cc07917e9 0x54404a844700aa 0x295c03c876d062e)))) (q (q (q (w 0x5a431740798866 0x7644d340d78856 0x53c46c85a481d7 0x104c25884b501db) (w 0x18c431c80d7134e 0x29cc04b85090a02 0x18a404582330f6e 0x35e215862f085e)) (q (w 0x6dc3af804700d9 0x7043ca81f700c2 0x28b45c980b117be 0x10ac2178233073e) (w 0x2a0c0b4404781ae 0x3ac5c980b1041a 0x1bda023c047085e 0x11c036c6d70976))) (q (q (w 0x25a023c42b085e 0x149463840eb8116 0x280c3be8123143e 0x19cc0d48211029e) (w 0x10bc11982090a1a 0x12c2a341238856 0x7041b787ed094a 0x19cc09181a9085e)) (q (w 0x10ac11982090a1a 0x160406f404b885e 0x10bc11982511766 0xfc00040df8856) (w 0x22c02580968003 0x9840aa403f808e 0x1b6414781ff033e 0x1434339802b0c86))))))))) (q (q (q (q (q (q (q (q (w 0x542f6868b012e 0x2c4119808b008e 0x10ac21786d7007e 0x2f405f817b0426) (w 0x1434339802b0c86 0x17b43458059012e 0x8cc0458047002a 0x35c215842f0dae)) (q (w 0x1640a4803f0162 0x1a2c3af842f01ae 0x812025c42f01ae 0x12c023815504aa) (w 0x1b5c01f80b10056 0xaa02cc42b085e 0x10ac21786d70af2 0x16601f80b100b2))) (q (q (w 0x2fe12a89790dbd 0x10bc21586d70056 0x13d2091c03f0162 0x48c00c8ad1035a) (w 0x82091c04b085e 0x60446c87731536 0x8cc01a81d9124a 0x63c025842f0d6a)) (q (w 0x200c215803f002a 0x12c00c8ad1035a 0x164524806100ae 0x48c01f80b1085e) (w 0xfc058802b017e 0x86215842f0dae 0x8cc01082590db5 0x86215842f008e)))) (q (q (q (w 0x841088be50dc5 0x11c04582330056 0x10ac01f80b10dae 0x9a43394021885e) (w 0x10ac21782330042 0x3d2010c0470116 0x11c075402b8232 0x274c09780ec806b)) (q (w 0xfe215842f0466 0x1b2c38a890b02d6 0x10ac21782330a02 0xd407381570826) (w 0x52a025c021138a 0xd541a081690802 0x26440bf816080b3 0xf3c053857f05b6))) (q (q (w 0x164037835507a6 0x52205fc35502d2 0x5a420b801b8036 0x7e40d486470022) (w 0x1bc05880bf03fa 0x164030807100d6 0x6a008c50906aa 0x6e1a1841700d6)) (q (w 0xb6c00d811d0055 0x6e1e980a70afe 0x6c03780c10299 0x11c01080350a12) (w 0x10ac217823301ae 0x44324804b073e 0x11c01080350096 0x10ac217823301ae))))) (q (q (q (q (w 0x52200dc169073e 0xd4c10c811b0316 0x35c010804b0036 0xdc037814c8057) (w 0xac08e81190316 0x6c1a9821901ae 0x44324804b0042 0x11c06b839f0096)) (q (w 0x10bc11980350042 0x120c01f40118856 0x53c46c81eb0c0a 0x10ac21782330ce2) (w 0x19fc4a380210cfe 0x84008808903d2 0x10bc11980350a1a 0x149406f40118856))) (q (q (w 0x6e0d4877d18e2 0xae0d480191765 0xde215842f0466 0x12e09788650c25) (w 0x1c0c35f80d710d2 0x8cc00880350a02 0xb4a02cc42b085e 0x14bc24284fd0096)) (q (w 0x2c403880590a62 0x1afc01080d7006e 0x142437e85010e06 0x4401a850d0cf2) (w 0x12e215842f0466 0x66c16189790b91 0x18c16282c1033a 0x143433c85090dfa)))) (q (q (q (w 0x10bc1198011006a 0x16602582550856 0x1bfc3ca81fd13e1 0x2c400d814f0382) (w 0x1afc025825500b2 0x1bf4280870300c6 0xd428686790a12 0x10ac21782330022)) (q (w 0x5413680368023 0x21e401f401b8856 0x442fc85eb0042 0x7ac2ed40378036) (w 0x4401085f9006e 0x9642fa40378036 0xeec47f805e8097 0x16ac3bf83e7174e))) (q (q (w 0x12c00a80db04da 0x10ac2178233006e 0x1a1201bc011008e 0x14404b404b823e) (w 0x14601b80470116 0x8cc00a8ba50349 0xdc028842b085e 0x1440c685fc80a3)) (q (w 0x10ac2178233006e 0x1812008c011008e 0x19c42098419007e 0x8cc0f4850d0112) (w 0xd40b4842b085e 0x4433f40358022 0x9a4010803506aa 0x22c215842f0466)))))) (q (q (q (q (q (w 0x6a409a4011808e 0x9a433b85090de6 0x8cc04580d7008e 0x25c2158011085e) (w 0x313a01ac08b008e 0x843478035041a 0xd6215801101ae 0x1a3c01a81ed0161)) (q (w 0xd621580110042 0x4402b8a270d49 0x299c05840378856 0x4421586bd006e) (w 0x53c4dd4037806a 0xa2c61f81c50f12 0x25c10d85090de6 0x22c2178233161a))) (q (q (w 0x35c2158807008e 0xfe01a810f0022 0x43c01f8a810161 0x35c0a58037006a) (w 0xc4c1bf8496806f 0x72c0fc86f50352 0x1c402780b10372 0x10bc119803700c2)) (q (w 0x8402380d70116 0xde01a842b0022 0xdc027c2690ced 0x22c215842f0466) (w 0x52a01bc011008e 0x17c45278677007e 0x10bc058801500ee 0x10ac008802101ae)))) (q (q (q (w 0x249201fc03703fa 0x1bcc0d488390fc6 0x10bc11980970a12 0x8402380d70116) (w 0x4401f8037006a 0x11c008804f0856 0x22c215842f0466 0x9f446281748023)) (q (w 0x25a01ac2cf0043 0x10ac217808b00da 0x19dc00d86fa806f 0x142428685010de6) (w 0x10ac1198011006a 0x82c52b401b885e 0x11e00a803f841a 0x5200dc01b006d))) (q (q (w 0xc7201bc42b168e 0x319c52b8b35041a 0x792027c01502a2 0x544027805713fa) (w 0x6c008842f0466 0x5ba01bc0370856 0xdc4868c67136a 0x10ac00a801102a2)) (q (w 0x54401f82aa806f 0x442158046807f 0x295c02d8c66808f 0x10ac0088015007e) (w 0x5e4019848280a3 0x295c05a804701aa 0x54401b80510256 0xfc633804f001a))))) (q (q (q (q (w 0x10ac008801b002a 0xcc05b82d2801b 0x24c09e8357065e 0x15403a831100f2) (w 0x11c006800b0012 0x54401f8c6714ae 0x10ac00a801b0022 0x10ac09082ce8013)) (q (w 0x26004801b0022 0xdf2005c073012d 0x74c04b400d80fa 0x6e3f280968023) (w 0x25a019cb570105 0xa201bc6f70972 0x13e3f280478012 0x2daa028c43316d6))) (q (q (w 0x16618c80558866 0x14402c800b0bed 0x2402a8057079a 0x2c05980968017) (w 0x15402b83cd00a2 0x1d4434a400b8012 0x24375800b008e 0x2e31980570cfa)) (q (w 0x25f2028c2d50531 0x12f425b80b1001a 0xd8406485bb0462 0x1562f880090bde) (w 0x17c4209802502d1 0x24558815b00aa 0x274c0bb8ab8804b 0x56c2f7850b020e)))) (q (q (q (w 0x127401280091562 0x8c42f740258012 0x30bc2ee40558012 0x404638827080b3) (w 0xa425e84b90162 0x15402c898b093a 0x2ac4012852f0be2 0x242f78377077a)) (q (w 0x15601285450826 0x54408b80fb0555 0x5c0ea819880bf 0x52200bc2470a86) (w 0x177402c811f0746 0x5c2f284130bde 0x942a2805500be 0x45a012c0091562))) (q (q (w 0x1d442ee40558242 0x15602a85f080b3 0x33401e87b90109 0x310a02fc0090d72) (w 0x24066833f0452 0x63c193834e80d7 0xd4409785cd00c2 0x5a41698b4b03de)) (q (w 0x6427e81a108e2 0x80c35c85310a5e 0x334022805f0162 0x2401e80570d46) (w 0x18661f8b1e8033 0x2c44ad85830031 0xe402b86a300be 0x114035814f10fe))))))) (q (q (q (q (q (q (w 0x2401e81f30862 0xf1c1de8ab1093a 0xc8200cc009004a 0x53c43f80190826) (w 0x7cc218804500d6 0x941e386b9007a 0x18200cc0091562 0x1ae4066803d0452)) (q (w 0x6404b40398012 0x8c43724019820e 0x8a00cc0090032 0x6600480190462) (w 0x1860dd815b002d 0x245588009019a 0x1b600c8025078e 0x1b94317844f0d1d))) (q (q (w 0x1be0368009004a 0x1c60ad891f0261 0x64558806100dd 0x1a3c03880d90012) (w 0x24558801900da 0x2400c8ab100c2 0x2c402f8a408033 0x4ec022896700d6)) (q (w 0xf1c02fc009007a 0x6401280091562 0x314167872e80d7 0x840f0406d8c5e) (w 0x9431780c500da 0x96004806b0dca 0x4043dc8acf143d 0x1bdc25e84b90162)))) (q (q (q (w 0x11400486bd0032 0x1a3c00484311562 0x2c2036c06b004a 0x1b9437b84bd0272) (w 0x1b433b80090c5e 0x1ac00c80250d1e 0x113c3724019806a 0x96317868f0012)) (q (w 0x3cc10580ab038d 0x1ae0878880806b 0x1b600481db0479 0x183a00cc01d0031) (w 0xbc01cc03904ee 0x2437280cd0862 0x1c600c876280df 0x154c31280310c69))) (q (q (w 0x76c03880c500ae 0x64036806f0012 0xc44e6862e8063 0x64037800903b6) (w 0x243b1803c8063 0x2202037c7a10032 0xc4037404b8096 0x31457740318012)) (q (w 0xc401180730c5e 0xc600c800900da 0x183c20580bd12bd 0x8cc316802f0446) (w 0x3340b686b900ae 0x8ea03ac0310012 0x1d406280570a0a 0xc4119802d012e))))) (q (q (q (q (w 0x1e6004817280ef 0x141420582230c39 0xbc04b807b057e 0xb403c80c500ee) (w 0x15c01880090466 0x15c11d407580ea 0x88a03bc639018a 0x187403b8079805e)) (q (w 0x8cc31c80c50816 0x1de36980090de2 0x33402b804b0c49 0x314040404b8012) (w 0x111400480cd0c6a 0x154c13280190aaa 0xc403a80770096 0x13c41b881b08097))) (q (q (w 0x44c28f840d0103 0x88c30740858832 0x1a8c3168265010a 0x21603d82bf00ae) (w 0x9944a98081035d 0xbc04281d30103 0x242a985550466 0x6640e58b60810b)) (q (w 0x21411f80630162 0x1d403b80570096 0x18ba025c0190062 0x169c04b40758102) (w 0x1d4025802480ef 0x1bec00486e50062 0xb3c02b804b0d4a 0x24048402580ae)))) (q (q (q (w 0x77431c404b804a 0x9401e876500eb 0x21c60a40818012 0x24fa042c0c7027e) (w 0x21412b815d08fe 0x21612e80190012 0x2262043c13f1061 0xc4040804b010a)) (q (w 0x24012803d0eca 0x9401e87650036 0x1cbc31c401b8012 0x1a0c34d80c70097) (w 0x4a040c009007a 0x8bc3118085825a 0x226335863f0d22 0x22e31a82e30151))) (q (q (w 0x20aa048c25d0119 0x2b1c318829908ca 0x23404880890e5e 0x20400487a1007a) (w 0x9401e87650062 0x1a6a040c01b0012 0x1cbc3f4404b8096 0x12c00480910112)) (q (w 0x9401e87650f42 0x6e040801b0012 0x92a025c1dd0c41 0x222c16a808703ba) (w 0xc43d080750096 0x27ac004803d0eca 0x78c058404b804a 0x1a0c11082430482)))))) (q (q (q (q (q (w 0x19fa03ac9eb0da6 0x4a040c553088a 0x131c20586fd0c8e 0x21c03280b10312) (w 0x2401e888b05aa 0x1e8403a808104f2 0xf43b280310032 0x944f5801b0012)) (q (w 0x1d9405740138096 0x65406381408097 0x1d94025829b13c6 0x944f58009007a) (w 0x2a40e940138026 0x111414b83ab07fa 0x2401e87650aa6 0xc400c87a102ae))) (q (q (w 0x4c01289eb0012 0x12e01486b08027 0x12a032c0290cd9 0x94032404b8012) (w 0x196009801b0012 0x1a9c08a80850c49 0x9e4014825d0c82 0xc402580650012)) (q (w 0x24012803d0eca 0x21a009c0130036 0x784347401b80a2 0x2401e8677018e) (w 0x18bc4ce810c8097 0x1bec33b825d0096 0x24012803d0026 0x25c0d182ce8027)))) (q (q (q (w 0x24012803d0eca 0x12e009815f00e6 0xb3a027c04f1609 0x14600480830052) (w 0x1bca032c4b90ded 0x14404b80650036 0x12c37d825d018e 0xf43b280130216)) (q (w 0x6e0188009004a 0x1dc40c80f3059d 0x1d94009804b0036 0x740048025007a) (w 0x6e3b185ee8027 0x9600980190012 0x52408781410511 0x179403c85e309b6))) (q (q (w 0x14142f580250e5e 0x176c00485ef0bfa 0x15a2012c0130816 0x17d2018c5df0be6) (w 0x21b40d681a70e52 0x25c01880f50076 0x97c14a824f02fa 0x14142ef825504c6)) (q (w 0x32c3d080bd0bfa 0x4c2f785dd019e 0x11142fc40318012 0x141400c81930062) (w 0x4c2f385ef0bfa 0x9400487a1005a 0x242f880bb0862 0x7400985dd0bce))))) (q (q (q (q (w 0xc60048430804b 0x15c2f180590bdd 0x2401280290bca 0x4140ba403b8026) (w 0xa401d81511082 0x17bc2fe8505003a 0x9600980250012 0x17bc2fe850517c9)) (q (w 0x940b885e70012 0x12dc2fc403b8026 0x4c01285f70076 0xa439785e4804b) (w 0x15c00485dd0f42 0x92009c013004a 0x4e0098151013a 0x6421880450071))) (q (q (w 0x743728013007a 0x8f428580258012 0x104c0ab89c28073 0x31400980190376) (w 0x7401c803b804a 0x9403582888097 0x9601c804b02da 0x56c138852d0375)) (q (w 0x74025c0130012 0x1c2012c039004a 0xe600480cd018a 0xe601c801d0075) (w 0x4a01dc98f01c5 0x9400c89db00be 0x11401d87a680a3 0x12c009800902da)))) (q (q (q (w 0x2421880510072 0x12f406e86f68077 0x9400c803b0162 0x1152012c01300a2) (w 0x12c004807b044a 0x7401280510072 0xe60048098804b 0x25a01dc5930c41)) (q (w 0x244ad85350136 0xd2c11b87e88097 0x12c0d48ba5072a 0x244ad8535012e) (w 0x10b431783770076 0x94004862d0072 0x30c004829e8077 0x9401d85350c62))) (q (q (w 0x4c00c80dc8077 0xe401d842d0c5e 0x19a012c293004a 0x7240dd841302ae) (w 0x6411880398052 0x15c004803d0026 0x8c401e403b804a 0x6ea025c0570012)) (q (w 0x37407040518826 0x15c00480190052 0xec025c0130096 0x1ba01dc01d004a) (w 0x166012800900ae 0x47c25b80050b31 0x2c1058a93037e 0x8044098167006a)))))))) (q (q (q (q (q (q (w 0x56c01481c903a6 0x4c004843100ae 0x1602c803b004a 0x3dc393820b038d) (w 0xec012800b80ae 0x92002c01d000a 0x1600e80050042 0x12dc2fb89af02ad)) (q (w 0x6408380970bf2 0x17bc28581170be2 0x1792010c0050012 0x6ec209801701fa) (w 0x17c400485ef02b6 0x4c0108005022e 0x2c405585f6802f 0x8cc00b84bd096e))) (q (q (w 0x142fc80210bba 0x9625c85f88043 0x842fa85dd002e 0x1e8400d4017800a) (w 0x2400c801700ae 0x6401c401b800a 0x4c00d8009002e 0x4c02580168027)) (q (w 0x1400985f5004a 0x1600e800500aa 0x9b40d48043012d 0x1b400280150012) (w 0x4e083800900d2 0x5e03e81a90141 0x2a9c5d982550889 0x662aa85530012)))) (q (q (q (w 0x72c0c38a131195 0x7341338019014a 0x540d487f900c6 0xd341b14019800a) (w 0x6e0a7876117c2 0x1400a81a90032 0x2a9c0f8866a8033 0x5413d8009007a)) (q (w 0x4c0188019000a 0xd2c5d282368033 0x2c1a010c1a9072a 0x1400a8021029e) (w 0x8543a887a8804b 0x457540358012 0x32c067814b08a2 0x18f419b867f0ec6))) (q (q (w 0x2410a827903be 0x1400a803503e2 0x2410a83390aa6 0x4c0188019004a) (w 0x1401080148003 0x1400a81a90036 0x1a3c01a87628033 0x34400280150272)) (q (w 0x6400486e50cee 0xaa000c0310002 0x235a00cc00504da 0x7040fa81fb0696) (w 0xc344d384088037 0xddc0e084b1094a 0x2400c803d0043 0xae3a88676804b))))) (q (q (q (q (w 0x1400a80250001 0x9413d8166804b 0x5400980010032 0x1d444d14035800a) (w 0x9401a8009007a 0x1400a80010032 0x8431640018026 0x400280150012)) (q (w 0x600980010fd2 0x5400f82391501 0x452b8c67000a 0x112c05684a68033) (w 0x85c57584df061a 0x5c0858377023e 0x5400c891d0062 0x4c2aa8553000a))) (q (q (w 0x452b80090046 0x544478a808033 0x123c140401f800a 0x247408f821715d6) (w 0x5c482810b003e 0x2dac0a784c11676 0x154c00280150032 0x319c00480230026)) (q (w 0x5e000800714ae 0x5452b800d0061 0x5c3f48001000a 0x12e40e740018026) (w 0x36379868f0dee 0x60c0028a7f0029 0x12fc33e40138002 0x5e52f814301a2)))) (q (q (q (w 0x7cc00982530385 0x600e80090002 0x19dc00488950079 0x1812009c00100ae) (w 0x14335801317aa 0x219a009c00100ae 0x1400980d117aa 0x240008057007a)) (q (w 0x4c02380008027 0x9ac00e8001007e 0x22542ff4013800a 0xf43178bd50c46) (w 0x4c004800100ae 0x40148005002a 0x3f2000c01d0012 0x19ac30280138832))) (q (q (w 0x33428985550cee 0x1a6c009861c8033 0x33428285550b0e 0x5f40e8808e803f) (w 0x861368b37147e 0x640d487f9003e 0x1400a80010012 0x9340b38096803f)) (q (w 0x7c00280150002 0x3bc0bb86168047 0xf14222825511a6 0x2406686190c3a) (w 0x1fe400081150466 0x9600280150352 0xa4410e80bd0815 0x8c00f8115004a)))))) (q (q (q (q (w 0x1400a80010466 0x1bdc1488428804b 0x8cc01180250c22 0x408a81a90ff2) (w 0x1fe40108005002a 0x8cc00280150352 0x8bc33540218002 0x9615186188047)) (q (w 0x8404b80ab0541 0x3340028015003e 0x12400082330012 0xa600482748043) (w 0x185430c84cb0c39 0x52405e82128063 0xa402480310522 0x27b42878a068053))) (q (q (w 0x24066868f0d26 0x2430580a2806b 0x1413680130002 0x1fc18d80528027) (w 0x2a7c0a988370212 0x43f380f714fe 0x1bca01cc00504da 0xe4009803b853a)) (q (w 0x1400a8029006a 0x29c4009c009019a 0x8cc08a81270042 0x1cba014c0090002) (w 0x1400a81c7002e 0x25c01489ed01f6 0x33401080130032 0x408a82330012)))) (q (q (w 0x230c44c4013824e 0x3340248013005a 0x4e00082330012 0x3c0be80d30369) (w 0x45bc839500fe 0x1400a81a90ff2 0x287c0a38394802f 0x5c1368045166e)) (w 0x1400a81a90ff2 0x43 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,8486434621845811880075),(2,152),(3,123158390112289),(4,215),(5,15436619887),(6,1035951072080740448),(8,67078129074206),(9,8265006138415384887327),(10,15033811097),(11,1117019716214972599),(12,554661821994208282137682247711),(13,129206509232294),(14,225),(15,571996005633533908053517402143),(16,127008627089591),(17,8265105217608932884538),(18,128653330341916),(21,67706560945655461003395103),(22,13893034107),(23,963884132261617799),(24,1117019161895059484),(25,1008911882130513953),(27,1008873394659975264),(29,8486511147300516790359),(32,9150639020533574271086),(35,1581243),(36,102265050619931),(38,1008920128266493985),(39,15704481856),(40,16711041117),(43,1581239),(46,16644595814),(48,16711639154),(69,7084387493898233847895),(71,7637825841062141542546),(75,8188248174),(79,134700644655253),(84,58035154460801521080852506),(92,1117015865776078881),(102,14362820694),(116,12886179873),(120,8338887688651923308658),(121,1053965471060451424),(123,15705358447),(124,1058459725442965643),(125,16711557234),(126,33249039122131600391012383),(127,126456723005504),(129,547231159739103878495264227476),(136,126458199466014),(148,1008923974544007311),(151,1679517),(159,129208120270962),(169,134705409581170),(172,66801010720483155689808022),(173,16712114290),(190,100617327632498),(194,842273746773524594),(204,102816619511922),(221,16711909490),(223,113811266068619),(231,7919747131),(233,7651319838),(243,1040445325121503367),(259,67078330368103),(271,7158178969947428929650),(275,107214867447922),(278,16711630971),(281,15034073202),(282,1121523315305422962),(290,544988887400505376),(292,6899906522572792053874),(301,302093943761077187263253110816),(311,544988887064510493),(319,9187577553472756039794),(321,1035951072483262497),(322,12953444385),(326,113811735363694),(334,67077592113239),(338,97311141593120),(375,102815746982031),(398,53199193144131744341041287),(446,129204361502862),(458,11745411214),(554,15705358563),(577,121509458231453),(586,12550750355),(736,1999025),(933,954878033860771985),(942,136354878636151),(946,136351656632407),(949,436896996301987869),(973,963870386218524806),(975,117659958960158),(985,136353804115998),(1034,1035927981665935530),(1043,55616491349509745386061958),(1044,12483256350),(1103,8523269556600267137170),(1121,391843406298734618),(1134,78617229123610),(1135,1121515617918664857),(1170,12550807706),(1206,1058459725509836934),(1233,128655075172406),(1238,15772434619),(1270,126456320352314),(1279,126456051916854),(1283,549504033108009025),(1311,1040432681274704047),(1321,396364601467789343),(1323,123158188392481),(1343,15772434607),(1344,12550791322),(1353,1040445325188653191),(1363,9150593984536695742522),(1396,1035908187906162799),(1443,12550791315),(1514,106114617417881),(1549,102816082436238),(1567,12550643851)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2083891 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1a4c34d89ed040d 0x243ae828c8053 0xd600082330042 0xe6574896d01f1) (w 0x6c0d3800501a6 0x5f401c403d81ee 0x6c0d38001049e 0xa9200dc03d01ee)) (q (w 0x1400a801b04aa 0xe446e81f68073 0x1400a80f70382 0x840148035023e) (w 0xa60008233005a 0x1aa435880ff040d 0x8cc010802d0052 0x27b414e40298002))) (q (q (w 0x2401680cd0d26 0x33402880fc806b 0x8401480350012 0x33401d80010466) (w 0x8cc0108009005a 0xa4136801b0002 0x8cc00280150042 0x100c122401b8002)) (q (w 0x19ac34d88c3012e 0x2406687650d1e 0x240668765039e 0x1a6c12d808a8043) (w 0x334347866b0d0a 0x6c01085530012 0xb609f8a7e8053 0xb201ac0011346)))) (q (q (q (w 0x96c355402d8002 0xb405484b70e22 0x3340028015006a 0x47c01085530012) (w 0xb425b86f48073 0x5401480390dee 0x8600d8021000a 0x230c52983fd0489)) (q (w 0x1a3c335869b154e 0x81a014c009019a 0xe633d868313fe 0x3fc25c825b0e15) (w 0x1d940548039039e 0x14f40108009019a 0xac00d8029023e 0x6c00480cd0052))) (q (q (w 0x120c46f82348043 0x400281bb025e 0x6c01082270053 0x9fa009c0010026) (w 0x84009800102b6 0x3c43a540138036 0x6fc00dc09508aa 0x5c106805b06fa)) (q (w 0x5441198015009a 0x4a4003800101d2 0x5e002800914ae 0x2543cd81590e95) (w 0x9cc02d813d028a 0x7dc0fc889f016a 0x8cc00a820d1526 0x1c00080e902a2))))) (q (q (q (q (w 0x140048a570252 0x25a00bc013002e 0xdc282816501fe 0x5c14180b90a0a) (w 0x4c0048033019a 0x1c01480e8802f 0x6ca00bc0170026 0x16c1be81bf0036)) (q (w 0x5c10681f9063a 0x3a452b80070252 0x54004801302a2 0x1e0008233000a) (w 0x400487b30021 0x281a009c0071052 0x3ec51f40178f3e 0x5c000800504da))) (q (q (w 0x1400a800903a6 0x1c414862f0c4a 0x42009c0010026 0x20a400480130222) (w 0x92003c001000e 0x1d9404b80350ed6 0x13c02b8009019a 0x5401680f3052e)) (q (w 0x545ea8007000a 0x52009c007000a 0xe200bc005050a 0x33429e80310ed6) (w 0x1c02b80230026 0x3343b2800d0012 0x1c00980570012 0x1c002801517aa)))) (q (q (q (w 0x18e413785fe801b 0x54006862f17aa 0x5c00480cd000a 0x230c01a400d800e) (w 0x334024801f012e 0x8b400b80570012 0x1c00680010466 0x12009c005002a)) (q (w 0x2c04b401b97aa 0x15c00480190026 0x3400d822d002e 0x2e0028015000e) (w 0x8b4005879f0021 0x240038057001a 0x1fc12440078002 0xbc0c2839501a6))) (q (q (w 0x400280090352 0x27c0c888268017 0x2a040728c1b0b82 0x79c24a82ef03ee) (w 0x2c0048273037a 0x5400080070466 0x79c10f400b800a 0x118c000805d037a)) (q (w 0x5400082330016 0x182005c007000a 0x1c005800d8002 0x6f400081988017) (w 0x24945a381248023 0x6f40088003102a 0x1400a80010466 0x150a001c00b000e)))))) (q (q (w 0x6f4143800102a6 0x4e0028015000e 0x151c09b81330205 0x23c0138005025e) (w 0x26b407b8041001e 0x2d1c54082730026 0x4440a81d9187e 0xc00481bd0466)) (q (w 0x1400a80070016 0x11c003800d0002 0x1d000e 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h31 h45 h79 h84 h86 h94 h95 h109 h119 h120 h123 h125 h126 h128 h136
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1190,(R u45 Z2285 45),Z3941⟩,⟨Z345,(R (R Z1473 u31 31) u157 157),Z2664,Z4047⟩,⟨Z611,(R u98 Z1837 98),(R u63 Z3019 63),Z4147⟩,⟨Z817,Z2106,Z3496,Z817⟩⟩,⟨⟨(R u65 Z125 65),Z1280,Z2370,(R Z3964 u79 79)⟩,⟨(R u65 Z440 65),(R (R Z1631 u31 31) u160 160),(R (R Z2747 u119 119) u125 125),Z4067⟩,⟨Z650,Z1905,(R Z3096 u188 188),Z650⟩,⟨Z917,Z2173,Z3729,Z917⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1366 u31 31) u155 155),(R u111 Z2465 111),Z3987⟩,⟨Z517,(R u34 Z1721 34),(R u63 Z2820 63),Z4091⟩,⟨(R Z721 u94 94),(R (R Z1982 u47 47) u167 167),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z721 u94 94)⟩,⟨(R u86 Z1053 86),Z2226,Z3900,(R u86 Z1053 86)⟩⟩,⟨⟨Z300,Z1411,(R u34 (R u18 Z2561 18) 34),Z4028⟩,⟨(R Z559 u79 79),Z1780,Z2946,Z4111⟩,⟨Z785,Z2031,(R u63 Z3273 63),Z785⟩,⟨Z1132,Z2256,Z3922,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1202,(R (R (R u45 Z2297 45) u47 47) u173 173),Z3946⟩,⟨(R Z351 u79 79),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z2696 u84 84) u114 114) u120 120),Z4052⟩,⟨Z615,(R u98 Z1841 98),(R u63 Z3029 63),Z4155⟩,⟨Z822,(R u34 Z2137 34),Z3602,Z822⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1286 u81 81) u90 90),(R Z2377 u109 109),(R Z3968 u79 79)⟩,⟨(R u65 Z447 65),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2753,Z4073⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1936 98),Z3117,(R (R Z668 u79 79) u109 109)⟩,⟨Z961,(R (R Z2191 u47 47) u171 171),Z3794,Z961⟩⟩,⟨⟨(R u65 Z232 65),Z1375,(R Z2487 u128 128),(R Z4009 u120 120)⟩,⟨Z524,(R u98 Z1730 98),(R u63 Z2826 63),(R Z4095 u120 120)⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),Z1997,(R (R u126 (R Z3229 u94 94) 126) u128 128),(R (R (R Z747 u31 31) u47 47) u143 143)⟩,⟨Z1063,Z2231,Z3905,Z1063⟩⟩,⟨⟨Z314,Z1426,(R Z2616 u179 179),Z4032⟩,⟨Z575,Z1792,(R (R Z2960 u123 123) u125 125),Z4118⟩,⟨Z789,Z2055,Z3321,Z789⟩,⟨(R (R Z1150 u31 31) u151 151),Z2261,Z3926,(R (R Z1150 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨Z88,(R u86 Z1222 86),(R (R (R u45 Z2302 45) u47 47) u173 173),Z3952⟩,⟨Z401,Z1503,(R Z2721 u181 181),Z4057⟩,⟨Z621,Z1855,(R u63 Z3036 63),Z4160⟩,⟨(R Z827 u79 79),(R u98 Z2152 98),Z3635,(R Z827 u79 79)⟩⟩,⟨⟨Z176,Z1343,(R u111 (R (R Z2430 u79 79) u109 109) 111),(R Z3975 u79 79)⟩,⟨Z455,(R u34 (R u1 Z1663 1) 34),(R u126 (R u86 Z2788 86) 126),Z4077⟩,⟨Z699,(R u98 Z1943 98),(R (R Z3122 u123 123) u128 128),Z699⟩,⟨(R (R Z966 u81 81) u84 84),(R u111 Z2197 111),Z3847,(R (R Z966 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1392 u95 95) u123 123),Z2513,Z4018⟩,⟨Z531,(R u98 Z1739 98),(R Z2883 u184 184),Z4099⟩,⟨Z777,Z2011,(R u63 Z3237 63),Z777⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2240,Z3912,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨Z320,(R (R Z1441 u84 84) u90 90),Z2630,Z4037⟩,⟨Z594,Z1799,Z2965,Z4122⟩,⟨Z793,Z2064,Z3385,Z793⟩,⟨(R (R Z1155 u31 31) u151 151),Z2267,Z3931,(R (R Z1155 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1260,(R u45 Z2333 45),(R Z3957 u120 120)⟩,⟨Z405,Z1617,Z2732,Z4062⟩,⟨(R u45 Z631 45),Z1888,Z3081,(R u45 Z631 45)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2161 98),Z3642,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1361,(R (R Z2459 u47 47) u176 176),(R Z3979 u79 79)⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 (R u65 Z1689 65) 98),(R u63 Z2811 63),Z4082⟩,⟨Z706,Z1958,(R u63 (R u45 Z3138 45) 63),Z706⟩,⟨Z1023,(R u111 Z2214 111),Z3868,Z1023⟩⟩,⟨⟨(R u86 Z281 86),Z1400,(R (R Z2539 u81 81) u114 114),Z4022⟩,⟨Z547,Z1769,Z2922,Z4106⟩,⟨Z781,Z2021,(R u63 Z3269 63),Z781⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2252,Z3916,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨Z332,Z1447,(R (R Z2645 u119 119) u123 123),Z4042⟩,⟨Z606,(R u98 Z1827 98),Z2994,Z4138⟩,⟨Z797,(R u45 Z2077 45),Z3488,Z797⟩,⟨(R (R Z1180 u95 95) u119 119),Z2275,(R Z3936 u120 120),(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1191,(R u45 Z2286 45),Z3943⟩,⟨(R Z347 u79 79),Z1490,Z2670,Z4048⟩,⟨Z612,(R u98 Z1838 98),(R u63 Z3023 63),Z4149⟩,⟨Z819,(R Z2112 u109 109),Z3498,Z819⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1282 u81 81) u90 90),(R u126 Z2371 126),(R Z3965 u79 79)⟩,⟨(R u65 Z441 65),Z1649,(R (R Z2748 u119 119) u125 125),Z4068⟩,⟨Z652,(R u34 Z1910 34),Z3111,Z652⟩,⟨Z935,Z2174,Z3756,Z935⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1367 u31 31) u155 155),(R u111 Z2466 111),Z3993⟩,⟨Z518,(R u34 Z1724 34),(R u63 Z2821 63),Z4092⟩,⟨(R Z722 u94 94),(R (R Z1983 u47 47) u167 167),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),(R Z722 u94 94)⟩,⟨(R u86 Z1057 86),Z2228,Z3901,(R u86 Z1057 86)⟩⟩,⟨⟨Z308,Z1412,Z2594,Z4029⟩,⟨(R Z560 u79 79),Z1781,Z2947,Z4112⟩,⟨Z786,Z2041,(R u63 Z3274 63),Z786⟩,⟨Z1136,Z2257,Z3923,Z1136⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u86 Z1210 86),(R (R (R u45 Z2298 45) u47 47) u173 173),Z3948⟩,⟨(R Z352 u79 79),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z2699 u84 84) u114 114) u120 120),Z4053⟩,⟨Z616,Z1850,(R u63 Z3030 63),Z4156⟩,⟨Z823,(R u98 Z2145 98),Z3613,Z823⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1297 18),(R u127 (R u111 Z2414 111) 127),(R Z3969 u79 79)⟩,⟨(R u65 Z449 65),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2756,Z4074⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1937 98),(R (R Z3118 u123 123) u128 128),(R (R Z670 u79 79) u109 109)⟩,⟨Z962,(R (R Z2193 u47 47) u171 171),Z3813,Z962⟩⟩,⟨⟨(R u65 Z233 65),Z1381,Z2488,Z4011⟩,⟨Z525,(R u98 Z1732 98),Z2869,(R Z4096 u120 120)⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),(R u111 Z1999 111),(R u63 Z3232 63),(R (R (R Z748 u31 31) u47 47) u143 143)⟩,⟨Z1064,Z2233,Z3906,Z1064⟩⟩,⟨⟨Z315,Z1427,(R Z2619 u179 179),Z4034⟩,⟨(R Z588 u140 140),Z1794,(R (R Z2961 u123 123) u125 125),Z4119⟩,⟨Z790,(R Z2058 u120 120),Z3325,Z790⟩,⟨(R (R Z1151 u31 31) u151 151),Z2262,Z3927,(R (R Z1151 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1233 u84 84) u120 120),Z2329,Z3953⟩,⟨Z402,Z1512,(R Z2722 u181 181),Z4059⟩,⟨(R u45 Z622 45),(R u45 Z1866 45),(R u63 Z3037 63),(R Z4162 u120 120)⟩,⟨(R Z828 u79 79),(R u98 Z2154 98),Z3637,(R Z828 u79 79)⟩⟩,⟨⟨Z185,Z1350,Z2435,(R Z3976 u79 79)⟩,⟨(R Z484 u2 2),(R u34 (R u1 Z1666 1) 34),(R u86 Z2789 86),Z4079⟩,⟨Z701,(R u98 Z1948 98),(R u63 Z3135 63),Z701⟩,⟨(R (R Z967 u81 81) u84 84),(R u111 Z2203 111),Z3848,(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨Z244,(R (R Z1393 u95 95) u123 123),Z2525,Z4019⟩,⟨Z541,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2884 u184 184),Z4100⟩,⟨Z778,Z2013,(R u63 Z3238 63),Z778⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2241,Z3913,(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨Z323,(R (R Z1442 u84 84) u90 90),Z2636,Z4038⟩,⟨Z597,(R u34 Z1801 34),(R Z2990 u62 62),Z4135⟩,⟨Z794,(R u45 Z2065 45),Z3412,Z794⟩,⟨Z1156,Z2268,Z3932,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1273,(R u126 Z2367 126),Z3958⟩,⟨(R u1 Z414 1),(R (R Z1628 u31 31) u160 160),Z2733,Z4063⟩,⟨Z632,Z1894,(R Z3092 u188 188),Z632⟩,⟨(R u18 Z893 18),(R u98 Z2163 98),Z3644,(R u18 Z893 18)⟩⟩,⟨⟨Z194,(R (R Z1362 u31 31) u155 155),(R (R Z2460 u47 47) u176 176),Z3981⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 (R u65 Z1692 65) 98),(R u63 Z2814 63),Z4085⟩,⟨Z715,Z1971,(R u63 Z3139 63),Z715⟩,⟨Z1038,(R Z2220 u123 123),Z3895,Z1038⟩⟩,⟨⟨(R u86 Z287 86),Z1401,(R u34 (R u18 Z2551 18) 34),Z4023⟩,⟨Z548,Z1770,(R Z2933 u185 185),Z4108⟩,⟨Z782,Z2025,(R u63 Z3270 63),Z782⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2253,Z3918,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨Z333,(R (R Z1469 u31 31) u157 157),(R (R Z2646 u119 119) u123 123),Z4044⟩,⟨Z607,(R u98 Z1828 98),(R u126 Z2997 126),Z4139⟩,⟨Z814,(R u45 Z2083 45),Z3489,Z814⟩,⟨(R (R Z1181 u95 95) u119 119),(R u45 Z2281 45),Z3937,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1192,(R u45 Z2295 45),Z3944⟩,⟨(R Z348 u79 79),(R (R Z1494 u94 94) u95 95),Z2681,Z4050⟩,⟨Z613,(R u98 Z1839 98),(R u63 Z3024 63),Z4153⟩,⟨Z820,(R Z2115 u109 109),Z3553,Z820⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1283 u81 81) u90 90),(R u126 Z2374 126),(R Z3966 u79 79)⟩,⟨(R u65 Z443 65),(R (R Z1653 u94 94) u95 95),(R (R Z2750 u119 119) u125 125),Z4070⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1922 34),Z3112,(R (R Z666 u79 79) u109 109)⟩,⟨Z941,Z2180,Z3773,Z941⟩⟩,⟨⟨(R u65 Z227 65),Z1369,(R u111 Z2468 111),Z3995⟩,⟨Z519,(R u34 Z1726 34),(R u63 Z2823 63),Z4093⟩,⟨(R Z723 u94 94),(R (R Z1984 u47 47) u167 167),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),(R Z723 u94 94)⟩,⟨(R u86 Z1058 86),Z2229,Z3902,(R u86 Z1058 86)⟩⟩,⟨⟨Z309,Z1413,Z2613,(R Z4030 u120 120)⟩,⟨(R Z564 u79 79),Z1789,Z2948,Z4115⟩,⟨Z787,Z2044,Z3317,Z787⟩,⟨Z1139,Z2258,Z3924,Z1139⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u86 Z1211 86),(R (R (R u45 Z2299 45) u47 47) u173 173),Z3949⟩,⟨Z396,(R (R Z1499 u95 95) u125 125),Z2700,Z4054⟩,⟨Z617,Z1852,(R u63 Z3031 63),(R Z4158 u120 120)⟩,⟨(R Z825 u79 79),(R u98 Z2148 98),Z3632,(R Z825 u79 79)⟩⟩,⟨⟨Z139,(R u18 Z1299 18),(R u127 (R u111 Z2416 111) 127),(R Z3970 u79 79)⟩,⟨(R u65 Z450 65),(R (R Z1657 u95 95) u128 128),(R (R Z2778 u22 22) u62 62),(R Z4075 u120 120)⟩,⟨Z671,(R u98 Z1938 98),(R (R Z3119 u123 123) u128 128),Z671⟩,⟨Z963,(R (R Z2195 u47 47) u171 171),Z3823,Z963⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1389 u95 95) u123 123),Z2499,Z4013⟩,⟨Z529,(R u98 Z1735 98),(R Z2880 u184 184),Z4097⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R u111 Z2002 111),(R u63 Z3233 63),(R (R (R Z749 u31 31) u47 47) u143 143)⟩,⟨Z1065,Z2235,Z3907,Z1065⟩⟩,⟨⟨Z317,Z1430,Z2623,Z4035⟩,⟨(R Z590 u140 140),Z1795,(R Z2962 u123 123),(R Z4120 u120 120)⟩,⟨Z791,(R Z2061 u120 120),Z3327,Z791⟩,⟨(R (R Z1153 u31 31) u151 151),Z2265,Z3928,(R (R Z1153 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1235,(R u45 Z2330 45),Z3955⟩,⟨Z403,(R (R Z1525 u22 22) u62 62),(R Z2724 u181 181),Z4060⟩,⟨(R u45 Z628 45),(R u45 Z1867 45),Z3071,(R Z4163 u120 120)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2157 98),Z3639,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),Z1351,(R (R Z2456 u47 47) u176 176),(R (R Z3977 u79 79) u120 120)⟩,⟨Z486,(R u34 (R u1 Z1668 1) 34),(R u126 (R u86 Z2799 86) 126),Z4080⟩,⟨Z702,(R u98 Z1949 98),(R u63 (R u45 Z3136 45) 63),Z702⟩,⟨(R u18 Z972 18),(R u111 Z2207 111),Z3854,(R u18 Z972 18)⟩⟩,⟨⟨Z275,Z1394,(R (R Z2537 u81 81) u114 114),Z4020⟩,⟨Z542,Z1746,Z2912,Z4103⟩,⟨Z779,Z2019,(R u63 Z3241 63),Z779⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2242,(R Z3914 u120 120),(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨Z329,(R (R Z1444 u84 84) u90 90),(R (R Z2641 u119 119) u123 123),Z4039⟩,⟨Z598,(R u34 Z1815 34),(R Z2991 u62 62),Z4136⟩,⟨Z795,(R u45 Z2070 45),Z3417,Z795⟩,⟨(R (R Z1177 u95 95) u119 119),Z2269,Z3934,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1274,Z2368,Z3959⟩,⟨(R u65 Z434 65),(R (R Z1629 u31 31) u160 160),Z2736,Z4065⟩,⟨(R u45 Z633 45),(R Z1900 u109 109),(R Z3093 u188 188),(R u45 Z633 45)⟩,⟨(R u18 Z898 18),Z2166,Z3651,(R u18 Z898 18)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1363 u31 31) u155 155),(R u111 Z2462 111),Z3983⟩,⟨Z512,(R u98 (R u65 Z1694 65) 98),(R u63 Z2815 63),Z4086⟩,⟨(R Z718 u94 94),Z1974,(R u63 (R u45 Z3140 45) 63),(R Z718 u94 94)⟩,⟨(R u86 Z1051 86),Z2223,Z3896,(R u86 Z1051 86)⟩⟩,⟨⟨Z288,Z1404,(R u34 (R u18 Z2557 18) 34),Z4025⟩,⟨Z554,Z1778,(R Z2935 u185 185),Z4109⟩,⟨Z783,Z2028,(R u63 Z3271 63),Z783⟩,⟨(R (R u86 Z1126 86) u94 94),Z2254,(R Z3919 u79 79),(R (R u86 Z1126 86) u94 94)⟩⟩,⟨⟨Z336,(R (R Z1470 u31 31) u157 157),Z2647,Z4045⟩,⟨Z608,(R u98 Z1829 98),(R u126 Z3003 126),Z4141⟩,⟨Z815,Z2093,Z3493,Z815⟩,⟨Z1182,(R u45 Z2283 45),Z3938,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1200,(R u45 Z2296 45),Z3945⟩,⟨(R Z350 u79 79),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z2695 u84 84) u114 114) u120 120),Z4051⟩,⟨Z614,(R u98 Z1840 98),(R u63 Z3025 63),(R Z4154 u120 120)⟩,⟨Z821,(R u34 Z2128 34),Z3582,Z821⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1285 u81 81) u90 90),(R u126 Z2375 126),(R Z3967 u79 79)⟩,⟨(R u65 Z446 65),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2752 u119 119) u125 125),Z4071⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1932 98),Z3113,(R (R Z667 u79 79) u109 109)⟩,⟨Z960,Z2186,Z3793,Z960⟩⟩,⟨⟨(R u65 Z231 65),Z1370,(R u111 Z2470 111),Z4005⟩,⟨Z522,(R u34 (R Z1729 u2 2) 34),(R u63 Z2824 63),Z4094⟩,⟨(R (R Z746 u47 47) u143 143),(R u111 Z1989 111),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),(R (R Z746 u47 47) u143 143)⟩,⟨(R u86 Z1059 86),Z2230,Z3903,(R u86 Z1059 86)⟩⟩,⟨⟨Z310,Z1418,(R Z2615 u179 179),Z4031⟩,⟨Z565,Z1791,(R (R Z2959 u123 123) u125 125),Z4116⟩,⟨Z788,Z2052,Z3318,Z788⟩,⟨Z1145,Z2259,Z3925,Z1145⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1216,(R (R (R u45 Z2300 45) u47 47) u173 173),Z3950⟩,⟨Z400,Z1501,Z2716,Z4056⟩,⟨Z618,(R u45 Z1854 45),(R u63 Z3035 63),Z4159⟩,⟨(R Z826 u79 79),(R u98 Z2151 98),Z3633,(R Z826 u79 79)⟩⟩,⟨⟨Z172,Z1341,(R u127 (R u111 Z2425 111) 127),(R Z3972 u79 79)⟩,⟨(R u65 Z452 65),Z1659,(R u126 Z2787 126),Z4076⟩,⟨Z681,(R u98 Z1942 98),(R (R Z3120 u123 123) u128 128),Z681⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2196 u47 47) u171 171),Z3843,(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1390 u95 95) u123 123),Z2511,Z4017⟩,⟨Z530,(R u98 Z1736 98),(R Z2881 u184 184),Z4098⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R Z2007 u119 119),(R u63 Z3234 63),(R (R (R Z750 u31 31) u47 47) u143 143)⟩,⟨Z1069,Z2236,Z3909,Z1069⟩⟩,⟨⟨Z318,Z1439,Z2624,Z4036⟩,⟨Z593,Z1798,(R (R Z2964 u123 123) u125 125),Z4121⟩,⟨Z792,(R Z2062 u120 120),Z3328,Z792⟩,⟨(R (R Z1154 u31 31) u151 151),Z2266,Z3929,(R (R Z1154 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1248,(R u45 Z2331 45),Z3956⟩,⟨Z404,Z1606,(R Z2726 u181 181),(R Z4061 u120 120)⟩,⟨Z630,Z1881,Z3079,Z4165⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2160 98),Z3641,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1356,(R (R Z2458 u47 47) u176 176),(R Z3978 u79 79)⟩,⟨Z498,(R u34 (R u1 Z1669 1) 34),(R u63 Z2808 63),Z4081⟩,⟨Z704,Z1955,(R u63 Z3137 63),Z704⟩,⟨(R u18 Z985 18),(R u111 Z2209 111),Z3866,(R u18 Z985 18)⟩⟩,⟨⟨(R u86 Z276 86),Z1399,(R (R Z2538 u81 81) u114 114),Z4021⟩,⟨Z546,Z1763,Z2919,Z4105⟩,⟨Z780,Z2020,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z780⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2247,Z3915,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨Z330,(R (R Z1446 u84 84) u90 90),(R (R Z2642 u119 119) u123 123),Z4041⟩,⟨Z600,(R u98 Z1826 98),(R u126 Z2992 126),(R Z4137 u120 120)⟩,⟨Z796,(R u45 Z2076 45),Z3418,Z796⟩,⟨(R (R Z1179 u95 95) u119 119),Z2271,Z3935,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1277,(R u126 Z2369 126),(R Z3963 u79 79)⟩,⟨(R u65 Z437 65),(R (R Z1630 u31 31) u160 160),Z2745,Z4066⟩,⟨(R u45 Z634 45),(R Z1903 u109 109),(R Z3094 u188 188),(R u45 Z634 45)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2170,Z3726,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1364 u31 31) u155 155),(R u111 Z2463 111),Z3985⟩,⟨Z513,(R u98 (R u65 Z1695 65) 98),(R u63 Z2817 63),Z4089⟩,⟨Z719,(R (R Z1979 u47 47) u167 167),(R u126 Z3220 126),Z719⟩,⟨(R u86 Z1052 86),Z2224,(R Z3897 u79 79),(R u86 Z1052 86)⟩⟩,⟨⟨(R u86 Z289 86),Z1407,(R u34 (R u18 Z2560 18) 34),Z4026⟩,⟨Z558,Z1779,(R Z2938 u185 185),(R Z4110 u120 120)⟩,⟨Z784,Z2029,(R u63 Z3272 63),Z784⟩,⟨Z1129,Z2255,Z3920,Z1129⟩⟩,⟨⟨Z342,(R (R Z1471 u31 31) u157 157),Z2652,(R Z4046 u120 120)⟩,⟨Z610,(R u98 Z1836 98),(R (R Z3015 u90 90) u114 114),(R Z4145 u120 120)⟩,⟨Z816,Z2100,Z3495,Z816⟩,⟨Z1187,(R u45 Z2284 45),(R Z3940 u79 79),Z1187⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
