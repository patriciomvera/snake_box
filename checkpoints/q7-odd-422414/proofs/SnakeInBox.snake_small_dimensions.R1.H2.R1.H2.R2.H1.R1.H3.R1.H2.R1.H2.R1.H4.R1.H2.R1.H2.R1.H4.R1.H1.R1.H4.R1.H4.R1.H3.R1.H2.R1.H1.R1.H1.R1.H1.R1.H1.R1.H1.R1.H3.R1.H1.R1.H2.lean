import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2576111 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16644595832) (lf 155655) (lf 155655)) (lf 11879653543) (lf 122609439662223) (lf 2039929)) (node (lf 43433863667727) (lf 26941189333009) (lf 1777753) (lf 3342661)) (node (lf 1253401) (lf 66524279136297) (lf 4722803383716721393744) (lf 128653061865496)) (node (lf 53328528744465) (lf 98531217785703672605851654) (lf 58830516477995) (lf 13087653934))) (node (node (node (lf 11208302727) (lf 917590) (lf 11208302727) (lf 11208302727)) (lf 96218878664843) (lf 62128917192777) (lf 8255266907)) (node (lf 79724190736521) (lf 864788446912544936) (lf 123709622493337) (lf 3342697)) (node (lf 972865490711134344) (lf 102816351084699) (lf 1013430876934635680) (lf 128653330300956)) (node (lf 319523) (lf 5973286921) (lf 1062978719843958954) (lf 12214517814))) (node (node (node (lf 92919001391241) (lf 15436914790) (lf 92919001391241) (lf 92919001391241)) (lf 7315234859) (lf 1008921229322158224) (lf 8658034801)) (node (lf 10403094675) (lf 12550824083) (lf 4501428942933745811482) (lf 9663922192)) (node (lf 3394345040695296950284) (lf 35738222010417) (lf 65427989127207) (lf 15435874334)) (node (lf 1876149) (lf 58829979607051) (lf 1076488969238724782) (lf 12483076154))) (node (node (lf 13624369291) (lf 97318524510375) (lf 14832804051) (lf 3260709)) (node (lf 117110136316053) (lf 531455546046693398) (lf 1008927826794610844) (lf 85772107743256)) (node (lf 18144022470673) (lf 11953940565911115726914) (lf 1071984270166769830) (lf 737315)) (node (lf 127004935774343) (lf 13758980237) (lf 1675403389523623988) (lf 12885819456)))) (node (node (node (node (lf 1335431) (lf 13825253454) (lf 1335431) (lf 1335431)) (lf 15637815465) (lf 8781650092566125297806) (lf 70926621024313)) (node (lf 113809185431687) (lf 35737416605713) (lf 53332287348809) (lf 3342663)) (node (lf 3246879176145877778452) (lf 66524279119897) (lf 123710025212121) (lf 10940022812)) (node (lf 106113677893785) (lf 127007083520135) (lf 549497984988561450) (lf 123156980039726))) (node (node (node (lf 13355835527) (lf 1876058) (lf 13355835527) (lf 13355835527)) (lf 129204227498123) (lf 101553901350691461298487368) (lf 16376496348)) (node (lf 6493974569610265067656) (lf 32439284441139) (lf 136904298930329) (lf 3309941)) (node (lf 17044376608779) (lf 102816283967642) (lf 15772475619) (lf 11677319198)) (node (lf 1368227) (lf 13490512009) (lf 13429734148748914294828) (lf 15369420854))) (node (node (node (lf 1138699) (lf 1876080) (lf 1138699) (lf 1138699)) (lf 7315365933) (lf 47834460741651) (lf 8657969217)) (node (lf 12013723795) (lf 7852171315) (lf 53332555817037) (lf 102264245534736)) (node (lf 121506572230805) (lf 1581232) (lf 531481937547149350) (lf 11677319203)) (node (lf 56628003282983) (lf 129206509461643) (lf 508966138500743216) (lf 12483166266))) (node (node (lf 42333143965709) (lf 131403519221927) (lf 16443449557) (lf 3211559)) (node (lf 1237015) (lf 12282380454) (lf 6510338127) (lf 100065759117336)) (node (lf 35736342749209) (lf 1679561) (lf 62129454243913) (lf 15435874339)) (node (lf 127005875298439) (lf 15906611405) (lf 2007253) (lf 704579)))) (node (node (node (node (lf 1597579) (lf 13825343566) (lf 1597579) (lf 1597579)) (lf 58827026571307) (lf 44535523155985) (lf 4722911483303528431672)) (node (lf 927820697673220230) (lf 62126769446929) (lf 66526426882073) (lf 3162451)) (node (lf 119307280507029) (lf 66524279021593) (lf 123710025179297) (lf 105563585773596)) (node (lf 123708011454621) (lf 1035941177349128326) (lf 130307900334283) (lf 128654538260526))) (node (node (node (lf 7305658333200028598407) (lf 16643981402) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167022219) (lf 114912858316945) (lf 16376496348)) (node (lf 7674638256168252850312) (lf 102816619602099) (lf 1117015867454554264) (lf 3309943)) (node (lf 50031738740763) (lf 33539064504349) (lf 893029) (lf 548894)) (node (lf 10773348927599370633250) (lf 14564270217) (lf 15906480301) (lf 136351656640566))) (node (node (node (lf 9597722763) (lf 15435956326) (lf 9597722763) (lf 9597722763)) (lf 15906250925) (lf 116562394103954) (lf 3187075)) (node (lf 14161436819) (lf 12148170901) (lf 12839352759550854397980) (lf 9664380944)) (node (lf 720662262378037388) (lf 581699) (lf 128108608643239) (lf 12482723875)) (node (lf 56628540137479) (lf 5436448843) (lf 16443400371) (lf 113262583201856))) (node (node (lf 918828891648401546) (lf 1071953480082866318) (lf 16443416725) (lf 3277107)) (node (lf 47830836387863) (lf 100617260679318) (lf 6376087583) (lf 13087473688)) (node (lf 53330676293663) (lf 1876173) (lf 136904835915945) (lf 917539)) (node (lf 1384489) (lf 423382350740144198) (lf 16443416757) (lf 15033983072)))) (node (node (node (node (lf 4764803079) (lf 827478) (lf 4764803079) (lf 4764803079)) (lf 58827026554891) (lf 62127843434513) (lf 16712106216)) (node (lf 44533509398537) (lf 97318524493969) (lf 66526963769417) (lf 3309923)) (node (lf 720660063086346376) (lf 67623924949035) (lf 1013431976714764496) (lf 10469720092)) (node (lf 123708011454609) (lf 5973352521) (lf 129207851638955) (lf 105565330604086))) (node (node (node (lf 40133852274697) (lf 128657893703776) (lf 40133852274697) (lf 40133852274697)) (lf 8633913991695749628042) (lf 123709085556881) (lf 1007711)) (node (lf 5570224147) (lf 12148170899) (lf 67626206978123) (lf 3277185)) (node (lf 102264984453258) (lf 11658630518499585720364) (lf 1941733) (lf 737310)) (node (lf 1417385) (lf 50033081294923) (lf 16040943791) (lf 113262180548666))) (node (node (node (lf 10403045515) (lf 16643981424) (lf 10403045515) (lf 10403045515)) (lf 26391433527334) (lf 7852466261) (lf 3350935)) (node (lf 86321931657363) (lf 1499191) (lf 123709890863261) (lf 126453501706256)) (node (lf 990878240020267148) (lf 1630403) (lf 1071984270166999238) (lf 1597603)) (node (lf 96218610196615) (lf 6241755149) (lf 16376283314) (lf 12885729344))) (node (node (lf 43432789811215) (lf 35737416622125) (lf 4353854988144777773126) (lf 3195205)) (node (lf 100615582834835) (lf 35737953558569) (lf 15101321423) (lf 123155503644696)) (node (lf 35736342732817) (lf 47834058006599) (lf 1049465172316979368) (lf 100067235512366)) (node (lf 3288670217) (lf 122609573945543) (lf 7986798679) (lf 15705071722))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13825130574) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11342766217) (lf 8781650092566125297862) (lf 66528440295481)) (node (lf 96216999387275) (lf 35737416622097) (lf 53332287348821) (lf 3162439)) (node (lf 31337759301653) (lf 66524279136281) (lf 4722803383716721393696) (lf 10201464856)) (node (lf 53330676293657) (lf 98531217821732469624815622) (lf 549498535348551754) (lf 113261375242286))) (node (node (node (lf 13355786375) (lf 16643981398) (lf 13355786375) (lf 13355786375)) (lf 129204361732267) (lf 53331750363153) (lf 8255266875)) (node (lf 114908697043081) (lf 797232803100295312) (lf 136903762026649) (lf 3244397)) (node (lf 972865490711117960) (lf 12550815914) (lf 1859683) (lf 10469900316)) (node (lf 352291) (lf 14027399367) (lf 1071985919098699946) (lf 12214550582))) (node (node (node (lf 110511187435657) (lf 15704342629) (lf 110511187435657) (lf 110511187435657)) (lf 4094042157) (lf 1008921229187940496) (lf 8658034785)) (node (lf 12013707411) (lf 6863008549520194945170) (lf 4501428942383386017818) (lf 10939924496)) (node (lf 3394471143134332141588) (lf 576496490458316832) (lf 57731273252903) (lf 15704342558)) (node (lf 1026919682631073954) (lf 129206509478091) (lf 62129454063665) (lf 15369453626))) (node (node (lf 13624500363) (lf 97318524510351) (lf 16443416787) (lf 3309861)) (node (lf 954848893111279762) (lf 531455546046595094) (lf 1826911) (lf 10200793112)) (node (lf 35736342749213) (lf 1646787) (lf 1071983720075411622) (lf 1335386)) (node (lf 100617059360903) (lf 14832771277) (lf 2040053) (lf 136352327729216)))) (node (node (node (node (lf 1597575) (lf 15369617486) (lf 1597575) (lf 1597575)) (lf 15637749897) (lf 8781650092566125265038) (lf 66527500640313)) (node (lf 113811198713999) (lf 62126769446957) (lf 66526963769431) (lf 3211601)) (node (lf 3246879176145877778440) (lf 35737953443865) (lf 123710025212113) (lf 95667980976156)) (node (lf 123705863938201) (lf 127007486173319) (lf 131407546245347) (lf 11677769774))) (node (node (node (lf 11208417415) (lf 15435874394) (lf 11208417415) (lf 11208417415)) (lf 102816082649227) (lf 101553310987325458780586000) (lf 1999084)) (node (lf 7674566190327676371080) (lf 32439284424723) (lf 136903761928345) (lf 3342709)) (node (lf 32437673631771) (lf 35738222026805) (lf 8634112179769926238370) (lf 12214255646)) (node (lf 1400995) (lf 14564335817) (lf 15906726093) (lf 126456051843126))) (node (node (node (lf 2885804043) (lf 16643981413) (lf 2885804043) (lf 2885804043)) (lf 11879686315) (lf 50033618214931) (lf 8657838145)) (node (lf 14161207443) (lf 4094107701) (lf 53332555816989) (lf 105562780467216)) (node (lf 121506572230797) (lf 1581216) (lf 531481387455791142) (lf 11678277678)) (node (lf 30239724199943) (lf 927853687049044106) (lf 576522881958805552) (lf 136351925076026))) (node (node (lf 86321394720907) (lf 131403384971431) (lf 14564368533) (lf 3162411)) (node (lf 17044108140563) (lf 12282380438) (lf 6510338079) (lf 102264782405656)) (node (lf 53328528793625) (lf 1745097) (lf 108807456308923179341512744) (lf 15436374118)) (node (lf 6715398561535624495238) (lf 15906480269) (lf 2007221) (lf 1597526)))) (node (node (node (node (lf 1335443) (lf 136353267253326) (lf 1335443) (lf 1335443)) (lf 58826892337163) (lf 44535523123217) (lf 4722911483302723125304)) (node (lf 927837190347636870) (lf 106114751783085) (lf 66526963769429) (lf 3244381)) (node (lf 119307817394327) (lf 1531963) (lf 123710025113761) (lf 13087506460)) (node (lf 106113677861009) (lf 1646665) (lf 130307900334251) (lf 11677859886))) (node (node (node (lf 1122313) (lf 15033213024) (lf 1122313) (lf 1122313)) (lf 6862972516324592599178) (lf 123709085573321) (lf 1056891)) (node (lf 7674638256168252833928) (lf 100617462112403) (lf 1117012018828214424) (lf 3342711)) (node (lf 102814874558611) (lf 33539064438813) (lf 958565) (lf 1597470)) (node (lf 1384611) (lf 15638012041) (lf 1067481769849749676) (lf 105565599039546))) (node (node (node (lf 10403029131) (lf 136354877866086) (lf 10403029131) (lf 10403029131)) (lf 15906218125) (lf 1744981) (lf 3285391)) (node (lf 15944596496403) (lf 16443154611) (lf 15101305045) (lf 9664413712)) (node (lf 8117288054694580748428) (lf 614467) (lf 131407277777063) (lf 12483584058)) (node (lf 88859811084653856798556166) (lf 6241787981) (lf 15235440819) (lf 12885606464))) (node (node (lf 918828892453707914) (lf 1071953480082833550) (lf 65426915254355) (lf 3277117)) (node (lf 47832447000599) (lf 35737953558581) (lf 6376054863) (lf 113259898847256)) (node (lf 18143888220177) (lf 1876181) (lf 128108608430249) (lf 1335408)) (node (lf 3288670247) (lf 423382350740144142) (lf 8121147495) (lf 1876163)))) (node (node (node (node (lf 2617368583) (lf 1876054) (lf 2617368583) (lf 2617368583)) (lf 90068884478223274941366282) (lf 62128917192781) (lf 16712106200)) (node (lf 1771031555610981269512) (lf 106114751783057) (lf 53332287234073) (lf 3342691)) (node (lf 7969714099905612644488) (lf 549472143847866394) (lf 1013431976714764448) (lf 123155772080156)) (node (lf 864779649611399312) (lf 7047094345) (lf 1071986469458690250) (lf 12214362166))) (node (node (node (lf 84122371432583) (lf 15033303136) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 123709085524113) (lf 70376932425822)) (node (lf 5570453523) (lf 102816619585683) (lf 67626072694859) (lf 3309953)) (node (lf 1286173) (lf 11658617006051033448476) (lf 2007269) (lf 15033171998)) (node (lf 1482921) (lf 58829174317131) (lf 16040911055) (lf 12482953274))) (node (node (lf 11476787339) (lf 26391433527310) (lf 7852499029) (lf 3178789)) (node (lf 99516071190675) (lf 31339772796967) (lf 15101304989) (lf 128652524994576)) (node (lf 990879889489035404) (lf 1663171) (lf 1071984270166999206) (lf 13825761358)) (node (lf 127005338443943) (lf 14027432139) (lf 134155586912434) (lf 15369502784))) (node (node (lf 43433863553039) (lf 26941189365777) (lf 4353854988144777773078) (lf 3227973)) (node (lf 100615582834823) (lf 35737953558553) (lf 15034212558) (lf 10201374744)) (node (lf 53328528777233) (lf 56630687899719) (lf 1117020815994978472) (lf 102266258800686)) (node (lf 7046832169) (lf 122609439695047) (lf 7986798647) (lf 917571))))) (node (node (node (node (node (lf 1138823) (lf 13825163342) (lf 1138823) (lf 1138823)) (lf 15637749927) (lf 8191291231262545068174) (lf 66528440164409)) (node (lf 113809185431691) (lf 62126769446959) (lf 66526426882133) (lf 3211591)) (node (lf 31337759301641) (lf 35737953542169) (lf 4722803383716721328160) (lf 136349643374616)) (node (lf 53330676293649) (lf 127007486189767) (lf 549498535348551722) (lf 11677646894))) (node (node (node (lf 10134610055) (lf 15033172058) (lf 10134610055) (lf 10134610055)) (lf 102815948431499) (lf 62127843385361) (lf 8255135803)) (node (lf 114910844559501) (lf 864788446778294416) (lf 136904298930377) (lf 3309933)) (node (lf 1269787) (lf 12550815898) (lf 13060754226330580041762) (lf 136349911810076)) (node (lf 417827) (lf 14564270279) (lf 1941613) (lf 123157516910646))) (node (node (node (lf 110512261243017) (lf 15705350250) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 1728595) (lf 8658034753)) (node (lf 14161191059) (lf 1482805) (lf 1810525) (lf 95667175669776)) (node (lf 121506840682651) (lf 576496490458251296) (lf 531481937547378758) (lf 917534)) (node (lf 1368103) (lf 113813212455051) (lf 576522881959002192) (lf 126456320278586))) (node (node (lf 15944059559947) (lf 131403519221931) (lf 14295916693) (lf 3326245)) (node (lf 954862087250813074) (lf 531454995955236886) (lf 6510338139) (lf 10939990040)) (node (lf 53328528793629) (lf 1679555) (lf 1908841) (lf 15033172003)) (node (lf 127005875364007) (lf 15906513101) (lf 16712114389) (lf 13825065027)))) (node (node (node (node (lf 1204363) (lf 126457662455886) (lf 1204363) (lf 1204363)) (lf 1400875) (lf 8781650092016033906830) (lf 4722911483303528562776)) (node (lf 113811198697611) (lf 35737416572945) (lf 53332287348761) (lf 3244369)) (node (lf 3246879176145877762056) (lf 66524816023593) (lf 123710025212065) (lf 100066027552796)) (node (lf 106113677893777) (lf 927851487757353094) (lf 131407546245323) (lf 15369355310))) (node (node (node (lf 13355901063) (lf 15704342618) (lf 13355901063) (lf 13355901063)) (lf 129205167055019) (lf 101553901283135817486237712) (lf 1999068)) (node (lf 7674638247921714299016) (lf 11289650596080848748562) (lf 1117015867454554312) (lf 3162487)) (node (lf 50029859676187) (lf 35738222026797) (lf 827491) (lf 12482723870)) (node (lf 1466531) (lf 15638077641) (lf 15906726061) (lf 128655075131446))) (node (node (node (lf 5033517067) (lf 16644874360) (lf 5033517067) (lf 5033517067)) (lf 11611234445) (lf 12470404363979179180050) (lf 14167680478939081080896)) (node (lf 12013756563) (lf 7852204085) (lf 51133398229021) (lf 13087408144)) (node (lf 121506840682645) (lf 12953452704) (lf 131407277777123) (lf 12214255651)) (node (lf 56628540203047) (lf 1053954476615417994) (lf 576522881690370096) (lf 12885450816))) (node (node (lf 95118293082253) (lf 792729753094504590) (lf 16443482325) (lf 3309867)) (node (lf 17044108140551) (lf 100617260679318) (lf 6376087639) (lf 105563317338136)) (node (lf 35736342749201) (lf 1876169) (lf 108807751456828358694338600) (lf 15704342563)) (node (lf 8486285992611741450374) (lf 1695823) (lf 16712114389) (lf 737347)))) (node (node (node (node (lf 1597587) (lf 737366) (lf 1597587) (lf 1597587)) (lf 32438747488267) (lf 62128917192783) (lf 136905641238745)) (node (lf 1187857) (lf 97318524526737) (lf 53332287332377) (lf 3318163)) (node (lf 119307280507017) (lf 67624059232307) (lf 123709890961569) (lf 113260167282716)) (node (lf 123705863905425) (lf 5436416071) (lf 130307900137643) (lf 136351119769646))) (node (node (node (lf 13745036271623) (lf 15369764960) (lf 13745036271623) (lf 13745036271623)) (lf 8633859947400709554314) (lf 114912858284177) (lf 1056887)) (node (lf 1204243) (lf 12282405043) (lf 1117015867454455960) (lf 3187075)) (node (lf 102814874558603) (lf 35738221977629) (lf 1876195) (lf 13825064990)) (node (lf 1417379) (lf 8560262142083443769480) (lf 16040943847) (lf 12482797626))) (node (node (node (lf 11476770955) (lf 15704391786) (lf 11476770955) (lf 11476770955)) (lf 1062946280693907596) (lf 5973385299) (lf 3293443)) (node (lf 29139004497941) (lf 16443154581) (lf 123709890928797) (lf 123154966773776)) (node (lf 990879889489084564) (lf 680003) (lf 128108608413863) (lf 12885426211)) (node (lf 88859811120682653817520134) (lf 7315529805) (lf 16376414418) (lf 12885639232))) (node (node (lf 1171471) (lf 1071952929991475342) (lf 65426915254343) (lf 3350935)) (node (lf 47830836371475) (lf 31339772813337) (lf 6376054815) (lf 10201251864)) (node (lf 35736342732825) (lf 1026937276964864194) (lf 136904835670185) (lf 16643981347)) (node (lf 3825541159) (lf 423382350740111374) (lf 8121147479) (lf 15436636262)))) (node (node (node (node (lf 4764852231) (lf 15435874390) (lf 4764852231) (lf 4764852231)) (lf 90068884532266470469812234) (lf 53331750395921) (lf 136905574121688)) (node (lf 2951695242168969052172) (lf 106114751766673) (lf 66526963769369) (lf 3211625)) (node (lf 972865490711134356) (lf 549472143847800858) (lf 1013431976714698912) (lf 15369207836)) (node (lf 1008894837687255184) (lf 5436416009) (lf 1071986469458690218) (lf 13087719478))) (node (node (node (lf 92919001325703) (lf 136354475212896) (lf 92919001325703) (lf 92919001325703)) (lf 3288703019) (lf 941365585509941392) (lf 1958111)) (node (lf 3025491222364862709779) (lf 12550856883) (lf 3468402267056396386330) (lf 83572547584016)) (node (lf 51131384569877) (lf 11658630518499183001628) (lf 1892455) (lf 827422)) (node (lf 1876137) (lf 58829979639883) (lf 16040911023) (lf 12482986042))) (node (node (lf 13624270987) (lf 26391433494542) (lf 7852433429) (lf 3195173)) (node (lf 99516339658901) (lf 252231819058266134) (lf 14832803997) (lf 9664593936)) (node (lf 1318945) (lf 1728707) (lf 8781695141208057757862) (lf 704547)) (node (lf 100616656707719) (lf 14832738507) (lf 15168323762) (lf 126456722931776))) (node (node (lf 25840603750411) (lf 62125695688749) (lf 4353854988144777674774) (lf 3260741)) (node (lf 83573018345606) (lf 66524816023607) (lf 1843297) (lf 15369175064)) (node (lf 53330676293661) (lf 56630687948871) (lf 1925227) (lf 105564793733166)) (node (lf 3825541129) (lf 113813078204559) (lf 7986667575) (lf 1597552))))) (node (node (node (node (node (lf 1204359) (lf 123159127523406) (lf 1204359) (lf 1204359)) (lf 11879653513) (lf 8781587041621250719886) (lf 70926621024345)) (node (lf 96216999387271) (lf 62125695688721) (lf 48934106603545) (lf 3293511)) (node (lf 3246771085906328846344) (lf 66524816023605) (lf 4722803383716452892704) (lf 10469228572)) (node (lf 88521223381137) (lf 113812943986823) (lf 549498535348355114) (lf 11677679662))) (node (node (node (lf 11208351879) (lf 827482) (lf 11208351879) (lf 11208351879)) (lf 129205167038635) (lf 62128917192721) (lf 16443613405)) (node (lf 114910844690577) (lf 1466419) (lf 123709622395033) (lf 3285391)) (node (lf 17044376608787) (lf 12550750362) (lf 13060772240729089523746) (lf 1335326)) (node (lf 811043) (lf 15638012103) (lf 13429720636300764741676) (lf 12214640694))) (node (node (node (lf 900812294115631238) (lf 917605) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094009357) (lf 50033618231379) (lf 8657969249)) (node (lf 10403111059) (lf 4094074931) (lf 53332555817045) (lf 100065222246416)) (node (lf 86322065875085) (lf 576496490189815840) (lf 531481937547378726) (lf 16643981342)) (node (lf 30239724216359) (lf 129206375243915) (lf 576522881959002160) (lf 128655343566906))) (node (node (lf 24740957921293) (lf 97318524477583) (lf 14832836821) (lf 3162407)) (node (lf 954862087519248530) (lf 100617260679318) (lf 6510338135) (lf 95667712540696)) (node (lf 18144022437905) (lf 1745091) (lf 66528037642343) (lf 15033720928)) (node (lf 127005338427527) (lf 14027432077) (lf 16712114357) (lf 13826023502)))) (node (node (node (node (lf 1335435) (lf 128656685744206) (lf 1335435) (lf 1335435)) (lf 32438747504683) (lf 1712209) (lf 4722911483303528562744)) (node (lf 113811198697607) (lf 62126769446953) (lf 66526426882121) (lf 3293521)) (node (lf 88520954929301) (lf 66524816023577) (lf 123710025179345) (lf 102265050841116)) (node (lf 123705863938193) (lf 1035937878814244998) (lf 131407546245291) (lf 126455514972206))) (node (node (node (lf 13356032135) (lf 917594) (lf 13356032135) (lf 13356032135)) (lf 129204361715851) (lf 123709085573325) (lf 1933532)) (node (lf 7674638256168252850316) (lf 11289668610479358230546) (lf 1008925627771322520) (lf 3252619)) (node (lf 50031738724379) (lf 35738222026781) (lf 860261) (lf 12885426206)) (node (lf 1859747) (lf 15638143177) (lf 130307900154029) (lf 12214730806))) (node (node (node (lf 2730307288387953983499) (lf 128658296356966) (lf 2730307288387953983499) (lf 2730307288387953983499)) (lf 15906218155) (lf 14295916691) (lf 3162371)) (node (lf 14161240211) (lf 7852236853) (lf 53332555702301) (lf 113259361976336)) (node (lf 121506572181645) (lf 12953452704) (lf 128108608643271) (lf 12215148598)) (node (lf 56628003266567) (lf 1679437) (lf 16443531443) (lf 13087801408))) (node (node (lf 112710479126669) (lf 1071953480082866342) (lf 14832803989) (lf 3162419)) (node (lf 30238650343447) (lf 12282282134) (lf 6376087631) (lf 10201096216)) (node (lf 53328528793617) (lf 1745101) (lf 136904835915977) (lf 15704809578)) (node (lf 8486322021408760414342) (lf 44535523139655) (lf 16712114357) (lf 1597530)))) (node (node (node (node (lf 873787397950750854) (lf 15033172054) (lf 873787397950750854) (lf 873787397950750854)) (lf 58827831894059) (lf 53331750412305) (lf 136905574121688)) (node (lf 44531361882121) (lf 106114751783081) (lf 66526426865689) (lf 3162467)) (node (lf 119307280490633) (lf 67624059232299) (lf 123709890896033) (lf 10469687324)) (node (lf 123708011454617) (lf 4899528713) (lf 131407411962027) (lf 102266795671606))) (node (node (node (lf 22541666230281) (lf 126458870415456) (lf 22541666230281) (lf 22541666230281)) (lf 8633913990596238000266) (lf 123709085573265) (lf 1007735)) (node (lf 3422740499) (lf 12550840499) (lf 67626206978131) (lf 3219847)) (node (lf 85772310036618) (lf 35738221912093) (lf 1908965) (lf 704542)) (node (lf 1482915) (lf 1663051) (lf 16040943823) (lf 13087752250))) (node (node (node (lf 13624254603) (lf 136355146301546) (lf 13624254603) (lf 13624254603)) (lf 1433647) (lf 6241820755) (lf 3326211)) (node (lf 46731190542357) (lf 134152566751380) (lf 15101305037) (lf 15369109520)) (node (lf 990879889489084556) (lf 811075) (lf 131407143526567) (lf 12886237248)) (node (lf 100617059377319) (lf 7315628109) (lf 16376414386) (lf 123158187999296))) (node (node (lf 25840603766799) (lf 1450033) (lf 65426781003847) (lf 3178821)) (node (lf 47832447049751) (lf 66524279136309) (lf 6375989279) (lf 10201284632)) (node (lf 53328528777241) (lf 1630279) (lf 1117020816129425576) (lf 16644333688)) (node (lf 3825606697) (lf 423381800648753166) (lf 8121147447) (lf 15704342595)))) (node (node (node (node (lf 4764917767) (lf 15704342614) (lf 4764917767) (lf 4764917767)) (lf 102816082665643) (lf 62127843418129) (lf 16712007896)) (node (lf 2951695242168969052168) (lf 106114751733905) (lf 136904298930389) (lf 3309929)) (node (lf 972861642219094152) (lf 549471593488007194) (lf 1013431976446263456) (lf 126454307012636)) (node (lf 1008911880453062800) (lf 7047159881) (lf 1071986469458493610) (lf 113261912113206))) (node (node (node (lf 110511187370119) (lf 15435874405) (lf 110511187370119) (lf 110511187370119)) (lf 4094009387) (lf 1008921229322190992) (lf 1949918)) (node (lf 10134659219) (lf 12282388627) (lf 4501428942933745877018) (lf 85771570872336)) (node (lf 2213753419977885646860) (lf 1581121) (lf 65427989127239) (lf 1875998)) (node (lf 1482925) (lf 50033081278475) (lf 16040714415) (lf 123157785346106))) (node (node (lf 11476885643) (lf 25841342136334) (lf 14564368595) (lf 3227941)) (node (lf 117108525703317) (lf 531455546046693414) (lf 14832738461) (lf 136349106503696)) (node (lf 18144022470681) (lf 1859779) (lf 1044962122311188646) (lf 1335382)) (node (lf 127005875314855) (lf 15906480331) (lf 2007157) (lf 128655746220096))) (node (node (lf 25840603750407) (lf 35737416622121) (lf 4353854987594686316566) (lf 3293509)) (node (lf 100065692762246) (lf 31339772715033) (lf 53332555800657) (lf 126454038577176)) (node (lf 35736342700049) (lf 47834057990151) (lf 67627280850987) (lf 11677491246)) (node (lf 7046897705) (lf 122609439694991) (lf 13798705064517816729654) (lf 16643981379))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x216e36a82870f11 0x217614382910ef9 0x217436282850d95 0xd441ab854490bb) (w 0x21861d5837490bf 0x1732431c5f30a89 0x1dc12d486590ba 0x21a6141834690cf)) (q (w 0x20f22a5c1cd0a95 0xd12435c8370ace 0x1274381486d865e 0x1022437c8591076) (w 0xa441a348718862 0x21d6294855890e7 0x21de2b385f30c19 0x5c443cc4eb0a0d))) (q (q (w 0x21f6312863a90f7 0x21fe42884270db1 0x22063a284270d81 0x151a441c5f30c75) (w 0xd7c2cd4885838a 0x8142bd488786b6 0x10c421a83749113 0x1a8e35786a29117)) (q (w 0x19ea32fc5a70cbe 0x169e1b085a70d46 0x962351c22d04e9 0x78c177488d839a) (w 0xaf4191488f81f6 0x224e14283469123 0x225641784cb0e45 0x225e21381810a0d)))) (q (q (q (w 0x226631086230f79 0x226e2f985f51039 0x226c42985f91045 0x1e542fa8784913b) (w 0x17d42fe87b0913f 0x208c2fb87a09143 0x17dc3d548a39142 0x17ec42948a58be6)) (q (w 0x2192452c8a50f62 0x13ac39c48658ace 0x13c439d48a789ca 0x96a453c8a7104a) (w 0x1ca439688a9842e 0x5c40b686d49157 0x22be2458506915b 0xd1c283860b0b99))) (q (q (w 0x6b416080168c17 0x19be35a866e9163 0xab60d882ad0cb6 0x184a459c28504b1) (w 0x1742cf48b58ace 0x93c31548b784e2 0x22ee357867a9173 0x176245ec1e50ab5)) (q (w 0x1d7c00b48bf8bc6 0x192c39748c18fd6 0x230e0c581890e76 0x1ce2462c4eb0a09) (w 0x1d8c00b48c789da 0x4cc09a87638fde 0x1d5c00b48c98f7a 0x1fc400b47578f9e))))) (q (q (q (q (w 0x1d4c00b47678ece 0x196434047538f6e 0xdd2465c66506c2 0x147c26b84d30866) (w 0x10bc28e48cd8a36 0x129c250837509ae 0xdd2467c4f9119a 0xd32468c4d709a6)) (q (w 0x2052469c62f04a2 0x18fa46ac4ef09e6 0x10bc1ba48d78b7e 0x236e3ed87d111b3) (w 0x235439a84f51005 0x14e429d862891ab 0x204c2fb879e91bb 0x238606380fe91bf))) (q (q (w 0x238e3e985fd0f31 0x239639585fd0e6d 0x1d3e3ce874f002d 0x208a473c2930699) (w 0x23a63e987a105fa 0x1ec2475c1e505e1 0x23b63d287a10916 0x1e943eb82fd1079)) (q (w 0x205c2fa883c91df 0xabc329867091e3 0x1d7c0e146538cc2 0x19dc1b0475f9036) (w 0x14e429d862a91e7 0x1eec2fa87ca91eb 0x1cdc2fa874691ef 0x23ee25488a291f3)))) (q (q (q (w 0x23f639585f70e8d 0x19660d886590cc9 0x12a4332c5e30c35 0xd24125832291ff) (w 0x14d429d85d69203 0xc9402f83229207 0x1e642fb87e2920b 0x197e32f81b0920f)) (q (w 0x1672484c5e30bad 0x13e431f490b8a52 0x243e2f18616921b 0x244632086490fc5) (w 0x244e32086471079 0x24563eb86430fc5 0x245432586451079 0x245e0cb834a922b))) (q (q (w 0x1e1248cc3f50f05 0xe3a48dc72909ea 0xf741ba491d86b2 0x247e28e840306b6) (w 0x22643e386251059 0x247e217891e9243 0x248e3c184f70e51 0x2052463c8c70e6d)) (q (w 0x231e46384f509e2 0x24960f285bd0ac1 0x1c7a493c1e504e9 0x158a494c7c5065e) (w 0x200a495c35906be 0x5a496c47d07ea 0x39a497c74b0f02 0x24c6060846f0292)))))) (q (q (q (q (q (w 0x1d6e3f3875b002d 0x2092499c2d101cd 0x7b249ac71b025a 0x190c42c41ed8352) (w 0xc8a49bc9131076 0x14ec30c49398562 0xaec175493b8a6e 0x122c3ca493d81f2)) (q (w 0xdbc221493f8f0a 0x3cc171494186d6 0x25161c5840a9287 0x2a24a3c4910c21) (w 0x17124a4c05500b6 0x734415494b8ace 0x1274308494d8f46 0x8341538322929f))) (q (q (w 0x254e13b825a92a3 0x196c4aac6b50c9d 0x8644abc1b10006 0x3bc17149598422) (w 0x257623580e692b7 0xa4afc3b1008d 0x2472327c6510c9e 0x92c1a446518746)) (q (w 0x253e181894e92c3 0x172a4b1c02d0815 0xc0c1714965881e 0x25a617d82e292cf) (w 0x194620686510811 0xd124b5c24b046d 0x714171496d84ee 0xbec17e870492df)))) (q (q (q (w 0x1f2c10b879492e3 0x25d6181861092e7 0x168a4bbc1cd04bd 0x168a4bcc05f00c2) (w 0xd1a4bdc05b00ba 0xcbc1a1497d85fa 0x260623684e092ff 0x17324c1c5df0c59)) (q (w 0xbf43974985850a 0x1f3c17e8800930f 0x262e143825a9313 0xb824c6c1cd04b9) (w 0x2646181898f81de 0x9c24c9c2d30c59 0x169431749958402 0x266615382de932f))) (q (q (w 0x18b2348c6b50d21 0xa0c36e499b8bda 0x267612b82850f26 0x1f8a4cfc5df0c1d) (w 0x138c31f49a18606 0x1f3c21988da9347 0x159c30748db8fa2 0xdd24d3c303134b)) (q (w 0x6fc15249a988ce 0x26b623483749357 0x151a4d7c4a506e9 0x171a4d8c565039a) (w 0x9dc2e649b38ace 0x26de2918582936b 0x23624dcc1eb0ab5 0x1b9400b48d98866))))) (q (q (q (q (w 0x255433b46e58de2 0xd433bc3610006 0x42c06b80d30072 0x14aa0b9c1730212) (w 0x255a4aac5bd0b72 0x5a154c2a90556 0xaf417841b38366 0x147c1f1851a9377)) (q (w 0x26fe2b385cc937b 0x2706368828704b9 0x6c24e1c2bd0651 0x10644df48cb9196) (w 0x146a4e3c287138b 0x18a24e4c51d0756 0x14d429549cb8bc6 0x273621385068a57))) (q (q (w 0x17524e7c2bd05d5 0x18cc1a149d188da 0x2756246850293a7 0x1de63bc80770d8d) (w 0x194e16486530361 0x11ea485c5b51215 0x140a31cc6390c6e 0x17dc4a749d7898a)) (q (w 0x276615e85dc929f 0x276e01b83110215 0x27761dc83bf0ced 0xc724efc5290ba9) (w 0x19141a149e18256 0x2796324863a93c7 0x15944f3c5df0c19 0x27ae2ac85d513d3)))) (q (q (q (w 0x13024f6c1890695 0x22ec34649ef8262 0x19da45dc42b06c2 0xdd233bc44b088e) (w 0x26ba4f8c4a70942 0xb4c19149af893e 0x159c24e861293e7 0x3c4246847c93eb)) (q (w 0x16fc4ca827493ef 0x18402c8408932b 0x27ee15e85d693f3 0x15a62b484210b89) (w 0x27f616983270585 0x77c4ffc5ad0385 0x17542ee82d313fa 0xdac1d384510ab6))) (q (q (w 0x14a431e859d071a 0x28062f2857a93fb 0x175422f861b0af5 0x280610283751402) (w 0x1142501c4150b89 0xb4c4ff4a058f02 0xdac50285d50bba 0x15642b182051402)) (q (w 0x18f43c0878d0e96 0xf1c03089fd0a52 0x1d2c2d1859d0792 0x14a431e87810f1a) (w 0x3cc23e49fd801a 0x280620c879293ff 0x11f2502c6410f25 0x191c3c94a0781ee))))))) (q (q (q (q (q (q (w 0x282e1a5877c9413 0x140a506c15d02e2 0x159c3c94a0f8996 0x8c44e14a1190c6) (w 0x28562f485d49427 0x17e431d4a178a52 0x286e14f834e9433 0x2842385c1650e15)) (q (w 0x28243c44a1d8a46 0x179430d89af143f 0x11f2510ca050f2a 0x1e345104a2386fa) (w 0xbaa510c36f0f02 0x119c3164a25818e 0xc8a513c5e50c36 0x28a64ec82bd0b26))) (q (q (w 0x18b2515c1dd05dd 0x28342814a2d898a 0x1e2449f85e9145a 0x28be27184f90e52) (w 0x28762f48a1d0ba9 0x140a340c68106c1 0xdf450e470b8e16 0x1e5451787830f0a)) (q (w 0x285c510878f144e 0x21de43b8792942f 0x1e3a50ec5b70c7d 0x65c4674a119422) (w 0x289e24f861a9443 0x17a42ea858b0c7d 0x28c611888b0945f 0x10f250bca17145d)))) (q (q (q (w 0x28be28c851b032a 0x1e3a519c5231421 0x103c2e24a3590ee 0x28e61be8782946f) (w 0xa42014a3b9422 0x12444ba4a3d8812 0x1a642938a10947f 0x19fc205869506ee)) (q (w 0x106c36283610112 0x1dfc2078421084e 0xe3a520c78b0e92 0x172a1c7c403147a) (w 0xac0f64a43882a 0x11f2522c2e905d6 0x29263738a4781e2 0x285c525c5ab06e9))) (q (q (w 0x186a50bc7810f1a 0x293e22f8a4d88c6 0x1e043c685ab06ea 0x191c5014a51942e) (w 0x16dc51b838e9407 0x1e542b38a030f06 0x1e043c9864714a2 0x294e3c4878f0b4a)) (q (w 0x285a52ac37d08f1 0x29043c94a57949e 0x1e0c1e480170b8a 0x295c3ca85671406) (w 0x15f43a587930c8e 0x113c229858d0b4a 0x1e343c083df06ea 0x1e24529878f142e))))) (q (q (q (q (w 0x280e2db838e8b1b 0x29061f483e50a31 0xf9428c848108f1 0x248c3c2844507d2) (w 0x26bc5264a538b6e 0x28e45294a4d86ea 0x28e63c285f90b6e 0xe3c3c1892314a9)) (q (w 0xf9428c84811472 0x111452683df07d2 0x285c2c687850bf2 0x28e63c7878d0f02) (w 0x11e2529c4190b89 0x118428c4a558922 0x1e343c0837508be 0x28dc50b858d0b56))) (q (q (w 0x28142d287930ace 0x16363c78a390f2a 0x1e3c51bc5f90f09 0x19fc34a86a89473) (w 0xb3452bc3610bc2 0x171430686130836 0x24fc2b386470ad2 0x117c231861b0f2a)) (q (w 0x1dfc2d5837508a6 0x16943c0878d0f16 0x28e43c9878f142e 0x14840ca86c488a7) (w 0x13e43c1840f1402 0x11e424886e70b8a 0x117c23087950ace 0x1e342d58375149a)))) (q (q (q (w 0x285c22285a50f02 0xdf451c879309c6 0x1e243c284f90f06 0x15a63c7858d08a6) (w 0x28143ca85ab1499 0x1e3422987890ad2 0xbaa229ca170f02 0x16d431f45698196)) (q (w 0x187a500c4530b1b 0xad42eb4a398ae2 0x19ec1b04a4d8bce 0x156c017838c8cf7) (w 0xe2c2b14a598ab2 0x158a52ec1e114b7 0x11e2444c5591112 0x13943c2889f127e))) (q (q (w 0x22241bb8a17088a 0x114c29485b514a2 0x18b252fc7870f1a 0x1c228846308c2) (w 0x1e0450084f9071a 0x16d45288889142e 0x1e243c684530a52 0x9c205445394be)) (q (w 0x285e2fd863a9403 0xbaa528c131063d 0xafc1754a5f854e 0x1e2446889ca94c3) (w 0x298e3c0878d0c8e 0x16dc46c83c3071d 0x8142bc438f86ea 0x299e07d82ea94cb)))))) (q (q (q (q (q (w 0x29a62f382b50bb1 0x114c535c5e30c55 0x29be33f836094db 0x1752538c37d10c5) (w 0x17cc320852313ce 0x28443c9878f0ace 0x24fc50e878306fa 0x28463c287950f1e)) (q (w 0x159c2f986410c19 0x219253ac79514e7 0x1b9c2078439032e 0x120424885190a36) (w 0x1e143ca864114ea 0x1e2446886290bbe 0xdd43c784531422 0x1e4c536878d0f02))) (q (q (w 0x91612285a69423 0x17cc32089e70c55 0x1e3c49f85a78ace 0x218a4f3c7950f26) (w 0x19fc34a86990a4e 0x29cc247848506c2 0xdf446886290bbe 0x279c3c484f90f06)) (q (w 0x15f43c587490efe 0x1e4c3ca8567079e 0x29b450887850f1e 0x114c3c6878106ea) (w 0x1a6603c83f28cff 0x141431d84b907e5 0x218e32185008e93 0xb824f3c07907e9)))) (q (q (q (w 0x26bc30d4a1181ee 0x27be31289ee94db 0x272c53ac4670c35 0x29de33f85e508a6) (w 0x21de3c7893f10ed 0x29e62ef8a770f2a 0x1b9c2b384910c19 0x17cc2db8a2f0f26)) (q (w 0x29e43c487850c7e 0x1e3c53b879506de 0x19fc23684690bbe 0x1e142b38a70945f) (w 0x1e3c2db87830f26 0x17542918a770f2a 0xf2a517c63f145e 0x16742cd8a7180c6))) (q (q (w 0x29ee269862894f3 0x190c3c48a7d8bd2 0xdf451985d494ff 0x1e143ca87830f1e) (w 0x131426e870a9467 0x1e2449f8a7f0c52 0x138c51984f90e52 0x29dc3ca8a7f145e)) (q (w 0x1e3a385c4530cfe 0x13e453c85231476 0x28ce31e87950f02 0x177c51988770f11) (w 0x28bc1b787850e16 0x19fc53b879514fe 0x119c28f467f88a6 0x2344314470b8a3a))))) (q (q (q (q (w 0x6e42bd89b890ef 0x22c400b8233057e 0x17944448a710716 0x18c2ee85d506de) (w 0x17963c0878d0e96 0x17941ba83dd0c5d 0x16d42cd87810f1a 0x114c33f890b0a52)) (q (w 0x1e34468862e8bcb 0x1e52229c4530f02 0xbec1a3467f946a 0xbac01582e88e97) (w 0x298c32087949373 0x24ce0618932945f 0x7aa295c1af0a55 0xd7422841eb8352))) (q (q (w 0xe461ac839088a3 0x8ca1c6c3590719 0x6ac11b42338356 0x8d60d58234846f) (w 0x7ba1e5c35b0795 0x6b416141ef8352 0x8e60d582388587 0x16ca1e6c35b0799)) (q (w 0x14dc2bb45b38a72 0x15e629b85788aef 0x25aa2bdc5370af5 0x6bc4aa496b8356) (w 0x86e0d1821a92ab 0x17822b5c52f0ad5 0x192c43d45e18a66 0xe0e1a8838290f7)))) (q (q (q (w 0x15b210ec1a30439 0x694157456d8a5e 0x16a629885a8855f 0x752226c3550899) (w 0x6840e941d58342 0xe061a8838083a7 0x149a292c1a70a49 0x190c4a74527834e)) (q (w 0x28ae07d8a2a929f 0x233244bc647112d 0x191c4e648cd89f2 0xab60d282ac9467) (w 0x2562329c5330ca5 0xd4c4ee49598346 0x28d6325850293bb 0x27da51dc4e90a0d))) (q (q (w 0xd5433b49f789d6 0x281e2fe8a068cef 0x247a4f3c4f713cd 0x190c4fa491f86d2) (w 0x27fe24689fe93eb 0x182a531c5fd0c75 0x248c48c460b8c8a 0x248e46a892c9233)) (q (w 0xa431c48b10c5 0x195c00146558caa 0x195e32d81b08007 0x6c232dc65d0361) (w 0x198c0d8465d8cc2 0x198633c83608363 0x17fa1b0c67d06c1 0x1acc2ff46638d62)))))))) (q (q (q (q (q (q (q (w 0x17fe35685fe8cf3 0x193233ec6b90c99 0x1ad434b464d8d76 0x1a0e35a86828d2f) (w 0x19aa333c6b50ccd 0x1ad42ff466b8d6a 0x196e35b865a8bff 0x19ea330c6b70cc1)) (q (w 0x1a9c32e467b8d5e 0xd8635383608cbb 0x1a3a343c6950d0d 0x1a5432a468f8d2a) (w 0x1a5634a8a6e8cab 0x5a001c6750005 0x6dc00b41a98352 0x6be0d78016836f))) (q (q (w 0x5a0d5c1ab002d 0x6d400b41ad835a 0x19d63938016836b 0x5a353c76b002d) (w 0x1c2400b46ad8ee6 0x1ac63bb80168d5f 0x5a359c76f002d 0x240e140178d86)) (q (w 0x3e00781c28013 0x70a009c0130385 0xd5c29241c38eb2 0xd5e1ab85268a4b) (w 0xd5a292c52d0a49 0xd7c29543578a5a 0x1ad629a89548a4f 0x70a0d7c35f035d)))) (q (q (q (w 0xf942d941c38fe6 0x19d639986748d6f 0x1ab2353c7f50d4d 0x1c4c35746ad8ffa) (w 0x1ac640086b08d5f 0x5a359c7f90d65 0x69432940178d9a 0x13c627889ee8ca7)) (q (w 0x264235cc64110c9 0x13d450346bb8bee 0x1b361b8891e8d87 0x27fa384c5f313e9) (w 0x13cc43147278bfa 0x123c24286948eb3 0x1dbe0f482c28ed7 0x175a3b9c3410c1d))) (q (q (w 0x240d6477781a2 0x1ddc22847f3801e 0x188431d47778baa 0x14ae295877690c7) (w 0xc92432c05f0469 0x4c418d491f819e 0x25565028794925b 0x27424f7ca2f0f25)) (q (w 0x118c2ee49d188c2 0x17a431649f58bae 0x100c02e83cc93ff 0x16ec31f405d8816) (w 0x28be269862c940f 0x27fa537c89f0c75 0x1e043c6837511a2 0x29de065845094e3))))) (q (q (q (q (w 0x1b1434cc4190d31 0x2a060f482ee94ff 0x1472541c62114dd 0x2a1626c8439031e) (w 0x1e42543c05b0469 0x244974a8990c6 0x26da545c00f0026 0x2a0c3c849b78b4a)) (q (w 0x178c316445388a6 0x29c426b84531507 0x2a36311863a88a7 0xc92547c20105d1) (w 0x18e431d4a91857a 0x114c3c34a9381e2 0xfa44f744539236 0x1e5248dc45314e2))) (q (q (w 0x114c48d8a051506 0x246e2368a7488a7 0x11ea4f7c12f097d 0x1e3a502c49101e2) (w 0x9c0d44a719112 0x1e3c18788b494eb 0x2a564c18610916b 0x15ae32d869d0ad5)) (q (w 0x1e341bb837d14e1 0x29c621e85188d3b 0x186a54bc4f91439 0x3442b44a998bda) (w 0x2a2e3c68a8a8ad3 0x18ba54dc17d1469 0x741c14a9d898a 0x137426f8374803b)))) (q (q (q (w 0x2a860ef82ee953f 0xfc2551c445097d 0x21d200ec3f3003a 0x14a42cd43f18b6a) (w 0x1782552c5b510eb 0xb363068613059a 0xad4553c5eb0bad 0x11f405c844c9553)) (q (w 0x1a4c26840b988f2 0xf5c122444d8cf6 0x9162b385c50b9a 0xd0a1ebc6590d41) (w 0xe9c2ad44d182e2 0x105428343a78ac6 0x1e4a350c7930d27 0x12dc2804aab882a))) (q (q (w 0x16343c7837d08f2 0x1e4431b8793082a 0x11e2280c7870c42 0x14045374aad8c6e) (w 0x1d62280c93f0f0a 0x28c44fe4759953a 0xb0454581e1125e 0x14a42ee83a7056e)) (q (w 0x27f62f2863d0f02 0x1e4c4fe894b0f1d 0x2aac3ac85a50b5a 0x34455380128eb3) (w 0xdac53c84510b5a 0xfc434e857306d2 0xddc1be878f0a52 0x18f43ac8445155a)))))) (q (q (q (q (q (w 0xfb43c687810a02 0x1dec49f87850f2a 0x1e1c31087910c4a 0xf7453c450194de) (w 0x1c2234ec52910ea 0xadc2eb47598606 0x4d419348758bd6 0x29224fec2311297)) (q (w 0x1142524c481094e 0x1e3a53cc3cb001a 0xef41be879107e2 0x1b1403c83f307ea) (w 0x103c21d83ad0746 0x2ab611383269557 0xd32557c2bd05d1 0x1e3c2b386b9136a))) (q (q (w 0xeb421d83a307e2 0x26d63c98453081e 0x282c45ac8b50f25 0xe941d786e707e2) (w 0x26d428f8481094e 0x1e5431d86210f22 0x14043c484530f0e 0x2aac22949b5913e)) (q (w 0x29261be8a489417 0xe941d783f10f1e 0x282c2904aab88a6 0x175c16084509417) (w 0x1a7429486270baa 0x48c05f80e69563 0x124445a4ab38242 0x1df455988b58dce)))) (q (q (q (w 0xecc0dd8209069e 0x15de1b587950aee 0x1ae636284190d71 0x4dc08d89330649) (w 0xe440028007005a 0x22d41b58043076a 0x15dc285877d0d72 0xdac31e8ab10f1e)) (q (w 0x282c26d878107da 0x18943bd87911556 0x29bc31087950e52 0x1e1444f87930f0e) (w 0x14043c48453136a 0x18843c343918696 0x1ae61de83f28aef 0xdf439480791231))) (q (q (w 0x103c1f683f10f1e 0x10ec36283a3075a 0x22d6280878908a6 0x1e3c2e6856507e1) (w 0x10644f3837706fa 0x65c0ca885d0d8a 0xe461c885010f12 0xdf43c7852913d5)) (q (w 0x11ec23e844506ee 0x124431087910c6e 0xe4437380f10f2a 0x22d428c863d0e52) (w 0x1e243c386210f22 0x1e1453787930a02 0x18dc5248728916b 0x114c45a878514de))))) (q (q (q (q (w 0x1e424dac5010f12 0x26d43c783f10aee 0x29bc45a83a5075e 0x15de280878908a6) (w 0x1e4a45ac5f50c75 0x29bc31087910722 0x2ac21c8c7870e52 0x11f41be878f0b6a)) (q (w 0xe44373849101e2 0xdac3ca83ed0f02 0x18843c8863708a6 0x1ca453786250ef6) (w 0x14043c485770f0e 0x140613b83488723 0xe443c245778b9a 0x1b9e20a85048723))) (q (q (w 0x156c2ac802f03d5 0x26d6240887a8ef7 0x27ae2ac83a514b1 0x282e25584a306e9) (w 0x218623383e310c1 0xbba524c5ad0c5d 0x17bc30c45558aaa 0x2aae2f7862c94df)) (q (w 0x482558c3ad0c3d 0x16c43174ab58082 0x2ae61be8784956f 0x1a8255dc55105dd) (w 0x131452446a18902 0x1ca450686a0957b 0x179c30d46a18f12 0x2b062d2862a957f)))) (q (q (q (w 0x1762540c0fb1501 0x2a2561c5e7056e 0x1a843324ac580da 0x29fc39446a18722) (w 0x2b1e15e8a4494ff 0x195a564c15d068d 0x1992565c3570d2e 0x1a841c88453094a)) (q (w 0x1a8610485788723 0x8ca566c3c306e9 0x7cc4654acf849e 0x2b4e2f6837495a3) (w 0xdd256ac5ad0c55 0x8c08f499b9336 0xe0248ec91d005a 0x7e23d8479003e))) (q (q (w 0x11e61ba85ab0c5d 0xf242d1805b0811 0x19843424ad78b6e 0x2b661b584e08d0b) (w 0x2b6e145828f0cb1 0xd242b282770b8d 0x6341a54add8c32 0x2b861ee89a895bf)) (q (w 0x21c2571c5650ac1 0xf0c50148718786 0xdbc2564a0386d2 0x5741a54ae586d2) (w 0x2ba62b7861695cf 0x293e2ea8a4f0eed 0x17e42f1878f0a52 0x24fa575c785113e))))))) (q (q (q (q (q (q (w 0x140c49fc4810cca 0x1e243948a0d0f12 0x7a41c5856095db 0x15641d7888895df) (w 0x23cc341801e95e3 0x7aa00fc5070842 0x81454546838402 0xe141d382d30ab2)) (q (w 0x14a42f285dd0baa 0x1794222801e8bcb 0x14f43c9878515d6 0xe443c1877f0f16) (w 0x2bb455e84c70992 0x1e4a00fc7890f0e 0x177c2f1879514e6 0x7c3c78aed145a))) (q (q (w 0x1a5435482cc803f 0x17962f18a2c859b 0x7c5448aed113e 0x28dc31d401f8f0e) (w 0x177c2f1867e8d53 0x1e2449f801e8cff 0x159c4cb85c4803f 0x1e3c27f84c50f26)) (q (w 0x19fc3ca8aed0f12 0x7c2dd862d0bc6 0x2bb426283910f06 0x19fe1c3840a803f) (w 0x1e2400f8a0d0e51 0x7e1c88783121a 0xc923bfc89d0c75 0x1884354478b9162)))) (q (q (q (w 0x16dc2dd87910f1e 0x1e1c1c88783003e 0x1df40cc8a7e803f 0x23421c8c01f0c92) (w 0x1aa628f851d094a 0x18b244fcab90f1d 0x17ac315493f8bd6 0x25542528452941b)) (q (w 0x279a229c01f143e 0x16d420c878f1572 0x6643c886c50e52 0x19241c8877d077a) (w 0x287c31f84530a3e 0x1e4c3c38783003e 0x28de1f2862e945b 0x1e4c3208795135e))) (q (q (w 0x7c3c6878110c2 0x1e442da889e94ff 0x1ca41de86c513ce 0x103c28d83910332) (w 0x29fc3c986490efa 0x18fc51687870f06 0x234244fc01f143e 0x1e343c0889f1562)) (q (w 0x7c50f8a2d14fe 0x2a2a44fc01f12aa 0x282400f4a1f957e 0x185c2b7852a9413) (w 0x134c44f85e3152e 0x14643c0878d11a2 0x2554504878908a6 0x2a643ca452b803e))))) (q (q (q (q (w 0x14ac3c988d90c82 0x1e043c68453003e 0x14ae5048789113e 0x24623c0c42f135d) (w 0x287a3c6c78306fa 0x1e34524878f0ae2 0xef420c80790f22 0x114c0cc83910d8a)) (q (w 0x13e43c186490efa 0x1e243c387290f0a 0xd2c295801f0c8e 0x187c00f86490efa) (w 0x944315439188a6 0x1e1e286834a88a7 0x191c3be87890722 0x1e4c295801f0c92))) (q (q (w 0xa8a00fc01f12aa 0x8242bd43918402 0x173c2d0452b875e 0x1e3e29488888f1b) (w 0x1e4601580cb0351 0x167a3cac6210f59 0xc3c3d8489f845e 0x255620a860a9233)) (q (w 0x1412504c2850c15 0x8b41944a1f8996 0x29fe148886c945b 0x141a544c05f0355) (w 0x14a42d14a8b893a 0x2ac614283449533 0x2ae613c827f0cad 0x2af626c84d506e9)))) (q (q (q (w 0xd0a54dc4cb1535 0x6c2575c32b060a 0x1d3a13fc27904fe 0x2bb63d48013001e) (w 0x99e01382670d05 0x2bb2341c1711469 0x117c2ea4aed8012 0x21c139446988d2)) (q (w 0x2bd6116832695e7 0x114257bc52908d1 0x7bc13a4af988be 0x25ac13a4995932a) (w 0x76c2ad496b84e6 0x29de22f8a7695f7 0xc8a57eca0f0e19 0xf7c1e54aff856e))) (q (q (w 0x12d2580c5a30b3a 0x2bb2258c4b106d6 0xb0419244b58f52 0x2c0e325863a95db) (w 0x2c160ab80c102b5 0x2bdc4f583af06e9 0x9ba583c5290b6a 0x3341914b0983b6)) (q (w 0xef42604b0b864e 0x5ee0bd8706961b 0x972587c2170b09 0xa442e64b11838a) (w 0x25be4b785629627 0x6b258ac30312b5 0xb4c1614b178192 0xbba58cc5dd0baa)))))) (q (q (q (q (q (w 0x6a413a4b1b83ca 0x8140f54b1d8356 0x20ba58fc5590ac6 0x159c4184b21850a) (w 0x2c9610b88389647 0x20ea593c17910d9 0xedc2c44b29850a 0x2c9659287be8b13)) (q (w 0x166a4a2c5bb1289 0x1b42567c5a3159e 0x23a41a34b2b884e 0x2cbe2bc8618965b) (w 0x18b431583e909c1 0x2cce14386c89663 0x195a59ac93b1099 0xa143a5466b8cd6))) (q (q (w 0x9c0148562966f 0x2cee142825a9673 0x20da59ec02d0ac5 0xa0c1a24b3f839a) (w 0x2d0e1c288d09683 0x29ee2f18a7b0eed 0x255e032806712ad 0x293a5a2c5e30eed)) (q (w 0xf7c2d14a4f8bc6 0x106458943df8b3a 0x10644f34b138c92 0x1ec04086c0968f) (w 0x1cd403b86ce9693 0xdf41fa4b4b9692 0x2d3e20c85cc969b 0xd1259fcb3f0f49)))) (q (q (q (w 0x191c3494b518c92 0x3dc2fe847a96a7 0x1cbc0b786ca96ab 0x17f440a4b578fae) (w 0xdf41fb4b598f46 0x1f425adc81110a2 0x2043974b5d850a 0x169454e4b5f8fa2)) (q (w 0xa5c1498008953b 0xa5c14987f296c3 0x2d9639f801296c7 0x2d9e00780090ec5) (w 0x2da633a873f001d 0x2d945b4873f0011 0x9bc02c8a7496cb 0xc9c5858a7584e2))) (q (q (w 0x3c009875696d3 0x1f525b5c7db0012 0xe9c1c64b6d877a 0x2dc6294856296df) (w 0x2dce3ee837d0fa5 0x11425bac5290ab5 0x2de62ec8b7788c2 0x18ac5bdc3e90b65)) (q (w 0x88c4b54b7d8c5a 0x16b42ce4b7f84ea 0x2e0e2dc82231703 0x105e20b84271021) (w 0x1ef25c2c7090fc1 0x175a5c3c70f141e 0x127437b4b898d6a 0x16f431f4b8b9062))))) (q (q (q (q (w 0x1efc265870e971b 0x2e461e78172971f 0x2c02132c2650c7d 0x283c38a4b938b72) (w 0x2e5e1128326972b 0x46201cc039013d 0x19da4aec12112ba 0x2dea5ccc3bf0772)) (q (w 0x2dee316862b045a 0x1a8a5c9c22d1725 0x8b42d146a38b72 0x2bb406785d89737) (w 0x2ce40f38272973b 0x2e860ec8af2973f 0x2e8e04380830ce9 0x10e621c843b06e9))) (q (q (w 0x2e96012802b04e5 0xbbc1748b170c7a 0x186c1d78a64974f 0xda42204a658c32) (w 0x944137443f887e 0x8da220c63d049e 0x26ca5d4c27300b6 0x190c4574bab850a)) (q (w 0x2eb63258346915f 0x16224f7c62513dd 0x2d2c12d4589842e 0xebc1d283f0975f) (w 0x2ece2948a4e9763 0x2a925dac5710ab5 0x18ea5dbc3c30b56 0x18945dcc7450c82)))) (q (q (q (w 0xf242d18a310e5a 0x113c39c88c70cea 0x14a44fa85b50e66 0x23e45db8375142a) (w 0xe2c1c28bb30e8e 0x113e294873f0e66 0x16d4399869d0c5d 0xfda2cac595089e)) (q (w 0x25ec02b80ad1692 0x76c39483cb076e 0xb4c2d68b650402 0x235453c85d50bba) (w 0xdac1d183a9074e 0x1674227873506ee 0x14a42da859507be 0xf2c002838c942b))) (q (q (w 0x16d42ca83df142a 0xbaa1efc44f0a52 0x29543714595856a 0x17542228465023e) (w 0xb45258af70bd2 0x1cdc47c838d0046 0x1cfc399873909de 0x113c39a83770a52)) (q (w 0x8e1ef8aa50e8e 0x9645a582770159 0x8bc02a872904be 0xf7c2d1820d12f6) (w 0x71422783a90746 0x14a42da8023074e 0x47c51f86e280ab 0xb042ee8791018a))))))))) (q (q (q (q (q (q (q (q (w 0x77c0ed872b159e 0x17ac3a28b650c82 0x168c552824f0e66 0x1ddc2ef85290b6a) (w 0x1cdc47c80550cea 0xe941c483a9074e 0x1d1c1ef802306d6 0x8e5d985290b6a)) (q (w 0x8a458f8aa916c9 0x158c1028005045e 0x8c1f885290b6a 0x19d40f3823280ab) (w 0x17542eb80d1056e 0x14a42b181bf0bd6 0x8a62da80550046 0x2c7a1c4c76f0ce9))) (q (q (w 0x158c1c48007057e 0x231c5dc87468713 0x178c1efc8f90753 0xe2439c86250bae) (w 0x89c39680550446 0x158c102822916ca 0x8c1f885290b6a 0x1b8c18182de80ab)) (q (w 0x95c58f802b023e 0x8a63958563038a 0x9dc20c80ad0d81 0x15c39a85c70b8a) (w 0x79c33a897b0792 0xb4447e82290e52 0x17ac2eb82a7056a 0x2d9432083ad0766)))) (q (q (q (w 0x1d1c3a2857b15e2 0x159439f8bb30b5a 0x8c1f88563040a 0x1542ce85a50b46) (w 0x2d92056c5b50a52 0x81415c82298b5a 0x167401183f10ac6 0x2b429485b500aa)) (q (w 0x175c2f58228815b 0x81402a859d015a 0x14a401183f10ac6 0x22c20440238b6a) (w 0x101a02ac4f9086e 0x1d1a056c4050c7a 0x8a6240848b0c3e 0x1ba2168c5bb0af1))) (q (q (w 0x15ea1c4c7b10922 0x124437c4405875a 0x123441e44078916 0x1bd2203c4070e0a) (w 0xd3a227c817093a 0x149c2ea4465852e 0x1e462dc863e8edf 0x23f61b5836f0879)) (q (w 0x101e203844f1045 0x249a227c2d305d1 0xa4c1a449278b7a 0x292e02d826e942b) (w 0xdbc26985b30c61 0x27164e287348c63 0x9ca45bc22f116d 0xfac0384a4b9496))))) (q (q (q (q (w 0x56c317805300e3 0xa442e54a5582aa 0x2c5a578c64914f3 0x2ede19283270456) (w 0x22b436081850e75 0x2ee611689f2915b 0x283a5ddc9970b95 0x10543cf4bbd82ca)) (q (w 0x15c0394bbf8f5e 0x2f0e32385cc9783 0x1e7a5e2c8a30c75 0xd7c35a4bc78102) (w 0x1ade12886b68d6b 0x286a5abc8ad16ad 0xd6c5704a1b8326 0x1562df805495c3))) (q (q (w 0x2d523f9c0130fe5 0x16f45844b5589ea 0x13ae2758b029613 0x2c3a373c6470dcd) (w 0x19045d54b0f8c46 0x22de2dc88b69757 0x1c9a366c36f0d99 0x16fc4ca472789ce)) (q (w 0x299649d8a64932b 0xe3a51fc5fd147d 0x13dc34c438f89f2 0x281627a8a048d33) (w 0x141a523c4f5148d 0x13cc5114bc98c86 0x13d627a8a929447 0xf2a4b7c5f712dd)))) (q (q (q (w 0x18e2cd859d00c6 0x1b9a2cec1c30fe5 0xb045ce46e789d2 0x1b3627c86cc8583) (w 0x2d4a3f9c4e51535 0x192459b44e989d2 0x2a6e27788629527 0x1a72502c5f51409)) (q (w 0x16d43c7469d8b6a 0x288e2fc8a228f1f 0x91259bc6491125 0x1841e642458c82) (w 0x1126224869496a7 0x9bc525824f046d 0x2f2e01282ee973b 0x29925e6c5e314c9))) (q (q (w 0x33c2ee4bcf83ca 0x2f4e5e782ee97a3 0x15ea51dc4151475 0x1b025eac55b074e) (w 0x10645ebc73b0332 0x27443bb4bd9882a 0xdbc2308a7097b7 0xf5c2b64a7186d6)) (q (w 0xdee1bd867687af 0x2f7636a8419100d 0x258a5efc4db0c59 0x24325f0c5bf011e) (w 0xacc1744be38b7e 0x2f964df87408567 0xad42f38bcf05d1 0x2c760098b1c97cf)))))) (q (q (q (q (q (w 0xa5c0e18b61001e 0x4c3584b618526 0x2fa64268009001e 0x19425b7cb6f0ac5) (w 0x161a328c0050792 0x31c09b4beb877a 0x2fbe0a2819c97db 0x2fc61b483cd0159)) (q (w 0xc925f9c0c70649 0x93c191486590ca 0x2fde0cc834a97eb 0x2b1c5fcc201155d) (w 0x2fee1318b60958f 0x6ba5fec007026d 0x14d4004800f0026 0xac6158859c97ff))) (q (q (w 0x3c600c0130351 0x9841a44c038386 0x197433949399272 0x301e14b8348980b) (w 0x2c2c1938061026d 0xa7414f82b09813 0x2abc01582ea9817 0xac41754c0d857a)) (q (w 0x30465a786c0981f 0x304e2bc83af0c35 0x2d3a60ac5150961 0x22bc39b4c178aca) (w 0x2f2e0138bca915f 0x30661d683ab0c3d 0x171a60dc3870159 0x2a8c2ec4c1d8b4a)))) (q (q (q (w 0x307e2dc85a29547 0x1b02610c287169d 0x8245ea4c23850e 0x309e0f282e8984b) (w 0x1cd2614c1df16dd 0x122c2814c2b86fa 0x30be0118742985b 0x24324a1c3031285)) (q (w 0x163c11a490d8b76 0x2e7a2c7c24f0b7a 0x120c4654c318c7a 0xf6412381fd0742) (w 0xd141a3887b0a0a 0x7f6325809d013e 0x2c2a123c1d705dd 0x240d543a1843e))) (q (q (w 0x243ad43d98026 0x1d6e4058013001e 0x30ce40681cd0f3d 0x97261ac12b0e31) (w 0x178c30c4c3780ee 0x188c10b85869873 0x30f6311831c9877 0x13c261ac1311869)) (q (w 0x3bc37a4c3f877a 0x85c3d64c4181ee 0x190c31d4c438f2e 0x4c0048766988b) (w 0x8dc1384c47801e 0x1c1a624c005004e 0x1c3a097c12f0262 0x3c43d04c4b825a))))) (q (q (q (q (w 0x1b52620cc410dd2 0x5a626c16702d6 0x20d46234c4f801e 0x1ec40e68852988f) (w 0x314e453863a98a3 0xfda62ac21710cd 0x5409c4c5789ee 0x16fc4fc4c598022)) (q (w 0x316e07b82e293f3 0x9625c0c2271701 0x5a41a14c5d841a 0x2ca412e4c5f85f6) (w 0x2ca6403873b0102 0x185a630c08104b9 0x213a631c53b0a6e 0xfd41f9837d077a))) (q (q (w 0x267442e87e098cb 0x19243228858933b 0x13643f589f098cf 0xa82634c81b0e2e) (w 0xa8605780ab040e 0x2242635c29b0699 0xaf42ec4c6d844a 0x1ad42cb823498df)) (q (w 0x31ce14e834c98e3 0x31d61978bdf0e2d 0x9ca220c1e50881 0x1dc39b41d983b2) (w 0x31e61168b6898ef 0x178463dcadb0d55 0x183c24982cf18fb 0x87263fc3430c26)))) (q (q (q (w 0x15a4228404b8096 0xa5414c875e843b 0x964025825c9903 0x320e07d82ee8097) (w 0x3092642c8e90685 0x75245ec8bd03ca 0x6e12c825b0036 0xbde18082f70cb1)) (q (w 0xc92180c1331181 0xe9c1ba4c258266 0x195c333801a990f 0x199e04489448037) (w 0x9c2644c22f04e1 0x2ce45b74c8b811a 0xe0e34483829673 0x186a344c08f12d5))) (q (q (w 0x31a408e4b6f8952 0x323609d818b02a6 0x16e429481db1769 0x1e8462f86f4976b) (w 0x32461e1859e991f 0x324e27c84370a3d 0x147c28d84d50871 0x1c5c64aca8513e2)) (q (w 0x5b40b188170da2 0x1fac40d815d02e2 0x114264bc1690dea 0xd2a64cc5dd13ea) (w 0x27b437a4c9b8322 0x32760b2816b0e2e 0x208264fc4390a3d 0x32863e983450522))))))) (q (q (q (q (q (q (w 0x328e13984010ac5 0x29ac31683e91415 0xd1c47485e30c36 0x1fac40d8277194b) (w 0x207a653c7d30c96 0xa446524ca9951a 0x205c368864b1042 0x1fac40d818b030e)) (q (w 0x329c40b4ca58fa6 0x178c5964ca789b6 0x1f4c32482770c5a 0x3212653c821194e) (w 0x2e72655c7d30c92 0x30e450582050b56 0x189440a4cad8c36 0x16f44d2881c995f))) (q (q (w 0x55c5828a751963 0x32ce3f5824f04a6 0x20740ed8529074d 0x206c2d58375134a) (w 0x23840904cb58fd6 0x2b94624820302ae 0x32d42d98b9d07d6 0x228c659875f0bd2)) (q (w 0x18bc2ef85e31046 0x238631685eb1042 0x233c46a8cb51951 0x17a43f5881b11c2) (w 0x208c4518cb30ebe 0x208431785df0bc6 0x32c431685eb0f76 0x178c41188a311d2)))) (q (q (q (w 0x2084324862d0bbe 0x29ac5e248e18fa6 0x2a8a624c7d30c92 0x189c551c1310c4a) (w 0x205446386251892 0x329c41088e1098a 0x312639b87bb194a 0x1f4c1978b511041)) (q (w 0x9dc3dd8c490e2e 0x14a42a88b9c994b 0x32b430d83af0af2 0x18a465589091872) (w 0xcbc3f5881b1712 0x20843e987bb0e2e 0x178c47484d09713 0x1eec38b832f09a3))) (q (q (w 0x329e40b87d30c92 0x18b2655ccaf0c75 0x1f4c40b864b09a2 0x176423084e089a3) (w 0xcbc268862b07d2 0x3212268c7d30e2e 0x192c2688cad8bc6 0x1f4c38b832f102e)) (q (w 0x192465044d18e6e 0x13440ca86d11042 0x312438b87d3065e 0x2a8c40a44d18f76) (w 0x329c5c48aa3898a 0x2e263dd88a71042 0x18ec45188fb0c35 0x32b247dc7bb195e))))) (q (q (q (q (w 0x1eec38b87d3065e 0x20843248b8911f6 0x206c5c488cf11aa 0x1cdc62487d30fd6) (w 0xd0a268c4d1194a 0x23563d086f505f6 0x177c2f1894f1045 0x23ee40b86f50f42)) (q (w 0x229c47d8aa30c59 0x1924410494f8f76 0x18ec18a82e09547 0x228c32288d5118e) (w 0x136c31685e31046 0x31043d082fb129e 0x1f4c26886f50e6e 0x2a8c62f48d58f76))) (q (q (w 0x1bd446a8717065e 0x1f4c3d087bb09a2 0x24fc3af44d18e6e 0x253e324834691ab) (w 0x2e2636884811465 0x1f4a578c42715e1 0x1f4c5518a83190a 0x1c612980709893)) (q (w 0x30c0aa8159030e 0x174458c800d019a 0x1c5c316862f0b9e 0x1eec2688c49065e) (w 0xa9c2684c498fa6 0x323c31a82e0990b 0x1e8439b8c4105f6 0x63c0384c8f8dea)))) (q (q (q (w 0x30c0aa815911f6 0x174458c800d019a 0x1344316862f0b9e 0x1f4c647832f0e2e) (w 0x1c63dd8c851892 0x1cdc40a86251259 0x23a425586648187 0xa341de842c89a3)) (q (w 0x6c456d868b0436 0x1a5434086610cda 0x1414026845507a2 0xc7c27884bf0a06) (w 0x4c432584d1068e 0x20541c988170c4a 0xcac38b8a9f09b6 0x1fa4061832d065e))) (q (q (w 0x1fac3ae881b1032 0x131439b87d304ae 0x115456840c3918e 0x12fc16e8503065a) (w 0x317c575834707a2 0x4c4278864b0a0a 0x20541c988170c4a 0x20643f48a9f09b6)) (q (w 0x13143f5875d1036 0x274c18d421b85f6 0x86c38b832f0256 0x30c37a8c4105f6) (w 0x1eec6428071118e 0x1c639b87d30f42 0x238414a829911a9 0x1b440b1871709b6)))))) (q (q (q (q (q (w 0x205c0b486f502da 0x5743e9873702e2 0x11ac0ad407180e2 0x147425084388187) (w 0x188c40f412b8a36 0x228c4638caa8437 0x1eec41188210c82 0xc7e595850485bb)) (q (w 0x1d7a216c6990da1 0x115614b82931556 0xd22268c5711871 0x115603882dd08aa) (w 0x231c262829b063d 0x205c64e88210c8e 0x115403883490e6e 0x23442528abe863f))) (q (q (w 0x18fa336c81b0fd6 0x28543af48e18d6a 0x1c418f8c070cda 0x30ea038c45505ba) (w 0xa1441042dd877a 0x11562d28b0e863f 0x26ba336c3570a8d 0x23ee28e851f09b2)) (q (w 0x314a496c1710e6d 0x205c41186431146 0xbdc34d866c93a7 0x191c50b87a085ef) (w 0x1154535466d9042 0x27444cd44558a46 0x19521b5c36b06de 0xb0a4e8c07f00fa)))) (q (q (q (w 0x17540df80d181a2 0x19b2161c5b31212 0xb0a336c817114e 0x2a0c40f83e908aa) (w 0x1eec5d985e314d6 0x20744e980710f0a 0x1c63dd8caf0cda 0x16d429485e9190d)) (q (w 0x115662087368587 0x2082336c8c70c75 0x228c411866d0c82 0x2a0c26d871693a7) (w 0x135c5414ad1865e 0x30ee33289af1657 0x1c4624c7eb1036 0x1dc4c549d393a6))) (q (q (w 0x1eec65789d29317 0x92c128859e93a7 0x317e558882098a7 0x2c5a642c64b0689) (w 0x2c6c1748a4b174a 0x309c2934c8783ca 0x2e9a647c2b5154e 0x1d7c0eb8ba79496)) (q (w 0x192c63f8346993b 0x206440e889d0ace 0x2c0a63fc8230eba 0x328644e87bb195e) (w 0x328464385291179 0x1e1440b88a70fd6 0x229c3bf48bd93a6 0x1eec31188170c96))))) (q (q (q (q (w 0xd1c3028a32994b 0x323c6548c810da2 0x1eec3f58c8704ee 0x32944e988230c96) (w 0x229c3e988bd103e 0x18163c28821102e 0x199461c83af0d41 0x2a0c1d78a9e8d43)) (q (w 0x2e9a45ec6651872 0x1a842f18c8f94ca 0x329e4e9863f0fd6 0x304e53785ef1825) (w 0x1a842f18c8f0c7d 0x19946408b88991f 0x17bc5be4b8997ce 0x2e246434be7837e))) (q (q (w 0x1e144108605194e 0x205c45389d30fd6 0x2e2644988208c0b 0x205a554c5291551) (w 0x32863e988a71942 0x18b4161c5ab0585 0xcbc38b8a9f0c5e 0x1d7c0ef83a7068a)) (q (w 0x192c3dd87eb1036 0x274c5548529050a 0x242c0e28c5c994f 0x329c0dc85ad17aa) (w 0x328441082850a52 0x328630287d3102e 0x183c30984590bc1 0x32a6652881e994f)))) (q (q (q (w 0x6a655c9d70c5d 0xc341a34cad842e 0xcac1968285195a 0x2084325853d1562) (w 0x1eec4e982d91046 0x207c65488190eba 0x181440b87d31942 0xcbc45e87169943)) (q (w 0x206c656cc851953 0xa1440b87bb0fd6 0x18143e98ca11042 0xdae1b587768c0b) (w 0x206c2938ca18bc6 0x12ac30f4caf8fd6 0x24b43024cb18ade 0x208a302c7d3102e))) (q (q (w 0x16e43c282850c16 0x16dc4018821082a 0x1e144108285195a 0x1eec3f5881b0b72) (w 0x32ce2de877e995b 0x1eec311864b0f0a 0x182a62fc64b18be 0x200c63f84150682)) (q (w 0x1e142de85bf1042 0x2552305cc5f1046 0x20844018955850a 0x208c3058ca50b76) (w 0x229c40b8cad103e 0x2a0c26286e68c17 0x205c2df88211006 0x229e3e986050c16)))))))) (q (q (q (q (q (q (q (w 0xd1262fc4810cc9 0x1e1441082851952 0x1fac40d860b114e 0x1f4c40b864b0f76) (w 0x1f4c40b892d0c0a 0x32542d5843c8c0b 0x18bc467851d1392 0x1c5c37a84db0316)) (q (w 0xd141a3832f061e 0xc7c32287eb1036 0x1fac643877e8c17 0xc7c3c248a793a6) (w 0xd1413b88a718ff 0x208c32288150c4a 0x26ca453c7bb0fa6 0x19142f985670ee6))) (q (q (w 0xef414c842c8ee7 0x2354161881f173a 0x274c0f287eb1036 0x20843b9881d0882) (w 0x208c40a880313a6 0x31d42ef84f90e6e 0x1c5c26d862f0b4a 0x18143e987bb065e)) (q (w 0xb0a216c63f114e 0xb7440f831f1622 0x1e1431d8081113a 0x136c31785a5085a) (w 0x229c1978c750e2e 0x1fac40d88230c8a 0x13e440187370fa6 0x181431f88150c4a)))) (q (q (q (w 0x14a4647431f8f76 0x10b64e987eb14f6 0x21dc293850915d1 0x206c2f18a7b1396) (w 0x181431f842d0fd6 0x17bc64e442d863e 0x26bc1a2861b04ee 0x1fac40d85ad0b56)) (q (w 0x181431f87d313a6 0xdaa3b9c42d063e 0xdae2f187eb1036 0x274c0f2896d1739) (w 0x1f4c2168773195e 0x1f4c3dd8ad1063e 0x1f4c551831f0c0a 0xa145688344885b))) (q (q (w 0x1eec30287d31042 0x1e1418f87d31546 0x146a18fc9a3085a 0x1894659442d935e) (w 0x1dce4118645102a 0x182e411863d0c15 0x208c32285bb0efd 0x18bc2d282dc914f)) (q (w 0x2ac4197871709b6 0x182c40f88a71006 0x191441087730f0a 0xc7c30287d31046) (w 0x182e3dd88150c4a 0x2d421b5c6b506d5 0x1eec305882115a2 0x31fa3b9c6050fa6))))) (q (q (q (q (w 0x1f4c3b9860b06d6 0x654095431f863e 0xc7e463831e8257 0x207a1b5cc970e6d) (w 0x3740ad460b9152 0x33446047739902 0x45c04182eb191a 0x2cc057803b022a)) (q (w 0x14844f8806f0ee6 0x11e208bc7eb1036 0x20430587eb1036 0x45c25384a10f0a) (w 0x57430289d30a42 0x58c38b87bb1006 0x5a437a816d0da2 0x11e63e9831f0e6e))) (q (q (w 0x37c09180a302b5 0x1fac40d850f0872 0x1e1414284788943 0x1b4437a84a1022e) (w 0x58c0b681690e2e 0x274c31f84f90e6e 0xc7c0ae86050fa6 0x58c39b41179042)) (q (w 0x45c26d871708f3 0x45e18f86050fa6 0x1f4c08b863d06d5 0xa0c4be4117863e) (w 0xdae115894a863f 0x11fa045c08b09f5 0x1b4a250c35106aa 0x1074340460580ee)))) (q (q (q (w 0xd1a305c4890906 0x11cc25f428d851a 0x301419d44738a06 0x1a1634283808677) (w 0x1dce28184b70c71 0x2d52453c28310cd 0x16bc2cf48d58902 0x152e1be854a8b5f)) (q (w 0x28424a5c0cf15f1 0x268e153896d8bfa 0x2e8253dc5750c3d 0x23c13a4aa38532) (w 0x6ec0df82a295a3 0x2d4609686be95d3 0x20c2602cae90691 0x30b442c4c75985a))) (q (q (w 0x31fe24586de985b 0x105c36784150db9 0x32361258326882f 0x109c647c48b10b1) (w 0x229a64ec5050a06 0x15c42b048a7841a 0x32a617e82e0994b 0x122c4184cad81ee)) (q (w 0x32ce0a28324995f 0x32d62fe85f90f55 0x186423383af095d 0xa541384cb78c36) (w 0x1caa65dc21f1973 0x24643744bc7978e 0x2684376491992e2 0x3cc371497192e2)))))) (q (q (q (q (q (w 0x75c13949a19882 0x3c1ec4cbd8532 0x51454143d98386 0x33064318742997f) (w 0x199425185e31661 0x2a7c1af8b449987 0x199425584a31506 0x2ac44174cc591ea)) (q (w 0x282c2d58c90998f 0x1ddc2b8835f0a4e 0x128c31e85e31872 0x33146614c919276) (w 0x5744eb8a829993 0x229c36a49d798be 0x330c0c38cbf064e 0x7c4eb873b0fae))) (q (q (w 0x4c0078136914f 0x166c1ad8acc93af 0x32fe663801e959b 0xc92665ca33105d) (w 0x1f82666c905026e 0x33463258ccf8c8e 0x1f5c669c6491075 0x229e4538cd199a2)) (q (w 0x24f44dc89051181 0x1e8c65687d499ab 0x335e45087391062 0x96a66cc2fd10b1) (w 0xbe4179833b047e 0x1dc5a08a1119b7 0x212c3ba86df0506 0x28cc3d74cdd995a)))) (q (q (q (w 0x33743638cdf91da 0x245400f831302ba 0x338609d88a1054e 0x111c20e84230d09) (w 0x11f428381cb039a 0x122c07b82e508f6 0x1f343f186cb0f32 0xfb40ae8ce10fb2)) (q (w 0x22841538915003e 0x1d1c18f86c0883b 0x1074397872b0d0b 0xa9c66b815d030e) (w 0x107600f88a7122a 0xfec1c58a311531 0x71462885290ac6 0x32b4400885705ca))) (q (q (w 0x18f407b863b0c42 0x2bf2518c8a1054e 0x24545188ce191da 0x338e2458a0e9463) (w 0x28c4672c7e30e22 0x338c3834a31922a 0x335c20e8a310e8e 0x229c48a801f02ba)) (q (w 0x122c665441d854e 0x167a518c8310da6 0xaf420e4ccb8792 0x335e2458a32883b) (w 0x169436f8af110b1 0x1b1c21387ae95e3 0x2bc4245897d0a0e 0x1b2c66b87e095e3))))) (q (q (q (q (w 0x18bc4ce8af10fc6 0x7c0ae81871966 0x1c8c2658c2c95e3 0x184c1bb8ae2985b) (w 0x7140e6882b08fa 0x3dc24582fd18b6 0x1ce441887a30faa 0x1962571c8a10c7a)) (q (w 0xbe41798681066e 0xa14449841b068a 0x140c2448483185a 0x1ec439284cb0a0a) (w 0x7c3ff884b0eea 0x33a617e889299cf 0x2bf42458a0f0e46 0x2bf600f8ce70916))) (q (q (w 0x5745788ae319ca 0x10744538915003e 0x26e4482876295e3 0x8c46654ce5927a) (w 0x10746724ccb8c7a 0x164c64c4ce595e2 0x18bc099824f046a 0x32cc1928323120a)) (q (w 0x33c2c985dc9967 0xc941918905026e 0x339c431885699cf 0x11ce31b847299cf) (w 0x24f409b4ceb8c76 0x24f43584ced864a 0x215c6658cec8d63 0x11cc6738ceb0c42)))) (q (q (q (w 0x1d1c39284cb025a 0x24143574ccb82ba 0xbac07d80f9141e 0x32cc0ae8ccb0916) (w 0x245420e8af119ca 0x188441c441d914e 0x23bc449883a8d5f 0x1f5c48a815d15e3)) (q (w 0x332e48287669967 0xaf417580fb01f2 0x229c00f841d1966 0x33964748b88883b) (w 0x245420e87d302ba 0x3352453c01f114e 0x107620e88a7057a 0x290a432c8650645))) (q (q (w 0x107427d48a7850a 0xd7c2d58a0a883b 0x128c2b887770a4e 0xadc2ce861b1872) (w 0x141a521c5390bc6 0x18844074cd5882e 0xbf43634ce7900a 0x6a41744ced8dbe)) (q (w 0x33c6004800f19df 0xdc41b984e111b9 0x33d654d874299e7 0x306060847101cd) (w 0x4da67bc4711265 0x4b44174cf980b2 0x8fc19d4cfb8e46 0x33fe413844c99fb))))))) (q (q (q (q (q (q (w 0x1b7c17e88930db9 0x33f61838cfc9a03 0xca2681c31f1045 0x33aa194c3d913ae) (w 0x96a4ebc1310c4a 0x18ec5a08d05862e 0x1ef436986050506 0x21f43644d0796b2)) (q (w 0x7c3bc80770bfa 0x7f421387c89a13 0x1b24141886905e6 0x1e5c3a887b50f82) (w 0xa0c62a87ac9a17 0x17f465a86c71766 0x342468586250c76 0x341e08b801f1a0e))) (q (q (w 0x1efc684c5fd10f9 0x57468387a5104a 0x334a683c41d022e 0x341e6838d0b8c96) (w 0x1cac3968d090e71 0x45c0cf8d071186 0x148c4d848c3883a 0x2ecc52786170f8a)) (q (w 0x18ec24089210bc6 0x1ef438785fd141e 0xcbc66346178f2e 0x298c38649b18e32) (w 0x26c44eb86250996 0x185e00f864b0c2e 0x17642228c5f16a9 0x189418d82a70bc6)))) (q (q (q (w 0x209449a87bf065e 0x45c30b87a50e36 0x17f43128b028c2f 0x1cec39587390e5a) (w 0x57446181870c2e 0x1d1230bc41d022e 0xc7c36448c3850a 0x1b4a49ac7970f96)) (q (w 0x13aa18fc831063e 0x228418f89b18c4a 0x108c46546858d0a 0xcb418684c9098e) (w 0x21a4281887b0656 0x1ec44768283068a 0x1e6c3d1872b0d8e 0x245434287a70e9a))) (q (q (w 0x7c0ae89351966 0x107408b8617122a 0x1f2c671870e8d0b 0x228400f8ae310fa) (w 0x1efc43e8824926b 0x228448a89351967 0x2ec3294935822e 0x1a140c38934998f)) (q (w 0x185e20e815d0c2e 0x1ecc342c87d0fa9 0x238c3eb8ccf126b 0x299230bc41d0c2e) (w 0x128c3bb82ef1576 0x19942f18c390226 0x17944eb46178c2e 0x1c641978cbe9a0f))))) (q (q (q (q (w 0x28cc3e44cbf9a0e 0x1c3a683c15d0d92 0x341c0c38d09941e 0x5743e587bd0916) (w 0x341e30b841d022e 0x7f2686c9210c75 0x1dd436f8077084e 0xcac45a87ff1096)) (q (w 0x22d442c4d0f8c4a 0x28c431283451a1e 0x1b4c2fa887c9a1f 0x343e68782830dbe) (w 0x1c92436c86d0e31 0x18944eb84cb116a 0x2c82688c86d116b 0x343c0c38d11116a))) (q (q (w 0x45c00f815d1a0e 0x32ca45ac617083a 0x185c20e88b511e2 0x32ce68284ea916b) (w 0x1a4434a83510171 0x183205ccab904fe 0x21f213fc5330a5e 0x107439c872d11f2)) (q (w 0xd4668588b50c2e 0x14a454c83fb0ac5 0x8340e287dd07f7 0x18ec12d825d0bf2) (w 0x189431e88a90fbe 0x1b2c4ce87d500ee 0x185e26589d68a67 0x1f5429981870e22)))) (q (q (q (w 0x45c00f84fb02ba 0x10741a887b30fae 0x1f5a20ec3510e5e 0x10741a88533999e) (w 0x107658882ee86a3 0x303464c8905035d 0x3dc3d14691857a 0x5c464248b5902a)) (q (w 0x1a4649e86909573 0x5c4325831f0f45 0x97416d8cdc863f 0x1dc14181710c96) (w 0x5c4325834719be 0xa0c451813b0626 0x5c43258283165a 0x321468086c6990b))) (q (q (w 0x7c34881710c96 0x192c4344c85998a 0x3214661486982e2 0x283c32c860a99bb) (w 0x1dd4392833703fa 0xbcc5a087ff1096 0x192c43482fd05f2 0x340c03b828302e2)) (q (w 0x1afa0fec1710c96 0x7f436886df19c6 0x7c66e831f19c2 0x7f664281710c96) (w 0x178c3328af918dd 0x1a440fe431f927a 0xc8c5fa83d883fb 0xd7c1ac85588c17)))))) (q (q (q (q (q (w 0x5c4325889290d3 0x140c25b8b54990b 0xb944a8825899bb 0x338e62f8a3499bf) (w 0x3212680c1711759 0x7c418882f05fa 0xfe410480b0990b 0x2f542b1855b0082)) (q (w 0x18f40e28c510a52 0x1884674885719be 0x5c432582851606 0xfe6647807501ee) (w 0x32141fc87730c75 0x3dc0b8864b003e 0xf4c16480b887f3 0xd1c308839b08ae))) (q (q (w 0x2d54281887b05c2 0x20c424582fd0c26 0x3dc32588270ec2 0x336c1a240b982e2) (w 0x5c432582851126 0xc4c425877510b2 0x122c66e487b8276 0xfe431d80b910f6)) (q (w 0x2e60b8864b003e 0x19dc00180f508f5 0x177c306839b0d02 0x131426484c70c5a) (w 0x1fc03e85030a0e 0x5c4325801f07f3 0x1e8c3cd874d0f4e 0xd1467e825a8cef)))) (q (q (q (w 0x1ebc0f882851126 0x18b452485eb096a 0x18843d68683098a 0x23b43d886770c76) (w 0x2e43d3874d0f46 0x5c4325801f06a2 0x332445181fd0626 0x192c5c440b98276)) (q (w 0x7c05c88e902e2 0x2bf457140b99992 0x33940b8801f0c96 0x192c00f8cc90172) (w 0x326205cc4fb02e2 0x7f615e8c0d035e 0x7f2180c1350601 0x55a1a8c133026a))) (q (q (w 0x145fe44b580da 0x2e634880b88cef 0x542194c59d0651 0x472126c327049a) (w 0x27f4458468381fe 0x4c627487b864a 0x1c09c48938012 0x1bc0a94ae3800a)) (q (w 0xd7400a8b1895fb 0x16745224b8986be 0x2ff649d8cb10aea 0x462627c0df02a5) (w 0x137c55b4c8581ba 0x33261418c54991f 0x187c30d8bfd15a5 0x2b4e49d8a0b157e))))) (q (q (q (q (w 0x5525fec59d19e1 0x6b46774cdb81ba 0x1ef45c78ce299bb 0x5c43258cbf02e2) (w 0x2e3e05c8117198a 0x122c65fc7731605 0x1e5c3de87cb01ee 0x20c266fc1710c96)) (q (w 0x192c581862512fa 0x18944174ce382e2 0x338c14284eb19cb 0x338c4d887a299c7) (w 0x228c08b801f19be 0x1ed43a883f899bf 0x8fc59d848b0f82 0x192c00f813b0676))) (q (q (w 0x1ef43e0875102e2 0x2eb4183830d1a12 0x1ef424581710c96 0xfe60b8864b068a) (w 0x32fe0b8864b197d 0x1f221fcc3f90f91 0x23dc3e583f9050a 0x7fc2b643f9803e)) (q (w 0x1a5434f85cd068e 0x1ffc325848909fe 0x20c426484c71096 0x7fc0d844ff8bf2) (w 0x108434a85c7068e 0x1ffc0b8864b10f2 0x215a2b6c7751096 0x16942b6469f92e6)))) (q (q (q (w 0x131c196832b0c5e 0x131431d84ff0992 0x192c41889d70c4a 0x13fe55c885902e2) (w 0x7c27f828510b1 0x15b62fa84ea89ff 0x106c210844913a1 0x192c31c88791966)) (q (w 0x274420e444982e2 0x6c422480e901ea 0xcb41958bad061a 0xd1424585f502e2) (w 0x209c0b8864b0ada 0x7c41787ed0ec2 0x17d44d8801f1642 0x337c08b83f909fe))) (q (q (w 0x332a05cc0b9171e 0x17e441b8a81057a 0x334c31d40f5927a 0x2e440b87a50bfa) (w 0x2e418f883c87f3 0x1914674431f87f2 0x10762fa8cac87f3 0xc7c2fa86450c75)) (q (w 0x309218fc0b9102e 0x27f43b384498576 0x24144dc81aa89ff 0x4cc3b3456d8646) (w 0x20d445e49b1826a 0x2bc400f49d18fe2 0x299c27f4ab98c66 0x20e44e88ab9057a)))))))))) (q (q (w 0x13fe05c88250c42 0xc7c27f8cc31571 0x3e409b4ab98172 0xaf41758325120a) (w 0xc7c27f8ab915e3 0x2a7c21a8c1a89ff 0x2242c985990c5e 0xc8c09989b11932)) (q (w 0x16663f88835064a 0xa9c3d288ef1421 0x20e44e88599057a 0x18dc40b88250c42) (w 0x58c456871b09f6 0xc7e05c831f09fe 0x274448a88f10c75 0x4ff8172))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,16949685320931284596141119062757670946),(14,807167736690843351689300885576),(15,11677712430),(17,15772475422),(28,24181209833117721066348558),(37,90068884532268669761585190),(42,1013423729169260689),(46,71939720343210412343918790),(49,8781713157805590560972),(56,123157786050646),(69,1008928923822727311),(86,936862535504150670),(92,4543811930510354952110716217729055),(96,1103480875222524053),(97,8117544790660069171340),(104,950361788171845811),(122,67706745804945653590917207),(139,12886425686),(149,68917073752787108832157841),(151,85768014356507),(185,136127569817955574348880391086603411529738),(189,702614870398582801),(212,873790146729820294),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(216,14905419600110310195234),(217,873791246241448070),(218,873793445264703622),(219,873797843311214726),(225,107214464712872),(233,10847144907794660253702),(234,10847144912192706764806),(236,8781442908838773768327),(245,819750800968704134),(246,1035923583082487942),(247,1035927981128999046),(254,102816619315338),(269,128651115544635),(270,14228807863),(276,1044888445837303838),(281,837765199746654346),(282,1053937981860438154),(283,1053944578930204810),(284,1053944579064422538),(290,20106865611006487074551378498111995970),(291,100617059377302),(294,6899861494274374975636),(306,122057670385835),(307,100067437764751),(319,576527280676577368),(326,4722659247634501599249),(336,515041091202301341315915432076),(340,16616688732438838669006218255830958086),(342,30225137972940911122120722),(343,1378133375302656018),(344,8412557571359201657000),(345,100617462005907),(352,16376094867),(353,74055451266559896605704358),(358,21270102396305980850987113510334955586),(360,1076488417939357864),(366,3984978655114472939567),(379,164716273852864984474176525813564045574178),(384,842259452384034902),(399,4543811930510834662063011166429215),(404,8412557569709464420508),(413,247606446115881701997610811420),(424,102816619405467),(427,23757406307),(432,14794739153262386675778),(437,102816082534539),(445,17115838912022541379696567684838801414),(448,12027736546106405347334),(449,15053002578592818323462),(452,9150404799260976144438),(454,113263121064070),(455,581901340111485294469973606594),(456,797232803100287120),(464,102816082665619),(467,1071983720075436198),(468,136347630092318),(485,113263389532298),(486,128656552321162),(491,2434149150677748454006948261855266),(492,1026919682631098536),(495,16643997726),(504,129208187412678),(508,4464621008333423632416),(509,71939757277239202746286246),(514,136355079921832),(515,136354475475033),(523,113259362132049),(526,4464503914743112024095),(534,616563056637872164009267445920),(540,8412728724089973784721),(543,123159329751184),(544,8744797145060078903469),(548,102816619405459),(550,247616118703174372530829410332),(551,134702456807590),(552,14228807826),(553,16376012973),(554,100065759379479),(562,106114617516192),(564,15168381141),(569,2596443088316683262692488374386714),(572,47283362340893),(592,531476438915244054),(600,136354476007576),(602,8117346603139205382289),(616,16711999657),(628,508960090113040416),(629,549504032235331615),(632,414381198463688735),(634,38689980055634130512371737),(639,37222907334740827915517156819554803743),(640,1581105),(658,23757373539),(659,15705358563),(661,136355079987377),(665,123158188269632),(677,35667112149311342361632815),(682,1049465720126496918),(692,14161469587),(693,2271889873848535090615370251567138),(694,873801144329453714),(699,869265104410837072),(700,128108541313192),(701,136355079848104),(708,7489927591911066394671),(710,15772475614),(711,1076490618572988554),(714,12282405014),(718,1026919683100868776),(723,1062916040097063000),(724,1639371844329504812),(727,8781708637711677890730),(729,130307833036972),(752,204517015191604),(754,2039901),(767,14352107386729103278134),(770,648567827518971919),(773,8744783614469786189992),(779,2596388618048149638249384660688925),(792,1099006967040090284),(796,553991138517336086),(806,14905550241887463145536),(807,14351864145614343323654),(808,71939757272735053362872459),(809,4316799350066922192914),(810,14942159955973048975366),(811,14315123789751604543522),(812,15089887040847405711394),(813,14499591230488700059682),(814,14794739135668052885538),(815,269902968788123804504984715298),(816,14499591248083033849922),(817,14905509708940389826614),(818,2040024),(819,8523395675534191108231),(821,11031603344631304355874),(822,8590934134),(823,3186995),(826,80273610948638),(827,10470252679),(828,15053083661530066239542),(829,14647165200672710262850),(830,14757976289297786732608),(831,71939277558301698372518023),(832,15052993570294320398402),(833,65288709594692868663033990),(834,7084126249934266040379),(835,3318087),(836,589330188498078278923557355655),(839,3318097),(840,12550856857),(841,38689795628729638756933664),(842,14942313105852063088706),(843,3187043),(844,508950193568473105),(846,8707921675711766184130),(847,9150639005139001606187),(848,16711991473),(849,1058448728514674830),(851,1035908187906162790),(852,75264044999740253590274208),(854,80273610948720),(855,1053965466362183771),(856,74960300722633429914534008),(857,1053922586415644778),(858,16040878255),(859,130307833077937),(860,3948026620171965292558),(861,544965794837291033),(865,396364600662482975),(870,8781663602815117344928),(882,684627416971264024),(883,508960090381475872),(900,4464621029226963206169),(901,1013431976244936864),(915,436896997308817433),(932,2596440612436604687422291097944078),(933,4722659247085215547417),(935,819735405792378934),(937,837749804301860922),(939,864771402066083904),(940,4464621029226963197977),(941,927840490828922958),(943,98967590600790),(945,80273610948698),(947,1008886590141939808),(949,122408203798455938494070850),(951,134156123947218),(953,2596452991836997541229438672568342),(955,16376414420),(956,6715398548333900587023),(957,71939646596776408078729384),(959,1117019160016011358),(960,75264044999737504878420162),(963,123710025212097),(965,873801142382968966),(966,9039967574835913449642),(967,9150643533481265135814),(968,15772401839),(970,1053942376617959478),(1017,436899197540114461),(1069,8264925050529462878257),(1070,864786795631353905),(1071,64878166204483),(1072,1026942225639678146),(1073,576525630670880859),(1074,1053945129088696492),(1075,216198623455862801),(1076,130857454854339),(1077,9150621011627119288416),(1078,47152829736813112009818144),(1079,1117015863091658841),(1080,71939757236698009872507022),(1081,4722875425365424341009),(1082,15168135349),(1083,9003074082841747325122),(1084,4722803380417380745247),(1085,8670843515786073686150),(1086,576525629798441019),(1087,1035907085978312785),(1088,79171347423262),(1089,576527830633734238),(1090,752166015937077346),(1091,130857723322563),(1092,74962182506742967994745030),(1093,8412670175645416308881),(1094,463901001410535466),(1095,100617059246215),(1096,12550856874),(1097,8412526040113757683728),(1098,85769423954013),(1099,4169401061505165893649),(1100,12483256427),(1101,15436030071),(1102,16644882551),(1103,8781713157803979694219),(1104,136351656632407),(1105,16644489335),(1106,136354878374007),(1107,38689795678270883321356335),(1108,481917598943272974),(1109,6862972480582209224718),(1111,4464548966683981905950),(1112,873801144060690566),(1113,508942495175229478),(1114,100061598179351),(1115,1062978716488294539),(1116,16375980203),(1117,2028478670243140771177216585777168),(1118,136904500068509),(1119,16711827634),(1120,80273610948694),(1121,35737416622110),(1122,4722803382616404000799),(1123,95),(1124,707150362641645626),(1125,2028448957264014187371642338213922),(1126,8412728726288862822560),(1127,8412728721340187803801),(1128,1026944424931295426),(1129,120959232483488),(1130,977328953398583327),(1131,14899863727),(1132,8412728724089973891266),(1133,8301989711202151415872),(1134,1876188),(1135,1117005969500332110),(1136,15235530927),(1137,105565331054656),(1138,12214788126),(1139,106114617548960),(1140,1116998272918667321),(1141,1040432131183337622),(1142,1117015865104736310),(1143,9150593972441799458873),(1144,136354475204704),(1145,14315123807345938333762),(1146,229),(1147,136351925067834),(1148,16643973150),(1149,616563056637872157411526312093),(1150,117112015798416),(1151,16711950489),(1152,106115422896301),(1153,1876146),(1154,12550815883),(1155,1116998272918937664),(1156,16711958706),(1157,129758144553130),(1158,15503990991),(1159,16712007896),(1160,136352327802993),(1161,136354475286641),(1162,136354475802753),(1163,15101075609),(1164,1116992773347090489),(1165,16711917781),(1166,8486475161390424465556),(1167,116011027546259),(1168,15704998011),(1169,62264033538115550323064846),(1170,1044962120432017583),(1171,1040432130981970062),(1172,8486340029205837258813),(1173,130857387450534),(1174,53332085841953),(1175,783706608773414958),(1176,121508115734677),(1177,116560246309013),(1178,7084387464211822526528),(1179,16644833409),(1180,7121285486199667286183),(1181,2040037),(1182,102816619372691),(1183,1802421),(1184,123159598211216),(1185,4464643538426188316697),(1186,8523395675534191083655),(1187,38690090871222504845148185),(1188,6494024117452704669832),(1189,14564352155),(1190,1035927975893524519),(1191,508942495779258400),(1192,12549775403),(1193,97309933518862),(1194,299615645240557871899471110176),(1195,16616688715103144019930474951534026758),(1196,2170465435547780508135207559380998),(1197,4353683833213707083801),(1198,54407565543407564495143048),(1199,977373487780929670),(1200,12953428139),(1201,71939277558301695017074823),(1202,941322698448797744),(1203,4464643520832861315094),(1204,4353724365610353369110),(1205,71939720181062681064751242),(1206,391843957598208031),(1207,589329282504743856253971128342),(1208,1116998270905163831),(1209,9150422825756194070571),(1210,38690090871222504912248857),(1211,463901001343385614),(1212,1071985919098314891),(1213,1071985919098216587),(1214,4722911454162376327200),(1215,4722659249284775673885),(1216,1103505068840812700),(1217,1802357),(1218,4722875446807511965743),(1219,864757652734271518),(1220,1116999922856960055),(1221,508932599234945041),(1222,463901001410535438),(1223,4353683833214512390169),(1224,4464643520833666670617),(1225,14765433011),(1226,69520872399639044158505094),(1227,1802349),(1228,806209208243904550),(1229,9187505490382368080066),(1230,864786795630829615),(1231,9039481123398356893752),(1232,819738700904062999),(1233,806192165813674015),(1234,38690090871222506590363704),(1235,316949224417054773988259455001),(1236,8412710712439907877058),(1237,864790646137094288),(1238,9039931536143424225474),(1239,9187505493132019597506),(1240,8264983604474263158880),(1241,4722911480554212614192),(1242,977334450822586399),(1243,1067477914444718154),(1244,12282380423),(1245,102816619479190),(1246,1013431976446238880),(1247,4722911480553876881456),(1248,5313171247268398153742),(1249,102816619511962),(1250,510069986276425370615704436753),(1251,38690090848697359345770513),(1252,1013431976714641568),(1253,16712040668),(1254,38689795628729638756548625),(1255,12550856854),(1257,12483739734),(1258,38689205319407381590048793),(1259,2596388618048186549767325564010527),(1260,124258908332215),(1261,36573252854964684002082833),(1262,2028466290842674116885172300431366),(1263,134156191064274),(1264,4501275802401184669725),(1265,544971293066723360),(1266,549504033309311041),(1267,360331405596811281),(1268,9039954005207722934360),(1269,71939646596776410427801794),(1270,12953297049),(1271,3468402267056396263453),(1272,8412728726838417309849),(1273,134702725243050),(1274,15168348338),(1275,4353868498392762802201),(1276,8191291231260732776587),(1277,134155586724023),(1278,129205166907531),(1279,1802453),(1280,71939277558301698171396231),(1281,71032878404546850786484418),(1282,544983389170819097),(1283,15503966415),(1284,299615645240557872449226924064),(1285,9187505488733100589209),(1286,1933493),(1287,38689205319406831901343773),(1289,1058448729051447435),(1290,12953444525),(1291,576527829425700919),(1292,576527829425700951),(1293,106114214731921),(1294,15772401871),(1295,38689205319406831364472861),(1296,8412728721340188074137),(1297,463919145969901590),(1298,100617260589203),(1299,136905574064341),(1300,1067482318397464759),(1301,100616656593031),(1302,1058448728716075162),(1303,16376406229),(1304,74958713915301084124602400),(1305,4169401061505165950993),(1306,3579091739248066830368),(1307,14765662413),(1308,136904701575337),(1309,4722875442959758254112),(1310,8781650092566125297799),(1311,4722911482202070376473),(1312,1067476821644869837),(1313,9187546004635394605209),(1314,1035928531555958952),(1315,4353827965996116467737),(1316,15772385453),(1317,1071953480082833547),(1318,136904365760693),(1319,2040034),(1320,4501415413990170116127),(1321,4722875449008145948689),(1322,8117342099539577962640),(1323,35364769950886800243834932),(1324,71939646596776409689555138),(1325,8781690634858375987335),(1326,8781690634858376011911),(1327,12282150963),(1328,12282151059),(1329,576527828821663799),(1330,136905574105255),(1331,100617260572807),(1332,136903292018869),(1333,2040044),(1334,9187577552375861838018),(1335,16712007861),(1336,68010268680586249780183184),(1337,544999334170386520),(1338,71938244396500788295458962),(1339,14564352151),(1340,4722875449006535221265),(1341,136903694819497),(1342,15839535317),(1343,38689795484595205469085713),(1344,127005875183751),(1345,2040028),(1346,1013431975707648145),(1347,1053937981860438159),(1348,873792346357121158),(1349,38690090776634817572503577),(1350,576525630670880827),(1351,100617260769449),(1352,12550856858),(1353,4169256924873861890073),(1354,8117143919712879181880),(1355,15772426447),(1356,1071985919434244266),(1357,576525630670856271),(1358,893021),(1359,1026942224498704541),(1360,127005875314838),(1361,1071952929924194439),(1362,129758144553162),(1363,15168086194),(1364,129208119910581),(1365,16711909557),(1366,129205167038618),(1367,12550856870),(1368,4722875425365692899360),(1369,65289816489413132611166344),(1370,7969754636150751019153),(1371,14765629613),(1373,1049465722005545110),(1374,8412728729037172129949),(1375,16711876789),(1376,1998957),(1377,136903292051637),(1378,53199119357155448965939336),(1379,1035930730914783406),(1380,725149913113362480),(1381,32040224014487368405155874),(1382,589330793994194933590863241416),(1383,71939757254709658328088714),(1384,8781582520427289559175),(1385,75263159416391684324688025),(1386,16376488109),(1387,8670987650219026014347),(1388,1008927826257715356),(1389,123616834470152191827386402),(1390,9187577533127898046572),(1391,12953297041),(1392,1026942225639629000),(1393,12483518599),(1394,136354476007629),(1395,1581089),(1396,99517682008208),(1397,4722659249284574347289),(1398,12550619283),(1399,8781695141206782566535),(1400,102816619397273),(1401,8781442908838572466311),(1402,129205167055002),(1403,129208120189141),(1404,14564352146),(1405,8781695141208057569449),(1406,66498483964537087903039633),(1407,12550840490),(1408,8781708649256818393226),(1409,549504032235569217),(1410,990879889489027212),(1411,71032915325061543705018562),(1412,1040428282691272873),(1413,12550750355),(1414,36876185524866912287842330),(1415,486447590205251631),(1416,91812442529806),(1417,508963937799643153),(1418,4464643520832861364249),(1419,873796744135131270),(1420,1017928976990388370),(1421,127005875363990),(1422,39549157744366023161490262293113553030),(1423,71939609680754869359984774),(1425,1116954837042126938),(1426,8634085135073625366571),(1427,4722659249284238778385),(1428,8265069139326038040614),(1429,16711950541),(1430,614076294640081469416294187040),(1431,1121530463070519464),(1432,134155452711068),(1433,6862837375892594237487),(1434,1876088),(1435,508942495779250208),(1436,8781690634858308878479),(1437,508942495175229454),(1438,8781690634855624401031),(1439,8486511180284925698087),(1440,4722659249833927507985),(1441,69823878811473872481214658),(1442,16711958740),(1443,508950193300037649),(1444,79170139185167),(1445,113259361722383),(1446,3800452665383265624078),(1447,4722875446807444717585),(1448,5756032719373581115408),(1449,128656552321179),(1450,396364601467789343),(1451,123158188392481),(1452,12214788186),(1453,69520835190854387031949326),(1454,7600923311624432263215),(1455,927847080649941007),(1456,71939498851661743459262606),(1457,564559297937638673671957897362),(1458,98967590600734),(1459,8412526040113757700186),(1460,8781523980229606236330),(1461,864790096045736000),(1462,864749957629435968),(1463,136905574064281),(1464,1071985919434211494),(1465,1035933472713662528),(1466,1071985919501590694),(1467,14832787602),(1468,134155251105938),(1469,1098981125161058475),(1470,16376479916),(1471,71937949244090909535092874),(1472,1071985919098577069),(1473,129207784300717),(1474,58032903917492130325921817),(1475,460560847443929816516740464672),(1476,13087752374),(1477,1116976276981891161),(1478,15503966383),(1480,279048158010132321621127127005903496290314),(1481,8670987641421523443850),(1482,4178562654333706465385734193397792),(1483,102815948292235),(1484,2028466291749516073564784185065478),(1485,8781708649256550097071),(1486,71939831077705953421156518),(1487,8781690634856295686279),(1488,8781442908838773792903),(1489,788210208870621214),(1490,1071953480082710663),(1491,71939314388726255191449766),(1492,589330187723269991831885406374),(1493,4464621031976145002543),(1495,927820691297132586),(1496,129208120189129),(1497,16712032487),(1498,1121525515335098537),(1499,7158178969947227742342),(1500,1103511113872875695),(1501,990862294349643824),(1502,38689205319406831901335581),(1503,927841585306673206),(1504,918845935957803149),(1505,508963939007725616),(1506,1116992771736944734),(1507,927841582420713487),(1508,4464548966684519170080),(1509,12282093703),(1510,16711991463),(1511,1121530459916198055),(1512,124256760586387),(1513,1121530459916198038),(1514,9150657044280012767398),(1515,869283245211238416),(1516,7121168354119737008158),(1517,16376414429),(1518,8265069165717538734161),(1519,16376406173),(1520,8191291231260732743815),(1521,15101190319),(1522,69517957539321729878720542),(1523,16712024245),(1524,1116991675178483832),(1525,4501492001574866247722),(1526,85772310077578),(1527,8265136729060617158800),(1528,70729835225346106966786186),(1529,102816283811987),(1530,130304678707373),(1531,15101075601),(1532,102816619569321),(1533,71939498851661743459262635),(1534,68915929878992161663680658),(1535,124806650757288),(1536,564559297457987292910505246854),(1537,8412526040113757872262),(1538,106115020210320),(1539,12953444521),(1540,111612980969628),(1541,68915893003520062491336849),(1542,12550856839),(1543,8412557571358731862166),(1544,43526052381573457734139934),(1545,136904634179752),(1546,1117014218186694808),(1547,8596759261228663439377),(1548,16711819465),(1549,7674777890850203615367),(1550,1067423488015138864),(1551,1058470170803429546),(1552,4722875446807444709393),(1553,648580472037040158),(1555,127005875388591),(1556,71939609680759267473563782),(1557,927798153926205470),(1558,5030423857687630039026178384912416),(1559,15503015966),(1560,8523413698176957669511),(1561,8486430115490425069607),(1562,85765866643483),(1563,216198623187427345),(1564,2040040),(1565,136904500322498),(1566,481918149437243418),(1567,3948017612972643278879),(1568,100065758928919),(1569,8633913996085943459883),(1570,549505682912321630),(1571,1008905284121591904),(1572,16711950422),(1573,6862891406993494630427),(1574,1008885483583037465),(1575,66498779112442267255906444),(1576,9150620988537844391975),(1577,1071985917487882413),(1578,3947868970543292342289),(1579,355825057190371342),(1580,13087752347),(1581,4353823445353052291103),(1582,94011465785382),(1583,2039897),(1584,355810761995763743),(1585,16711983320),(1586,579425455088583571087947325454),(1587,16644055105),(1588,8302030247994227081244),(1589,106114617442449),(1590,102816619536523),(1591,134154512982199),(1592,1076485117055426698),(1593,106114483224721),(1594,614056948690868023731757441056),(1595,47282154250255),(1596,8781708631663357329583),(1597,112736502093620529255030818),(1598,289712125036910250448807927842),(1599,9150233632238566301712),(1600,810745251450986582),(1601,100616455266439),(1602,6678442016945168629896),(1603,8781690617264579412143),(1604,8781708621766947094667),(1605,8781582520977380950155),(1606,102816216883354),(1607,13758734493),(1608,75263860496262470588244121),(1609,1013428677307007121),(1610,564568668182714883271296229521),(1611,999846400638591007),(1612,15168061586),(1613,15101075613),(1614,614056948690868023731555663889),(1615,564568668182813991052883787921),(1616,136904500330690),(1617,589329282504856493531709431974),(1618,9187550532425552830630),(1619,112434824135643815970537524),(1620,4464643526331560509462),(1621,8707439716875834687520),(1623,1116946039942357079),(1624,136904701452441),(1626,126456051982423),(1627,1121530462668038296),(1628,8781438404139701903502),(1629,8781492448434943303822),(1630,8781474434036165386382),(1631,2393564522011632938528907152580630),(1632,8633652752125868597278),(1633,136904231321753),(1634,16711393433),(1635,4316911943906366947368),(1636,3947895998188370518033),(1638,102816283852946),(1639,105561774104640),(1640,15033958529),(1642,62264992948960715774558240),(1643,36574175444404037633703953),(1644,1116954284601581623),(1645,8117382631936224346265),(1646,873798942822842502),(1648,41210611579740937163839757370727514144),(1650,8255307835),(1651,128656685883470),(1653,2596450515956918974974137769132058),(1654,9150404794861318774800),(1657,15369765020),(1658,8633652752125667172382),(1659,134702188167317),(1660,85772310036623),(1661,85769423413275),(1663,28110846098317551004565532),(1664,436884901741330463),(1670,1053944575976980574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576111,get4 s2576111 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576111 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ec2ccc6491561 0x58c3df832f003e 0x2e418f84ff0e36 0x18f42948c2889ff) (w 0x27463128824915b 0x2e418f87bf09fe 0xc7e04088a88173 0x2c0227fc0b90e71)) (q (w 0x290c1914a118c7a 0x29ac52785ad0b26 0x290c2fe8cc09487 0x17f44314ab98e6e) (w 0x266617e89989603 0x2664590cc5d0645 0x17f40118741039a 0x1d1c58087430e6e))) (q (q (w 0x1ca432587371572 0x2e439584ff0172 0x15b227fc0b90e5a 0x15b649e8733057a) (w 0x24f629381e9035d 0x13fc39680b90ad9 0x2e439488c30172 0x15b6245861289ff)) (q (w 0x20ba394c64b05fa 0x1e8a461c8550c42 0x188440f47958f2a 0x17f42a54999902a) (w 0x1e7c17e88128a97 0x20742fd87a09573 0x19943a34b01996a 0x2eb63108742971f)))) (q (q (q (w 0x17e4612c4d10e81 0x30a639b88f916ca 0x31763a385f30e81 0x2e4325887d0e71) (w 0x4c35644ff89fe 0x232a325c00f0012 0x232e3b888470ff6 0x22b2656c6250e71)) (q (w 0x33143834cb39456 0x199424087390fe6 0x1cec27f80b911f2 0x218c3ea40b98172) (w 0x218e31087d489ff 0x32d63ee87df142e 0x2b32660c63d1701 0x1f72566c3750b56))) (q (q (w 0x326250bc799142e 0xb9415385dd123e 0x1cbc07b81cd0bf6 0x1f5431287b30f32) (w 0x290e52187b2923f 0x1f8c2a385670fc1 0x189448f85231486 0x1f740e685fb0faa)) (q (w 0x32d43e98a170f32 0x333c05c87990efa 0x18ea48fc0b90fae 0x238c27f4907920e) (w 0x297227fc0b90fbe 0x4cc3ab4a178c7a 0x1c444fe8a1710f6 0x2dac245877302ca))))) (q (q (q (q (w 0x2ecc66088750fc6 0x1f3c31287b30a52 0x1e643e980f70faa 0x21ec471863a90f7) (w 0x247c27f84fb0e5e 0x1f5c66780b90fae 0x173c30c44ff8172 0x11ec1bd847c90f7)) (q (w 0x28643e9437b8bf2 0x1c4248fc0b90fba 0x1a443d949fd82ca 0x247c50bc7d50c4a) (w 0x1dda48fc0b909fe 0x85c5284a198946 0x1f5c667891e9487 0x2ef4388491f8172))) (q (q (w 0x15c45348b6b191e 0x12045058abb14ee 0x1f3c3328c391942 0x247c3eb87d50fb6) (w 0x14cc05c872f09fe 0x4d43ab45338172 0x17d450b863a923f 0x14cc48a87e30fa6)) (q (w 0xf6205cc0b909fe 0x59438744ff8496 0x24565a5825c8a67 0x1b1c1de86990f5d) (w 0x254c1a44a178f5a 0x29461de869892a7 0x29762ce80131931 0x2aee10482010ab5)))) (q (q (q (w 0x32863e5862310ad 0x32d63a186230e59 0x33160b2816f0d7d 0x20c2665c1bf16f9) (w 0x1d12667c8570c42 0x167464c4c239846 0x1f2410b885499a7 0x70c0098bfc99bf)) (q (w 0x33140bd86c097fb 0x1ee4040872c82f7 0x2cce59987c8998b 0x338e40882870d9d) (w 0x287a674c5011151 0x32b43964cef882a 0x13145dd8894995b 0x335c39b4cf18a0a))) (q (q (w 0x335e3a287470d82 0x204a67ec1610e35 0x3e40d44d038bea 0x341617582e91372) (w 0x2282683c9370c75 0x1b72684c63b1986 0xd240c9827710ce 0x191c66f87450696)) (q (w 0x2e400f89ed1a12 0x244a684c92100e2 0x17f44f6863b1986 0x2e468487a51076) (w 0x31d2038c92100e2 0x2e2489c6d302de 0xf0c4c04c7593da 0x944629862f0c56)))))) (q (q (q (q (q (w 0xd2c1a481930546 0x1c463a83c38c7a 0x2f12038c0b909f6 0x2e44f68cc3126e) (w 0x6fc2f58b7c9303 0x2eb65d6873898eb 0x34263108bbd0e41 0x342e1a681931461)) (q (w 0xa7431784c51225 0x1c640b28d0b04a2 0x2eb4667848b1a12 0x260463a83291332) (w 0x23d44f68cc3126e 0xf0a038c0710172 0x330c683491393da 0x20e42fe862113da))) (q (q (w 0x1c43d28817104a 0x1c605c84fb1226 0x1c1a489c427143d 0x33c24c0c7390996) (w 0x330a4ccc6d3084e 0x5ec66b4d0793da 0x122c21386de99af 0x30b407b877319e2)) (q (w 0x2f1466b817b19c2 0x26644174bc5926e 0x244c368499982f6 0x26645e287171042) (w 0xd2413b8d07126e 0x1c450d89ed02f6 0x324451c49998172 0x18841fd8838978b)))) (q (q (q (w 0x20dc5e289370c76 0x96c0e281cd041a 0x17f4412863d04ba 0x1dc41d885b102e) (w 0x26643d2873b0daa 0x1c450d801f09f6 0x1a4465640718172 0x2666114850287f7)) (q (w 0x30b64eb8c4b19d5 0x1ef43028ce91059 0x22444908999185a 0x64c0ae8cc30af6) (w 0x13841b484c50696 0x27b4317862b08da 0x266666189368c0b 0x92c00f89ed0c0a))) (q (q (w 0xd2415182510786 0x13ec4f6834b0326 0x244a302c0b900e2 0x205441086d10c8e) (w 0x64c3028c4b8e2e 0x2e44f6834b02ba 0x30a41fd863a8c0b 0x44e08982ee87f7)) (q (w 0xd2c10482010c3e 0x132c3924c298692 0x30b631d8c2d0bea 0x1b2438789130f91) (w 0x5ec5188c2d0c4a 0x6ec1fd8c290d22 0x18144f68a1b0372 0x27b44cc80b900e2))))) (q (q (q (q (w 0x286c0bd8c4b0172 0xfee05c89ed0c0a 0x315431d80f50f7d 0x1b541e188390c42) (w 0xd2c1a4819304ee 0x27b441288170e76 0xfec3c480b900e2 0x317c1bd40f589f6)) (q (w 0x2f141e78837039e 0x205c3b2883315a6 0x3a412d820d0372 0x3e417481ad0092) (w 0x216c12e81c505de 0x1b5403b88251076 0x1e2427d873b1436 0x28ac1fd87f10172))) (q (q (w 0x1efa0e7c07101ea 0x23c431d8625155e 0x216c12e81c5039e 0x286c36a80771076) (w 0x1c439d882501ea 0x1c61fd87890172 0x2e403889ed1331 0x2e665b862c80e3)) (q (w 0x5ac37640f58bde 0x21f437541cf82e2 0x60c371437b8dee 0x1894375418382e2) (w 0x32fc41743c38dee 0x178c05c43fb9042 0x1e8c31287968173 0x18ec24687728c0b)))) (q (q (q (w 0x2a443d9491381e2 0x11ce23989d7024a 0x13144ccca830fc5 0x1f4c48984730bea) (w 0x1f5439786ed039e 0x11ce27e825700e2 0x13f412b80710171 0x1b7c44b88589437)) (q (w 0x2082518c5f515be 0x225e56f86d1112e 0x95c03884071462 0x2ffc6694a3189fa) (w 0x115c67f4ad38026 0x141c281842307a6 0x108e3f686d3140a 0x108a5b3c01316cd))) (q (q (w 0x4ec489883115be 0x1c42038a31112e 0x273a211c4fd04ae 0x18ec3b983c301d2) (w 0x1c142fa86f7080e 0x13f412b80710dea 0x1b02211ca1b0846 0xd2c3a2818d139a)) (q (w 0x108c3718737091a 0x2b9c27e825700e2 0x1c7c30b882a8847 0x3d45fe46178f8a) (w 0xd2c0ce829f053a 0x1dce27e80f58692 0x225e4188a0f0e49 0x273638b8a0f1029))))))) (q (q (q (q (q (q (w 0x1dcc20388970bea 0x13f4679825700e2 0x20bc2b386168ee7 0x133c166856507e2) (w 0xe54490850308ae 0x21e431d84f506ee 0x1fb4413871913ee 0x27341bd88971226)) (q (w 0xbaa267c4fd080e 0xc94482861797da 0xd2c0ce8c0b139b 0x13f467984cf0692) (w 0x95c038877301ea 0x3d627e842319e6 0x1cdc371898113a9 0x108c12b807101ea))) (q (q (w 0x59437040f589fa 0x5dc38344cf82d6 0x3d40bbc4cf0dc6 0x13f412b80710846) (w 0x108e424864a81eb 0x208207ac0f508e5 0x204a239c8030d26 0x2c32325c6f3093a)) (q (w 0x1a4c42c47738c42 0x2d9a4c0c4fd080e 0x12743e549d59052 0x286e545874693ef) (w 0x224a518c3d90645 0x93c55246d78dae 0x27dc37548939532 0x2a2e2fa875e93ef)))) (q (q (q (w 0x5be0b781810dc5 0x5bc360816b0d79 0x2a6668188028303 0x2c3640a85f91055) (w 0x20525b3c48d0dfd 0x1c5a5e2c8310bea 0x21625f6c7250bea 0x105a605c8210bea)) (q (w 0x17d44c04c29853a 0x30b659a859c9303 0x312e4028693105d 0x13f405c89811531) (w 0x22724c0c16b0202 0x18fc4c085bb0172 0x40419f80f509fa 0x19941d782d09303))) (q (q (w 0x315631f82d19872 0x19942348575095d 0x13f405c45759872 0xdf45234c5f8202) (w 0x244c2468c4a9923 0xb32625c16b1302 0x29cc21083d308b6 0x2f242818567197f)) (q (w 0x1fb4413882f1056 0x244c62585bb1062 0x5ac19f80f50c7e 0x260662f8981091a) (w 0x213a625c0251375 0xd2262fc7c50c46 0x17cc42c4cc384a2 0x334e2838a3310fe))))) (q (q (q (q (w 0x335e3e285f30f95 0x1b7a670c5570a4d 0x141c669887f0be6 0x8c42d14cd38c76) (w 0x86e10d87ba99d7 0x3002678c1450ced 0x300600781c30012 0xbbc53bca770ba9)) (q (w 0x30e433285530a9a 0x2e5440245538bc6 0x140c2838895082a 0x281c5caccd515be) (w 0x5ac679c33f01ea 0x114e2298b7c99ff 0x29de2f18a770cc9 0x283e38f8a0f1055))) (q (q (w 0x9fc22d885f0599 0x106c2108a730ace 0x17cc2818507112a 0x334c56f8897141e) (w 0x2874293892114ee 0xb3619f80f5172a 0x106e3dc86251009 0x21644188cef0e49)) (q (w 0x5ac23944219026 0x15d462a445b9302 0x2484293863b113a 0x40427e845b143a) (w 0x116e67f833f01ea 0x23cc34383bb0039 0x105431d85ff0cc6 0x212c65088570c96)))) (q (q (q (w 0xb642a9886f0ffe 0x163429e863f09fa 0x40419f80f5140e 0x7624e849b092a) (w 0xfd43a4853f0aed 0x192c04084151716 0x13f4332886f10a6 0x8041a443bb8902)) (q (w 0xa9c239c2e9148a 0x328442b8b8b1486 0x120412b866513ee 0xcfc07a83bb143a) (w 0x40422d849d003a 0x33a200ec98102d6 0x1ae45c543bb8102 0x116e20a864b0102))) (q (q (w 0x3d431f858f1955 0xaf4192805f067e 0x30340d544959122 0x165c4ec835d0ad2) (w 0xaf4192805f0b82 0x29ac203449b9122 0x95c24d858f092a 0x18fc0b5810109fa)) (q (w 0xc9402f833f01ea 0x6aa24ac891057a 0x14fe317834d19e2 0x93c125835d0ad2) (w 0x16ec293823513b2 0xc9402f8495143a 0x95c31f82bd1122 0x7600e833f01ea)))))) (q (q (q (q (q (w 0x5dc0b78adf0d81 0x5de51986c082df 0x3d424ac5530c7d 0x149c53b4553867e) (w 0xbbc3498735143a 0x5bc3328bcd0902 0xcfc07a85530e8a 0x286c0b7c01d0202)) (q (w 0x1d142dd8735082a 0x7419f80f50c7e 0x32d431d455395ce 0x2f2465f85028aeb) (w 0x1cc42bbc5670be6 0x1d043a2849d0e7a 0x740b787470aa6 0x31c544401d95ce))) (q (q (w 0x3034192832305d6 0x33c29f416f857a 0x2764192824b049e 0x14fe15e8c6d1122) (w 0xa8a2a9c2871151 0xbc0f6458f84a2 0x163445487008b2f 0xcfc07a85f30dfe)) (q (w 0x1dc1a482770dd6 0x1c1456f86bd0dc6 0x7437886fd117a 0x744f6837b13da) (w 0x299416682ee8bff 0x19942f184950902 0x1b8c267833f01ea 0x1bca166c5ff003a)))) (q (q (q (w 0x33cc2dd870108b6 0x133c2f986ff0b1a 0x18fc38186e30bfe 0xb34382833f01ea) (w 0x741bd42cd803a 0x44c1a7401d859a 0x44e33286a1179a 0x178c089854d1431)) (q (w 0x1082089cc390cca 0x227419f80f5140e 0xcfc07a863f0226 0x18fc089872502ca) (w 0x18ea166c33f01ea 0x2874210437b9942 0x44c1bd872502ca 0x18fc00e85ff059a))) (q (q (w 0x20aa166c33f01ea 0x21444068415143e 0x3d42c68a1d0e3e 0x207a1bdc5f3067e) (w 0x281c47b8a990776 0x3d42ff837b1136 0xb342fa8601067e 0xdec0b2871686f7)) (q (w 0xdee16685ff0bea 0x203c1ddc48b0d25 0x18ec311821b10aa 0x1ee41dd87ba8437) (w 0x1634503821b0f92 0xdec166833f01ea 0xeee0c9834a8437 0x1b9a22dc01d19aa))))) (q (q (q (q (w 0x200c40e8415048a 0x122c41087e91032 0xb3422d84930932 0x3d450e857d0436) (w 0x2b9c1bd8d0d067e 0x44e089863e8437 0x91619f80f5003a 0x1d1439a8415115d)) (q (w 0x9143a3863f0b76 0x91610d833f01ea 0x15dc3a3848b0e6d 0x3d408987470e8a) (w 0x1cf4398801d067e 0x5ec10d82450e82 0x762ff801d0776 0x77c10dc2090ab5))) (q (q (w 0x2a9c48083d8848b 0x2abc4488ac70aae 0xd2447a863f057a 0x7419f80f504ae) (w 0x7600e834917f2 0xb3642885f91041 0xdee38f85f90e2d 0xeee36f807b1025)) (q (w 0x30222dc3dd16a5 0x138c03840c185aa 0x124e12b899c80e3 0x2e5a24ac2d91341) (w 0x16d44494499826a 0x138e2798b4c899f 0x2b42279c5b710e1 0xd9450145578b7e)))) (q (q (q (w 0x192e0648bf28bff 0x316a328c5b70ca1 0x17d44a346638bfa 0x1ae62de8c868d27) (w 0x2e9a373c6411365 0x17dc39446fd8c7a 0xf5e29783d68e53 0x250a39ec45f14e1)) (q (w 0x14ec16147498bee 0x1ffe0c38c948587 0x182a272c4e51779 0x5b45a0460b8a72) (w 0x21be3108a4290bf 0xaa2276c4ed18c9 0x13dc31d42a9834a 0x139e2738c9c89ef))) (q (q (w 0x1dca438c5f30c25 0x17a451744ef89de 0x224e32488a68ee7 0x1afa44ac64512f9) (w 0xf6244bc6d30996 0x167451848a7849e 0x1ec2fa86d0915f 0xed21ddca990776)) (q (w 0x17d436f494386ee 0x2a2c5f449478da2 0x207c2a9882092fb 0x21642a988569303) (w 0xeec4a389810bea 0x92c11a43bb91ee 0x260661587408aa7 0xc9402f89010469)))))))) (q (q (q (q (q (q (q (w 0x95c4cec2bd1122 0x27143a245758aea 0x8c54b87411846 0x1d1c0cc86c10aea) (w 0x254a2bac01d0e76 0x163441b49a1841a 0x2a343df49b39072 0x7412b8839133a)) (q (w 0x101c52386f8933b 0x2f744f349c5902e 0xdf44e281930daa 0x28744d9883b100e) (w 0x7440b899d0afa 0x3384178499d8aea 0x4dc00a80c70a7e 0x2244192805f046a))) (q (q (w 0x124427a49b3857a 0x95c4d98d0c938b 0x18943694a038c7e 0x12ec34c4a0f8d92) (w 0x28663de87c90f72 0x20141438b23169d 0x2864312882f1056 0xdf44094a19941e)) (q (w 0x28644e2847f10a6 0xdf45a349c581e2 0x1af437f87030de6 0x200a4e2c63b138a) (w 0x1b44410881d138e 0x2a5c24d89c51046 0x6640cb8a030b1a 0x15d431f899d0322)))) (q (q (q (w 0x24341dd457584ae 0x6440cc863f1366 0x15d444e88f10b1a 0x138a1ddc01d04ae) (w 0x44c05c407b80f6 0x19dc19341138776 0xd742ea457581fa 0x337c14386da933b)) (q (w 0x145431649b3842e 0xeec08986650bc6 0x147c38584b28227 0x1354061851a8777) (w 0x13561be882a8187 0x138a089c1130695 0x32c2ee470b8832 0x128625087e8938b))) (q (q (w 0x271e3dd848b0f7d 0x7942de892b0d71 0x1b5467e873a9407 0x122c539417b82f6) (w 0x109621286949433 0x109250dc2770dcd 0x40ea441f883e 0x69432d82ad0cd2)) (q (w 0x14b42988b0e834b 0x90c16381f3034a 0x22a44378c3d04be 0x14fa0d2c131042e) (w 0x149c11a89d906ba 0x126c192805f143a 0x75631f82bd1122 0xaf4448826b05d1))))) (q (q (q (q (w 0x1d0a0eac1d50c7e 0x2a3c522426b9156 0x126e312882a884b 0x44c00f452d8f8a) (w 0x14c643e882a8227 0x1cea29fcba904dd 0x122c41d417782ee 0x1f2a437c8591042)) (q (w 0x1e4449048a9938e 0x754089889d0c76 0x69604081a483ab 0x14741a686b70c5d) (w 0x2e3408948ab89b6 0x148c442411383aa 0xba4130832283ab 0x287e14b88858562))) (q (q (w 0x322245bc5a5116d 0x159c4384a2f8106 0x290e1878b3690e3 0x29c63ab86ad0dca) (w 0x29de0e781830e5d 0x1c22544c20303d9 0x11b42ec4709861e 0x2a360b887449517)) (q (w 0x1942547c79110a9 0x149c64c4ad1810a 0x11243ab4a139426 0x75c5574b0f86d6) (w 0x2d3611588909647 0x15da509c2bd1425 0x1f523e6c7d90f9a 0x4d43888b4f89ca)))) (q (q (q (w 0x1bb424e87cc96a7 0x284a24eca770fba 0x273c07c875716a6 0x122c3e947cd8e5e) (w 0x4cc48f47cd8f9a 0x247e39781650e22 0x127608987cd0939 0x1bfa3e6c00d1425)) (q (w 0x139437b4a139486 0x2d4e52186e30dc2 0x2d4a5cac01f026a 0x2a445ca8a710266) (w 0x101c24e801f0226 0x12760898a7709fa 0xc9c19282bb0355 0x2a4402f88908577))) (q (q (w 0x6bc15e8c9894e3 0x29c44e780f916a7 0xfec3a2449d893a 0x1f8427e80e910de) (w 0x21442f989cf0226 0x1bbc2bb43fb893a 0x127659b830f0df6 0x1a163d985f30d09)) (q (w 0x14c43e246ef8fba 0x27dc43e8b8a8a63 0x284a24ec531093a 0x201224ec49d0be6) (w 0x2482298c7b910fa 0x14c44f28a0f15a2 0x24d42458a3312aa 0x7c089889d022e)))))) (q (q (q (q (q (w 0x127400f493587f6 0xf242db8408893b 0x105420d8955810a 0x283c49085cd081e) (w 0x17cc1428a3313ca 0x17cc4f249f78ace 0x109c4aa8a0e9427 0x45a4aac921081e)) (q (w 0x27de4fb8ad18916 0xa840218a9f0969 0x61c03584b58156 0x44207887f010a) (w 0x141c20a880d1082 0x20ac56887f30e3e 0x44c377849d13ee 0xdd224ec3fb003e))) (q (q (w 0x10d42188a9f189e 0x1ac0088085096a 0x1cd420a8be48863 0x2d5c383873f0862) (w 0xa140be817114ee 0x57400f84fd0dde 0x10c61fd8113093a 0x44c3ee81130d09)) (q (w 0x18943b1443587f6 0x61c08c449d8ea6 0x189443644b581b2 0xbb454484b5170e) (w 0xf0c24e82bf01f2 0x2cdc519830f141e 0x7c50982850d0b 0x279238fc11315a2)))) (q (q (q (w 0x1f1424d87f39136 0x10d421883fb0e3e 0x10c54f81548937 0x1c1c07c84b501b2) (w 0x5453b8b570e7e 0x5c40ae84fd0cea 0x10c421a849b02fa 0x18943ea41558226)) (q (w 0x10d64fe872e8863 0xfec08987f30ddd 0x1a9c0668a248937 0xfec0aa86ef1426) (w 0x1a120aac9350226 0x55400f828515a2 0x44c1fd86ef126a 0x5c4656849a82ab))) (q (q (w 0xfec08986ef02aa 0x1f24672888282ab 0x5560aa885107f6 0x270a1fdc7090785) (w 0x226c31d449b8456 0x188c3c887de896b 0x255420d46858f66 0x9dc45b46ef882a)) (q (w 0x32d22e2c5cd0b8a 0x159c2e247098f22 0x1716490852d0dde 0x12d60aa849b096a) (w 0x103c20a89f91019 0x1c7e2df840c8ddf 0x180e1a386030b99 0x220c3778ad11791))))) (q (q (q (q (w 0x12d40aa8113169a 0x12d45a685c4896b 0x1e4435944b582aa 0x17165a987530c46) (w 0x1eca377c0150575 0x3e41fd44318862 0x1bbc15f843105d6 0x1bbc3c88c5e87f7)) (q (w 0x44c3bf85c507f6 0xb9a1fdc4b502aa 0x23844ec47f383ae 0x7542ee4841819e) (w 0x18dc178c56705e2 0x31c06788410a5a 0xfec3bf85c5019a 0x1c1a1fdc155096a))) (q (q (w 0x5f621a817d02e2 0xdac21ac1710ce9 0x1cd225ac17d161e 0x1d02436c7d102e2) (w 0x220c44dc7dd02e2 0x238621a8756916f 0x22de1fd8113116d 0x46249ac13502f9)) (q (w 0x10d24aac11d12be 0x10d60be891f0266 0x31c06782f10a59 0x5c438440c7819a) (w 0x3425a82f18d0a 0x5415d82f0896b 0x10c2178c4b50b8a 0x24d425accad02e2)))) (q (q (q (w 0x10d406388e08b8b 0x22dc31b82f10b8a 0x31e0aa811307f6 0x2aa178cce50f91) (w 0x220c42843fb8086 0x188c5474435818e 0x126e24d85c58f92 0x126c2e286ef0d59)) (q (w 0x126e0638155086a 0xbc45a688410d59 0x31c0aa849b086a 0x55634f831c818f) (w 0x20c431287cd0f95 0x189415d87ca886b 0x31c21a88011062 0x189441842bb8efe))) (q (q (w 0x194421044358f96 0x1ac46678059026a 0x18dc41189130e0a 0x1dfc41882bb0e8e) (w 0x31c3bf8435018e 0x10860b887468577 0x44c06387e30576 0xa36186828c818f)) (q (w 0x2f4215dcb730fa1 0x188c3a9449b819a 0x5c45b545c58d66 0x1cfc0b887da8d0b) (w 0x1bbe52f831a8d63 0x1c260f485bb14b5 0x25aa3a9c1911155 0x1dfe0f1808f0b7e))))))) (q (q (q (q (q (q (w 0x1f363a28a430dc5 0x21061b485ab10ed 0x100e1ac835b0805 0x21de1b183591111) (w 0x1152441c2850b8d 0x30242d14455892a 0x22ae48c8346892b 0x176e230846d0bb5)) (q (w 0xdd245bc22b1329 0x1e6248fc8490ffa 0x58c35f493592e2 0x33d439a495f82da) (w 0x313439d49718e72 0x201a0c0c1810df2 0x5c43ef486d90da 0x5c43ea49959072))) (q (q (w 0x1416463850493ef 0x1d0a4fbc9f70e71 0x58c38c4995932a 0x57c39749f98e72) (w 0x1c824fec7110dda 0x1b82509c74302c6 0x231c28146e182d2 0x296e0b487ce8a07)) (q (w 0x209252fc5fb0cd9 0x17cc3ee4a8993ee 0x17ec3d74a8f8fc6 0x58c3704ad190a2) (w 0x17ce2f988508dc3 0x2c3e4028415105d 0x147a25fc8c7097d 0x1b3a5a6c43b032a)))) (q (q (q (w 0x2d4e3e8873502da 0x24464888c670fc1 0x1cea483c8c7120d 0x5f43eb871b02c6) (w 0x17ce2f9885882fb 0x2b6238dc8c710f9 0x10543a2487d86d2 0x19241a14ad98e6a)) (q (w 0x1f5438c882f065e 0x2b46568871a970f 0x2e2e40986411021 0x2e5642b864110a9) (w 0x2e5e4188641105d 0x2e9e3a386410e89 0x214c5d4c64110a1 0x18243038172977b))) (q (q (w 0x190420c86de8c0f 0xd2456f8ae88c13 0x1894097831a97a3 0x1b8c0ba870697cb) (w 0x25da0bac9fd0dc2 0x73436346e18102 0x87c2ce49fd8db2 0xdac3c54bf3856e)) (q (w 0x2a2e2308a8a97f3 0x2fce1938bf30649 0x2bca606c1e5155d 0x4cc0d54af383ce) (w 0x30ae4488a9100be 0x1ecc3df81710e59 0x313609981ae987b 0x313e2de81db1949))))) (q (q (q (q (w 0x22c409981ab0645 0x31325fcc36b17f2 0x12640074135826a 0x315611581aa989b) (w 0x1eba62dc27716d1 0x1d1262fc851039a 0x183a370c7af0dc2 0x231c62246538ca6)) (q (w 0x231c667863a988b 0x1c740b1873e8c77 0x1c1c0bc86c098cb 0x2cdc408417992be) (w 0x316e62d834692bf 0x1caa210c4211079 0xd22633c7a502e2 0x188437b4c6d88a6))) (q (q (w 0xa5c2ce4c878e02 0x8b41918b69056e 0x231c2834c8991ea 0x130646384c08a0f) (w 0x11f225ec8c70979 0x231c23f447d918e 0x11ee463847a88ff 0xfca261c8c70985)) (q (w 0x231c1fa43f3918e 0xfde46383f687eb 0x28ca51ac8c71469 0x231c5314a33918e) (w 0x7e463801e94c7 0x27ba5adc8c716b5 0x231c5e449ef918e 0x275e46389d69793)))) (q (q (q (w 0x244a581c8c71605 0x231c07a4913918e 0x279646389e481eb 0x722bbc8c70aed) (w 0x231c250401d918e 0x44e46381128943 0x31a0bbc8c702ed 0x231c29840c7918e)) (q (w 0x231e4638a088a63 0x2672504c635148d 0x1154395499d86be 0x3cc23e44559882) (w 0x32561bb847c9883 0x20743a0896d0f55 0x328601381ee993b 0x32961de84ed103d))) (q (q (w 0x2072655c905036d 0x1b4a65fc7a1131a 0x31dc3684b5196a2 0xb0439e845098ef) (w 0x18f45f185e30baa 0x30b451846b58d6a 0x15e239ec2970526 0x18642528cd3971a)) (q (w 0x33561a482970c36 0x335416982650645 0xd24300893b0e7a 0x8b46048c1e84cb) (w 0x318c55583288e7b 0xa5c132850d0a22 0x9960c883490526 0x7a288cb8d003d)))))) (q (q (q (q (q (w 0x2aae13b86b98d72 0x1ae613b82870d71 0x2aae1a28ab11555 0x18aa227c44f0c35) (w 0x2041fa4ab18b26 0x1400680fc99ab 0x7d60fa825899c3 0x6a0ffc1ff07ad)) (q (w 0x1204283401b83ea 0x296052815a83eb 0xc3c31989830d25 0xf5e3198a9484b3) (w 0x7a54acb110ac1 0x20462b4b118f22 0x1054324850699cb 0x6544f8852099d3))) (q (q (w 0x142453d88d099df 0x155c04681ac99e3 0x33d6248847c99e7 0xfca67ec41907e9) (w 0x16f42b14b6d96da 0x340e2ef869299ff 0x1f5a259c4b31481 0x16dc22d40f581ea)) (q (w 0x18ba520c40b015a 0x13e431e806309ae 0x2e4c1b5873c9a0f 0x160c3ef473d89f2) (w 0x277c5cc85a50a46 0xde44e585e30eee 0x11f422282bb06fe 0x1f6431a863308f6)))) (q (q (q (w 0x1f443ea87d30eaa 0x142424f8cd109f2 0x1cbc07886650902 0x1bb2684ccd10fa6) (w 0x24446688d0911fe 0x136c54189109a13 0x148c2ea4d0b99a2 0xef42618583088a)) (q (w 0x186c4d785ab10aa 0x1ff4424882f0c66 0x178c2d284f91022 0x18a4284861a9a1b) (w 0x33ec4888d0d0bc6 0x19246688d0b0e8a 0xf741e54d099a12 0x3c0048b1c9a17))) (q (q (w 0x236c324891e963b 0x134c4cd48db99a2 0x10bc46d837306ce 0x24441f68cd10866) (w 0x10be2938b4486e7 0xdcc668851909a6 0x172219cd091222 0x16ec63184031686)) (q (w 0x334428c84d70866 0x2a5c4888d0906e6 0x1294668437399a2 0x10ce1b984039222) (w 0x19243ed87cf06e9 0xe3c21748db923e 0x127c46d836506e2 0x24441b98cd10866))))) (q (q (q (q (w 0x20ba1b9ccd1121a 0x24d2217c7d50c92 0x26dc5a244339232 0x236c26b86331396) (w 0x33442018911093e 0x2042217c42f077a 0xdce1b987d10c92 0x215449ac5ab1395)) (q (w 0x127c46d84d70c92 0x10bc66884031222 0x24d43ef49b786e6 0x135c1b9842f136e) (w 0x2444201849f11b6 0x63c28d437399a2 0xdcc332440389b6 0x2e641f943739222))) (q (q (w 0x279c1bf837908f6 0xfca217c0790c6a 0xa2432c48db80f2 0x146420783f28513) (w 0x26de09884c29223 0xef427784c51221 0x272e1b9866c9223 0x10e23a5c1690e95)) (q (w 0x13e440587e70ee6 0x1bf60eb86fc9687 0x2e6627c8b4311f9 0x1562668c30f0de5) (w 0x14c22acca590746 0x234c5ae4a599716 0x16941f285b30b96 0x14a4317840f1022)))) (q (q (q (w 0x13e428585131716 0x265e285899691a7 0x2da25aec2fd0cc5 0x172c2c28277041a) (w 0x1f9c673880f132e 0x148c2078b8b1022 0x1e0c31e8a9914b2 0x161629484f911a6)) (q (w 0x1554469cab9068d 0xb442e8b530fa2 0xe3421c834f1862 0x15ec4448b990412) (w 0x18f42c28559075a 0x2e2c408880b0fce 0x17322aac51309f2 0x20342b3840f1716))) (q (q (w 0x13e440988110aaa 0xa441a787d08aab 0x155413b8b430d9e 0xd3e27c88110a26) (w 0x144e27c8a990cd9 0x28422aac1990699 0x8b4517826f03aa 0x15543e882850f06)) (q (w 0x159c289841b19ce 0x13e454c88130c7a 0x8b458441d584ee 0x33041428a5d0f06) (w 0x155429487d110ea 0x13e4405841b19ce 0x754406866d04ee 0x1dda0eac4f91532))))))))) (q (q (q (q (q (q (q (q (w 0x13e434e84d30c4e 0x16ac68345598a52 0x14a42ac8521160e 0x202c3f3851319ce) (w 0x13e4406834f1716 0x1a766688ac88b0b 0x15543e88585032a 0x20445c581d51026)) (q (w 0x1a743e8458589f2 0xd1a34ec199032a 0x27aa42ec30f02d2 0x15643ad85210412) (w 0x106c673852910ea 0x19b427c87e70c7a 0x20341a78b8b1532 0x20440ea869d09f2))) (q (q (w 0x161427c88131716 0x23440218ab2932f 0x29f4317850909b6 0xa743e8885d0de6) (w 0x1f9c4cb81bf04a2 0x20440ea869d1016 0x13e439a88131716 0x18468545858b0a)) (q (w 0x18f46298a49155a 0x7544df858480c3 0x13e45c588131022 0x19ec24285a683ab) (w 0x16941ea842b0d1a 0x10ae3f288090dce 0x1f441428c790f05 0x339c21582770aaa)))) (q (q (q (w 0x13f446883930cda 0x204440587e70c7a 0x2e2c54c88131006 0x10ae0ea809509f2) (w 0x15642c2cce70cd9 0x2a643f3842b101a 0x2a6429884f91716 0x1e7a215c4f91716)) (q (w 0x169e07480f7139e 0x11f233dcab90fa1 0xe54336841b0b4e 0x200c54c87350732) (w 0x29cc406468d89f2 0x31bc4ec85df0a52 0x1e7c1818d028d3b 0x18b43c1c8130de6))) (q (q (w 0x144c20d8ce70d3a 0xf3c67786f30922 0x1114223868d1176 0x1f9440487e709fa) (w 0x204c40188051016 0x2d52289c09509f2 0x2354290468d8922 0x1e7c34686f3032a)) (q (w 0x13e440987351006 0x25241e3859e8d1b 0x2abc682875b0402 0x21042d581150bd6) (w 0x65467782eb0a42 0x13e440587e70c7a 0x326208ac2bd1492 0x124423d43c78266))))) (q (q (q (q (w 0x169c34681150de6 0x1cd4401841b19ce 0x19b427c8a991026 0x20440ea842b0a26) (w 0xd3c27c8b8b1532 0xa4457888d2822b 0x1c540b087870fa2 0x454367873509b6)) (q (w 0x75627c88111716 0x2a640ea84f90a61 0x75627c8b8b0de6 0x13e45c58a990a61) (w 0x18bc2d585848857 0x1f9c40589f11532 0x144e0c5852109f2 0x1f44148869111a5))) (q (q (w 0x16ac4f88521032e 0x5843368ce70c5e 0x75421585130e2a 0x204440587e70de6) (w 0xd3c5c58a990e6a 0x45627c81150d9e 0x1e0c18189a30bb1 0x1114673869d0f3e)) (q (w 0x124408084f50cda 0x204408a85311026 0x2e2c54c87351006 0xd241b9410189f2) (w 0x7561118cb8822b 0xd3e31e8b6104e5 0x2a0a215c5e30201 0x404215861b0a12)))) (q (q (q (w 0x10ae1a583728203 0x241415e8a2503f9 0x13d615e81fd864a 0xd2c2868cc30c5d) (w 0x14c665283f28a27 0x292439e835f1911 0x22141a445858c7a 0x7042d3ca15180e)) (q (w 0x21c01d80b08383 0x11e623c87d28d1b 0x2bc348c05b064d 0x24b440b469d80d6) (w 0x11e657384788e7b 0x2edc0a880a10235 0x2b9c08b815d0fd6 0x27c2050c4790e2e))) (q (q (w 0x24a3c1c50915fa 0x1bd446080d90142 0x1cdc23c871702d2 0x2bf2049cae70fa6) (w 0x2edc08d40a189b2 0x48a26ccabd0086 0x1364051ccef0146 0x206c3c1811702a2)) (q (w 0x3640508c970fd6 0x1cdc0b486f51182 0x11e438b8ae70fa6 0x1fac051415182ba) (w 0x28606c80a11036 0x2af4021864b0235 0x3643c181170142 0x1c5c0b486f51182)))))) (q (q (q (q (q (w 0x1fac40d815d08f2 0x2b9c3e98737192e 0x54c28582a08143 0x1e0c04981510142) (w 0x1fac46080d9049a 0x1c5c08b815d1036 0x1bd464b84f908f2 0x2b9c3e9873702d2)) (q (w 0x2af402181228127 0x206c3f5878302a6 0x1ac0b486f502ba 0x1cdc64b84790e2e) (w 0x2aa050cae70fa6 0x1d7c34e82070d22 0x28406f80dd0872 0x1fac049806b0932))) (q (q (w 0x1c5c08b815d1036 0x1cdc0b486f508f2 0x32fa035cae70fa6 0x24e2958bcb0ac2) (w 0x325c31e85210952 0x9dc013802900ea 0x2ac04387850166 0x1bd406f84390076)) (q (w 0x2b9c3e9873702d2 0x206c3f584790e2e 0x482050c06b02ba 0x2ac01280a118d2) (w 0x10e4035803b02ba 0x1cdc0b486f501be 0x11e438b8ae70fa6 0x33ba050c81b0fd6)))) (q (q (q (w 0x10e4050806f029e 0x1c5c40d87eb01be 0x1cdc0b486f508f2 0x48a050cae70fa6) (w 0x1ac01d80a10f06 0x1cdc64b81690dea 0x1f4c0ae881b0fd6 0x1ae23c871715ce)) (q (w 0x325c0ae850f0245 0x1cdc0b486f50076 0x1c5c03583010fa6 0x286573811708f2) (w 0x1bc05580250231 0x206c3f580a119de 0x5a437a803b02ba 0x1ac18087d30e6e))) (q (q (w 0x2b9c08b84790e2e 0x46c01280aa8143 0x284634850b0296 0x1bd401d8c9702ba) (w 0xc043e9873702d2 0x45c23c871700d6 0x24c3c240a195ce 0xa401382770952)) (q (w 0x2cc2908075010e 0x51c0a484390156 0x1bd401d80a101be 0x1cdc64b81690c7a) (w 0x206c3f5806b0602 0x2b9c3e9811702ba 0x1f4c39e84790e2e 0x27b43e9406b95ce))))) (q (q (q (q (w 0x1ac368873702da 0x1c5c0b087368127 0x24e03586d10126 0x24c37a81670e6d) (w 0x462035c06b0da2 0x19b2049c03d01f6 0x170c28340a19146 0x39a051c613068e)) (q (w 0xe84460414788de 0x17f43d640838106 0x1694535414b903e 0x2c0426888a2829f) (w 0x54e213850482a3 0x1594410814f0b8d 0x87c1498b68829f 0x1004014838c849b))) (q (q (w 0x313c51c834f074a 0x16f4126875f03b6 0xa640d87eb171a 0x2052180cc391145) (w 0x252c55f434f877a 0x206c0148bf31586 0x18d40a783008053 0x1c4257414f9146)) (q (w 0xe3651d88168603 0x179c15b82c11955 0x1d7c0418cba8803 0xa443688af30802) (w 0x16f40a782770fd6 0x228c0a880290fa6 0xa641089d31602 0xa14041c3490fa5)))) (q (q (q (w 0x9dc014801f1042 0x282c65b4029829e 0x178c40d87eb0cca 0x2a0c5358c4907d2) (w 0x5461288a6a829f 0x2052200c0290cd9 0xa4336846f8c42 0x65c0384479903e)) (q (w 0x172c2bf898a8933 0x11e226cc2870cda 0x143e0a788230c82 0x21d43af8abb0691) (w 0x14ae2da85291982 0x16322bfc0cf08a1 0xfe43e9452b8a56 0x208c3d0806b0a56))) (q (q (w 0x1e144e9850f029e 0x76c10d8b08829f 0x53c1168cc10ebe 0x14a42c685b510ea) (w 0x316a0a7c9d30a1e 0xdcc3e9821b91d2 0x8b45278c890a1f 0x18f44e9806b0fd6)) (q (w 0xdcc0358b2c8a57 0xa5c35085c38fa6 0x267c5be469184ee 0xa441188e90ace) (w 0x14ac348834906e6 0x1a460a7881d0372 0x1a760dc85e316f9 0x170e3e982910b85))))))) (q (q (q (q (q (q (w 0x6e4295869d0d21 0x87c035821a8a57 0x1d7c12687d306e6 0x1fac31e88750a56) (w 0x3284137421b93a6 0x86c0a8869184e2 0x21d4295875f043e 0x86e31e814f13a6)) (q (w 0x8b419185cf15a9 0x2bfa295c9d30a4e 0x1d7a34ec9d3045a 0x30e42e1452b8a56) (w 0x1b4429582970412 0x86c293869d1902 0x2f34287452b829e 0x9bc03587eb1912))) (q (q (w 0x8b429586910372 0x18f44e9821b0a4e 0xa143a5421b829e 0x191c37a80830a1f) (w 0x204080881700e2 0x20e3c287a10e6e 0xa743af82b71641 0x9dc3a587d3053e)) (q (w 0x1c432386f50106 0x31dc0408101102e 0x1e840e689d30e6e 0x2afc20340838f0a) (w 0x64c38b84e50902 0xa743af834b031a 0xd2439b84fd053e 0x14ae5058664831b)))) (q (q (q (w 0x14ac2e1c8e9166d 0x2794310881f09e6 0x6343e9850f0dea 0xa440d806b0fd6) (w 0x191c04180750f42 0x1cdc040880318ee 0x31da279c8150f0a 0x170a34ec78517ee)) (q (w 0x10dc0ca851f0952 0x20428788030dea 0xdcc3e98c770e6e 0x20c27988170d3a) (w 0x20e3c287a100d6 0x1e843e982851319 0x63440a44f38f0a 0x13cc5fb88170c8e))) (q (q (w 0x73404189c10106 0x2072041c7850f42 0x1462041c083029e 0x129c5a6418d8202) (w 0x13ce09588d1094f 0xd1c147828b0ca5 0x2dc48488230ace 0x2074293806b054e)) (q (w 0x8b42dc8c5a816f 0xb7c17180b70a1f 0x2de03583130fd6 0x1ac24084a90719) (w 0x18fc2df88030cca 0x2dc47482fb0dea 0xa43d0821b029e 0x1f4c1b989d30106))))) (q (q (q (q (w 0xb7e0f38556816f 0x109c0a98a9d0b95 0x208c132834a82a7 0x20c3238641102e) (w 0x191c23c426593a6 0x177c32089a6871b 0x53c40e8c6d1046 0xe3440b81970dea)) (q (w 0xa63d08029016e 0x66401486b50c7d 0x2dc04189d30436 0x2dc1a5838d102e) (w 0x2de10d87908053 0x172a014c0830052 0x155c40184191582 0x27cc02c88c104ca))) (q (q (w 0x1d7c57a8b0b0da2 0x9bc13b82970536 0x8b42dc86a3049a 0x7144e980830fd6) (w 0xd3c34c414f8052 0x21c2ab86d11006 0x20c19080cd1182 0x207c01481c513a6)) (q (w 0x86e39b8059029e 0x86c19182630691 0xf6210dc9d30106 0x2df42f58265980e) (w 0xc8c10f814f1036 0x9b21a7c08313a6 0xc8406682b716c6 0x20c40d87eb069e)))) (q (q (q (w 0x86c01481c513a6 0x2df416982648053 0xa41928327043e 0x53c4e980831036) (w 0xa41b984008053 0x2dc041402988de 0x15aa014c029103e 0xbf44f1408383f6)) (q (w 0x53e01d8030816f 0x18b42ec82c116ed 0xb0415b8b7883f7 0x9963108bea8437) (w 0xb062ee849b08a1 0x11842bf434f864a 0x100624c863e871b 0x1186191822d0a4d))) (q (q (w 0x24da014c0291041 0x1a02237c3730ea6 0x141a23cc4830912 0x14541da448386e6) (w 0x272a244c51711a2 0x13bc3d6449b867e 0x15fe1d28ae08ad7 0x20436e8c6b0f25)) (q (w 0x194e1b985c380f2 0x102c28e857f0a3d 0x194c40881010812 0x18fa204c0751092) (w 0x66436e80790202 0xdcc20787450812 0x1e4c2df88108813 0x1b7403b80790aff)))))) (q (q (q (q (q (w 0x2342329c1990e8a 0xe9642487fd074a 0x11bc0558c731781 0xf7457089af0762) (w 0x1dc36e83a5015a 0x1ff42df85b70f26 0x147c28e80751092 0xe9631e83730ca6)) (q (w 0x194c1d285c31021 0x103c204874506e6 0x20bc67d84c0874b 0x14a45084409898a) (w 0x160c10985a888df 0x13c106846f10aa 0x1a94292804900ca 0xfbc42886970c9e))) (q (q (w 0x288c479869506fe 0x1244223844b148e 0x104c20880f1140a 0x4044178cfb1042) (w 0x211c3b887fb09f2 0x277421440498e46 0x125c330868b105e 0x211c3b887fb0732)) (q (w 0xdcc0cb870310b2 0x84e1e8883b0856 0x20ba1bfc3bf105d 0x20442db88550782) (w 0x4a4032804f06fe 0x2164024863f0e46 0x66436e81970e06 0xe941b981910e8a)))) (q (q (q (w 0x20ec21586330c6a 0x21541de882e809f 0x16fc2dc80659022 0xc72094c9530f26) (w 0x287c3c9431d8666 0xc743e489530692 0xc243d781b10476 0x264c174423b8606)) (q (w 0xd2414b82690846 0x1ebc3c984c5142a 0x25c181825b0282 0x3ac08381090132) (w 0x104c40840eb81a6 0x1e4c03385bf1196 0x18fa18ec25b0136 0x1c0c42c80490252))) (q (q (w 0x1d140cc86dd032e 0x18d41d283730322 0x4a641d842b0c66 0x9dc04d80690639) (w 0x41c18480d70692 0x3b401a89db0216 0x211c3b8823a806b 0x16dc5ca40ed9092)) (q (w 0xf5420885871022 0x3b40b9423b8c66 0x211c3b887fb13b6 0x90c04d40ed82ba) (w 0x4140d88957027e 0x26e18883090206 0x23cc13d84130afd 0x43406a80d70362))))) (q (q (q (q (w 0x211c3b887fb0132 0x35c033813e8133 0x161c47985a90492 0x16e440888550826) (w 0x35642387fb0b7e 0x1e4c12d82810131 0x8ec076809b01aa 0xd432a864f0d4a)) (q (w 0x102428c848101d6 0x103c42387710ff6 0x2164024863f0e46 0x66436e81970e06) (w 0x5741b981910e8a 0xd63198635074a 0xd204cccfb0e89 0x64404c804f0252))) (q (q (w 0xd641d83730856 0xa9c35d88910f5d 0x2082027c8590646 0x16d42db809b96b6) (w 0x16fc2de809a81ab 0x13c06a8cdf0f26 0x65c381804f841a 0xcc4565409b8e8a)) (q (w 0x1dc43e4831b041e 0x7242ba82a7108e 0x2e5406485b90f26 0x15140e2858105de) (w 0x1c8c31a86330a92 0x1e4a06ac851041a 0x9dc0e2826904ba 0x2d8c169845281d7)))) (q (q (q (w 0xdcc42487fd0b72 0x1e4c5638cde81db 0x20441f780d48207 0x181c07681030b6e) (w 0xba417780e90192 0x1b7442387710ff6 0x26442c87030e46 0x2661b9834907a2)) (q (w 0x84c19182ab0f91 0xb8c0b982a703a2 0x1fec18180ef0d76 0x83439188470ee2) (w 0x18fc01a809b07a2 0x65c38188590092 0x6443a281990dba 0x18d41b983a50856))) (q (q (w 0xd2206ac83b0c66 0x1e3456a40eb81d6 0x3ac04c40ed8b5a 0x26c42880d50f5e) (w 0xe94024863f006a 0x1c0c42c86330c6a 0x66436e8191032e 0x10ac41d83730e8a)) (q (w 0x16d42dd80648133 0x12431f809b0132 0x1b740cb870310b2 0x64431986350332) (w 0xdcc2158745074a 0x13a032c0351076 0x18fc01a8065009a 0x18d431988590092)))))))) (q (q (q (q (q (q (q (w 0x1b743a28191074a 0x10ac0cb87030332 0x50201ac3731076 0x291a024c0d708ae) (w 0x632026c399072a 0x1ff41e78411135e 0x122027c40f1092 0x121c083847b012e)) (q (w 0x134027869501ae 0x1934204882101e2 0x18d431988470ff6 0x1c8c0cc86dd067e) (w 0x18040cb87030322 0x10ac3a2815d006a 0x1d1467d883b06e6 0x20ec1b9842b0322))) (q (q (w 0x121c1b0867c8093 0xcfc42387fb1412 0x1804410874506e6 0x66436e841307de) (w 0xf4401a81970e06 0x20ec1b9842b0092 0x10a4347864c809f 0xdcc19f8635009a)) (q (w 0x65c381804f1042 0x1241e880350c02 0x20ec1b9842b0e8a 0x1361de88da8093) (w 0x19b2027c16312fd 0x2f9c1b985f31186 0x87c13083d90692 0x75c4248891045a)))) (q (q (q (w 0x1f52032caaf03ca 0xbf43d9409793f2 0x25c5c340998f96 0x23e4336409b8f7a) (w 0x58c39240d586e6 0x17d44e540d78fc6 0x17d433640d781ae 0x40e0e787d681d7)) (q (w 0x70450a8c070dad 0x41e2488c40820b 0x140a086c3ab0885 0x8bc60f41298916) (w 0x3dc23f41418792 0x96c18b834482e7 0x63614286330102 0x18cc28284b907e5))) (q (q (w 0x136c0c5851c8393 0x9c410086a2839f 0x3fa0e8c22d0b72 0x33e2109c11f0cee) (w 0xbec4c740cd819a 0x4741d889a88477 0x246c59841198232 0x29605380a484c3)) (q (w 0x20ba053c4f900e1 0x16dc56642698ace 0xa062dc8b9a84f7 0x1d12184c07101f9) (w 0x5ac37f43119822 0x40a18bc741106e 0x29dc37c873b02d2 0x20dc48986fe8207))))) (q (q (q (q (w 0xc764158741103a 0x2af4542818f0859 0xcce26b8ab68663 0xc0465b836f1335) (w 0x191c00e43618c2a 0xe66358883486ff 0x105c1d2cbdd1075 0x1d0442f86d88757)) (q (w 0x2ff21d8c3730fba 0x24ba0e0c1c103ae 0x192c356876706fe 0xbac4dc81c1120a) (w 0x23d415e82e91202 0x283450a8bfc8383 0x6721bfc8f5180e 0x189c16b814d021e))) (q (q (w 0xa6c15a82eb127e 0x301c5fe834b0692 0x43e50a837f0a72 0x1efa0a6c47507e9) (w 0xad4613437f93a2 0xa6e14d8348877f 0x1a821e0c93b17f9 0xf461a483cf89a2)) (q (w 0xf663008b3517fa 0xd221f7c29d0691 0xf661ec83f382a2 0x1efc41288f10e35) (w 0x7c1ec8937003a 0x1382204c10f0382 0x18b456f85ab1236 0x17bc5f38c050c56)))) (q (q (q (w 0x1046204810f126e 0x185a209cc63193d 0x2a4444882bd00be 0x10a61cd81fe882f) (w 0x220a216c08d162d 0xe3a237c01f0aca 0x11d646c85b70cfe 0x18ba243cbe3021d)) (q (w 0x2f8438f86b708b6 0xb4c0db8325005a 0x9d41398ccb0456 0x2d8432585bf0d46) (w 0x30b222dc5bf04e6 0x2f4c0eb82d3142a 0x44c30082ef05d6 0x2f3c2f7875a892f))) (q (q (w 0x12e650a811303ae 0xb4c30c83af19a5 0x24ec14b8b63089e 0x44c17480c90fce) (w 0x121c24b84b90692 0xd641ad840c889f 0x10341ed840a892f 0x20ec42d825c87b7)) (q (w 0x13062f184528973 0x13860898349143a 0x85c407858d0d41 0x1ee40898b4b04b6) (w 0x113c00f84e119c6 0x13844038bf70692 0x113e227801f003a 0xb5c23580bf01c5)))))) (q (q (q (q (q (w 0x300a071c5ef157e 0x38c1a4829f053a 0xac56f834b0326 0x38e49d82e905d6) (w 0xb5e211864117d1 0x2f9a211cbf7126d 0x2afc1d785790b1a 0x1674227842314de)) (q (w 0x108c07183ef1276 0xa7c1a440e3889e 0x2452071c0e30847 0x1a7c4c5446b99c6) (w 0x287446b84e1803e 0x149632086df0e8e 0x85c5d3807712a5 0x287446b8b95003e))) (q (q (w 0x2e2c29287c90dba 0xf46071844f07a2 0x1dc50e8cdf12a5 0x1b7a292c01f0dba) (w 0x2874292864109c2 0x113c5c58ba7090e 0x163c535444f81c6 0x113c1e880e30692)) (q (w 0x28545f3875a81c7 0xf44071879111ae 0x165c50040e3889e 0x246c47841ed83da) (w 0x2f4438d8b310c5a 0x743df85eb104a 0x43c2088409003e 0x704071c0e30202)))) (q (q (q (w 0xf4649d85a68383 0x24e4131845b05cd 0xa5c1588be90646 0x16fc126884d0692) (w 0x44c03286411002 0x38c1e881131716 0x38a126c1c10202 0x28744324263857a)) (q (w 0x404131890108d6 0xd2c0cc824d003e 0x38c55781c50382 0xbc01689ba81c7) (w 0x93624585068383 0x7a131c0271895 0xd744ec42e7966e 0x192c1e8c1ab035e))) (q (q (w 0x18dc648444f9122 0xdf403c892288b7 0x121e5d5801e88d7 0x18b2270c63314f1) (w 0x29c4227421b8436 0x25c1a1444f85d6 0x229a292c6330faa 0x2cdc3a245398a72)) (q (w 0x1ecc31187de8a8b 0x178463d80828a93 0x42412182cf08ba 0xf5a084c343068e) (w 0x7f449042cf898a 0x1cbc0b086ca83fb 0x20920bcc1790e22 0x18844ca43d78d5e))))) (q (q (q (q (w 0x1aca22ec4fd13ee 0x182c4328b051546 0xccc037863d120a 0x1b6c21c8cef09e6) (w 0x5b42f585e90e02 0x18bc3a1862d02d2 0x2114490815d09b6 0xf5c3ef8a130ff2)) (q (w 0xa64346433388ba 0x321c369843910ca 0x17a4464824f114e 0xc8c0b4816d0bd6) (w 0x18bc39c862d064a 0x20a43ea809709b6 0xf5c19986210fde 0x2484189815d08ba))) (q (q (w 0xdca199c15d0696 0x178c2ea44118822 0x15d62da8b7488bb 0x2bea07ac41101e9) (w 0x190c06345798b7a 0xdc61b888408aff 0xa322c0c3131365 0x17f40b9428d8c8a)) (q (w 0xc2627c830882e7 0x33c22cbc64910e5 0x70c58e41bd837a 0x170e2fa8c448b53) (w 0x244a041c52f0105 0x19044df452f82d6 0x181e3248aaa8be7 0x13821a7c5db069d)))) (q (q (q (w 0xdcc48344e18832 0x28e32280a28bb7 0xc7223ac00b08e9 0x19143364317862e) (w 0xcfc1b98344863b 0x15fe300857e8c17 0x21c21b2c36506e1 0x5b42cb43718c82)) (q (w 0x11d627c84748b2f 0x18cc23d8cc70c21 0x2fc07f46178c6e 0x16fc04781d8817f) (w 0x18dc319897483b3 0x191643187de8c87 0x213a324c5710a4d 0x7343a4464d8c42))) (q (q (w 0x154c6388bfa8c9f 0x17c47a83490496 0x7ec2f58323064a 0x7ec2f483250582) (w 0x333c3498c8683f7 0x1fbc31087f88583 0x7ee0fd89208ca7 0x19862408665199d)) (q (w 0x7f43a38b550f61 0x29aa330c661088a 0x15bc1ba862d07d2 0x117c61c86778bc6) (w 0x242433289030a4e 0x333a22fc35d0cc2 0x1caa22fc45f117e 0xb1c0414661930e))))))) (q (q (q (q (w 0x183c3088343073e 0x25b40d08279050a 0x20e07b82e3068e 0x9e63d784e90f49) (w 0x11fa1c0c5430701 0xabc00083810176 0x1a1c355866f194e 0xcdc0d886590cae)) (q (w 0xd0c1a381f3058e 0xbf407b866312da 0x195e0f986168703 0xd0c1a3848f066e) (w 0x18cc4b682e30702 0x19be07b82fd0c6e 0xb1c12181f30675 0x25b41718343068e))) (q (q (w 0x18cc337824381ee 0x248418983330c6e 0x19140fe879505fa 0x1db45d6845f03f6) (w 0x90a163c6211086 0xc4c19986370c66 0x7ec32282fd1242 0x7f43ca8bad08be)) (q (w 0x1884421876d0677 0xee422584bc8cdf 0x19c43b582af099a 0x7cc32e81b10c2e) (w 0xd0c1a38335066e 0x19bc096896d05c6 0x1db442187f7058e 0xccc31b86330c42)))) (q (q (q (w 0x191417e89210626 0x2eb407b845f03f6 0x74a163c1fd0f2a 0x2ec23f837d0106) (w 0x12142f082af0002 0x185c35586710cd2 0x7cc32c865d0cb6 0xb8c19a8337068e)) (q (w 0x3dc31b852512da 0xbf409d88270ec2 0x248418983330c66 0x7ec32281fd0f2a) (w 0x90c1638bad08be 0xc4c19986370c66 0x7ec32282fd1242 0x7f43ca8bad08be))) (w 0x616388270ec2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1053940177594671183),(1,15089733908562725388294),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,16949685328359529442341665865445228578),(14,869295341987176495),(15,1425454),(17,15772475422),(20,1491030),(26,1116963633604853841),(28,24181209833117721066348558),(36,70926016970833),(37,90068884532268669761585190),(38,3948013103325701726225),(39,4722659249284775665693),(42,1013423729169260689),(46,71939720343210412343918790),(48,8670974130622641348781),(49,8781713157805590560972),(50,102816619552880),(53,704545),(56,123160269013145),(61,3800421136337515962385),(65,1427412408980015565182199510982979797551153183),(69,1008928923822727311),(73,6752269527285920596103),(75,105563585986593),(76,9150449853946866901047),(77,864793393506238520),(80,136351656706170),(81,299617156988141716291329654816),(82,8117508742071639507089),(83,122609439457433),(86,936862535504150670),(91,544971293066715168),(92,16711942296),(95,100065692786822),(96,134700644655253),(97,8302034749395301539980),(99,74961887318280646809354337),(102,98416760938639),(104,950361788171845811),(106,136352327745566),(107,74960485068459931217436703),(113,12953509966),(117,70376932450391),(118,1058456975120375978),(122,8265145753304180457519),(128,15101321294),(129,123158188458017),(130,7121285486199264378896),(131,4464643538427195088921),(132,11693317835176881179282530408390424084044522397718),(134,1008925627570028688),(135,123158255820975),(137,1117014766332076160),(138,1441921),(139,12886425686),(140,564567458592812481988309205140),(148,4722911471757045719072),(149,68917073752787108832157841),(151,85768014356507),(154,1022419930287661190),(160,1058470171138973835),(163,995394484165582994),(165,128655075237994),(166,4390725957743834423310),(167,59847953079089831810809991),(168,16711557293),(169,4722875442957073514513),(170,5030616993865470451630607920750618),(183,13020651703),(185,391858252256043039),(186,105563586494497),(187,8264789925496533286942),(188,105563586428961),(189,123155772473377),(190,123158188490785),(192,123155504037921),(193,83569393803297),(198,304567404733485990960005644319),(210,264949999373134790097285537823),(212,873790146729820294),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(216,14905419600110310195234),(217,873791246241448070),(218,873793445264703622),(219,873797843311214726),(222,9187491981233894211753),(224,109413957820551),(225,107214464712872),(228,37178048031371698632917006),(231,1013431975908974745),(232,1058448728514699406),(234,8781708621217057087630),(236,932341891634372743),(245,819750800968704134),(246,589328980125760083290194509991),(247,1035927981128999046),(250,977351494393790496),(253,128655813918843),(254,128655142830203),(255,297137347494716231541116469282),(265,534845108852159037446066159752),(269,16376094901),(270,14228807863),(276,1044888445837303838),(281,837765199746654346),(282,1053937981860438154),(283,1053944578930204810),(284,1053944579064422538),(285,4353724365611158724633),(290,8781690634856765464745),(291,100617059377302),(294,4722911471756710117408),(300,8117121401712661766169),(304,1121530462668038300),(305,102816619290759),(306,486447589735653418),(307,100067437764751),(308,66527500755034),(309,8633913991687494156302),(316,8264961048537874219040),(317,71032804635587153480974530),(319,576527280676577368),(320,1058470170803527855),(324,1012665177679242374300435759121),(326,544971291791458321),(333,12953444497),(336,515041091202301341315915432076),(340,2028404386284037923462673126735878),(342,30225137972940911122120722),(344,8412557571359201657000),(345,100617462005907),(349,1035941176878358592),(352,614088987254382798944443490360),(353,9039972078437487100070),(355,1053940177594703959),(358,15436013680),(359,4538444042564889411640),(360,136905238372520),(363,1116991675178483841),(366,3984978655114472939567),(367,1040445325121503367),(371,783688461931970592),(376,12483256432),(379,164716273852864984474176525813564045574178),(384,8265145767050023076014),(388,8228180197664971964550),(392,5313238811160560926750),(395,8486511163794399346790),(398,67078330433601),(399,3947959048583220944927),(404,8412557569709464420508),(408,616563056637872153013479776401),(409,128654806835233),(413,70728728042343782907396124),(423,124259646529714),(424,102816619405467),(427,23757406307),(432,41376947734811523371596847006342299800),(434,134156191015117),(437,102816082534539),(440,544997684231733304),(441,1572993),(445,126454307151900),(447,123157785567328),(448,95792025226130462717727405692492258651229578634453021),(449,15053002578592818323462),(452,9150404799260976144438),(454,14832787611),(455,581901340111485294469973606594),(456,797232803100287120),(460,125909115338785),(464,102816082665619),(466,1008919575893114961),(467,1071983720075436198),(468,136347630092318),(469,123159127916625),(472,8486367044206531674159),(477,74961702850853658038632600),(479,127005875413167),(480,1121496924610199720),(481,102264782938136),(483,1017916332069593243),(485,113263389532298),(486,128656552321162),(487,16711557289),(488,6899906536317224304774),(491,128657893843040),(492,136902151168180),(493,8781650092016235233422),(495,16643997726),(503,12953428113),(504,129208187412678),(505,16711688365),(506,43985767284750),(507,43435675926542),(508,4464621008333423632416),(509,62871558931738411075223692),(512,1071962825864519833),(513,1013431976445845649),(514,136355079921832),(515,136354475475033),(516,123158255820980),(520,15033884801),(521,616562149832799962598647005329),(523,12550856860),(525,113262180917326),(526,4464503914743112024095),(527,122407908650548009959440401),(528,1117015860943790113),(529,12953395345),(530,1035928531555983534),(532,297137347494756763937762803746),(533,1310849),(534,62569069307998209798430854),(535,175602318527068736271817242003670432923665),(536,105565599522880),(537,1116998272919207993),(538,136351925100664),(540,8412728724089973784721),(543,123159329751184),(544,8744797145060078903469),(548,102816619405459),(550,247616118703174372530829410332),(551,102816619577478),(552,14228807826),(553,16376479921),(554,12215058455),(557,37178269378793632556113945),(558,16711958738),(559,1053940177594941527),(560,1035952721415782575),(562,106114617516192),(564,15168381141),(565,34230014470837062295296716277375221777),(567,8596966435060141883457),(569,1035934029449674926),(570,581901340111485294469973131399),(572,123314123386405015691821122),(573,531473140380483606),(574,531473140380385302),(575,531472590289027094),(577,864744460675317792),(579,6420011935335491362881),(580,574473095302164718967770587272),(585,105562780344367),(586,8781708649255543324828),(587,1071978770997993614),(588,1004408831453962393),(589,8188248129),(590,837749804301860987),(592,7919394838),(595,1013431975439179921),(600,136354476007576),(601,614089896642395531977132933272),(602,864793391291703329),(604,67706266013928010761420814),(607,549489738181656602),(608,16712024241),(609,549489187821797402),(615,129208120066221),(616,16711999657),(618,1035877398157582407),(620,316948317538182071736936423441),(624,4538408008269372596241),(625,463918595744325646),(626,4722803382067185049629),(627,74958123619489625705545745),(628,508960090113040416),(629,549504032235331615),(630,70730646359605113329934350),(631,481935743771074586),(632,414381198463688735),(633,8412728729586524954769),(634,1532087),(635,576527830432210975),(639,1026919682966642856),(640,1581105),(641,576514084792107040),(642,576514084792041504),(643,576514084523606048),(647,581890458266250522592830488608),(648,15503966254),(649,123710024982701),(658,7084252353472343015480),(659,15705358563),(661,1121521665232617625),(662,126456320450662),(663,38689980096168726517506073),(664,8634112104443513790478),(665,6862891410292029530143),(668,130304208887976),(671,71939720181063231424790694),(674,292764765259038750),(676,1053947878404218944),(677,3800470679781707800623),(681,1053939631262097546),(682,123708011577489),(683,932341341542989959),(684,8671010169867437056194),(692,14161469587),(693,70728875476679835796291610),(694,38690090871215908446724152),(698,129208187412646),(699,2596448044912875760097527062872096),(700,1044962122311000233),(701,136355079848104),(703,8486502173637977514081),(704,8633724777281293246507),(706,71032693941616309448433839),(708,7489927591911066394671),(710,15772475614),(711,1067450430144184464),(714,12282405014),(715,508942495779119121),(716,508942496047685664),(718,1026919683100868776),(723,1026926830463410351),(724,71939498793112199188775054),(727,8781708637711677890730),(729,130307833036972),(737,67078330261591),(738,8633913976300372017275),(749,1116998272918962240),(754,2039901),(761,544997684231667760),(767,8671005664617535496397),(769,316949224453934733192304394272),(770,102266796204086),(771,69822624243666292723646496),(772,9150233649832362909775),(773,35738154827808),(779,20439334824658866588895419905951989782),(792,1099006967040090284),(796,553991138517336086),(797,1117021359039250550),(801,4538444041465041969177),(802,128655746359360),(804,1121524965713928361),(805,12550594707),(806,1053968764897116251),(807,4464575984431777832985),(808,8671005664617467854987),(809,15705071739),(810,14942159955973048975366),(811,167439030883605435096231279872307747938326),(812,15089887040847405711394),(814,14794739135668052885538),(815,269902968788123804504984715298),(816,864791192133902366),(817,391843957598109727),(818,2040024),(819,8523395675534191108231),(821,11031603344631304355874),(822,8590934134),(826,80273610948638),(827,9187528014429429596354),(828,15053083661530066239542),(829,9150512907648506642489),(830,14757976289297786732608),(832,15052993570294320398402),(833,65288709594692868663033990),(834,58035080944080237218766879),(836,589330188498078278923557355655),(840,71939572589096243238879400),(841,4722911482202070384665),(842,14942313105852063088706),(844,508950193568473105),(847,9150639005139001606187),(848,16711991473),(851,1035908187906162790),(852,75264044999740253590274208),(854,80273610948720),(860,8523269560994420367377),(865,396364600662482975),(870,8781663602815117344928),(875,810742502202146832),(880,6715119302618693099562),(882,684627416971264024),(883,544997684567400496),(887,6752183937996037775386),(894,8228121655819296432297),(900,1040455772629557383),(901,4169428079254035374094),(909,70376663769147),(915,436896997308817433),(916,4464580493531110973495),(932,544983387358937113),(935,819735405792378934),(937,1053966022762569885),(939,864771402066083904),(940,4464621029226963197977),(943,98967590600790),(945,80273610948698),(947,1008886590141939808),(951,134156123947218),(953,1843413),(955,16376414420),(956,6715398548333900587023),(957,71939646596776408078729384),(959,70729798237272470224715911),(960,75264044999737504878420162),(963,123710025212097),(965,873801142382968966),(967,9150643533481265135814),(968,15772401839),(970,128655075270710),(998,5608355169699897802782),(1017,824256600089108630),(1023,68917073752772812697968785),(1072,1026942225639678146),(1074,1053945129088696492),(1075,216198623455862801),(1076,130857454854339),(1077,9150621011627119288416),(1078,1008919579114192929),(1079,136354475147353),(1082,15168135349),(1083,9150657044280147460291),(1084,4722803380417380745247),(1085,136904768774323),(1086,123160135016604),(1087,1035907085978312785),(1088,79171347423262),(1091,130857723322563),(1092,74962182506742967994745030),(1093,8412670175645416308881),(1094,463901001410535466),(1095,100617059246215),(1096,12550856874),(1097,4169450602749730758703),(1098,544971292731113504),(1099,702640713217318928),(1100,12483256427),(1101,1035933474257379361),(1102,16644882551),(1103,8781713157803979694219),(1104,136351656632407),(1105,16644489335),(1106,136354878374007),(1108,1117015865373171770),(1109,74960116115567355575533600),(1110,71032915302537496710422662),(1111,1026923531458674856),(1112,873801144060690566),(1113,508942495175229478),(1114,100061598179351),(1115,569514986882342018429739950214),(1116,16375980203),(1118,136904500068509),(1120,80273610948694),(1121,15704481904),(1122,4722803382616404000799),(1123,36574175444396339576037408),(1126,8412728726288862822560),(1127,8412728721340187803801),(1128,1026944424931295426),(1132,8412728724089973891266),(1134,1876188),(1135,1117005969500332110),(1136,7084207325725359611937),(1137,105565331054656),(1138,12214788126),(1139,106114617548960),(1141,1040432131183337622),(1142,1117015865104736310),(1143,9150593972441799458873),(1144,136354475204704),(1146,229),(1147,136351925067834),(1148,16643973150),(1149,616563056637872157411526312093),(1150,117112015798416),(1151,16711950489),(1152,106115422896301),(1156,16711958706),(1157,129758144553130),(1158,15503990991),(1159,16712007896),(1160,557140121030885110659537911822),(1163,15101075609),(1164,1116992773347090489),(1166,8486475161390424465556),(1167,116561924391024),(1168,15704998011),(1170,1044962120432017583),(1171,1040432130981970062),(1172,8486340029205837258813),(1173,130857387450534),(1176,121508115734677),(1177,116560246309013),(1178,136904970043597),(1179,16644833409),(1181,2040037),(1182,8634098644228005576842),(1183,1802421),(1184,123159598211216),(1185,8560262142083443261511),(1186,8523395675534191083655),(1187,136349106495504),(1189,14564352155),(1190,1035927975893524519),(1191,508942495779258400),(1192,12549775403),(1194,50780788071051228687237254),(1196,2170465435547780508135207559380998),(1197,4353683833213707083801),(1198,54407565543407564495143048),(1199,7600409874877156548640),(1200,12953428139),(1201,71939277558301695017074823),(1202,941322698448797744),(1203,4464643520832861315094),(1204,4353724365610353369110),(1205,71939720181062681064751242),(1206,391843957598208031),(1207,589329282504743856253971128342),(1208,1053955571093258270),(1209,9150422825756194070571),(1211,463901001343385614),(1212,1071985919098314891),(1213,1071985919098216587),(1214,1116991675178483831),(1215,4722659249284775673885),(1216,1035941169831927838),(1217,1802357),(1218,4722875446807511965743),(1220,1116999922856960055),(1223,4353683833214512390169),(1224,4464643520833666670617),(1225,14765433011),(1226,1053965470992777249),(1228,120959164940352),(1230,1999043),(1232,106114348081166),(1233,806192165813674015),(1234,38690090871222506590363704),(1237,864790646137094288),(1238,9039931536143424225474),(1239,9187505493132019597506),(1240,8264983604474263158880),(1242,977334450822586399),(1243,4501415426636164587551),(1244,12282380423),(1246,1013431976446238880),(1249,102816619511962),(1250,124256760553619),(1251,1008908579233275962),(1252,1013431976714641568),(1253,12885901430),(1254,102816619577500),(1258,98967590600794),(1259,316941969902793790093026131999),(1260,124258908332215),(1263,134156191064274),(1264,4501275802401184669725),(1266,67078129066049),(1267,360331405596811281),(1268,9039954005207722934360),(1270,12953297049),(1271,414381199000559645),(1272,8412728726838417309849),(1274,15168348338),(1277,134155586724023),(1278,8486322008206566809616),(1279,1802453),(1281,127005875372207),(1282,544983389170819097),(1283,15503966415),(1285,9187505488733100589209),(1286,1933493),(1287,102264246067216),(1288,8670987650768647307402),(1290,12953444525),(1291,70728875710867016419557407),(1292,4464634545523806445655),(1293,797203662082244711),(1294,15772401871),(1296,8412728721340188074137),(1297,463919145969901590),(1299,136905574064341),(1300,1067482318397464759),(1301,100616656593031),(1302,1058448728716075162),(1304,8412557569709867106472),(1305,508960090112655377),(1306,436899747295928352),(1307,14765662413),(1310,8781650092566125297799),(1311,4722911482202070376473),(1312,67103537386355034053369998),(1313,4464621008332886638617),(1314,1035928531555958952),(1315,4353827965996116467737),(1316,15772385453),(1317,1071953480082833547),(1318,136904365760693),(1319,2040034),(1320,4169446095851568226321),(1321,4722875449008145948689),(1322,8117342099539577962640),(1323,35364769950886800243834932),(1325,878307482668359705),(1327,70376932302903),(1328,12282151059),(1329,70376932171831),(1330,136905574105255),(1331,100617260572807),(1332,136903292018869),(1333,2040044),(1334,9187577552375861838018),(1336,12550856843),(1338,71938244396500788295458962),(1340,4722875449006535221265),(1341,136903694819497),(1343,38689795484595205469085713),(1344,127005875183751),(1345,2040028),(1346,1013431975707648145),(1347,1053937981860438159),(1348,123158187950113),(1349,14832804018),(1350,61579161247777),(1351,1117019164310954048),(1352,12550856858),(1353,4169256924873861890073),(1354,71939646596761005922312206),(1355,15772426447),(1356,136353267245134),(1357,576525630670856271),(1358,893021),(1359,1026942224498704541),(1360,127005875314838),(1362,129758144553162),(1363,15168086194),(1364,129208119910581),(1366,129205167038618),(1367,12550856870),(1368,134156191031467),(1369,65289816489413132611166344),(1370,7969754636150751019153),(1375,16711876789),(1376,1998957),(1377,136903292051637),(1378,53199119357155448965939336),(1383,71939757254709658328088714),(1384,8486321999414836289595),(1385,125356406571176),(1387,8670987650219026014347),(1388,113256207884318),(1389,123616834470152191827386402),(1390,9187577533127898046572),(1392,1026942225639629000),(1393,12483518599),(1394,136354476007629),(1396,99517682008208),(1397,4722659249284574347289),(1398,12550619283),(1399,8781695141206782566535),(1403,129208120189141),(1404,14564352146),(1407,12550840490),(1408,15436529783),(1409,67078128934977),(1410,990879889489027212),(1412,1040428282691272873),(1413,12550750355),(1414,15436013658),(1415,113256207958097),(1416,15772401710),(1417,508963937799643153),(1418,4464643520832861364249),(1419,873796744135131270),(1420,1017928976990388370),(1421,127005875363990),(1423,71939609680754869359984774),(1425,102816619552937),(1426,8634085135073625366571),(1427,4722659249284238778385),(1428,8265069139326038040614),(1429,16711950541),(1431,1121530463070519464),(1432,134155452711068),(1433,837748699420827695),(1434,1876088),(1435,508942495779250208),(1436,8781690634858308878479),(1437,508942495175229454),(1438,8781690634855624401031),(1439,8486511180284925698087),(1440,4722659249833927507985),(1442,16711958740),(1443,508950193300037649),(1444,79170139185167),(1445,113259361722383),(1447,58033162144882616692891677),(1448,702640708787593232),(1450,396364601467789343),(1451,123158188392481),(1452,12214788186),(1454,4464503914743111925791),(1455,927847080649941007),(1458,98967590600734),(1459,8486186877131357364311),(1461,864790096045736000),(1462,7084031653450363699214),(1463,136905574064281),(1464,1071985919434211494),(1465,1035933472713662528),(1467,14832787602),(1469,1098981125161058475),(1470,16376479916),(1471,71937949244090909535092874),(1472,1071985919098577069),(1473,129207784300717),(1474,58032903917492130325921817),(1476,13087752374),(1477,136353267327054),(1478,15503966383),(1479,14496497694),(1480,279048158010132321621127127005903496290314),(1481,8670987641421523443850),(1482,136355146375274),(1483,16644055130),(1486,71939831077705953421156518),(1487,8781690634856295686279),(1488,8781442908838773792903),(1489,788210208870621214),(1490,1071953480082710663),(1491,16644055070),(1492,126452495229030),(1493,4464621031976145002543),(1494,15704481822),(1495,927820691297132586),(1496,129208120189129),(1497,16712032487),(1498,1121525515335098537),(1500,1103511113872875695),(1501,990862294349643824),(1502,136354877939814),(1503,927841585306673206),(1505,508963939007725616),(1506,16643973210),(1507,927841582420713487),(1508,544988887132012576),(1509,12282093703),(1510,16711991463),(1514,9150657044280012767398),(1515,869283245211238416),(1516,7121168354119737008158),(1517,16376414429),(1519,16376406173),(1521,15101190319),(1522,702611573675876402),(1523,16712024245),(1525,4501492001574866247722),(1526,136349911801884),(1527,8265136729060617158800),(1528,70729835225346106966786186),(1529,1026923531123097754),(1530,130304678707373),(1531,15101075601),(1532,873801143792410758),(1534,1026921332435419304),(1535,124806650757288),(1536,1026919682631073959),(1538,106115020210320),(1539,12953444521),(1540,111612980969628),(1541,16643973232),(1542,127006143865007),(1543,8412557571358731862166),(1545,136904634179752),(1546,1117014218186694808),(1547,8596759261228663439377),(1548,16711819465),(1549,7674777890850203615367),(1550,1067423488015138864),(1552,4722875446807444709393),(1553,79168125919262),(1554,136900539891742),(1555,127005875388591),(1556,7600927850414807457873),(1557,873801144329281670),(1558,810746350761476216),(1559,15503015966),(1561,8486430115490425069607),(1562,85765866643483),(1563,216198623187427345),(1564,2040040),(1565,136904500322498),(1566,1008911882129981473),(1567,3948017612972643278879),(1569,8633913996085943459883),(1571,1008905284121591904),(1574,8412557569709195894923),(1576,9150620988537844391975),(1578,7158178969948368552070),(1579,355825057190371342),(1580,13087752347),(1581,4827693862928079481538128686546976),(1582,136354877857822),(1583,1035927977369919527),(1584,355810761995763743),(1586,125904550895649),(1587,1008906376451637281),(1589,106114617442449),(1590,16376479937),(1591,134154512982199),(1594,1917109),(1598,289712125036910250448807927842),(1599,9150233632238566301712),(1601,100616455266439),(1602,6678442016945168629896),(1603,128653062004760),(1605,8781582520977380950155),(1606,102816216883354),(1607,13758734493),(1609,1013428677307007121),(1610,896281202939060246),(1612,15168061586),(1613,15101075613),(1614,1035927976698904626),(1617,589329282504856493531709431974),(1620,4464643526331560509462),(1622,12483256350),(1623,1116946039942357079),(1624,136904701452441),(1625,71032915302537496710422681),(1626,128655343706142),(1627,1121530462668038296),(1629,8781492448434943303822),(1630,8781474434036165386382),(1632,1058470172212813997),(1634,927843781712404495),(1636,3947895998188370518033),(1638,102816283852946),(1639,136355146326136),(1642,360331405596942367),(1643,1117019163908300858),(1644,1116954284601581623),(1645,8117382631936224346265),(1646,873798942822842502),(1647,1053944574902657067),(1648,10201784459),(1650,355825057190502431),(1651,128656685883470),(1652,4169401058206027358240),(1653,8781708649256550097035),(1654,9150404794861318774800),(1655,564568668108990981562980049041),(1657,512565815771121345115649622159),(1658,4464643538427194843158),(1659,134702188167317),(1661,85769423413275),(1662,508950193299922958),(1663,1040455772025512102),(1664,436884901741330463),(1669,121509860958346)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576111 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1c41387610675 0x123c32b83468177 0x25b417183370702 0x405d813b0a4a) (w 0x3dc1638761104e 0x1e5432282fd175a 0x7ec490831308be 0xccc0fe86370c66)) (q (w 0x2ee0fe80290003 0xacc177802d01f9 0x159443581c50ac2 0x2f5c04085c704ba) (w 0x18ac04a82770b4a 0x18f4602834b0692 0x17ac41d80e300e2 0x43c00f801d0812))) (q (q (w 0xd2016c9370226 0x190436e40358c12 0x2eb433640958dbe 0xd2413b8bba821f) (w 0x1434071874517b2 0x74e0168ba70226 0x1b4c41580f108d5 0x7ce1f688150dee)) (q (w 0x10ba0fdcbc50cd9 0x211c3b8849101e2 0x38c32080950e06 0x74c0168199032e) (w 0x13f401a80e28487 0x20bc121802d0332 0x2052121c6411042 0xabe29883f509aa)))) (q (q (q (w 0x2ef42a185a50b91 0x12241f8825d0c5e 0xddc14b8209003e 0x133c21242b384ee) (w 0x301415184ff01da 0x2ff2163c02d0332 0x1e44149850d127e 0x27c01982b3058e)) (q (w 0x2004426834904ee 0xedc5a384fd006a 0x29445ca815d0d32 0x1b7c41880e310b2) (w 0xb412181d30332 0x214c35c8bba8487 0x208c42c84190e16 0x66407188010dbe))) (q (q (w 0x90c089802d0a1a 0xb4286862e8567 0x1eea163c2430226 0xcce507852d0e16) (w 0xccc15e85a708e5 0x66444e866d0c4a 0x90c089850d11ba 0xbba199c0e3005a)) (q (w 0x77c4568529167a 0x38c1f68ad30666 0xb428688dd0c7a 0xb1c2d682430226) (w 0x277c0ef82c28667 0x281420c844503e6 0x1b4c5e289d50922 0xccc3f788150dee))))) (q (q (q (q (w 0x6640cb82c70b5a 0x38c159802d03a6 0x90c089850d127e 0x27a41f84113805a) (w 0x11141bb885113be 0x3c45028a471446 0x17d40cb87030922 0x38c15981131042)) (q (w 0x44e121802d03a6 0x19b462b84770985 0x208c42b812d077a 0x7ce3928ccf1062) (w 0x7f60fe82bd1241 0x251c2fa8a51103d 0x6640fd866d1816 0x44c0fe819103e6))) (q (q (w 0x38c01681d30486 0x251c507866c8227 0x1e404086c5020a 0x6640e980e30226) (w 0x44c03c8095005a 0xb4071819903a6 0x1e45b2402d8696 0x23d445741058dae)) (q (w 0x74e44e866c8227 0x2e9c01a804d1729 0x1f2a01acb97012a 0x2082026c7c90c82) (w 0x1a841a441f389c6 0x14f4121c02d03f7 0xb1e350802c8567 0x12042b8842f1055)))) (q (q (q (w 0xba461686651872 0xcce016860101c6 0x97419ac1d7003d 0x20aa19bc1c51802) (w 0xd9436c841909da 0x30e40058a6d0ae2 0x30b415f80fd0bc6 0x67419b82e905de)) (q (w 0xb43008b3501c6 0xb46128b64833b 0xcee268802c866f 0x67419982870669) (w 0x1da437f841901e2 0x38c19d86d9107e 0xf04016419d866e 0x245c19d88368667))) (q (q (w 0x108c1998647033a 0x664208419d8666 0xcd41df8c04866b 0xb40ce81bb1826) (w 0xcd619d82c6833b 0xacc09d819d0695 0x205a159c02d07e6 0xb219bc2b30c8e)) (q (w 0x14f41c1415182a2 0x1d7c1628c130cb2 0xdc0338151066a 0x27c04e8019072e) (w 0x1bd43688419168e 0x9dc40c875d0e6e 0x245c159815d01c6 0xd2419b8199005a)))))) (q (q (q (q (q (w 0x2d2400f40198696 0xace0718a1507de 0x264a19bc3350691 0x2afc6098c270a2a) (w 0xcdc5a58105003e 0xb407183ed0332 0x1e2414d86d4820b 0x1cec071808100f2)) (q (w 0x191c1a582b3020a 0x1e43a240198032 0xa6c00f42b381c6 0xacc36e87450102) (w 0x5441a4429b81c6 0xdc033865c8567 0xccc04f809d058a 0xde1a4815104ee))) (q (q (w 0xdc19d81f310a1 0x19f402487030dba 0x104427e89170332 0xb430080e3067e) (w 0xa6c0ae8771108e 0xba200cc34b0032 0xdf40ce4037856a 0x106438389e70e2e)) (q (w 0x1c8c35f834b020a 0x38c64d82b317ee 0xa8a00cc4110032 0x12619a82b317ee) (w 0x28540f280370665 0x90c19a804900cf 0xcd403340498692 0x2b72033c349058e)))) (q (q (q (w 0x20ec01685ef1582 0x64033801f003a 0x6601683d90092 0x763a085f90e6d) (w 0x322a016c0190905 0x25ec0e840498b7e 0x2760f28cfe80cf 0x2e4a071c9930b39)) (q (w 0x25e4193406780ce 0x1f2a082c63d1422 0x239a0a8c6eb061e 0x17dc336419d8312) (w 0x15e41048b0883e7 0xa6e5fa862e8487 0xace4178ad10f91 0x9d202cc0590271))) (q (q (w 0x4e631e896b0442 0x242162c1cd12b5 0xe92048c007001a 0xb1e1a4829d1852) (w 0x1f8a18fc285063d 0x19843a343338842 0x26604c8796866b 0xcde3d78cd90fc1)) (q (w 0x1f4219dc4310cd9 0xe063ef87d51536 0x1f743f18b850dd9 0x2ec33643838fae) (w 0x1b8c3ac8744872f 0x1cec3a0872b0e8e 0x167c1f083ca874b 0x1f121dbc25300a6))))) (q (q (q (q (w 0x1c6a1e0c7970bf6 0xf2e40287b911be 0xf663a282910d81 0x18f45d043ef8e5e) (w 0xcd44a743f38532 0xdcc19d43358e5e 0xba4104887a8677 0x10260eb835f0dfa)) (q (w 0xcd2208ca8f0675 0x16944494335850a 0x10be0cf895c884b 0x117e31685cf10c9) (w 0x190a235c19318d5 0x2ec15e87951306 0x19344a644739242 0x33cc13a4477839a))) (q (q (w 0x230c1fc8cce84eb 0xaf423b87948907 0x5ea23bc9210176 0x9d20bdc18113da) (w 0x79407c8b17045e 0x25da0c0cb1b184e 0x14e42d1448580ea 0xf7403144898b36)) (q (w 0x147c31e85210b36 0x45c00c802880c7 0x20a431287c2822f 0x2a7c4688260891f) (w 0x9862f1899d091e 0x98461c83af0cc9 0x1f8420a87d084c3 0x130e20a87c8897b)))) (q (q (q (w 0x1ec2130c2611505 0x13363d787ab0dce 0x127221ac2610869 0x4e00780090026) (w 0x1346371830f0e8d 0x135653882351121 0x138e14a829916c9 0xcc647d843b0661)) (q (w 0x324c09584a715c1 0x2b1202ac4f900aa 0x26b2043c0870076 0x100e26d84031392) (w 0x234221dc56f121d 0x1f8a276c7330e7e 0xd1c3f087dd134a 0x15ac3d1452586e6))) (q (q (w 0x159401989428a63 0x1064589809f19fa 0x27e03c80338522 0x48c49980db1999) (w 0x27c41745399566 0x201439c85090a16 0x136c04b87d509f2 0x27e3f7882911a2)) (q (w 0xd1419785390f79 0x25c3ea871906e6 0x1cc0df8ab2812f 0x9dc05880b300a2) (w 0x142c26b84d3012e 0x10c26d85090a1a 0x20a4468809f0da6 0x192c66640518fde))))))) (q (q (q (q (q (q (w 0xc9c066832280e7 0x251c65886d8812f 0x1cb204fc6d10bf2 0x1cbc3838373164e) (w 0x36c22885d88167 0x48c55982d51266 0x136c284850d09a6 0x1cbc4bf872c819b)) (q (w 0x1f2229cc3730e0e 0x15ae36480790066 0x15c63f185f509ed 0x4b6096812f0e1d) (w 0x168e3e787db11a1 0x136c38e871311a1 0x1f0c3db88d08b4f 0x17862fa871a8b93))) (q (q (w 0x1ecc2e480430ad5 0x142c27c87b90e5a 0xa222b5c0cd0a12 0x2c9c340828d060e) (w 0x211c3b8885912fe 0x111c27883b90e46 0x1e425f803306aa 0x1c6a019c3930c4a)) (q (w 0x142c2628033013e 0x14409783730a12 0x404066804309b6 0x1b041ec80b28067) (w 0xecc021861f0066 0x45c066850909b6 0x19942bd40338ad6 0x74a04fc5090416)))) (q (q (q (w 0x23d446840b390d2 0x189431e80b3025f 0xcc04f85090c3e 0x15ac066805106e6) (w 0xecc30f85708067 0xcc3e8872f0b46 0x142427c856b0c4a 0x45c066805106e6)) (q (w 0x168c0b185a68067 0x136c0bc804309da 0x24cc1e886828087 0x5409b8327064a) (w 0xec47a88d10022 0x142428684d309b6 0x14606680430066 0x21a43fa870b123d))) (q (q (w 0x11c00b820b00f2 0x4400a87eb0fce 0x134c27c863d0016 0x14409784ed09ae) (w 0x6d41944017819a 0x24c43c54047836e 0x143426b864b0232 0xdb4022803f008e)) (q (w 0x10c019801706c6 0x472028c4db019a 0x11c02880db0c96 0xcc284850d09b6) (w 0x1141b683630086 0x11e0668017007e 0x24cc15880ff0231 0x3fa028c1bf199a))))) (q (q (q (q (w 0x8940a381191122 0xfc00680510652 0x134c26b850d06c6 0x5c1b684db008a) (w 0x11c06680430066 0x4b43de4017922e 0x32b41d44033986a 0x2c8c3e6801e807f)) (q (w 0x6f43a3830f0a72 0x5d4371872f0e66 0x10e26d8787002e 0x11543718cf50e6d) (w 0x10c4b885591302 0x142453d88f90e8e 0x1ccc00b878706e6 0x10e27684f90e6e))) (q (q (w 0x89c03083b704a9 0x13e431e85ad155a 0xc3c29c810f008b 0x136c0ba83730bea) (w 0x1cbc00b86e30e6e 0x10c5698b8f0f0e 0x282021c8f50a12 0xd7432989d9168a)) (q (w 0x19b2023c37306be 0xaf445183730582 0x1ddc1a78b450bbe 0x134c00b8787008a) (w 0x2ec4d1879480a3 0xdcc27a88a30cda 0x142402885270876 0x2b4c022804711a2)))) (q (q (q (w 0x23d426987870086 0x199427a8432808b 0x11427a802880a3 0x1e1c00b850900a2) (w 0x23dc61f8856808b 0x14608b85f5178a 0x2674293856f11a1 0x14448785e3168a)) (q (w 0x131449081011396 0x23d43c3850909a6 0x167a030c043008a 0x291467082231a16) (w 0x16b431585cf05d6 0x1a4c1e140798a52 0x22742ef89cb086a 0x18c2948a6b0c56))) (q (q (w 0x142c27c80610b5a 0x1e1c1b985090a1a 0x45c47a8ad3002e 0x1e40314061808a) (w 0x142c27c863d0b5a 0x10cc47a8ad30a1a 0x1e1c00b85090cca 0x144336406180c2)) (q (w 0x184028c9210202 0x142426280450cca 0x116021878706e6 0x1e1c1b984c500a1) (w 0xa9c05d40518086 0x14c4336896d00c3 0x27e32285da80f3 0x8ac0d983f316a1)))))) (q (q (q (q (q (w 0x27c2cb8b37003e 0x49467d8aed064e 0x10cc451804700f2 0x5d41b984c50052) (w 0x135403987f2808f 0x1440808047057a 0x1e1c00b84d309b6 0x11433281b90086)) (q (w 0x136c4e640478a12 0x1ce10e85d880a3 0x124422d407989a6 0x19b421a83c30a5a) (w 0x18c29480b3913a 0x14408b80790c4e 0x1e1c1b9850d09f2 0x14243328043002e))) (q (q (w 0x14628580470202 0x24aa031c0b3022d 0x11431e855903be 0xaf408b80b3008e) (w 0x5c3c3837300a2 0x40428486650086 0x1244145861680a3 0xf0c38d88ab12da)) (q (w 0x26c2188605086a 0x2e242ac82b30cda 0x10c26d817506e6 0x1154014804703e2) (w 0x228c3c380170866 0x1424022866500a2 0xde43b481088087 0x11f4309837d16e6)))) (q (q (q (w 0xdcc248827f0d26 0x143c549801e808b 0x20043f188590f62 0x228c0148373008a) (w 0x1c0c28782e680f3 0x26e1b986f10dda 0x18f42ac852910ed 0x11c284866511ea)) (q (w 0x10cc03c809a8167 0x14422a80430166 0x142433280470202 0x136c00b878702ea) (w 0x11e2f5821a8087 0x31d402140518086 0x10d402283c280f3 0xdcc22a84330cda))) (q (q (w 0x11644e811702ea 0x1ce2f582b500e5 0xdcc03980450795 0x267403c8559157e) (w 0x134c26d84f90bd6 0x10c3c380170a12 0x2d466e401780a2 0x338415382ad1372)) (q (w 0x1bbc1a28be5047a 0x20c4392832f13c2 0x10cc0a8884b1002 0xbec0ba803306e6) (w 0xc3c21a830b060a 0x10e00b8a828067 0x13c3e540338066 0x2a0c2ef86930e4a))))) (q (q (q (q (w 0xdcc00b80330c5a 0x17d44cc4033822e 0xcc218866d008b 0xce1b98117002e) (w 0x272c2fa8a830e09 0x5c01983c3022e 0x1c5419787d08067 0x1460b187ce809f)) (q (w 0x1c4a039c43919dd 0x1460bc807300a2 0x23dc6058a7f128d 0xbc42708a0e80f3) (w 0xcea03cc0790cda 0x45c0398079008a 0x17a42d2810106e6 0x181a03cc01711ba))) (q (q (w 0x302c451889d065e 0x248433688f7008a 0x45c00b80790b56 0x1784400407986e6) (w 0x45c04dc7ef0f6e 0x1c3c5f6871a8167 0xdcc05980790e32 0x18b4541862f0066)) (q (w 0x248406b4079802e 0x237403c80510b56 0x2a0c3178033022e 0xce00b862d0bd2) (w 0x272a03cca8311f1 0x5c0198079195a 0x5c03c803e8067 0xfe00b862d0bc6)))) (q (q (q (w 0x2e5c02682dd1729 0x2484603866d003e 0x2ce1a4803280f3 0x133403181cd1779) (w 0x65c63080790586 0x80400f81010696 0x2b4c0598277052e 0x237431785a50a26)) (q (w 0x5c49f8b89007e 0xcc00c85e31146 0x272a019c0170c5a 0x326c1b9403f8032) (w 0xf0a031c0330cda 0x5c218843504b2 0x1e60198c9b022e 0x110442b897317d5))) (q (q (w 0x90a059c5a51492 0x161c2c1869f0a46 0x338442b8237077a 0x2b4c0ef8aa10586) (w 0x2f1444e88010166 0x2a0c2d288a31532 0x24fc46e862f0c5a 0x19b427c81170bea)) (q (w 0xcc64d837300f2 0xcc4f68079802e 0x295403780728167 0x62c00b88dd02b6) (w 0xaba037c03300f2 0x124c20783ad152a 0x7c29083a31696 0x29d44f8837500e6)))))))) (q (q (q (q (q (q (q (w 0x4040ab8b0518b2 0x29241288253049e 0x237427c863d191e 0x2cc01980790316) (w 0x5c31685e90c5e 0x44455080a0816b 0x62c2d983e50a42 0x295431780b306e6)) (q (w 0xcc00b80790316 0x14a46598b18819b 0x35c49080cc81af 0x295406c845109f2) (w 0x17a401980790316 0x18a066c0170c5a 0x2d456980cd113a 0x294a031c01711ba))) (q (q (w 0x14b450782f10ace 0x334031841b086a 0x1694059837309f2 0x237431780b515a6) (w 0x26c0394063802e 0x45c00b88dd0b56 0x26e059837300f2 0x2ac0ab8b0500b1)) (q (w 0x26c2d983e507d6 0x2d456980630082 0x2374317862d0bd2 0xcc03c818b002e) (w 0x14b45d582f08083 0x1b1a02cc431086a 0x1ba031c79902da 0x3743168c590be2)))) (q (q (q (w 0x62c00b81bf19b6 0x102019c03300f2 0xce03c803311fe 0x10646e80e31461) (w 0x2152037c0730e05 0x3aa03cc82f04ca 0xdcc3f588010ca6 0xd0c2cc83368137)) (q (w 0x12ec23f40b386e6 0x12ec0b940b599ca 0x1e3c15d40cd87ee 0x74400f40d786ee) (w 0x1ca06cc07516be 0x5d40bc80510e66 0x1ce2b983f080a3 0x1bb206dc3770576))) (q (q (w 0x103c3658a3f19de 0x28a43cc83f519fa 0x1f4c1b9800708a2 0x3763e784f90fa2) (w 0x3343cc82bd089d 0xdd406d80dd0cda 0x18bc2d580d90fc2 0x17ac02085e90bbe)) (q (w 0x1cbc1b980330c5a 0x13e43e887cf0faa 0x5c46e87d3008a 0x1141c080430fc6) (w 0x5c27c83730fa6 0x17ac6038040808b 0x33600b80330c5a 0x19b206cc29f0aa9))))) (q (q (q (q (w 0x11dc62881cd1752 0x824100855b18c2 0x64451863d04ee 0x33422f801f0692) (w 0x18b42f580410086 0x7ca066c0170066 0x3763a380db974e 0x40402180cd175a)) (q (w 0x1cac50b87a2819b 0x10406c8019019a 0x5c019862d0bd6 0x173c24a40cd8202) (w 0x7c5a589a10646 0x36464d80cd0b0a 0x17ac02084f90c7a 0x33600b80330c5a))) (q (q (w 0x30bc3a28bab0e81 0x73404140d98e8e 0xd0414288590f5e 0x228c059825b04be) (w 0x36404084170052 0x146080837300a2 0x2ce0408b3b0dc1 0x216419b80830f5d)) (q (w 0x2041b980b31676 0x1ff403786dc8107 0x20c0b681691676 0x228c01481010102) (w 0x834116801f01b2 0x334022857d0b56 0x169431685df0bd2 0x237401980430c5e)))) (q (q (q (w 0xf1c548406f802e 0x7c028806f057a 0x2374106822d0b26 0x17a42ef85a50086) (w 0x33402280330c5a 0x5c31785ab0afa 0xc8c2e7810480a3 0x18b401984f900a2)) (q (w 0x18844e54051802e 0x1e8c45a8ca880df 0x43c451806f1062 0x1eb2041c8a306e6) (w 0x20c42b8743083a 0xc8c15380838052 0x10c0668051008a 0x99436940b38066))) (q (q (w 0x106453c40d98db6 0x366080807901b2 0x1441b98321072d 0x10c4518033019a) (w 0xfcc0d640e38166 0x10cc59b40eb8456 0xfac150815d032a 0x7c2d285b300f2)) (q (w 0x10e40758a870202 0x26c02285e90c5e 0x237431685eb0082 0x10c0668051002e) (w 0xc9457680b3041a 0x83406c803301c6 0xdcc31785a50166 0x3340288017008a)))))) (q (q (q (q (q (w 0x334028809b02de 0x1f7a020c0330086 0x228c04187d500de 0xa9c5248a830a26) (w 0xcc02080170536 0xcc020829b057a 0x12443714017802e 0xadc05d40338e8e)) (q (w 0x10e26e89fe8083 0x28b2022c5b516e1 0x26bc65b40519162 0x1be2f1852b0cca) (w 0xdd2031c0630e55 0x2bba03ccaf71762 0x123451940838b76 0x1bb43f084f90fae))) (q (q (w 0x642fc87dd1502 0x2a0437681670c7e 0x1b2c2fc87dd0b76 0x162400f40b38032) (w 0x13d420687b312d6 0x2242dd85630a46 0xe2c0f480450fbe 0x30344b540cd8032)) (q (w 0x33427c80f5003e 0x11439780b30112 0x1f742dd81e90716 0x1d5c3e986370bf2) (w 0x6408140b38032 0x3662a4866c819b 0x6405984f50675 0x3661b980d88167)))) (q (q (q (w 0x2d5a071c0190549 0x14bc3a340eb8032 0x1c140b487468203 0x17cc44d886a820b) (w 0x10841b982850b9a 0x1d140b8883a8213 0x24ec00441098212 0x78c00284f516fe)) (q (w 0x9cc1e785bf011e 0xdc2df808f03c6 0xf7451e403783c6 0x11c41ba410f87c6) (w 0x282c08f8c190c36 0x2c0f683db1276 0x9c01b807101f6 0x8401781dd03d2))) (q (q (w 0x320c0ee82d11906 0x13d4130803e8043 0xdbc180861a804f 0x2b44dc83cd0b9e) (w 0x15945e1840f128a 0x20c384856f008a 0x2cc14281e90716 0xdc00f8005000e)) (q (w 0x3074314403f89fa 0x178c61c84c50aca 0xa1401f8b0d13ae 0x1c059801906e6) (w 0x45c01b801f000a 0x224206403789ea 0xdbc1e6805d0886 0x16ec0028021095e))))) (q (q (q (q (w 0xfe041856f0716 0xbb415a80e502b1 0x43c24f84f515c6 0x1c00c86cd0336) (w 0xf84333861516de 0x26bc2dd8781147a 0xe2c0f48045007e 0x9400580830a6e)) (q (w 0x2c01f8781128a 0x7a402280830a6e 0x1a241b0403f8716 0x2c01f84f91502) (w 0x20c29b856f0b76 0x7a4022800509ea 0x173c30d403f8716 0xfc38481e905d2))) (q (q (w 0x173c2e8845c807f 0x1dba02ecb6f14ce 0x11442f1803f08ea 0xe3c3b740b3800e) (w 0x11442f1803f094a 0x66a072c00b000e 0x39428f851909b6 0x2c46c80b30112)) (q (w 0x289c02e84f90032 0x258a02ec8f50bc6 0x845b340b3804a 0x141c02e803f022e) (w 0xfc43f801906e6 0x13d408b40e589ea 0x9c07285f9021f 0x1f1401b874081cb)))) (q (q (q (w 0x9c16681170bf2 0x39427a8089007e 0x205c2fc8026806f 0xfc02e8037106e) (w 0x9c01080cc804f 0x119c052402180ba 0x2ac44580df0236 0x12b2013cac500da)) (q (w 0x2ad401880df070e 0x9c00481dd0126 0xec0be8399190a 0x2c0ae80eb0112) (w 0x9e07d80210032 0x1c2018c0050efd 0x10d418783c3111e 0x5744678026806f))) (q (q (w 0x84258403f8016 0x159c041852c80bb 0xb41bf40838aca 0x120454b805d007e) (w 0xbc201fc40f03fa 0x33202ec4350106 0x122c0164027804e 0x9c08b843506fe)) (q (w 0x145c4ff4027881e 0xfc01388cd11b2 0x261400f40278016 0x10c417883730f22) (w 0xb60fe805d0032 0xbba01fca9703f9 0x283c044840b005e 0xb401f837f084e))))))) (q (q (q (q (q (q (w 0x9c17885b70166 0x15b408b402783fa 0x9c27c803706fe 0xdcc21a843100ba) (w 0x9e27a86370032 0x14d429d89fb091d 0x4044184027804e 0x18dc411883d0e0a)) (q (w 0x9c530849c805b 0x290c1e1402f89ea 0x10d427c80710206 0x7c00c84f50862) (w 0xdc4b28ad6806f 0x7c2d282f1050a 0x10c41b981410b36 0xf242db84f50032))) (q (q (w 0x16201fc02f03fa 0x194402d859f0b4a 0x2f8c00f83c90b6e 0x10d4013857f06fe) (w 0xfc294802f0032 0xbc201fc4f503fa 0x7c03883c31486 0x3a02cc43509f2)) (q (w 0x9c42cf82510b2a 0x1640468247045e 0xfc27c837f096a 0x10c424785b70792) (w 0x13d400c802f03fa 0x8bc50d8270801f 0x962017c5b7011a 0x3e42ec83c30c4e)))) (q (q (q (w 0xbc24e80c90196 0x10d400780270b4a 0xdfc25a8059022e 0x13d40fe843109f2) (w 0xc3c051402f8032 0x18dc24e80f90786 0xdfc24580190862 0x227a01fc435022e)) (q (w 0x9c017803f0792 0x12d402c85b7001e 0x7f421884f906fe 0x14b4178801909ea) (w 0xf2401f402f89ea 0x12d40078027154a 0xbc400c84f906fe 0xfe27a81fd005e))) (q (q (w 0xdc0eb82451945 0xbc401f85ad15a6 0x123c01785291552 0xbe0fe85b709ea) (w 0x9142ba8a0308dd 0x14a4554801303be 0x123c00c843106e6 0xbc42d685a50b6e)) (q (w 0x121a009c4f503fa 0x14b42bf837f17c6 0x9c2d282f10026 0x13d400c8431086a) (w 0x2a5c1bf4013805e 0x13d421a80270afe 0x2712017c1fd005e 0x2a941e4849d162e))))) (q (q (q (q (w 0x4c443802f0a52 0x13d401381fd0b6e 0x23445b400f801e 0x31943ed4013800a) (w 0xbe00b84f2804f 0x15ea01bc1bb1355 0x1ca201fc3b30416 0x17f401440598ace)) (q (w 0x1204519405b85b2 0x1be43a4883c80bb 0x1b431840838f4a 0x2a1421c84030186) (w 0x22626d80170a3a 0x18fa049c3d50cbd 0x7942bf40a5802e 0x94448540ab83c6))) (q (q (w 0x280c10484ff16d6 0x643ed8575056a 0x643be8c2703ca 0x1d5c15f8c268167) (w 0x643be808f011a 0x30e2e7862a811b 0x2e7c13188eb173a 0x7945258757174a)) (q (w 0x64059877d0b7a 0x1f841b98c168193 0xddc67e40cd8d96 0x9dc066892501cb) (w 0x2343e887e10efa 0x24406480190d96 0x17430e408d811a 0x109c5ab824d0fc6)))) (q (q (q (w 0x6436583730fae 0x3943e887d317c6 0x8244928c270b9e 0x1b2c3f082a5048a) (w 0x23413989270496 0x643be85bd03ca 0x1d4557896a80bb 0x23411580d8811b)) (q (w 0x1d449381e50b7a 0x64059877d00ba 0x23600c87d30bea 0x38c12284090c7d) (w 0x249c125808d0fc6 0x79402e807504e6 0x17600c877d0b7a 0xa5414c83bf16d5))) (q (q (w 0x280c02e80190efa 0x19b202ec0190efa 0x60c37c408d9602 0x1c1432087028123) (w 0x16cc1b484b28167 0xe342e8862c8193 0x2bfc2f58b7a819b 0xd2414b82930226)) (q (w 0xd7c1ad828081b3 0x1d1c06d872a81c7 0x2eb44c88cce81b7 0x3142072cc870f2a) (w 0x9744868c5f0c82 0x25427780771716 0x39406d866d172a 0x189c451825504ee)))))) (q (q (q (q (q (w 0x66463684c50bc6 0xa9c0928019003e 0x4dc02980d90646 0xc9c58580170ea6) (w 0x163c1a4405392c2 0x20c206dc1b90c5e 0x1ce45ac89910cca 0x6402986f70f46)) (q (w 0x14544b08323054e 0x3641a5819901b6 0x14c60480ec80a7 0xd2c0cc80db028a) (w 0x3644b083270646 0x139c41e4053922e 0xb1a075c9370dbe 0xb9426c8b3f0b76))) (q (q (w 0x1b5441c883b01ee 0x6407581290f4a 0x1412075c01f126e 0x18fc075873b1102) (w 0x173c45189370b42 0x18ac53584c51812 0xa9c12582510c5e 0x6240c989010692)) (q (w 0xa4038834b02ba 0x3ae02980d90032 0x140c3d283d714c5 0xa745f780da81db) (w 0xd2c02980d90692 0x14e0758961064e 0x2df406dcbb303f5 0x201a075c0530bc6)))) (q (q (q (w 0x1e2441b86d500f6 0x2544170407b8756 0x27f43a4410184b6 0x44603b86bd0dbe) (w 0x31440e683030dfd 0x406088825d0202 0x1cac3a3864f0e81 0x140408041118dc6)) (q (w 0x2b02080c0190222 0xa1c30685c70bbe 0x1ebc3d585670c82 0x4041c487b10d8e) (w 0x364014801f08aa 0x2fdc00c80eb1146 0x20e59f80828203 0xc5c0168a19105d))) (q (q (w 0x131425b862d0bbe 0x115433686390a06 0xd2c0ae84071146 0x36400f8083126e) (w 0x6401480eb0202 0x3b649b80ec8107 0x108c02980470225 0x24345a589a08203)) (q (w 0x364080801f0106 0x2e2c4888b948223 0x494072866d172e 0x18bc60a8111064e) (w 0x17a448680c91696 0x3ac451805316fa 0x7c00b81010106 0x1634153801901b2))))) (q (q (q (q (w 0x2192064c0170106 0x5c06c80530b1a 0x140a064c0c90106 0x15d2072ca33112e) (w 0x4061a482010412 0x19b40168473190d 0x228c01480ed098a 0x44a016c937080e)) (q (w 0xb402980470202 0x64075815d0106 0xd22016c34b0192 0x14c1a581930722) (w 0xd2a041c02d01b2 0x32601680d90802 0x17a41ba81f50769 0xeac21f807b0baa))) (q (q (w 0x16d42db858b0b56 0x33dc572821280f7 0xa403d8b7d0b66 0x5da03dc93711ea) (w 0x3b63a2873b0452 0x23143d28b3f05c9 0x3fc0128a41081e 0x2cfa012c4c501d2)) (q (w 0x290403a825d0a06 0x9408f848110c2 0x157c2d085c101da 0x13144988c090b9e) (w 0xa403d862f0c56 0x9dc00f89ed11ea 0x324041849902ba 0x2c2c15182070412)))) (q (q (q (w 0x228c19180cd054e 0x2ba400c80eb126e 0x65c0c9834901b2 0x9601680530696) (w 0x2cfc36a80770971 0x1dc63f86c280eb 0x54c4fe407b8ef2 0x1d403d825d18be)) (q (w 0x9dc00f801901da 0x24dc1a5815d0692 0x20440a986ce80eb 0x1ee1d58cd5100e) (w 0x1cec39a822909d1 0x1d42dd807b0e8a 0x3ac49b802506ee 0x9dc00c801f0052))) (q (q (w 0x824064819702ba 0x3641a581930546 0x96029802d0692 0x17c2a985b7175d) (w 0x36400f8025041a 0xd2c0c9834904ee 0x4da012c0c9005a 0x27b40128011002a)) (q (w 0x27f41724025805a 0x3dc12d8b4b0b76 0x6443386c70bfa 0x1cec323815280a7) (w 0x18fc02986c10e8a 0xc9c1068277003e 0x12640128325054e 0xd2c0ae81970326))))))))) (q (q (q (q (q (q (q (q (w 0xa406c802d0692 0x191c59240258032 0x14e00f802d99be 0x71c33181f704b9) (w 0xcf409e89ee80bf 0x1954339844b017a 0xc6c16581b10cba 0xaa44b6882d0262)) (q (w 0x85410781a3067e 0x7c10b87f71086 0x288438040758c66 0x198c04082ff101e) (w 0x1fe403a81c700be 0x14c00f8217108a 0x1aa45ca40538626 0x203c36d84370332))) (q (q (w 0x21143fc808100ee 0x14c014405f802e 0x7c1898c430396 0x2152029c3730032) (w 0x14c12e40758c8e 0x16043a1805f01de 0x95c0cb81990e02 0x943e380190f5a)) (q (w 0xd2c1b980751072 0x941b9405386e6 0x1ebc32087b080bf 0x1a5203ac3730032) (w 0x1a422b841f0072 0x2f419c813f0286 0x256433980d3024e 0x263c17a81b10cba)))) (q (q (q (w 0x68c1b9833f0c6a 0x72c0e38211042e 0xe603b80ef04ba 0x19942408b91135d) (w 0x1dc12e803905b6 0x1b24599872d01de 0x6440cc86eb0e1e 0xb466f804d032e)) (q (w 0x1f043db87c30f6a 0xdcc00c805f1886 0x14c10c82170346 0x252016c42b02ba) (w 0xd2c1b9819910ce 0xb41b984c1174e 0x130449b402d84ee 0xa2016c115005a))) (q (q (w 0x192422e403992da 0x148c2ee404d9872 0x2e2461d4053888a 0x21a43fa40698032) (w 0x20e052893680f7 0xdcc02f88f500d1 0x1a600b858c80bf 0x259c42c40a5805a)) (q (w 0x2e9c61b80ef050e 0x7342158199012a 0xdcc31a8075177a 0x17c05980a500be) (w 0x1a8202fc373122e 0xdcc1a4802d1766 0x2e2a016c05f126e 0x20c2dc85bf006a))))) (q (q (q (q (w 0x24dc1a6819909fa 0xd61b9802d003e 0xa5c16b85b918e9 0xb400f80350526) (w 0x1304016c08306e6 0xb201ac3730692 0xb61b9803501b6 0xb433640358142)) (q (w 0x19b203ac5f900bf 0x18ea041c02d001e 0x22c405d4095805a 0xba006c00d000e) (w 0x5d40bc80270f9e 0x1c4c01740a182fa 0x5d401380a102c6 0xba050c17d02f2))) (q (q (w 0x5e40ba80270e66 0x48a013c0a102fa 0x1743ee40a1807e 0x1f4c47185f901ea) (w 0x122c33287e2814b 0x1f4c00b87d70902 0x1cbc00b87d7169e 0x1ba059c02d0e22)) (q (w 0x2ffc316862b0b62 0x13405ec53506be 0x10452785d30b9e 0x138a026c0bb04c2) (w 0x32614a82990d0a 0x16a2045c08b00e1 0x33631e8299052a 0x298a046c02d0119)))) (q (q (q (w 0xb42e640d3805a 0x1b040b486bc81b3 0x5fc0b686e281b7 0xb427b40db81b6) (w 0x3ae294889c81d3 0x1f9a076c02d03a5 0xd1a077c7330102 0xb42834101805a)) (q (w 0x44e01685028223 0x184a08ac02d0c21 0xb4307411b805a 0x47e01685ca823b) (w 0xd0a092c02d0b8d 0xb44624127805a 0x4f60168878825b 0x1a4a09fc02d15d5))) (q (q (w 0xb438d4143805a 0x54601689d6828f 0x139a0a9c02d09c9 0xb42974157805a) (w 0x56e016857682b3 0x31a0b1c02d1841 0xb430140c7805a 0x5ce0168c5a82df)) (q (w 0xc42094c02d0251 0xb418b4177805a 0x60e0168b4082ff 0x3920c5c02d14bd) (w 0x33b4365402d805a 0x181417e843481cb 0x656120888c8323 0xc9a0cbc0170a35)))))) (q (q (q (q (q (w 0x20920cccaed18aa 0x132c094419b995e 0x47c21481248347 0x6b601786c6824b) (w 0x1caa0d8c16b0e55 0x136c0afc70d02be 0x6c637481b10f4a 0x5940b081ad0f49)) (q (w 0x6c4395879d0f52 0x319c1a5879882c3 0x58438684db02cb 0x5740b2416182ba) (w 0x5963ce87a9005e 0x57e0b2815f0dd1 0x5c54284030c59 0x57c395816b0f4a))) (q (q (w 0x1e743d481650dd2 0x18a0afc16102ba 0x18e0af815d0696 0x1e8a0afc52917b5) (w 0x5963cb8161828e 0x6b600b8a37039d 0x228a0cbc4db032d 0x5c5c641b1935e)) (q (w 0x6f62ef811c836f 0x1cb20e3c49d00bd 0x1ef43df89c702a6 0x120408841538e1e) (w 0x12611080488397 0x2d5a0e9c89b106d 0x23843f8417b82f6 0x17a0ebc00b0022)))) (q (q (q (w 0x3142ee41dd995a 0x11c416a8cf701ce 0x18c13c879e818b 0xd8c2bd807a81cf) (w 0x3d402e407b8c7a 0x78e00e805e81eb 0x7a6042888b0159 0xec20f6c32f0b31)) (q (w 0x7c603a87dd1252 0x23da0f4c8f503d1 0x17d402f415582aa 0x25020fac7e303e7) (w 0x2b6056840d09f2 0x2ddc22884630c59 0x5ac37540cb8196 0x62c3a041f78e5a))) (q (q (w 0x15c1fd837483f7 0x222c04281e9078a 0x62c3e2405791ea 0x62e47a8374810b) (w 0x22220f4c8f5119d 0x23d44d7420791ea 0x2647a80088417 0x2a7a107c8f51415)) (q (w 0x23d42ce421191ea 0x85647a8a208427 0x2b8210bc8f50871 0x23d445e421991ea) (w 0x4ae47a812a8437 0x1ffa10ec8f511f5 0x23d4607422191ea 0x89647a83288447))))) (q (q (q (q (w 0x3132113c8f517e5 0x23d42d4422991ea 0x8be47a8ad28457 0x462017c8f5005d) (w 0x23d4445411991ea 0x90647a827a847b 0x19da123c8f51801 0x23d4198424d91ea)) (q (w 0x15647a8054849f 0x1ba06bc8f501ad 0x23d403c406f91ea 0x22647a808880f3) (w 0x6c2066c8f50199 0x51c41241b191ea 0x936126852684a7 0x128212ac0251959))) (q (q (w 0x26da12cc7e901ee 0x1cc4312835506a6 0x6f62b281bc84c7 0x962132c1e10089) (w 0x2f5212cc73100b6 0x21d45c08243048e 0x14a42de822d1766 0x9e623487768487)) (q (w 0x96612c84f50f35 0x1fb412c82630f69 0x8bc1fe8b7e84b3 0x27452684890282) (w 0x7942dd8529176a 0x6b421e851c8283 0x5c4e4802f03d2 0x16d458f41ad89b6)))) (q (q (q (w 0x194c07189d903d3 0xd7c005835d06b2 0x27d415f81a884c7 0x1943e441a986ce) (w 0x94e12987be80cb 0x1cba026c04d00bd 0x36c37686cb02ce 0x1ccc52d86f081b7)) (q (w 0x75e00a81d682cf 0x128c4ce824d0eed 0x93633285e31872 0x128c1378ab11689) (w 0x18f433285e3179a 0x1a84038824d176a 0x5c038824d176a 0x5de1f78176849b))) (q (q (w 0x93612680170171 0x2252137c4691689 0x1f843d786dd030a 0x131c52b418590b2) (w 0x19a13dc2590992 0x330411781d107fe 0x19e43a863d0502 0x175a05ac6370169)) (q (w 0x2ec2948575037a 0xb8417182a7038a 0x19ec59b41bd8bee 0x8642d7427f9022) (w 0x22e40378527075e 0x2a0c5ed8c390cca 0x17a037c63d0bc6 0x98402f421987ae))))))) (q (q (q (q (q (q (w 0x17c0a681108503 0x1c09981988223 0xb2413d4133802a 0x25b41ca81150226) (w 0x5362fe86c3027a 0x211c3f0833702e2 0x9ea0ccc8590f5e 0x46c08982c90736)) (q (w 0x45609e82e1022a 0x1132001c2590005 0x964340427b84b2 0x56e12c815a850f) (w 0x270a12cc25908f1 0x2a343f0428986a2 0x5c0e7428b9076 0xa3600b89c8839f))) (q (q (w 0x75207ac01901e9 0x17d408341d58b72 0xa4e2dd8ca2820f 0x116a13ac5bf04e9) (w 0x17d45814295891a 0x6062db8180852f 0x5d20f8c1f1022d 0x5740be817900aa)) (q (w 0xa66450805e80ab 0x2afc534856915f1 0x3642a0825c8537 0xa7e18f801e853b) (w 0x6aa0f4c22d03d1 0x3dc17242a19712 0x8e426782328547 0xd640d782a1013a)))) (q (q (q (w 0x97a04ec1ab06b6 0xf4404e423381de 0xd640f48be68543 0x7ac2bd855c83d3) (w 0x81a152c22d0b6a 0xa9411a85bd035e 0xd6415081bb03d2 0x6fc0d781ab06c6)) (q (w 0x15ec2af41e9813a 0x16f411a81b903d6 0x87c10282468373 0xd6458f88690ac6) (w 0xa840d5809d035e 0x16d40dc409d83d2 0xd641b181af013a 0x6bc22e82a10356))) (q (q (w 0x262204ec1ab06ba 0x1ab42b3811d004a 0x20042fd85d50bbe 0x1a9c1e8874f08ba) (w 0x6ac0d7835d013a 0x7a62fc81168373 0x16e42e281eb80be 0x8160dc809d0d4e)) (q (w 0x1d5c14280ef04b5 0x16dc3568b890032 0x6e4102801f0472 0x8e2077c1ab041a) (w 0x73411941b9959e 0x8341f6801f0e9e 0xd6c07781b907a2 0x27435381af0356))))) (q (q (q (q (w 0x1d8c0ac8674840b 0x29e05388c10dca 0x1d3c1068485092d 0xd6c07781b907a2) (w 0x7c04e86a7035e 0x81e0d582050fce 0x81c27c80a70ecd 0x1d3c2fd82050fce)) (q (w 0xd6c0d781b907a2 0x3bc04e86a70356 0x934012809a814f 0x71c071821f0386) (w 0x175446082d30bf2 0x1a9c1ae81af0bba 0x18fc05381ab013a 0x17e4460409d81de))) (q (q (w 0x38c32940a78d4e 0x5404e40e3893a 0xb2c1cf81fe813b 0x3be305810109d2) (w 0x220d5c0cd04e5 0x238406483f3010e 0x1c40ae817d16ae 0x37e06f818a8193)) (q (w 0xb8a0d7c5330e59 0x335c02f41b9967e 0x71e02d805e8387 0x2a605883e70151) (w 0xdfa058c92100bd 0x9b400f41ff896a 0x41608287e2840b 0x49a103c659050d)))) (q (q (q (w 0x8240544233862a 0xc627a80308153 0x158211ac0251241 0x52a100c2010412) (w 0x51c3e3414b8032 0x52e416814b004a 0x8e62408665080d 0x1e5a136cb0d00bd)) (q (w 0x2d6402f428781a6 0xa96472805e8543 0x152c17282a700a5 0x5c11c4053839a) (w 0x9ee1e9827a8473 0xbbc17482bf0611 0x25f412281df1406 0x18f40758a490e12))) (q (q (w 0x6a075c93f113a 0x55434f8341065a 0x1dd442588f7003e 0x309c15f80fc82ab) (w 0x3ac0aa80311636 0xc644e800f05b2 0xcb41ce81f9040d 0xc4093810b0202)) (q (w 0x131426484c7027e 0x1dd40988151027a 0x23dc2fc80a51096 0x6411c85f5178a) (w 0x17c08780f109f6 0x35427a84fb001e 0xc600c84fb001e 0x50c2ef844518dd)))))) (q (q (q (q (q (w 0x94a052c30f140a 0x29439d40d591e2 0x1f5c41e881701aa 0x6408180310032) (w 0x29621a805e8063 0x20ba06ac0310069 0x32b4051c1590146 0x228448c80a501aa)) (q (w 0x29611c80310052 0x3ae41881590e8d 0x3c601880291142 0x3f618180f30379) (w 0x3f40bf82690235 0xc0c11c825502b2 0x42e294896e81fb 0x35421880fd0c09))) (q (q (w 0xa445080a501e2 0x18f408540a58062 0x1e8c0ac872a81ab 0x35405183a481e3) (w 0x3ac078872706ee 0xa4450823908aa 0x252051c0311232 0xb3c08940959142)) (q (w 0x228411c8095063a 0x28c01889190052 0x28e012872e812b 0x28c0ac80250fa9) (w 0x29401880291142 0x150c08d4095812a 0xddc06a883705c6 0x3cc18183d7020e)))) (q (q (q (w 0x20f401487a500be 0xa44508239012a 0x95408140958062 0xc401488a100be) (w 0x1912051c09502d6 0x9408140a5846a 0x254051805f06fe 0x5c01880291142)) (q (w 0x2562fa81468063 0x13d437484330229 0x17d437d80950dd6 0x8e437b86f50e0a) (w 0xa5c38240a38062 0x3c01886ed0dea 0x24427d80a308aa 0xc437186ed0df2))) (q (q (w 0x25437b4091802e 0x9437587050dea 0x5c05c80310122 0xadc4a583248063) (w 0x542048c6651586 0x1e5c38680958996 0x45c2fe8b590f4a 0x20c404a87248147)) (q (w 0x45c2fa88f10f96 0xafc125827481ab 0x9346138a03045e 0x7941df892b01aa) (w 0xc4038863d0146 0x1f2a06ac4fb00be 0x17ac2ec40eb82a6 0x3c62ca82b50196))))) (q (q (q (q (w 0x1efc3e285f909d5 0x1c4c03740f3822e 0x17c04a8b0c81fb 0x1d441b409581fa) (w 0x8bc079809500eb 0x45c07880ed049a 0x179c2558b2e812b 0x28c02f40f1957e)) (q (w 0x2cc06a80950147 0x25b41198152812b 0x10d400781910c0a 0x13ec08b80b3012a) (w 0x23dc58187be812b 0x18ba059c0f5001e 0x173c22940d58882 0x309c5018181048a))) (q (q (w 0x131406a897d1456 0x24ac4788bc502a2 0x1c41df863d03ca 0x2cc08b80830062) (w 0x8bc21681388107 0x9340a08c271636 0xefc49580830042 0xc4038863d03ca)) (q (w 0x22a40ad80648043 0x1efc3e287c10f96 0x22740a3803100e2 0x66c0ad882e80cb) (w 0x209c412882b1062 0x13ec010811700ca 0x8bc3db806e80cb 0x542037c29b049a)))) (q (q (q (w 0x2ce08b80838bca 0x13ec010806500de 0x84007811700ea 0x84007826d09f6) (w 0x22a40a6402189f6 0x1e5c3e087cb0132 0x22840a381170f7e 0x8241494065822e)) (q (w 0x2e0c11781db0af2 0x22840a3406f8a52 0x196010806480eb 0x4a41ca845704f5) (w 0x66c23e8b551792 0x20943d188b51062 0x45c4508065104e 0x19601080950276))) (q (q (w 0x2561308287022d 0x61c045805712d5 0x153c2a8853f006e 0x2ecc25182790c32) (w 0x18f40df8abf0bce 0xde018807109f6 0x323c108820f0875 0x1e9202bc0311506)) (q (w 0x20c150409981a6 0x25413081170132 0xc2010c02100ca 0x8f2032c24d01e2) (w 0x20e05785270352 0x7fc08b81f30665 0x15c11740958042 0x840eb8027006e)))))))) (q (q (q (q (q (q (w 0x7ba01bc095049a 0x1b40ea80490106 0x3341178273010e 0x254126803700ca) (w 0x9c5ab81d70116 0x1c431e802102ba 0xf7a010c4fb0062 0x2c0a01bc021195a)) (q (w 0x1304501404991ca 0xc403880490046 0x84656873b0e5e 0x8465681e3006e) (w 0x24fc2f5815e8043 0xa6408b403798ea 0x1bc19f80a50032 0xc403884fb006e))) (q (q (w 0x119411740378042 0x5ea024c19d0312 0xc4038815d18d6 0x9d413380ac80af) (w 0x2a2c23382b9123a 0x2cc42c8859301c2 0x2f6c0c98349141a 0x24fc1a585eb10fa)) (q (w 0x64038863d18ea 0x2e2427d803113da 0xde01080370032 0x4f4213846b0da5) (w 0x1c403a819b105e 0x3ac02b81170062 0x228412980210032 0x1240108019022e)))) (q (q (q (w 0x840188071006e 0x1d1c0d18706806f 0xdc39d873913da 0x8402b81170062) (w 0x1264f68030806f 0x98402b80190145 0xa9401080370092 0x8400c803704c2)) (q (w 0x90c02080348043 0xc40388021181a 0x3040cf8954806f 0x89c07f8cbb08a6) (w 0xb7c585809704e2 0x90c31e8225043e 0x1c401084fb181a 0x22c0d540418062))) (q (q (w 0x12601880710c7a 0x1c40108c0d0069 0x122c01640578062 0x12402b88c3199e) (w 0x3034121802903b6 0xdc01880710042 0xb601b8041004e 0x15842028bf10af5)) (q (w 0x2fe41c5808f03ce 0x18f40dd807b06d6 0x2fe201bc2430a7a 0x1ec117821f05be) (w 0x76201bc0370a7a 0x2fe431e838b0402 0xdc0ed892b0083 0x1c431e84fb005a))))) (q (q (q (q (w 0x82016c0210062 0x2f41374047808e 0x15e12686650bc6 0x4a016c02d008e) (w 0x33c06581370446 0x149c5dc8a2d0bb2 0x6ec0df8875056e 0x19610f8890808f)) (q (w 0x1a4464683a1026d 0x8bc10f80650026 0x742036c0470c7a 0x1b4293822d012e) (w 0x1d604d81b280df 0x12b41e6810d1835 0x3140918ae508d2 0x67c21780cb0baa))) (q (q (w 0x6cc04783f3007a 0x1c4010806709f6 0x3402f403d8062 0x1bc033809b007a) (w 0x11c0368b230026 0x84018807109f6 0x13ea006c02d113a 0x84018807100da)) (q (w 0x36016800d049a 0xf643a82b708c1 0x8410f80c30645 0x462023c03100e2) (w 0x323c3178149028a 0x6d413a802b0062 0x89c02380670136 0x94411483a10646)))) (q (q (q (w 0x18f427d80650d22 0x3401e822f043e 0xc40388021005a 0xe8453282748057) (w 0xc8c2e7835f09f6 0xb401e822f043e 0xac010803100e2 0x11c033804c808f)) (q (w 0x8bc0328b010056 0x1c4010802d007a 0x4d4028402b8062 0xd7c29381d1011e) (w 0x55c54e811e808f 0x61429280e5084e 0x114c2ef8029113a 0x1d40ec83f304ee))) (q (q (w 0x19c126803d0192 0xac5918013008e 0x84016800d09f6 0x34099803100e2) (w 0x3601880710042 0xadc29480bb00bd 0x30343d285fd10ea 0x205c01880710042)) (q (w 0x15c477402b801a 0x1f5c31e821f02e6 0x1c40108c0d0fe2 0x1b52016c00d0062) (w 0x12441d81010522 0x89412681db11de 0x1f5c02a802b005a 0x8427d8c0d0fe2)))))) (q (q (q (q (w 0xae006803100e2 0x8427d8091006d 0xb6015803100e2 0x311c4d8821f05bd) (w 0xc4038802d044e 0xac27d800d0042 0xc4038802b0082 0x13ec00687f10042)) (q (w 0xb603382188057 0x84018807100de 0xac41b85f909f6 0xa8a01bc00d102e) (w 0xc8c3d281c5054e 0x26c410f80650aae 0x1cec27d8227188e 0xf440b88370bf2))) (q (q (w 0xf601880710042 0x2c8c00980470059 0x20dc2fc8037007a 0xc403884fb0056) (w 0x9400688170042 0x34c08b400d8042 0xd5c001869a8027 0x3600b800c8007)) (q (w 0x3450e40178f22 0x63c2c680888043 0x302c02f402b801a 0x345c6402d85e2) (w 0x231c01bc01f0063 0x1ee43e587bf082a 0x105407780d8807b 0x2b6c12c86788083)))) (q (q (w 0x181c196832b0082 0x14f4096813d0992 0x204c41e841505b2 0x10642587751002) (w 0x104023c5f5022d 0x163201ec8a3007a 0xf45e24041801a 0x17c0208920807b)) (q (w 0x6dc01ec02d007a 0x1c040e787208093 0x5bc187832f081e 0xa1459b859910ae) (w 0x14f4024801f034a 0xb6401e8069005a 0x4991ee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,128654806835287),(1,3911155618682440335366),(4,98967590600839),(6,223),(7,13893034107),(9,12483248183),(11,1925295),(12,1581239),(13,16949685328359529442341665865445228578),(14,15436013598),(15,1425454),(16,1925327),(17,15772475422),(18,1581243),(19,12886179873),(20,1491030),(21,1040455222001115281),(22,16644522096),(23,123708078497937),(24,1892527),(25,1116976276444995614),(26,16644489338),(27,1892398),(28,819685922198405151),(30,614088083216700549988866064415),(31,16644907145),(32,1925351),(33,1745053),(34,129208120033446),(35,12483240055),(36,337598493622586192561102959126404678287391),(37,90068884532268669761585190),(39,7600923335263932358715),(41,292184982321312132606376402966),(44,36574175471427284665638967),(45,974903),(46,127005874454574),(47,999542),(48,15704481843),(49,12214255649),(52,15772475617),(53,704545),(57,1058472919515578537),(60,1058472920589369538),(66,1035930177064353847),(67,435807790716356108556700885127),(68,8634089643075595116689),(70,15436529786),(73,269902968788146322503121567778),(78,107213860454534),(79,1117021363334725696),(80,9150634518031109398676),(82,15704481856),(83,1035908187906162807),(84,70427492918818678030581896),(85,8191178623677325320289),(88,15704998006),(89,75262494896705281672347679),(90,304560755936689072120994717718),(91,544971293066715168),(92,16711942296),(93,15704932475),(95,100065692786822),(99,9150621010532305518689),(104,950361788171845811),(105,8187994167),(107,74962071713673139607625792),(108,62129386946608),(109,105563317993505),(110,136347629576222),(111,7527172408662136397973),(113,7195018398955125915771),(114,9150449851753615007760),(115,1008919578443186230),(116,67078128787487),(118,16644882554),(128,35737886392352),(129,123158188458017),(130,1116998270905679905),(132,614087780985182537662673051681),(136,36875816558453642829758478),(139,1523798),(141,545000433077911608),(142,545000433883349048),(146,2434168959531839468935591106019362),(148,544988887400505376),(149,8302034753245873905809),(151,123709890822338),(163,7919591483),(165,15705055338),(167,59847953079089831810809991),(168,29319845736439718850330655),(172,4353868500592926908441),(176,100063477456950),(177,508963937799495697),(178,102266796163126),(179,107215269855265),(186,105563586494497),(187,864770300272304158),(188,105563586428961),(190,123158188490785),(193,292766964282294289),(197,116561924391106),(198,304567404733485990960005644319),(200,837769594503962681),(202,4021854109070092787757),(203,123709554950301),(204,5030513005690957151201815511621663),(210,264949999373134790097285537823),(214,1013416579524960409),(215,837755299107913761),(216,8302012226451644268663),(219,15503990959),(220,4665508860987962704314399751266326),(222,8522949771332191445014),(224,109413957820551),(225,1117019163908325434),(227,999479),(228,37178048031371698632917006),(229,119303521828896),(233,1035951072483262497),(234,1058442131310518414),(235,123158390112289),(238,12483215390),(244,12483223655),(245,12483248231),(246,4169256927072885145629),(248,69520319015320784275980335),(250,1116998268892143680),(251,837753100084658209),(253,126452024926238),(254,15704973435),(255,1008911882130513953),(258,792727004046802990),(261,1121520016837673154),(263,1121515617918664857),(265,98968060395688),(266,1013423728632537241),(267,1013426478418247825),(269,16711696541),(270,75263934305757314929655965),(272,8302034738949739716753),(277,8781460923237484789902),(282,15705055355),(283,1053944578930204810),(285,4353724365611158724633),(288,8670987644721400709314),(291,98967590600871),(295,75263934305749616066535569),(304,16711630971),(305,127006680768635),(306,1058472919314014343),(308,66527500755034),(309,8633913991687494156302),(310,15436038234),(319,614080526249628192074428178464),(320,16711630966),(324,102816619511965),(325,123158188130337),(326,123709823721632),(330,37178269419326029202448409),(334,35969712561610621612056590),(335,52592442599325622658883615),(349,1035941176878358592),(354,35667111960142563678347289),(358,15436013680),(376,12483256432),(379,164716273852864984474176525813564045574178),(409,1117015865776078881),(410,614076294640013903875803447326),(411,1116998272918880313),(434,134156191015117),(440,544997684231733304),(445,126454307151900),(449,74961887327292795073855544),(467,1071983720075436198),(477,74961702850853658038632600),(480,1035930181091385402),(481,102264782938136),(488,6899906536317224304774),(508,4464621008333423632416),(515,136354475475033),(520,1117019164311502912),(521,616562149832799962598647005329),(525,113262180917326),(530,8744265651027836411951),(536,105565599522880),(537,1116998272919207993),(538,12483256440),(548,102816619405459),(554,12215058455),(558,16711958738),(573,531473140380483606),(574,531473140380385302),(575,531472590289027094),(577,74962034446311996887785504),(585,105562780344367),(589,8188248129),(595,1013431975439179921),(606,927847082864812096),(609,837722862441324602),(616,1116976274834137118),(625,810745251450986526),(628,508960090113040416),(630,123709890822174),(634,1532087),(648,15503966254),(659,15705358563),(662,126456320450662),(674,292764765259038750),(698,129208187412646),(710,15772475614),(716,508942496047685664),(737,67078330261591),(767,8671005664617535496397),(770,102266796204086),(771,69822624243666292723646496),(773,35738154827808),(809,15705071739),(817,391843957598109727),(818,2040024),(821,11031603344631304355874),(829,9150512907648506642489),(854,80273610948720),(883,544997684567400496),(953,1843413),(955,16376414420),(957,71939646596776408078729384),(968,15772401839),(970,128655075270710),(1078,1008919579114192929),(1079,136354475147353),(1082,15168135349),(1098,544971292731113504),(1100,12483256427),(1105,16644489335),(1106,136354878374007),(1108,1117015865373171770),(1112,873801144060690566),(1113,508942495175229478),(1114,100061598179351),(1123,36574175444396339576037408),(1142,1117015865104736310),(1144,136354475204704),(1147,136351925067834),(1148,16643973150),(1150,117112015798416),(1151,16711950489),(1156,16711958706),(1157,129758144553130),(1168,15704998011),(1178,136904970043597),(1182,8634098644228005576842),(1187,136349106495504),(1190,1035927975893524519),(1199,7600409874877156548640),(1203,4464643520832861315094),(1204,4353724365610353369110),(1226,1053965470992777249),(1230,1999043),(1242,977334450822586399),(1246,1013431976446238880),(1253,12885901430),(1260,124258908332215),(1266,67078129066049),(1270,12953297049),(1274,15168348338),(1278,8486322008206566809616),(1283,15503966415),(1287,102264246067216),(1306,436899747295928352),(1319,2040034),(1333,2040044),(1336,12550856843),(1345,2040028),(1346,1013431975707648145),(1348,123158187950113),(1355,15772426447),(1363,15168086194),(1388,113256207884318),(1394,136354476007629),(1404,14564352146),(1408,15436529783),(1415,113256207958097),(1416,15772401710),(1418,4464643520832861364249),(1423,71939609680754869359984774),(1428,8265069139326038040614),(1429,16711950541),(1433,837748699420827695),(1435,508942495779250208),(1436,8781690634858308878479),(1439,8486511180284925698087),(1445,113259361722383),(1450,396364601467789343),(1451,123158188392481),(1454,4464503914743111925791),(1455,927847080649941007),(1461,864790096045736000),(1462,7084031653450363699214),(1463,136905574064281),(1472,1071985919098577069),(1478,15503966383),(1489,788210208870621214),(1493,4464621031976145002543),(1494,15704481822),(1497,16712032487),(1503,927841585306673206),(1505,508963939007725616),(1506,16643973210),(1507,927841582420713487),(1509,12282093703),(1519,16376406173),(1523,16712024245),(1548,16711819465),(1553,79168125919262),(1557,873801144329281670),(1561,8486430115490425069607),(1564,2040040),(1566,1008911882129981473),(1571,1008905284121591904),(1576,9150620988537844391975),(1582,136354877857822),(1583,1035927977369919527),(1584,355810761995763743),(1598,289712125036910250448807927842),(1602,6678442016945168629896),(1603,128653062004760),(1610,896281202939060246),(1612,15168061586),(1614,1035927976698904626),(1622,12483256350),(1626,128655343706142),(1630,8781474434036165386382),(1634,927843781712404495),(1636,3947895998188370518033),(1639,136355146326136),(1651,128656685883470),(1652,4169401058206027358240),(1653,8781708649256550097035),(1664,436884901741330463)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576111 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2e343678cc9003d 0x343f3804f0056 0x1f9c3dc880f0c0e 0xf4034802d0092) (w 0xf4034892100be 0x20b40db829e8057 0xb401588050f7a 0x248401a803d00d2)) (q (w 0x242a015c03d00d2 0x6c092820d0b4a 0x181c59b832d0656 0x6e14282d90a7a) (w 0xac016c00d140d 0x10c4023805e8057 0x2c2015c02b0fc6 0x30f447b803d80d2))) (q (q (w 0x88408240478056 0x17d447889471002 0x5b40b8802700d6 0x11c312805f001a) (w 0x2f1401e40478056 0xf601580471512 0x15d41d380df0141 0x7d2023c0790a52)) (q (w 0xac035803d0862 0xf600b801e8057 0x1efa024c00d0c7d 0x24a026c7cb0252) (w 0xd0437380d90492 0x13e2b38307061a 0x70a028c18f0111 0xa341dd40558056)))) (q (q (q (w 0x136c017818f042e 0x6345884057801a 0x19e042879680cb 0xa14080804f0c15) (w 0x1f243c8801f00db 0x1f143e587510f82 0x15400688991242 0xac07640558056)) (q (w 0x248403282f080df 0x196006800f0836 0x11641958c7d05e1 0x9a408d80b7023a) (w 0x1d8421a86370202 0x18140c88625104e 0x1bc015852d00ca 0x156015841100aa))) (q (q (w 0x19602a81ff00dd 0x1b24038c02f0dd5 0x18943f740758f6e 0x283c1e1822100ea) (w 0x9c032806f001a 0x15602a816902da 0xae02a802b0821 0x40202ac5ed0315)) (q (w 0x130c3dc4065851e 0x1d658780b300df 0x20ec0d2801b1071 0x1d944198807104a) (w 0x6e16c853d0f7e 0x6c03a89b50cc9 0x26743008031003e 0x984009401b8bc6))))) (q (q (q (q (w 0x1e9203acbbf0063 0x1992009c2610026 0x6c00980750396 0x6e17c80648027) (w 0x17a009c0130055 0x1f246628285053a 0x9843e2806f007a 0x33a416640658056)) (q (w 0x1be332848100be 0x19940ac820f0de5 0x20343f385f9126a 0x45c0a884c500de) (w 0x4c015826100ca 0x1be2938a4e80cb 0x196015801300ca 0x1d60ea8cbd0455))) (q (q (w 0xac130806504d9 0x9840f540658026 0x4c41b802b00f7 0x16e403a401380ca) (w 0x1eb40d2851080cb 0xc400c88a280eb 0x17c2c682348063 0x1d2018c00d0062)) (q (w 0x1e8c3cf853d1766 0x228c00680190f2e 0x1e5c0a380310032 0xc600c80310f46) (w 0x1d612f831905c9 0xc2041c1e1048d 0x1e2018c00d140e 0x188c0a5407995ca)))) (q (q (q (w 0x2c0400c8160810b 0x2140e380310032 0x2260068791010b 0x232001c1a70005) (w 0x45a045c0310032 0xaac001408d81ee 0xb942a3807f00fa 0x10d44a6856700ea)) (q (w 0x64046852d05e2 0x22400f80850afa 0x22c31286370062 0xe00c808b0c0a) (w 0x106c4a6808100e9 0x1d631286370c0a 0x19e00c803100cd 0x1f600c808d0f2d))) (q (q (w 0x12dc026407f8006 0x1ef408b88a908f6 0x22c1e0807f04c2 0x13601880030032) (w 0x1340d789ed03ed 0x1baa001c0030f7e 0x7c0e6821512ce 0xf043db80030f22)) (q (w 0x9843e580190f2e 0xc4033807d0f8a 0x1c4599404d801a 0x7c0e68c61162a) (w 0x1f2c02687b9002e 0xf043cb806704c2 0xc400c87b70f8a 0x2a5c00140178006)))))) (q (q (q (q (q (w 0x13600c88b48007 0x643c88075003d 0x34312804d0062 0x2c400b808b0006) (w 0xe01880191602 0x117200bc05b03ba 0x26f2018c90901a2 0x34542404d801a)) (q (w 0x1c600685fe80cf 0x87203ac00d0255 0x34063407d801a 0x21600684a680ff) (w 0x93a044c00d0825 0x34055408b801a 0x308c5a5826a801b 0x95c3bd408d803e))) (q (q (w 0x24612b8b1e811f 0x7a049cba3003d 0x138c00f4087810e 0x36006801e812b) (w 0x7a04bc0e3003d 0x95c046401f80ca 0x2c008809c80cb 0x15bc02a861a811b)) (q (w 0x6400b872a80ab 0x34c3f540038006 0xc01581fa802f 0x66001802b195a) (w 0x2660ae8197004d 0x1c603883e31269 0x199410784df1269 0x16c14080188137)))) (q (q (q (w 0x36c03381748033 0x16e04c84a90416 0x16c04c84a902cd 0x19e0c7808a80b7) (w 0x24200cc0410031 0x23a04cc47d06ee 0x16d401f85750406 0x15430f403f8a52)) (q (w 0x2342d04055841e 0x492046c35f06b6 0x2f9c018408f8b4a 0x27600c82d90063) (w 0x372050c42514d5 0x2482051c0030056 0x30e2051c0a30032 0x27429380490a9a))) (q (q (w 0x1cd200cc0190146 0x1cbc39d87450142 0x229430289ca8093 0x279204ec0030032) (w 0xac3a2872f18ba 0xb404e800f0006 0x3c2938030801f 0x1f12018c021005a)) (q (w 0x2be4332409d83d2 0x3c22e8909057e 0xb401880210a4e 0x1dcc2938776801f) (w 0x4c39540218bc6 0x3c00c80030f32 0x98408881168063 0x1f5c25e8b5f0056))))) (q (q (q (q (w 0xf4001872f0fa2 0x159c5e140a1801e 0x3c39a84150e8e 0xa1402487410e8a) (w 0x4c3a2873b0046 0x3c001803d0142 0x3c5b687d08143 0x1f72051cb5f0006)) (q (w 0x4c001805d00f6 0xc400780030056 0x17c01b801c8063 0x760508031196a) (w 0x1f5c3ef84bd0145 0x3c05080030026 0x1243a34013803a 0x1d1439d8415118e))) (q (q (w 0x74009872f0e6a 0x13a2009c00f0006 0xdc200ec79f11da 0xc63a384d10066) (w 0x1ccc04284ed00e9 0xac62e81dc8067 0x8202ec07b0006 0x1743a0802b007a)) (q (w 0x3172010c0130006 0x1b0202ec0030056 0x2cdc0b184d10066 0x1cbc39a87450ace) (w 0xc01587470e82 0xa040108013001e 0xc0f487dc80f7 0x27403d408580f6)))) (q (q (q (w 0xb340f6837a813b 0x274010801300ce 0x19e03d805d010a 0x7c402e85e317bd) (w 0x84009800300ce 0x17a02ec07b0c6e 0x1ccc3f380a7031a 0x543e787b70ffa)) (q (w 0xc02e800b0022 0x592010c021001e 0x104010405d8032 0x23e402e805f03fa) (w 0x1994010c0030056 0x12940978a8280bb 0x4e009802100ba 0xd7c1ae845d0041))) (q (q (w 0x8dc10240138026 0x2540068087003e 0x321400380050126 0x6403180fb0076) (w 0x2b6403f810902ba 0x1cec081817d16ae 0x1cbc009801900c6 0xc0158747001e)) (q (w 0x1ac0198030800b 0xc01587410e5e 0x1cd40bb80050026 0x1d1c3a08567001e) (w 0x170a002c0030056 0xc0158747196a 0x1cec011801300d6 0x1e00280030056))))))) (q (q (q (q (q (q (w 0x14001802b0045 0x4c0288174801b 0x1c006802f0006 0x340328036800f) (w 0xac0078005000e 0xc01587450006 0x1d42368088800b 0x22c0ba84a916de)) (q (w 0x3064026818a800f 0x36c03e84a911fa 0x3c0018b5702f2 0x36009800502ba) (w 0xc002821b02f9 0xc00680070026 0x16009800502ba 0x75c399805b0055))) (q (q (w 0xe00280130006 0x9400140058626 0x361188002800f 0xa007c8b10005) (w 0x27640014013857a 0x16002804a8033 0xa00fc8750005 0x30ac001402194e2)) (q (w 0xae6758002804b 0xa018c4f50005 0xf4400140339702 0x12e0e080028077) (w 0xa026c2630005 0x112400140518512 0x1cac44a872e8007 0xa9c17e803880b7)))) (q (q (q (w 0x2ec0528795175a 0x17602f8039999e 0x1d1a032c03d00dd 0xf402e405b80b6) (w 0x3b202ec065114a 0x19601e805d03fa 0x19401e85271211 0xde01b805d0026)) (q (w 0x1611f866b0009 0x166201ec05308fd 0xa1400d88b3000a 0xcd4397400585e6) (w 0x16dc1e4802a8037 0x30cc4b486f28057 0x1761be803c80a7 0x32743d282950dd1))) (q (q (w 0xd94105406585c2 0x19e2f186650172 0xdc2da85290131 0x198a03ac8a30052) (w 0x2cdc3a287af18be 0x1ee08184330706 0x240f08c950089 0x14a403a801f0066)) (q (w 0x228c203807b0b6a 0x19c01b802908aa 0x1e6416287dc8013 0x2d72022c6ed0e5e) (w 0x2cdc42c87af18be 0x229421980450a8a 0x36c0218056808b 0xa40228043804e))))) (q (q (q (q (w 0x19c01b800900d2 0x15e59b80368013 0x242a004c0310011 0x83411f82cb011e) (w 0x318412d860b0342 0xdc142853d0102 0x1bcc17d879e80cf 0x1f8c0de805e80eb)) (q (w 0x6f43d7407b8f32 0x3a4080828510b2 0x1ec13f807d806e 0x1bfa03dc023006e) (w 0x17601b82fb00ba 0x1e9437482950f55 0x1d1202ec0e900ba 0x12f45b6405780ae))) (q (q (w 0x1f445af80090fbe 0x1f203fc7d7006e 0x257a03ec0b90866 0xdc22a807d00ea) (w 0x44203ac07f0206 0x2f1c3cf87a5177e 0x1d431b80290bfa 0x19203ac103006e)) (q (w 0x3a402e8001054e 0x658084550052 0x2c0400080530f3d 0x2401b807508aa) (w 0xbec2a2400180fe 0x1fc00086e30e56 0x3a2000c0370206 0x17a029c23b00c2)))) (q (q (q (w 0x321a02ec009014a 0x3a43ca80e900a6 0x14c673849a80a7 0x6c2029c00900ba) (w 0x14c45186651656 0x22c02140538002 0x10e0ae802701b6 0x1cac37182fb00ad)) (q (w 0x4029872f0086 0x20c04840018062 0xcc1208385074e 0xdc2948aa713ea) (w 0x992029c5b70062 0xcc00782130716 0x14a4029801f0056 0xb4000400f8b6e))) (q (q (w 0x4004806e8003 0xa401b8001008a 0x10c08140018062 0x2ca2000c0070002) (w 0xf2004c7d7167e 0xdc3e887dd0576 0x28d4004402b81ee 0x2c0401480370056)) (q (w 0x24d402484c501ce 0x1994240820f00e2 0x260208001006e 0x1f4407484150391) (w 0x3c011803716be 0xae3eb87e10faa 0x1ec33d82fd00cd 0xa4007802301ee)))))) (q (q (q (q (q (w 0xb400e87a4805b 0x76004800f0056 0x1ebc19b80f700f5 0x240078029003a) (w 0x7600488a30046 0x122c5aa84b70251 0x1f8c3ea805f0052 0x7445287990fae)) (q (w 0x14680402b8012 0x212c3ba8c51107a 0x15f41fc8037050a 0xdc0158009003a) (w 0xdc2be806c800b 0x1eac3d887a70e9a 0x2400e802b000a 0x1601b80090036))) (q (q (w 0x20bc41d81990051 0x24002874510de 0x23fc00040058062 0x97200dc0050013) (w 0xbc36580770926 0x1f740e68001006e 0x1403480370f32 0xae02787ae803b)) (q (w 0x40412e82fd18a1 0x27f407282e2805b 0xa0c016403d914a 0xa407b803d00ee) (w 0x1a40008037005e 0xa6002801b003a 0xa0c0c1802b0201 0x15f4000802f0d8e)))) (q (q (q (w 0x1eac3d887a70e9a 0x1a400e8029006e 0x16a00dc0050036 0xbc36082830012) (w 0x6c39780050002 0x2002c031006e 0x1cc06b401b8136 0x2a2406980b506ee)) (q (w 0xcc00f886d16d6 0xdc29485b5001e 0x1ac07b80270036 0xbdc08d401d800a) (w 0xa62fe8037039a 0xa413e81950dcd 0x74c01b848b0ace 0x1d543ec87d7003a))) (q (q (w 0x6c199806b0afa 0x7600280270516 0x15d459c80a9008d 0xa62da85290002) (w 0x78409080bf0245 0xcc00f8c470052 0x16d40078079007e 0x57400080370a52)) (q (w 0x14013801b16ae 0x740b882fd0372 0x1ac03185fd01ee 0x14013801b0666) (w 0x1643a0400f806e 0x3c39780230e76 0x9c00d83330516 0x3e002806b00c6))))) (q (q (q (q (w 0x407c80fb0075 0x14400682eb0037 0x5740d6400d8026 0x9c006800f0002) (w 0xfa402a4005800a 0x1bc0008a8314d6 0x1404f800d800a 0x120c451849a801f)) (q (w 0x1401b800d001e 0x3c3ca8034801f 0x360188005001a 0x144ca86211511) (w 0x18c2fe89cb001a 0x53a007c00d00d6 0x24f400d8bcb0096 0xc01080251932))) (q (q (w 0x4c5ab80050002 0x34013800f00a2 0x2400280388003 0x400480350002) (w 0xd7c000c0070062 0x1600580008007 0x2004c35d0001 0x54000400b8022)) (q (w 0x5c0268000801b 0x643ce400f8002 0xc000800f0023 0x17ec008400f8012) (w 0x4600080030012 0x20045d580070f9d 0x194c04685a508ba 0x400787f50d5a)))) (q (q (w 0x3400580090006 0x1fd4008805f000a 0x17a001c001001e 0x1fd40088003012e) (w 0x340008005001e 0x16 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h55 h79 h92 h94 h95 h107 h109 h120 h121 h123 h125 h126 h128 h143
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u57 := (R u121 Z2912 121)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2576111 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4100,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z997 82),Z2002,Z3071⟩,⟨Z320,Z1188,Z2223,Z3641⟩,⟨Z565,Z1403,(R Z2456 u176 176),Z3935⟩,⟨Z795,Z1769,Z2719,Z4021⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4120 u107 107) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1052,Z2028,(R u63 Z3138 63)⟩,⟨Z380,(R Z1230 u120 120),Z2262,Z3800⟩,⟨(R Z616 u92 92),Z1490,(R Z2487 u128 128),Z3956⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1814 34),(R Z2751 u125 125),(R Z4039 u107 107)⟩⟩,⟨⟨⟨Z184,Z4142,Z184,Z184⟩,(R u18 Z1083 18),(R Z2062 u120 120),(R u63 Z3269 63)⟩,⟨(R u65 Z437 65),(R u121 Z1280 121),(R Z2300 u173 173),(R Z3897 u79 79)⟩,⟨(R Z693 u142 142),Z1617,Z2603,(R Z3975 u79 79)⟩,⟨(R u82 Z914 82),Z1872,(R Z2855 u120 120),Z4057⟩⟩,⟨⟨(R u65 Z238 65),Z1156,(R u98 Z2148 98),Z3493⟩,⟨Z501,(R (R Z1364 u31 31) u155 155),(R Z2377 u109 109),Z3918⟩,⟨Z779,(R u34 (R Z1729 u2 2) 34),(R Z2645 u123 123),(R Z3997 u109 109)⟩,⟨Z953,(R u98 Z1938 98),(R (R Z2990 u57 57) u62 62),(R Z4075 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4106,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1009 82),Z2008,Z3089⟩,⟨Z333,Z1196,Z2228,Z3651⟩,⟨(R Z588 u140 140),Z1410,Z2462,Z3942⟩,⟨Z815,Z1782,(R (R Z2726 u55 55) u181 181),Z4025⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4126 u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1059,Z2032,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z400,Z1236,Z2268,Z3848⟩,⟨Z620,(R (R Z1499 u95 95) u125 125),(R u121 Z2525 121),(R Z3963 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1829 98),(R Z2779 u62 62),Z4043⟩⟩,⟨⟨⟨Z194,(R Z4146 u120 120),Z194,Z194⟩,(R u18 Z1094 18),Z2068,(R u63 Z3273 63)⟩,⟨(R u65 Z446 65),(R u18 Z1297 18),Z2331,Z3902⟩,⟨Z704,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R Z2619 u55 55) u179 179),Z3981⟩,⟨Z924,Z1894,(R (R Z2882 u55 55) u184 184),(R Z4061 u120 120)⟩⟩,⟨⟨Z262,Z1162,(R u98 Z2157 98),Z3500⟩,⟨Z512,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u63 Z2390 63),Z3923⟩,⟨Z783,(R u98 Z1735 98),Z2653,Z4005⟩,⟨Z963,(R u98 Z1948 98),(R u126 (R u121 Z2997 121) 126),(R Z4081 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4110 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1027,Z2015,(R Z3094 u188 188)⟩,⟨(R Z348 u79 79),Z1202,Z2233,Z3697⟩,⟨Z595,Z1414,Z2468,Z3946⟩,⟨Z819,(R Z1798 u107 107),Z2732,Z4029⟩⟩,⟨⟨⟨Z139,(R Z4131 u109 109),Z139,Z139⟩,Z1069,Z2041,(R (R u126 (R Z3229 u94 94) 126) u128 128)⟩,⟨Z404,Z1262,(R Z2272 u107 107),Z3856⟩,⟨Z634,Z1506,(R u34 (R u18 Z2560 18) 34),(R Z3967 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),(R u126 Z2799 126),Z4048⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4154 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1115 82),(R (R Z2112 u107 107) u109 109),Z3318⟩,⟨(R u65 Z452 65),(R u82 Z1322 82),(R Z2354 u62 62),(R Z3907 u107 107)⟩,⟨(R Z718 u94 94),(R u34 (R u1 Z1663 1) 34),Z2624,Z3985⟩,⟨Z937,(R u34 Z1906 34),(R u121 Z2948 121),Z4067⟩⟩,⟨⟨(R Z296 u66 66),(R Z1179 u95 95),(R u98 Z2163 98),Z3559⟩,⟨Z519,(R (R Z1393 u95 95) u123 123),(R u63 Z2398 63),Z3927⟩,⟨Z787,(R u98 Z1740 98),Z2682,(R Z4009 u120 120)⟩,⟨Z970,(R (R Z1979 u55 55) u167 167),(R u126 Z3010 126),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4116 u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1039,Z2021,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z372,Z1214,Z2240,Z3773⟩,⟨(R Z612 u92 92),Z1465,(R Z2482 u128 128),(R Z3951 u109 109)⟩,⟨Z823,(R u34 Z1810 34),Z2745,Z4035⟩⟩,⟨⟨⟨Z159,Z4136,Z159,Z159⟩,Z1075,Z2052,(R u63 Z3239 63)⟩,⟨(R u1 Z421 1),(R u121 Z1271 121),Z2284,Z3890⟩,⟨(R (R Z670 u79 79) u109 109),(R Z1522 u62 62),(R u98 (R u82 Z2586 82) 98),(R (R Z3971 u79 79) u109 109)⟩,⟨(R u82 Z906 82),Z1854,(R u127 Z2847 127),Z4053⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4163 u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u34 Z2131 34),Z3328⟩,⟨Z486,Z1341,Z2370,Z3912⟩,⟨(R Z722 u94 94),(R u98 (R u65 Z1689 65) 98),(R Z2641 u123 123),Z3992⟩,⟨Z949,(R u34 Z1923 34),(R (R (R u121 Z2961 121) u123 123) u125 125),Z4071⟩⟩,⟨⟨Z309,Z1184,(R Z2191 u171 171),Z3633⟩,⟨Z541,Z1399,(R u127 Z2416 127),Z3931⟩,⟨Z791,Z1751,(R Z2696 u120 120),Z4017⟩,⟨(R u18 Z982 18),Z1989,(R u63 Z3035 63),Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4103 u107 107),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z999 82),Z2005,Z3080⟩,⟨Z329,Z1190,Z2224,Z3642⟩,⟨Z568,Z1404,(R Z2458 u176 176),(R Z3936 u120 120)⟩,⟨Z796,Z1770,(R (R Z2721 u55 55) u181 181),Z4022⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4122 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1053,Z2029,(R u63 Z3139 63)⟩,⟨Z392,(R Z1231 u120 120),Z2265,Z3813⟩,⟨(R Z617 u92 92),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2488,(R Z3957 u120 120)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),(R Z2752 u125 125),(R Z4040 u109 109)⟩⟩,⟨⟨⟨Z185,Z4143,Z185,Z185⟩,(R u18 Z1087 18),(R Z2063 u120 120),(R u63 Z3270 63)⟩,⟨(R u65 Z440 65),Z1282,(R Z2302 u173 173),Z3899⟩,⟨(R Z694 u142 142),(R (R Z1629 u31 31) u160 160),Z2604,(R Z3976 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1881,Z2878,Z4058⟩⟩,⟨⟨(R u65 Z239 65),Z1158,(R u98 Z2151 98),Z3495⟩,⟨(R Z507 u66 66),(R (R Z1366 u31 31) u155 155),Z2382,(R Z3919 u79 79)⟩,⟨Z780,(R u98 Z1730 98),(R Z2646 u123 123),(R Z3998 u109 109)⟩,⟨Z960,(R u98 Z1942 98),(R u126 (R u121 Z2992 121) 126),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4107,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1012 82),Z2009,Z3091⟩,⟨Z336,Z1197,Z2229,Z3690⟩,⟨(R Z590 u140 140),Z1411,Z2463,Z3943⟩,⟨Z816,Z1791,Z2727,Z4026⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4127 u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1063,Z2033,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨Z401,Z1247,Z2269,Z3849⟩,⟨Z621,Z1501,Z2537,(R Z3964 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1836 98),(R u126 Z2787 126),Z4044⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4149,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1103 82),Z2077,(R u63 Z3274 63)⟩,⟨(R u65 Z447 65),(R u18 Z1299 18),Z2333,Z3903⟩,⟨Z706,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R Z2620 u55 55) u179 179),Z3982⟩,⟨Z934,(R Z1900 u109 109),(R (R Z2883 u55 55) u184 184),Z4063⟩⟩,⟨⟨Z275,Z1168,(R u98 Z2158 98),Z3517⟩,⟨Z513,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u63 Z2392 63),Z3924⟩,⟨Z784,(R u98 Z1736 98),Z2670,Z4006⟩,⟨Z964,(R u98 Z1950 98),(R u126 (R u121 Z2998 121) 126),(R Z4082 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4112,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1033,Z2018,(R Z3096 u188 188)⟩,⟨(R Z352 u79 79),Z1210,Z2235,Z3745⟩,⟨Z598,Z1447,Z2470,Z3948⟩,⟨Z820,Z1799,Z2733,(R Z4030 u120 120)⟩⟩,⟨⟨⟨Z141,Z4133,Z141,Z141⟩,Z1070,Z2042,(R u63 Z3232 63)⟩,⟨Z405,Z1264,(R Z2273 u107 107),Z3857⟩,⟨Z650,Z1508,(R u34 (R u18 Z2561 18) 34),(R Z3968 u79 79)⟩,⟨(R u82 Z901 82),(R u98 Z1841 98),(R Z2802 u120 120),Z4050⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4156,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1121 82),Z2117,Z3324⟩,⟨Z460,(R u82 Z1323 82),(R u126 Z2367 126),(R Z3908 u109 109)⟩,⟨Z719,(R u34 (R u1 Z1666 1) 34),Z2627,Z3986⟩,⟨Z940,(R u34 Z1916 34),(R u121 Z2958 121),(R Z4068 u107 107)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1180 u95 95),Z2173,Z3602⟩,⟨Z522,Z1395,(R u63 Z2399 63),Z3928⟩,⟨Z788,(R u98 Z1742 98),Z2683,(R Z4010 u120 120)⟩,⟨(R u18 Z971 18),(R (R Z1982 u55 55) u167 167),(R u63 Z3023 63),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4117 u107 107),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1046,Z2025,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R Z374 u136 136),Z1216,Z2241,Z3774⟩,⟨Z613,(R (R Z1470 u31 31) u157 157),(R Z2484 u128 128),Z3952⟩,⟨(R Z824 u79 79),(R u34 Z1811 34),(R Z2747 u125 125),Z4036⟩⟩,⟨⟨⟨Z172,(R Z4137 u120 120),Z172,Z172⟩,Z1076,Z2055,(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u191 191)⟩,⟨(R u1 Z426 1),Z1273,Z2293,Z3891⟩,⟨Z671,(R Z1525 u62 62),(R u98 (R u82 Z2587 82) 98),(R Z3972 u79 79)⟩,⟨(R u82 Z907 82),Z1855,(R u127 Z2849 127),(R Z4054 u107 107)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u34 Z2134 34),Z3488⟩,⟨Z488,Z1343,(R u126 Z2371 126),Z3913⟩,⟨(R Z723 u94 94),(R u98 (R u65 Z1692 65) 98),(R Z2642 u123 123),Z3994⟩,⟨Z950,(R u98 Z1932 98),(R (R u121 Z2962 121) u123 123),Z4072⟩⟩,⟨⟨Z310,Z1185,(R Z2193 u171 171),Z3635⟩,⟨Z546,Z1400,(R (R (R Z2430 u79 79) u107 107) u109 109),Z3932⟩,⟨Z792,Z1754,(R Z2699 u120 120),Z4018⟩,⟨(R u18 Z983 18),Z1995,(R u63 Z3036 63),(R Z4095 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4104 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1000 82),Z2006,Z3081⟩,⟨Z330,Z1191,Z2226,Z3644⟩,⟨Z573,Z1406,(R Z2459 u176 176),Z3938⟩,⟨Z797,Z1778,(R (R Z2722 u55 55) u181 181),(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4124 u109 109),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1057,Z2030,(R u63 Z3140 63)⟩,⟨Z395,(R Z1234 u120 120),Z2266,Z3816⟩,⟨Z618,(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2512 u57 57),Z3959⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z2753,Z4041⟩⟩,⟨⟨⟨Z187,Z4144,Z187,Z187⟩,(R u18 Z1089 18),Z2064,(R u63 Z3271 63)⟩,⟨(R u65 Z441 65),Z1288,Z2329,Z3900⟩,⟨Z701,(R (R Z1630 u31 31) u160 160),(R (R Z2615 u55 55) u179 179),(R (R Z3977 u79 79) u120 120)⟩,⟨Z917,Z1882,(R (R Z2880 u55 55) u184 184),Z4059⟩⟩,⟨⟨Z249,Z1159,(R u98 Z2152 98),Z3496⟩,⟨(R Z509 u66 66),(R (R Z1367 u31 31) u155 155),(R u63 Z2385 63),Z3921⟩,⟨Z781,(R u98 Z1731 98),Z2647,Z3999⟩,⟨Z961,(R u98 Z1943 98),(R u121 Z2994 121),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4108,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1023,Z2010,(R Z3092 u188 188)⟩,⟨Z342,Z1199,Z2230,Z3691⟩,⟨(R Z591 u140 140),Z1412,Z2465,Z3944⟩,⟨Z817,(R Z1794 u107 107),Z2729,Z4027⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4128 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1064,Z2034,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨Z402,(R Z1259 u57 57),(R Z2270 u107 107),Z3850⟩,⟨Z622,Z1502,(R u34 (R u18 Z2551 18) 34),(R Z3965 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1837 98),(R u126 Z2788 126),Z4045⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4150,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1108 82),(R Z2089 u57 57),(R Z3290 u62 62)⟩,⟨(R u65 Z449 65),(R u18 Z1303 18),Z2338,Z3905⟩,⟨Z710,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2621,Z3983⟩,⟨Z935,(R Z1903 u109 109),(R (R Z2884 u55 55) u184 184),Z4065⟩⟩,⟨⟨Z287,(R Z1176 u95 95),(R u98 Z2160 98),Z3524⟩,⟨Z517,(R (R Z1391 u92 92) u123 123),(R u63 Z2394 63),Z3925⟩,⟨Z785,(R u98 Z1737 98),Z2671,Z4007⟩,⟨Z966,Z1958,(R u126 Z3003 126),(R Z4083 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4114 u107 107) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1037,Z2019,Z3111⟩,⟨Z353,Z1211,Z2236,Z3756⟩,⟨Z600,Z1454,Z2474,Z3949⟩,⟨Z821,(R u34 Z1800 34),Z2736,Z4032⟩⟩,⟨⟨⟨Z146,Z4134,Z146,Z146⟩,Z1072,Z2044,(R u63 Z3233 63)⟩,⟨Z406,(R u121 Z1265 121),(R Z2274 u107 107),Z3866⟩,⟨Z652,Z1512,(R u98 (R u82 Z2577 82) 98),(R Z3969 u79 79)⟩,⟨(R u82 Z902 82),Z1850,(R u127 Z2843 127),Z4051⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4158 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1126 u94 94),(R u34 Z2119 34),Z3325⟩,⟨Z471,(R u82 Z1334 82),Z2368,Z3909⟩,⟨(R Z720 u94 94),(R u34 (R u1 Z1668 1) 34),Z2630,Z3987⟩,⟨Z941,(R u34 Z1917 34),(R (R (R u121 Z2959 121) u123 123) u125 125),(R Z4069 u109 109)⟩⟩,⟨⟨Z300,(R Z1181 u95 95),Z2178,Z3613⟩,⟨Z525,Z1397,(R u63 Z2401 63),(R Z3929 u107 107)⟩,⟨Z789,(R u98 (R Z1745 u66 66) 98),Z2693,Z4013⟩,⟨(R u18 Z972 18),(R (R Z1983 u55 55) u167 167),(R u63 Z3024 63),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4118 u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1048,Z2026,(R (R Z3121 u92 92) u123 123)⟩,⟨(R Z377 u136 136),Z1222,Z2242,Z3794⟩,⟨(R Z614 u92 92),(R (R Z1471 u31 31) u157 157),(R Z2485 u128 128),Z3954⟩,⟨(R Z825 u79 79),(R u34 Z1812 34),(R Z2748 u125 125),Z4037⟩⟩,⟨⟨⟨Z175,Z4139,Z175,Z175⟩,(R u18 Z1077 18),(R Z2060 u120 120),(R u127 Z3260 127)⟩,⟨(R Z429 u137 137),(R u121 Z1274 121),(R Z2298 u173 173),Z3895⟩,⟨Z690,(R Z1526 u62 62),Z2594,(R Z3973 u79 79)⟩,⟨(R u82 Z909 82),Z1866,(R u127 Z2850 127),(R Z4055 u109 109)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u34 Z2137 34),Z3489⟩,⟨Z497,(R (R Z1362 u31 31) u155 155),(R u126 Z2374 126),(R Z3914 u120 120)⟩,⟨Z777,(R u98 (R u65 Z1694 65) 98),Z2643,(R Z3995 u107 107)⟩,⟨Z951,(R u98 Z1936 98),(R (R (R u121 Z2964 121) u123 123) u125 125),Z4073⟩⟩,⟨⟨Z314,Z1186,(R Z2195 u171 171),Z3637⟩,⟨(R (R Z560 u79 79) u107 107),Z1401,Z2435,Z3933⟩,⟨Z793,Z1763,Z2700,Z4019⟩,⟨(R u18 Z984 18),Z1997,(R u63 Z3037 63),(R Z4096 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4105,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1008 82),Z2007,Z3088⟩,⟨Z332,Z1192,Z2227,Z3649⟩,⟨(R Z587 u140 140),Z1407,(R Z2460 u176 176),(R Z3940 u79 79)⟩,⟨Z814,Z1779,(R (R Z2724 u55 55) u181 181),(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4125 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1058,Z2031,(R u126 Z3220 126)⟩,⟨Z399,Z1235,Z2267,Z3823⟩,⟨Z619,(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2513 u57 57),(R Z3962 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),(R Z2778 u62 62),Z4042⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4145 u120 120),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1093 18),Z2065,(R u63 Z3272 63)⟩,⟨(R u65 Z443 65),(R u18 Z1293 18),Z2330,Z3901⟩,⟨Z702,(R (R Z1631 u31 31) u160 160),(R (R Z2616 u55 55) u179 179),(R Z3979 u79 79)⟩,⟨Z922,Z1888,(R (R Z2881 u55 55) u184 184),Z4060⟩⟩,⟨⟨Z261,Z1161,(R u98 Z2154 98),Z3498⟩,⟨(R Z510 u66 66),(R (R Z1388 u92 92) u95 95),(R u63 Z2388 63),Z3922⟩,⟨Z782,(R u98 Z1732 98),Z2652,Z4000⟩,⟨Z962,(R u98 Z1944 98),(R u121 Z2995 121),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4109,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1025,Z2011,(R Z3093 u188 188)⟩,⟨Z345,Z1200,Z2231,Z3694⟩,⟨Z592,Z1413,Z2466,Z3945⟩,⟨Z818,(R Z1796 u107 107),Z2730,Z4028⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4129 u109 109) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1065,Z2039,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨Z403,(R Z1260 u57 57),(R Z2271 u107 107),Z3854⟩,⟨Z628,Z1503,(R u34 (R u18 Z2557 18) 34),(R Z3966 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1839 98),Z2789,(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R Z218 u133 133),Z4153,(R Z218 u133 133),(R Z218 u133 133)⟩,(R u82 Z1109 82),(R u121 Z2100 121),Z3317⟩,⟨(R u65 Z450 65),(R u18 Z1306 18),Z2344,Z3906⟩,⟨Z715,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2623,Z3984⟩,⟨Z936,Z1905,(R u121 Z2947 121),Z4066⟩⟩,⟨⟨Z288,(R Z1177 u95 95),(R u98 Z2161 98),Z3553⟩,⟨Z518,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u63 Z2396 63),Z3926⟩,⟨Z786,(R u98 Z1739 98),Z2681,Z4008⟩,⟨Z967,Z1959,(R u126 Z3004 126),(R Z4084 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4115 u107 107),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1038,Z2020,(R (R Z3118 u123 123) u128 128)⟩,⟨Z366,Z1213,Z2239,Z3765⟩,⟨Z606,Z1456,Z2476,(R Z3950 u107 107)⟩,⟨Z822,(R u34 Z1803 34),Z2739,Z4034⟩⟩,⟨⟨⟨Z158,Z4135,Z158,Z158⟩,Z1074,Z2046,(R u63 Z3237 63)⟩,⟨(R u1 Z420 1),(R u121 Z1268 121),Z2282,Z3868⟩,⟨(R (R Z666 u79 79) u109 109),Z1514,(R u98 (R u82 Z2583 82) 98),(R (R Z3970 u79 79) u107 107)⟩,⟨(R u82 Z903 82),Z1852,(R u127 Z2846 127),Z4052⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4160,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1129,(R u34 Z2122 34),Z3327⟩,⟨Z472,(R (R Z1337 u92 92) u94 94),(R u126 Z2369 126),Z3911⟩,⟨(R Z721 u94 94),(R u34 (R u1 Z1669 1) 34),Z2633,Z3988⟩,⟨Z948,(R u34 Z1922 34),(R (R (R u121 Z2960 121) u123 123) u125 125),Z4070⟩⟩,⟨⟨Z308,Z1182,Z2184,Z3632⟩,⟨Z531,Z1398,(R u63 Z2402 63),(R Z3930 u109 109)⟩,⟨Z790,Z1746,(R Z2695 u120 120),Z4014⟩,⟨(R u18 Z981 18),(R (R Z1984 u55 55) u167 167),(R u63 Z3025 63),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4119 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1051,Z2027,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R Z378 u136 136),Z1225,Z2261,Z3799⟩,⟨(R Z615 u92 92),(R (R Z1473 u31 31) u157 157),(R Z2486 u128 128),Z3955⟩,⟨(R Z827 u79 79),(R u34 Z1813 34),(R Z2750 u125 125),Z4038⟩⟩,⟨⟨⟨Z176,Z4141,Z176,Z176⟩,(R u18 Z1081 18),(R Z2061 u120 120),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u65 Z434 65),(R u121 Z1277 121),(R Z2299 u173 173),Z3896⟩,⟨(R Z692 u142 142),Z1606,Z2602,(R Z3974 u79 79)⟩,⟨(R u82 Z910 82),Z1867,(R u127 Z2852 127),Z4056⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z2145 98),Z3491⟩,⟨Z498,(R (R Z1363 u31 31) u155 155),(R u126 Z2375 126),Z3916⟩,⟨Z778,(R u98 (R u65 Z1695 65) 98),(R Z2644 u123 123),(R Z3996 u107 107)⟩,⟨Z952,(R u98 Z1937 98),Z2965,Z4074⟩⟩,⟨⟨Z317,Z1187,(R Z2196 u171 171),Z3639⟩,⟨(R (R Z564 u79 79) u107 107),Z1402,Z2446,Z3934⟩,⟨Z794,Z1764,Z2709,Z4020⟩,⟨(R u18 Z985 18),Z1999,(R Z3042 u57 57),Z4099⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
