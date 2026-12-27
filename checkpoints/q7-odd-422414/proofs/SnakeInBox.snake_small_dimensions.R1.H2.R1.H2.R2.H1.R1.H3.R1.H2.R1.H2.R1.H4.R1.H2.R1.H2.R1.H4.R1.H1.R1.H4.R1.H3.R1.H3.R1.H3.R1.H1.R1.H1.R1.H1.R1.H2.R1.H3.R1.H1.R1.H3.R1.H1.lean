import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2511208 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 7583703087) (lf 118211661586583) (lf 3408207)) (node (lf 113811198697611) (lf 101167352037526) (lf 127008761233574) (lf 3506559)) (node (lf 7969822186296669536392) (lf 175930450870320) (lf 132507057660081) (lf 1884262)) (node (lf 15637749927) (lf 15906513101) (lf 1056863) (lf 15637749927))) (node (node (lf 13355835527) (lf 1080961229026328720) (lf 136903762043033) (lf 3318163)) (node (lf 10134659219) (lf 136901614280857) (lf 1080992019110232232) (lf 1245208)) (node (lf 1269911) (lf 127007486189767) (lf 8389566549) (lf 1269911)) (node (lf 10994736874783114616842) (lf 999912930287337614) (lf 3416479) (lf 10994736874783114616842))) (node (node (lf 13624254603) (lf 100067639189650) (lf 8389369885) (lf 3506539)) (node (lf 1237015) (lf 103916399583387) (lf 138004481532075) (lf 117659421818926)) (node (lf 1482925) (lf 14027399367) (lf 13872528070709319761976) (lf 1482925)) (node (lf 3288703019) (lf 5704933395) (lf 3309867) (lf 3288703019))) (node (node (lf 1171471) (lf 1499191) (lf 194620672491619) (lf 3309941)) (node (lf 12282159251) (lf 68723570860061) (lf 139104127639725) (lf 128655343566906)) (node (lf 100617059360903) (lf 113813212455051) (lf 68727329366077) (lf 100617059360903)) (node (lf 1360113478899417126) (lf 14832836821) (lf 3440955) (lf 1360113478899417126)))) (node (node (node (lf 9799024774) (lf 3288670225) (lf 999917328870719638) (lf 3408215)) (node (lf 13892968591) (lf 3825655849) (lf 13282160193960348811304) (lf 113259361976336)) (node (lf 3959644171) (lf 1679561) (lf 132506990543024) (lf 2064508)) (node (lf 15637881001) (lf 43435743043599) (lf 8658067577) (lf 15637881001))) (node (node (lf 7305658333200028598407) (lf 3691421747) (lf 977398781112287384) (lf 3359079)) (node (lf 12013723795) (lf 1116994424628740248) (lf 59930564976683) (lf 136349643374616)) (node (lf 1826967) (lf 127008023109831) (lf 136905641074869) (lf 1826967)) (node (lf 129204361732267) (lf 132505178595533) (lf 3547567) (lf 129204361732267))) (node (node (lf 11476885643) (lf 7852171315) (lf 121510263619740) (lf 3342701)) (node (lf 47832447000599) (lf 138001260044443) (lf 1126029664986939562) (lf 131953073193006)) (node (lf 56628003282983) (lf 14564335817) (lf 136905574121688) (lf 56628003282983)) (node (lf 7315365933) (lf 14363033811) (lf 3457327) (lf 7315365933))) (node (node (lf 43433863536647) (lf 30239992635415) (lf 57731273482279) (lf 3424633)) (node (lf 14429642887) (lf 103916399665309) (lf 1135039063399415980) (lf 117661569302606)) (node (lf 819750800968704134) (lf 128656552321162) (lf 14020102025498287898684) (lf 819750800968704134)) (node (lf 97318524510375) (lf 14832803989) (lf 3350935) (lf 97318524510375)))) (node (node (node (lf 4764852231) (lf 132503030849709) (lf 66526426882121) (lf 3539287)) (node (lf 14026940559) (lf 8120639541) (lf 132506789404873) (lf 128652524994576)) (node (lf 102814874558611) (lf 1630279) (lf 203417436569682) (lf 138553901154406)) (node (lf 32438747504683) (lf 12322848423038629232654) (lf 1056889) (lf 32438747504683))) (node (node (lf 900812294652502150) (lf 3959873587) (lf 6376103963) (lf 3506535)) (node (lf 14161436819) (lf 33539064487979) (lf 1630362445917274154) (lf 113260167282716)) (node (lf 122056126677134) (lf 963883583378350214) (lf 136355885252788) (lf 122056126677134)) (node (lf 129205167055019) (lf 132505178595473) (lf 3195173) (lf 129205167055019))) (node (node (lf 95117487743115) (lf 12685058227) (lf 778327) (lf 3482023)) (node (lf 100615582834835) (lf 1126003273486385306) (lf 62129722712109) (lf 126456051843126)) (node (lf 56628003266567) (lf 15638012041) (lf 136904768684216) (lf 56628003266567)) (node (lf 12685025453) (lf 6241820755) (lf 3359031) (lf 12685025453))) (node (node (lf 9731956871) (lf 1396146124410372118) (lf 1612345298024710182) (lf 3375485)) (node (lf 1253401) (lf 139100906021021) (lf 1974385) (lf 131955220676686)) (node (lf 3288670247) (lf 6241787981) (lf 139105067180221) (lf 3288670247)) (node (lf 96768768688294) (lf 12617996333166656897094) (lf 3473729) (lf 96768768688294)))) (node (node (node (lf 11208302727) (lf 132503030833297) (lf 136903762043093) (lf 3440987)) (node (lf 1812127763) (lf 136901614297269) (lf 136905372803273) (lf 85772107743256)) (node (lf 837755303000948874) (lf 56630151012359) (lf 2007157) (lf 136355548954736)) (node (lf 58827831894059) (lf 999913480378728646) (lf 3260675) (lf 58827831894059))) (node (node (lf 5033287691) (lf 102816619602099) (lf 1558297154291384346) (lf 3342697)) (node (lf 117110136348821) (lf 1414163272302936090) (lf 138004616011979) (lf 128653330300956)) (node (lf 10470228112) (lf 7047028807) (lf 66528306077753) (lf 10470228112)) (node (lf 1053944579064430763) (lf 941365585509941392) (lf 3326245) (lf 1053944579064430763))) (node (node (lf 112711552966797) (lf 16443187381) (lf 1827031) (lf 3473779)) (node (lf 14429659287) (lf 4094124085) (lf 139104396091627) (lf 138550679928886)) (node (lf 100617059377319) (lf 5302214667) (lf 16846250171) (lf 100617059377319)) (node (lf 1433647) (lf 7852499029) (lf 3506487) (lf 1433647))) (node (node (lf 13892722831) (lf 100617327796375) (lf 127558852821190) (lf 3383707)) (node (lf 12416393367) (lf 4094107697) (lf 13577380161132188794928) (lf 126458199326806)) (node (lf 7046897705) (lf 14832738507) (lf 1139548161054703804) (lf 7046897705)) (node (lf 1450033) (lf 122610110882003) (lf 3227973) (lf 1450033))))) (node (node (node (node (lf 1138823) (lf 62125695688721) (lf 999917878962176198) (lf 3440975)) (node (lf 11745222791) (lf 100617260679318) (lf 1908841) (lf 3539327)) (node (lf 1269787) (lf 175930450837552) (lf 132506789224625) (lf 1917034)) (node (lf 12416589993) (lf 15906611405) (lf 25636634718) (lf 12416589993))) (node (node (lf 11208417415) (lf 1080961229026295952) (lf 136903762026649) (lf 3514795)) (node (lf 12013707411) (lf 136901614182553) (lf 1117020816129196200) (lf 126454038577176)) (node (lf 1269903) (lf 113812943986823) (lf 13724936103172250435636) (lf 1269903)) (node (lf 10994736881380184383498) (lf 1712209) (lf 3449251) (lf 10994736881380184383498))) (node (node (lf 10403045515) (lf 102266662445202) (lf 139103053717661) (lf 3539307)) (node (lf 47830433718291) (lf 102816351084699) (lf 1126029664987136202) (lf 1425454)) (node (lf 12081004712) (lf 14564270279) (lf 136905641238745) (lf 12081004712)) (node (lf 4094009387) (lf 712787) (lf 3359023) (lf 4094009387))) (node (node (lf 25839664226315) (lf 31339772796967) (lf 1884387) (lf 3342709)) (node (lf 14429642899) (lf 8389107765) (lf 139104396091597) (lf 131953878499386)) (node (lf 127005875364007) (lf 129206509461643) (lf 68726792364093) (lf 127005875364007)) (node (lf 1360113478899417102) (lf 16443449557) (lf 3473723) (lf 1360113478899417102)))) (node (node (node (lf 1105927) (lf 7583703081) (lf 1777753) (lf 3424599)) (node (lf 7600842263877932630150) (lf 3825655833) (lf 13282196222757367775272) (lf 117657408552976)) (node (lf 10537361555) (lf 1745097) (lf 132506722107568) (lf 128658296356966)) (node (lf 15637749897) (lf 12322848423588720623686) (lf 8658067569) (lf 15637749897))) (node (node (lf 84122371432583) (lf 3959857203) (lf 1117012018962530456) (lf 3408231)) (node (lf 14161207443) (lf 1116994424628641944) (lf 58830516477995) (lf 138548666662936)) (node (lf 1826959) (lf 118211393151111) (lf 139104664330421) (lf 1826959)) (node (lf 102815948431499) (lf 114912858316945) (lf 3383707) (lf 102815948431499))) (node (node (lf 13624369291) (lf 4094107701) (lf 138553297895580) (lf 3285391)) (node (lf 47832446984211) (lf 846779546229620890) (lf 1126029114627145898) (lf 102266795671606)) (node (lf 56628540153895) (lf 15638077641) (lf 136905574121656) (lf 56628540153895)) (node (lf 11879686315) (lf 14228807826) (lf 3506479) (lf 11879686315))) (node (node (lf 9731956875) (lf 1396146674501828646) (lf 1612345848116297798) (lf 3449251)) (node (lf 14429905047) (lf 139100906021045) (lf 1080994218401956012) (lf 1687630)) (node (lf 1035923583082487942) (lf 1679437) (lf 139105067245805) (lf 1035923583082487942)) (node (lf 97318524510351) (lf 16443416725) (lf 3375425) (lf 97318524510351)))) (node (node (node (lf 2617434119) (lf 97318524493969) (lf 48934106505241) (lf 3178841)) (node (lf 14027202705) (lf 8120639529) (lf 132506789404841) (lf 131951059927056)) (node (lf 102814874558603) (lf 47834058006599) (lf 203417436569650) (lf 131957099724906)) (node (lf 58827026571307) (lf 114912858300615) (lf 1056881) (lf 58827026571307))) (node (node (lf 1138699) (lf 3691405331) (lf 6241804315) (lf 3539303)) (node (lf 7748434236364146507923) (lf 32439015923739) (lf 1630361895557480490) (lf 117658213859356)) (node (lf 1286297) (lf 1035941177416278150) (lf 138554908508340) (lf 1286297)) (node (lf 129204361715851) (lf 132505178579089) (lf 3227941) (lf 129204361715851))) (node (node (lf 112709673787531) (lf 16443154611) (lf 778319) (lf 3359091)) (node (lf 118207768879251) (lf 9224218816401005428890) (lf 13429734148749316948012) (lf 128655075131446)) (node (lf 56628540137479) (lf 1663051) (lf 1121530463204868280) (lf 56628540137479)) (node (lf 11879686285) (lf 7852433491) (lf 3408183) (lf 11879686285))) (node (node (lf 96216999387271) (lf 101717107957927) (lf 128108608643239) (lf 3391869)) (node (lf 31337759301653) (lf 139100905906333) (lf 62129722695729) (lf 136353267253326)) (node (lf 3825541159) (lf 7315529805) (lf 139105067049149) (lf 3825541159)) (node (lf 96768768688270) (lf 12617996333166656897046) (lf 3522881) (lf 96768768688270)))) (node (node (node (lf 13355786375) (lf 132503030800529) (lf 119311441764505) (lf 3473755)) (node (lf 3422740499) (lf 101717107875993) (lf 136905372803241) (lf 100065759117336)) (node (lf 1286173) (lf 56630687883271) (lf 8389599349) (lf 138554572243056)) (node (lf 58827026554891) (lf 936862535504150670) (lf 3293443) (lf 58827026554891))) (node (node (lf 2885902347) (lf 100617462112403) (lf 1558297154291318810) (lf 3391851)) (node (lf 810733705035423890) (lf 1414162721943142426) (lf 138004616011947) (lf 131951865233436)) (node (lf 160532187676712) (lf 5973352521) (lf 66528305946681) (lf 160532187676712)) (node (lf 1053937981860438154) (lf 1080978823225868432) (lf 3162407) (lf 1053937981860438154))) (node (node (lf 918828891648401546) (lf 12685058197) (lf 1827023) (lf 3506547)) (node (lf 100615582834823) (lf 4094124077) (lf 132507057873101) (lf 113262180548666)) (node (lf 127005338443943) (lf 58829174300683) (lf 138555311341754) (lf 127005338443943)) (node (lf 26941189349415) (lf 14564368595) (lf 3522871) (lf 26941189349415))) (node (node (lf 113811198713999) (lf 828762948696850582) (lf 127558852821158) (lf 3408255)) (node (lf 14563877015) (lf 175925887434800) (lf 13577380161131920359472) (lf 128657222615126)) (node (lf 11879653543) (lf 15906480331) (lf 1139548161054572732) (lf 11879653543)) (node (lf 3288719405) (lf 119311441748167) (lf 3293509) (lf 3288719405))))) (node (node (node (node (lf 1204359) (lf 3288702993) (lf 999917878962176150) (lf 3457359)) (node (lf 13892706439) (lf 1515577) (lf 66528037642343) (lf 100065222246416)) (node (lf 3959660571) (lf 1441222253529727024) (lf 132506990739664) (lf 1966192)) (node (lf 15637815465) (lf 8707854109071898132620) (lf 2056415) (lf 15637815465))) (node (node (lf 13355901063) (lf 1080961228892078224) (lf 136903761928345) (lf 3162467)) (node (lf 14161191059) (lf 833265998702641304) (lf 1117024664621220008) (lf 128653061865496)) (node (lf 1826971) (lf 127008023060679) (lf 139104933028053) (lf 1826971)) (node (lf 102816082665643) (lf 44535523123217) (lf 3482023) (lf 102816082665643))) (node (node (lf 11476787339) (lf 1482805) (lf 139103053652125) (lf 3178861)) (node (lf 30238247673863) (lf 138001260109995) (lf 1126029664987136170) (lf 126455514972206)) (node (lf 1368103) (lf 15638012103) (lf 136905641238713) (lf 1368103)) (node (lf 7315234859) (lf 679955) (lf 3408175) (lf 7315234859))) (node (node (lf 43433863553039) (lf 31339772796951) (lf 1917155) (lf 3252619)) (node (lf 118209782145171) (lf 8389107757) (lf 139104396091565) (lf 136351925076026)) (node (lf 127005338427527) (lf 128656686547147) (lf 14020102025498824900668) (lf 127005338427527)) (node (lf 1360113478899384334) (lf 14564368533) (lf 3506491) (lf 1360113478899384334)))) (node (node (node (lf 1543626759) (lf 7583703057) (lf 66526426882133) (lf 3473751)) (node (lf 97316511015053) (lf 8120639543) (lf 13282196226605859799080) (lf 1179664)) (node (lf 10537361547) (lf 1745101) (lf 1085497268139327664) (lf 131956831289446)) (node (lf 8560118009301034123400) (lf 12322848423588720623630) (lf 1056893) (lf 8560118009301034123400))) (node (node (lf 900803498022609030) (lf 3557187603) (lf 1117012018962432152) (lf 3424615)) (node (lf 12013756563) (lf 1116994424494424216) (lf 1630362445917470794) (lf 100066027552796)) (node (lf 14966546583) (lf 127007486173319) (lf 138555110105300) (lf 14966546583)) (node (lf 129205167038635) (lf 132505178595529) (lf 3490077) (lf 129205167038635))) (node (node (lf 13624500363) (lf 7852236853) (lf 138553297830044) (lf 3375473)) (node (lf 47832446984199) (lf 1126003273486450858) (lf 1941613) (lf 113261912113206)) (node (lf 30239724199943) (lf 15638143177) (lf 136905573990584) (lf 30239724199943)) (node (lf 12684992683) (lf 14363025554) (lf 3522863) (lf 12684992683))) (node (node (lf 96216999387275) (lf 1396146674501828630) (lf 1612345848116297766) (lf 3187075)) (node (lf 118209782145159) (lf 103916399599773) (lf 1135037413930401964) (lf 126457662455886)) (node (lf 1035927981128999046) (lf 6241755211) (lf 139105067245789) (lf 1035927981128999046)) (node (lf 97318524477583) (lf 9003002018649834406036) (lf 3408193) (lf 97318524477583)))) (node (node (node (lf 4764917767) (lf 132503030849705) (lf 66526426882073) (lf 3359067)) (node (lf 7674638247921714299016) (lf 8120639513) (lf 136904835915977) (lf 136349106503696)) (node (lf 12550627475) (lf 56630151028807) (lf 203417436438578) (lf 136355146301546)) (node (lf 58827831877675) (lf 114912858267791) (lf 3162371) (lf 58827831877675))) (node (node (lf 1812062219) (lf 3959840787) (lf 5570650139) (lf 3211625)) (node (lf 99516339626131) (lf 1414163272303001642) (lf 138004616012003) (lf 1277980)) (node (lf 1286289) (lf 1035945575462789254) (lf 2039929) (lf 1286289)) (node (lf 129205167022219) (lf 132505178546321) (lf 3260709) (lf 129205167022219))) (node (node (lf 95118293049483) (lf 12685090997) (lf 6376054863) (lf 3391859)) (node (lf 10268893319) (lf 1126002723126591642) (lf 13429788191944845393964) (lf 131953610063926)) (node (lf 10847144907794660253702) (lf 5302231115) (lf 16980599019) (lf 10847144907794660253702)) (node (lf 15906250925) (lf 6241853525) (lf 3424567) (lf 15906250925))) (node (node (lf 113809185431687) (lf 101717107957911) (lf 128108608413863) (lf 3416479)) (node (lf 48932092846103) (lf 851282596235411612) (lf 13577380161132188991568) (lf 138552290541646)) (node (lf 3825606697) (lf 7315628109) (lf 139104664395965) (lf 3825606697)) (node (lf 96768768655502) (lf 12617996333166656798742) (lf 3547567) (lf 96768768655502)))) (node (node (node (lf 10134610055) (lf 797232803100295312) (lf 136903762043081) (lf 3490139)) (node (lf 5570224147) (lf 136901614297257) (lf 136904835670185) (lf 102264782405656)) (node (lf 10478164998020038606868) (lf 12027664488512367419398) (lf 8121131093) (lf 138555109113976)) (node (lf 58827831861259) (lf 999913480378728590) (lf 3326211) (lf 58827831861259))) (node (node (lf 9597722763) (lf 102816485367955) (lf 1558297153620230170) (lf 3441003)) (node (lf 954862087250813074) (lf 103916399648939) (lf 130307900137643) (lf 136349911810076)) (node (lf 1417385) (lf 7047094345) (lf 13872528070710125199416) (lf 1417385)) (node (lf 1053944578930204810) (lf 1728595) (lf 3162411) (lf 1053944578930204810))) (node (node (lf 918828892453707914) (lf 16443220149) (lf 1859683) (lf 3228021)) (node (lf 118207768879239) (lf 4094124061) (lf 132507057873069) (lf 1523770)) (node (lf 100616656707719) (lf 7181262859) (lf 2072701) (lf 100616656707719)) (node (lf 26941189349391) (lf 14832804051) (lf 3359035) (lf 26941189349391))) (node (node (lf 11745222795) (lf 101167352135846) (lf 1044962122311188646) (lf 3441023)) (node (lf 119307280507017) (lf 1441222253529727024) (lf 132507057856721) (lf 131955757547606)) (node (lf 12416524455) (lf 13758980237) (lf 1139548160517701820) (lf 12416524455)) (node (lf 3288719401) (lf 119311441748119) (lf 3342661) (lf 3288719401))))) (node (node (node (node (lf 1204363) (lf 7583703085) (lf 999917878962077846) (lf 3490127)) (node (lf 113811198697607) (lf 3825655861) (lf 62129454243881) (lf 102264245534736)) (node (lf 3959644179) (lf 178126521466952) (lf 132506990739632) (lf 2031736)) (node (lf 12416524425) (lf 1695823) (lf 2048222) (lf 12416524425))) (node (node (lf 13356032135) (lf 1466419) (lf 1117012018962530504) (lf 3342691)) (node (lf 10403111059) (lf 1116994424628740264) (lf 1925227) (lf 131951596797976)) (node (lf 1237135) (lf 118210990497927) (lf 139104933028021) (lf 1237135)) (node (lf 96218878664843) (lf 62127843434513) (lf 3514795) (lf 96218878664843))) (node (node (lf 13624270987) (lf 4094074931) (lf 138553297895628) (lf 3244397)) (node (lf 47830433718279) (lf 138001260109979) (lf 1062978719843958954) (lf 128654538260526)) (node (lf 30239724216359) (lf 13490512009) (lf 136904835801273) (lf 30239724216359)) (node (lf 7315267629) (lf 118211795902611) (lf 3440943) (lf 7315267629))) (node (node (lf 43433863536651) (lf 31339772698647) (lf 1892455) (lf 3375481)) (node (lf 12282159239) (lf 8389107741) (lf 132507057627309) (lf 138550948364346)) (node (lf 127005875298439) (lf 113263389532298) (lf 14020102025498824769596) (lf 127005875298439)) (node (lf 1360112928808026126) (lf 16443482325) (lf 3522875) (lf 1360112928808026126)))) (node (node (node (lf 2617368583) (lf 97318524526737) (lf 48934106603545) (lf 3490135)) (node (lf 11879456911) (lf 66524279136281) (lf 136905372803303) (lf 126453501706256)) (node (lf 12550643867) (lf 14228750536) (lf 7852417075) (lf 136354877866086)) (node (lf 1400875) (lf 12322848423588720590862) (lf 8658034801) (lf 1400875))) (node (node (lf 900812294115631238) (lf 32439284424723) (lf 1117012018828214424) (lf 3457383)) (node (lf 14161240211) (lf 1531963) (lf 1630362445917470762) (lf 102265050841116)) (node (lf 14966546575) (lf 127008023044231) (lf 138555110105268) (lf 14966546575)) (node (lf 102816082649227) (lf 114912858284177) (lf 3178789) (lf 102816082649227))) (node (node (lf 7453250302387237781643) (lf 12416622771) (lf 1826911) (lf 3457393)) (node (lf 10268893331) (lf 1126003273486450842) (lf 68727060930667) (lf 1490998)) (node (lf 56628540203047) (lf 14564270217) (lf 1121530463204868280) (lf 56628540203047)) (node (lf 15906218155) (lf 1744981) (lf 3277107) (lf 15906218155))) (node (node (lf 113809185431691) (lf 1396146674501730326) (lf 1612345848116068390) (lf 3219847)) (node (lf 7896026202252887867526) (lf 139100906021037) (lf 1135039063399170220) (lf 128656685744206)) (node (lf 1035927981531652230) (lf 7315497035) (lf 139105067180253) (lf 1035927981531652230)) (node (lf 96218744414351) (lf 1761367) (lf 3440961) (lf 96218744414351)))) (node (node (node (lf 4765048839) (lf 132503030849681) (lf 12691900403601361141784) (lf 3391835)) (node (lf 1204243) (lf 101717107974297) (lf 136904835915945) (lf 138548129792016)) (node (lf 12550627467) (lf 56630687948871) (lf 203416228479026) (lf 138554169589866)) (node (lf 32438747488267) (lf 113813078204559) (lf 3187075) (lf 32438747488267))) (node (node (lf 2885804043) (lf 11289668611578937106450) (lf 1558297154291384394) (lf 3309929)) (node (lf 117110136316053) (lf 1414163272303001626) (lf 130307900334251) (lf 126454307012636)) (node (lf 1253521) (lf 5973286983) (lf 66528306077785) (lf 1253521)) (node (lf 837765199746654346) (lf 1080978823360118984) (lf 3309861) (lf 837765199746654346))) (node (node (lf 112711552868493) (lf 12416622741) (lf 14967038159) (lf 3424627)) (node (lf 12282175639) (lf 1548349) (lf 13429788193594314162220) (lf 136351656640566)) (node (lf 10847144912192706764806) (lf 7181295691) (lf 16980598971) (lf 10847144912192706764806)) (node (lf 15906349229) (lf 7852466261) (lf 3473719) (lf 15906349229))) (node (node (lf 11745239183) (lf 101717107859607) (lf 127008828350631) (lf 3359103)) (node (lf 101715094462613) (lf 1135011022027194524) (lf 13577380161132188991536) (lf 1753174)) (node (lf 7046832169) (lf 14027432139) (lf 1139548161054703836) (lf 7046832169)) (node (lf 96218677297294) (lf 12617996332616565440534) (lf 3178821) (lf 96218677297294)))) (node (node (node (lf 11208351879) (lf 1080961229026328744) (lf 119311441666201) (lf 3539291)) (node (lf 3422773267) (lf 136901614297241) (lf 1117024664621465800) (lf 113259898847256)) (node (lf 8117414155484147122316) (lf 118211393167559) (lf 8121131061) (lf 8117414155484147122316)) (node (lf 10994520702001000833034) (lf 999913480378695822) (lf 3350935) (lf 10994520702001000833034))) (node (node (lf 11476770955) (lf 102816619585683) (lf 1810525) (lf 3457387)) (node (lf 954862087519248530) (lf 103916399648923) (lf 129207851638955) (lf 138548935098396)) (node (lf 1482921) (lf 7047159881) (lf 13872528070710125068344) (lf 1482921)) (node (lf 1417261) (lf 696403) (lf 3244331) (lf 1417261))) (node (node (lf 918828892453732493) (lf 9002857885867424759956) (lf 7181492323) (lf 3277173)) (node (lf 118209782161559) (lf 8389107771) (lf 139104127639757) (lf 126456320278586)) (node (lf 127005875314855) (lf 129206509478091) (lf 68727329366109) (lf 127005875314855)) (node (lf 26941189316623) (lf 16443416787) (lf 3391803) (lf 26941189316623))) (node (node (lf 13892706443) (lf 101167352135830) (lf 127558852591782) (lf 3473791)) (node (lf 14564139161) (lf 175930450870328) (lf 132507057856689) (lf 138552827412566)) (node (lf 11342766217) (lf 14832771277) (lf 1139544861982818492) (lf 11342766217)) (node (lf 3288719377) (lf 119311441649815) (lf 3162439) (lf 3288719377))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c7e34682030d85 0xe72390c349061d 0x18a2391c3a10682 0x19ac2e347258cf2) (w 0x1c1a394c62d0e4f 0x17aa395c701090a 0xeac1ce472d8cf2 0x16a42f9472f80f6)) (q (w 0x19a633586688be7 0xc0c29e87318bde 0x107e20f830e8e67 0x160a39ac6790b85) (w 0x199a39bc5ab0cee 0x19e433b47398cf2 0x1cf639286668e77 0x18ba2eec6790bb9))) (q (q (w 0x1d06238873f8b4a 0x199a3a1c17d04fd 0x1cb42e1473b8e76 0x1ce639c85d08b87) (w 0xe7a3a2c28504fd 0xddc3904747803a 0x19323a5c39f0e93 0x1d3e33b874d8cf2)) (q (w 0xc3a3a8c58309f6 0xc3a1d5c3ab075e 0x1994323475386c2 0x7da3aac4d50b66) (w 0x53c0f047578362 0x1d6e10083028eb3 0x1aea3aec6810b05 0x114437b475f85ba)))) (q (q (q (w 0x1d2e3a583a08ec3 0x4c23b1c19903c5 0xa34135476581d6 0xea41b083988ecf) (w 0xb7c17e47698b0a 0x142c1c085068ed7 0x6600c80308edb 0x1dbe1a08349080d)) (q (w 0xc3a314c74d0c51 0x1d361a083330752 0x1dc60e681cf0af1 0x14123b9c5dd0bd5) (w 0x123c283477589b2 0x1de61ed87488eef 0x15423bdc16308f5 0x16ac338477d8842))) (q (q (w 0x181632886048eff 0x172c303c6230c0d 0x168e2d185d48b97 0x1e0633986750bd9) (w 0x179230ac6790c29 0x19d42ef45a78b4e 0x169e2d3861c8f07 0x19c23c2c58d0e11)) (q (w 0x167c2fe46158c2a 0xe623c3c5b9060e 0x19f42c147898652 0x107e20d841e8cfb) (w 0x17223c5c16303e1 0x17c40f2878d8b4a 0x2403f86ea8be3 0x1e4604486c28f1f))))) (q (q (q (q (w 0x19e42e847938dd6 0x1e5e398853e8f2b 0x1e6613787950bd5 0x19fa305c66b0c15) (w 0x17262c185c90ca2 0x16a42e6479b83ca 0x1e7630586028b9b 0x9c23cfc1630505)) (q (w 0x19d433947a18462 0x1e96210854c8f47 0x1b3c3d3c28d0e0d 0x1eae04481f28f53) (w 0x16e23d6c5f7060d 0x14522cfc13b0b3e 0x161a2d0c5a10caa 0x6bc00445b98aae))) (q (q (w 0x4c23d8c6c30f5f 0x1ed608b87b380fa 0x45c3dbc1150011 0x22422d81308f73) (w 0x1d563aa813a8f77 0xadc3dec7830ba5 0x8c415b47bf84e2 0x185e33a86168f83)) (q (w 0x164438346098c12 0x56c249847e8f87 0x175639385d48f8b 0x180a393c5710b0d) (w 0x58c0fb47c78cd6 0xe7419a804d0f93 0x1afa3e5c081073e 0x19da35fc2df05ba)))) (q (q (q (w 0x19de2c183010e5a 0xb7435b472d85ce 0x6bc0fb47cd8dbe 0x1ae417387168f9f) (w 0x1f4e242846e8fa3 0x7ca3eac45f0e05 0x1f6604087d7835e 0x1f6e22282f3023d)) (q (w 0x106c3eec3c70809 0x141c1a584a28fbf 0x94c12147e18a12 0x1a0631186808fc7) (w 0x142a3f2c23f04fd 0xeea3f3c349069a 0xe7c1d0834906ee 0x193e2d2864e8fd3))) (q (q (w 0x1fae35a84410e11 0x1fb60e681d70991 0xeea3f7c38109dd 0xaa23f8c30b061a) (w 0xc0a154c2ab027e 0x17c418142ab83fe 0x195a2f8c58103fe 0x1fd62f087f38cd6)) (q (w 0xe843fbc37706d1 0x19e432947f9873e 0x4f40a082a68cf3 0x1ff628d85668ff7) (w 0xbfa3ffc1830439 0x19323c0c5670f02 0x19d42e948018cf2 0x1dfc32948038caa)))))) (q (q (q (q (q (w 0x1dfe33385408ca7 0x20161278255059d 0x1652403c4530dd5 0x42d788098cda) (w 0x64c0cd880b8276 0x203e28e853e901b 0x9c2408c6750ca9 0x18aa401c5131006)) (q (w 0x1c22409c6550cea 0x170c18048158a36 0x7fc16f85c383c6 0x165400048178b02) (w 0xd0419a45958b2e 0x20663c1862a8b2f 0x145240dc025073d 0x1ce42a0481d8a36))) (q (q (w 0x165c1ce473984de 0x117c25945978742 0x178e2f185a50c7e 0x171240fc1cb0379) (w 0x177e2ef88218cea 0x207e0fb881f03e9 0x1744411c23104d9 0x1aa22d5c5eb0b56)) (q (w 0xae22e8c28b051a 0xeb418748258ee6 0x20a611882ba904f 0x179a415c14f03cd) (w 0x53c23845a98b52 0x20b62ee86708bcf 0x16942eb482f856e 0xb8441785668b4b)))) (q (q (q (w 0x2408587eb0d6a 0x16043dc86dd0462 0x132a417c1030e12 0xc0a418c045008e) (w 0x12142a04833851a 0x20de26c84c4906b 0x15ea41cc1b103e5 0x9aa41dc51905ae)) (q (w 0x13642bb47bd8f7a 0x20064008516907b 0x195241fc3e30a61 0x194431f46559042) (w 0x15f412e85769043 0x7340e881f29083 0x21160bd81f29087 0x7da423c2530a61))) (q (q (w 0x18ba424c81f0092 0x206441445a58b4a 0x117c0a7819908e2 0x18ee33a863a8c5f) (w 0x117c23848198ba6 0x212e1d881389053 0x13aa426c3ad073d 0x19ac31e484f8a02)) (q (w 0x144425686578cae 0x214e2d482b490a3 0x1e3a42ac4910a09 0x215e4038387010a) (w 0x15f242cc1150db9 0x146c37a485b87ce 0x1b240ff869290bb 0x1b260ec82010d27))))) (q (q (q (q (w 0x20d2349c71f0d25 0x133c2b448358b02 0x2186241854890bf 0x218e04280230261) (w 0xcca432c44f0261 0x102420288678686 0x21ae00283ca90d3 0x18b2436c4cf09f1)) (q (w 0x1ca4238466b8cd6 0x1d0e3a1816a90df 0x1022438c3290741 0xc3a439c023004e) (w 0x2241ce487587c2 0x21e618f839890ef 0x89232ac6550a2d 0x1de4203487b8282))) (q (q (w 0x14240c284a28ef3 0xd3c187487d8a0a 0x12c1b4487f87c6 0x220e19584089103) (w 0xab2442c44f0b0d 0xf741874887827a 0x154412c85329113 0x105429f488b8a92)) (q (w 0x4f4110488d8a36 0x14642a442218446 0x223e24185508447 0x1282448c3dd0795) (w 0x224e2a4854d0312 0x160427d862908dd 0x60c0c285508c53 0x7d40fb81a7044a)))) (q (q (q (w 0x225e0d981f6912b 0xe8244cc8210961 0x1d0c141489b8112 0x440485f68e87) (w 0xf6c1e545f7860e 0x102444ec4071013 0x1e1e3c3813a913f 0xc0a450c3e30aed)) (q (w 0xd0c19845ab8b56 0x112c186844c9147 0x15240c4854c8897 0x11de23b8462889b) (w 0x14fa452c23b04fd 0x146c39dc5830e76 0x22a630b867a914f 0x17da455c583086e))) (q (q (w 0x11fa1aac35506b2 0xbfa456c34b0682 0xbfa457c58d05ce 0x13b23cbc5910f2e) (w 0xacc28b48b18706 0xffc1f648b38966 0x133c25648b58802 0x6c1a38030916f)) (q (w 0x142a1a3c1870037 0x120c28548b9891e 0xa54181854103f2 0x14140ea88b09177) (w 0x194430d48b18a16 0xd5c25984370c7e 0x240d381428c37 0xc3a31fc16502b6))))))) (q (q (q (q (q (q (w 0x19463f3850709ce 0x22f6129825d0599 0x22fe22b83290811 0xe72422c84503ed) (w 0x196a460c04b0086 0x230e30e85110c46 0x137e1af84df0985 0x23160af849308f5)) (q (w 0x183a463c17b02d5 0x160a340c5830d02 0x19d433d48c98cf6 0xc1a339c5830ce6) (w 0x13f42a445fd8bfa 0x183e311860e8ceb 0xaec33dc5a90d05 0x20b42b448cb8b06))) (q (q (w 0x176e2fa85da905b 0x17d62c1826d0d06 0x233620180250809 0x233e1ce80210731) (w 0x100a468c2e1056d 0xcd2466c8cd0666 0xe6a469c399119e 0x5aa46ac457066a)) (q (w 0x235e13e827f0046 0x11aa3a7c74f0b05 0x60c14048d9890a 0x2376055827e91b7) (w 0x125c23d817d0aa1 0x23860af847a91bf 0x17e418348e3892e 0x11ec01383308bf3)))) (q (q (q (w 0xcb424048e588f2 0x23a6247854891cf 0x1282475c35f11a5 0x17ec18348ed8302) (w 0x17ee311861c860f 0xd9a30ec67b0b05 0x19ee26284c3009a 0x18b230ec61d056d)) (q (w 0x22a421c462d8f8e 0xc5c1c547c78b06 0x23be19484029153 0x1e5a478c48f0a09) (w 0xa2c1814797852a 0x9fc011827c91e7 0x660bf801891eb 0x1e220bfc45b10ed))) (q (q (w 0x116c44d478988ae 0x34e06987de90ef 0x220a02cc0590fb5 0x116c43147db88ae) (w 0x218e03e88968fbf 0x2252396c58d0e59 0x166c000488380fa 0x16762ce80008b37)) (q (w 0x4ea000c5990001 0x16c409d45998b5e 0x16c62d9813a8b5f 0x4ea2d9c5b50275) (w 0x1a0c2c1413b8b6e 0x160e33f85828b6b 0x18922d6c6230b59 0x19b42ff45b78cda))))) (q (q (q (q (w 0x16ee33685ba8bff 0x16ba2dec66d0b79 0x199432e45af8cde 0x16c633285b08c47) (w 0x22fcc6650bf1 0x192c2d940018c96 0x166e310859a8b67 0x1672183c621060d)) (q (w 0xf7c423459d8bd2 0x18861c0884e8bd3 0x1f2a312c58d0ed5 0xd5c454464b8006) (w 0x199630b86008cbb 0x75409e84a30a15 0x2342336c87d09da 0xb7417f466f820a))) (q (q (w 0x1a0e1c185088cff 0x1d0a3b5c0490375 0x6ea3e5c0050156 0x211e16a82cf039a) (w 0x21f2427c7370bd5 0x11c1b4487d89c6 0x13b244ac39f0732 0x225e282850b03aa)) (q (w 0xb3a44dc20d09f1 0x38400448a9821e 0x213c18148d181ce 0x23e602281ba91ef) (w 0x1cc618187310a81 0x1d1247dc14508fd 0x18ec2564745844e 0x23fe0bd827c91fb)))) (q (q (q (w 0x10e2480c665086d 0x23f430046158c2a 0xb3408a82409207 0x17ec318490585a2) (w 0xd5c18b846b086e 0x41430a8566920f 0xcd41cf461585c2 0x242e02380031213)) (q (w 0x10e2486c8d306d2 0x243e2b3866f0a1e 0xd52488c01f0011 0xc1c31b49138626) (w 0x18de26c867a860f 0x12262d786350911 0xfc425688210c19 0xf0c1ab831708be))) (q (q (w 0xc03f89088b5f 0x185622086148c6b 0x239227ac74f09e9 0x1374283474f891e) (w 0x245616f86769213 0x243e2208105121d 0xf2c3e5c0b10f95 0x246612e857c922f)) (q (w 0x10da48dc7f30c31 0x120c28248c39186 0x22ae1ab88aa923b 0x161a48fc3790985) (w 0x364202492188b2 0x1114187492388b2 0x167c32449258886 0x22861f088a0924f)))))) (q (q (q (q (q (w 0x101c20180ab0795 0x134e32384d29253 0x144a495c49108f1 0x15642c3492d88ba) (w 0x24c62328478925f 0x24ce1a283410a09 0x24d6284834b0a0d 0xdb61b8836d0715)) (q (w 0x18e249bc311080d 0xd1423d49398b3e 0xbbc0dd493b8902 0x2474235493d85aa) (w 0xb441288240923b 0x1dd24a0c2d5127f 0x9fa4a1c349069a 0xc5c1f84945815a))) (q (q (w 0xc2c1a08928928f 0x252e1de85149293 0x20ee39d883b05fd 0x6862d885bf0341) (w 0x11ec23c802702d1 0xa0412782428b7f 0x39c0b3894d8506 0xc9420e8406929f)) (q (w 0x254e205854c92a3 0x12641874955850a 0x107420c830e92af 0x256e24a847892b3) (w 0x257623c834311c9 0x10962128423061d 0x1c861f0837f0e41 0x257e18584991115)))) (q (q (q (w 0xc024b0c2df05fd 0xa642a5496385be 0xbac2bd49658a4e 0x2b412049678a4e) (w 0xd2c445496985a2 0x16f40cf496b8616 0x1fcc288496d8b32 0x8fc141496f8cfa)) (q (w 0x1384179857c92e3 0x15542c349738aaa 0x25de14e855092eb 0x60c2a84979892e) (w 0x25ee26c849b0a0e 0xa024bec4590805 0xb6c2cc497f88e6 0x251e1e189469303))) (q (q (w 0x237c2df46818d02 0x139c10c850c9307 0x261e0eb857a930b 0x243a4c4c4e50af1) (w 0x136c187490f85c2 0x263619484789317 0x263e1cc834311a5 0x11aa4c8c1cf036d)) (q (w 0x14a42a6499388be 0xcac3a38406932b 0xc2c29288928e8f 0x265e1ef830e9127) (w 0x5aa4ccc4630985 0x148a4cdc49b091e 0x267628885170492 0x20f24cfc0a9059d))))) (q (q (q (q (w 0xc7c49449a18aaa 0x1141ce49a38616 0x269e1858448934b 0xe624d4c37910e9) (w 0x39420249ab868a 0x26be1bd8504935b 0x1e261d4848f0f12 0x209a4d8c35f0731)) (q (w 0xeb443c49b38752 0x23ae18488ea90f3 0x13644a188a1061d 0x26d60c1850a9143) (w 0x225a4dbc31f1129 0x35c13f49af935e 0x22261bc88889373 0x12ca11bc5cf046d))) (q (q (w 0x59c47345cf833a 0x26f640488be9377 0x26fe05780a7117d 0xe7a32dc60f0cb5) (w 0x270e03c89c188b6 0x256a4e2c0790739 0xe0418743218642 0x271e1bd839892b7)) (q (w 0xfc24e4c3c307e5 0x18241fb49cb8786 0x273e1e189cd886e 0x9f24e8c5a70571) (w 0x250c44a49d3844e 0x15324a1c3090686 0xf8c2a549d58a4e 0x15dc390854893af)))) (q (q (q (w 0xd5c480865c93b3 0x276e30386409203 0x14124eec5a90571 0x11aa4efc30f0706) (w 0x123c23c45a58b4a 0x278e2cd866093c3 0x138c2bb85430a09 0x279e1f1853293cb)) (q (w 0x9f414080e10485 0x27ae1be805a93d3 0x101a21cc1050871 0x16f40d149ed8656) (w 0xa5436b45bd8b32 0x27c60d882d493df 0xcac20383db0e95 0x6d416a49f38fb6))) (q (q (w 0x27de09a86ac93eb 0x27e614882e305fd 0x27ee0fd81fd0b31 0x27f616f882512c5) (w 0x27fe0fd81fd0275 0x1542500c35f0e5d 0xd1e00d83470316 0x280e168825105a9)) (q (w 0x7ca502c07303e9 0x140c0fa4a07842e 0x8440f94a0988e6 0x24c624789309417) (w 0x2836422816d03ed 0x15f2507c2510af5 0x85c0fa4a118aae 0x28560ad847a9427)))))))) (q (q (q (q (q (q (q (w 0xfc250bc089073d 0xd9a304c43d0c12 0x286626584c506f6 0x10ae215830b0859) (w 0x10b610084850e61 0x12142a0873d08dd 0x6040b64731852a 0x286e0ad81f08e7b)) (q (w 0x287616880ad0599 0x1a8250fc1d10a11 0x288614587a90842 0x2472511c4650901) (w 0x19ac236491d8e7e 0xe62513c63d144b 0x13342574a29875a 0x204e40985109457))) (q (q (w 0x9022a7c5190a9d 0x8443f04a2d84a6 0x17340f14a2f827a 0x289e0a28a269463) (w 0xee2519c8b70e11 0x2244034a3586ee 0x28e612882f6946f 0x9e416a4a3b83a2)) (q (w 0x1e663cc8302947b 0x1f640fb81f9028a 0x1a8400487b10516 0x3a406c80e30d9e) (w 0x7642c080c101d6 0x1f6a3ecc807146e 0x45c004832b113a 0x1d843ec813110b2)))) (q (q (q (w 0x1b744038a37089e 0x28fe07480088fb3 0x1d82520c0a90011 0x4f40de4a4381d2) (w 0x12440f8a0d02da 0x1fdc1cf4a45941a 0x1cbc09c47f790ee 0x212c382472f81fe)) (q (w 0x11c43928667106a 0x1cbc4ac870708be 0xc440a2844f0726 0x1d8440383290e02) (w 0x1c9620580ff050a 0x4e40a1820f0129 0xc341be842f0532 0x6c392839d06d2))) (q (q (w 0x56413f840501fe 0x291408580ad015e 0xcac194831f0012 0x1f6415788070fee) (w 0x113c51b81310ec2 0xa7c09c401b8e06 0x9fc3f1854a86fb 0x1284314872b06fa)) (q (w 0x4021bec1f90e0a 0x106c05bc0b7052e 0x1d3410881390286 0x5b4380802f06fa) (w 0x211418883290126 0xe8c3b7887703e6 0x434460804b0092 0x51400d8003000e))))) (q (q (q (q (w 0x1d843ec82af100e 0x21242278a370262 0x113c09887d9055e 0x1404263401b946e) (w 0x5141d1837d08ee 0x5b438080930622 0x21dc0f988450652 0x12c02488630ede)) (q (w 0xc003810d1182 0x1d843ec82af100e 0x6c2278a370262 0x2564398870686fb) (w 0x4e410b8a010e0a 0xc4420580ff0d42 0x283413f8409080a 0x42c05680af0e02))) (q (q (w 0x201c2c08009137e 0x6c22781310ec2 0x28dc0f9814506fa 0x1cbe3bc839e8e4b) (w 0x20d619587db10ee 0x16041d887310e09 0x106435087070272 0xc440a2844f01a6)) (q (w 0x1cac31447318816 0x1a3409c820d0842 0x1d3418787051402 0x51400d83a30e62) (w 0x10144df87010216 0x2bc204831f0622 0x4c41be88350012 0x1d84403844f146e)))) (q (q (q (w 0xe74260858686fb 0x20d400d872506fa 0x113c51b88070ec2 0x15544fe870886fb) (w 0x7dc0fc818f0b0e 0x40c00d837d03ea 0x28dc2c0844f0262 0xa2c2d5401b8fb2)) (q (w 0x3042c081f503f2 0x3ac36780d90d42 0x28dc3ec801b0ec2 0xca4414870086fb) (w 0x13438188770622 0xc0c0fc81f30366 0x175c3ca873f0bd6 0x3042c0828b04de))) (q (q (w 0x3ac36780d90d42 0x290c3b080e30012 0x51451b88070036 0x70c405401b86fa) (w 0x16ae0d7894086fb 0x20d2314c1630501 0x21da392c08901d2 0x5f4026816d0652)) (q (w 0x1cc604481f503e6 0xe74194804d1419 0x140c2a447d9873e 0x12040c081689053) (w 0x8c4135483588f2 0xc0c2f587951097 0xae24fec14f0b02 0xb741804a018bbe)))))) (q (q (q (q (q (w 0x288651086ce946f 0xcac3ed83db080d 0xa2c0ff89fc8657 0x1c141d8868c93fb) (w 0xada521c20103fe 0x264426147bd8f7a 0xca424049918996 0x2926250854a948f)) (q (w 0x9fa525c3291069 0x5ac09f817d0486 0x8043614a4d929a 0x20b43e04a4f8036) (w 0x293426386cf099a 0x1c243f582e108c6 0x40c00d858112ea 0x1ad402580490242))) (q (q (w 0x113c08b86dd021a 0x18bc367482d8012 0x1b0c0908103149a 0x202a528c6dd0036) (w 0x1c0a529c1510292 0xe84188882d14a2 0x12c08b88710e02 0x1c02416c44f0012)) (q (w 0x18be00d86c30c5e 0x1a8408e80f304d5 0x178421085ad0b46 0x19bc3df87070bca) (w 0xb8441782310a36 0x1014081855d0882 0x1b0c0a78121089e 0x25d438440f38036)))) (q (q (q (w 0x1b3c317870301e6 0x1d0c38081030d6a 0x113c20483110036 0x42c05680af0242) (w 0x20b400389bf10b2 0x15e41c1844881e7 0xcac435411d8af6 0x113c09080f30fb6)) (q (w 0xb86101868681e7 0x2192220c2310a29 0x16043cc45ad81e6 0x1d94367814f149e) (w 0x6c361844f01e6 0x364350828b0182 0x113c07987650d9e 0x178622780f30262))) (q (q (w 0xeea2f2c463098d 0x17340f0462f86fe 0x1e6610088f28cdf 0x243dfc36308c9) (w 0x1d94074883501c6 0x21c400d832901e6 0x20b622785e10e02 0x22fa417c01b0d85)) (q (w 0x21c41cf882d0ef2 0x113c2f087010652 0x21c439788be8bc3 0xfec3a5472f8652) (w 0x1da441343fb87b6 0xd841ce4769873e 0xca418f874d061e 0x176c3d047698ed2))))) (q (q (q (q (w 0x1c040a7846f0c66 0x1d9436783110652 0x304417844f01e6 0xad23bcc4830b5a) (w 0x8c438082d70bc6 0x156c0cc88350afe 0xf7c1ee870308ca 0x100c1a9836309fa)) (q (w 0xabc3bc83a1073e 0x3cc3b286cf0036 0x242c38769105e 0x1c142d680e901c6) (w 0x9ba2f1c44f0bc2 0x1cfc2eb87798516 0x1c040a7845f08da 0x156438184651496))) (q (q (w 0x6c24185e30dba 0x20bc07987650d9e 0x161c06c86a10182 0x178e22785ad01d2) (w 0x1e9e14285510f4d 0xe741d889fd0d19 0x1f5449783630dba 0x11c4413c82f089e)) (q (w 0x53c13785d70e7e 0x23bc20187010622 0x1da4060882f07be 0x1c1407180090b0e) (w 0x1a842f187a70bc2 0x1b3c2d680e901b2 0x20b6079844f0eca 0x12ca40ac5551029)))) (q (q (q (w 0xc440cc83a106a6 0x117c2ab84710dba 0x263428d87010e12 0x1c0c417844f08ca) (w 0x1c04194847e90b3 0x21964178145029e 0x1efe43887bf1495 0x100c1de88590a21)) (q (w 0x1c1c3ea84710622 0x208439f882d0a92 0x9bc2e988110bae 0x178c3d380c110ca) (w 0x161c3df87010d9e 0x16b407480e30012 0x113c00d80f30eca 0x8c441388028f4f))) (q (q (w 0x1e9c49788150dba 0x1c1c43287bf0e02 0x6c2f1882d0a92 0x30407987650d9e) (w 0x242c380d90d42 0x1c142d680e901c6 0x21622f1c44f0bc2 0x199c29f85410906)) (q (w 0x175c3ca873f1042 0x20bc2c0814f04de 0x1c1c147840b0182 0x1a842c387690832) (w 0x3cc3b286cf01b2 0x38c00483a106c6 0x16b42f183ff01d2 0x17862f08705089e))))))) (q (q (q (q (q (q (w 0x178438084651495 0x178c1ff83a106c6 0x113c07987650036 0x16b407480e30012) (w 0xd341a2840681e7 0x178603281e48b5b 0x219a079c0f3100d 0x178e20484050042)) (q (w 0x10b23b4c40b126d 0x12023d3c581052a 0x1e9a3dfc01f0042 0x34c20286a10816) (w 0x20bc093844f078e 0x3ca3d3c0f310ae 0x21bc415480390ae 0x1dbc4db4815829e))) (q (q (w 0x62428548278612 0x1e9c15687050306 0x209c4ac830f0e0e 0x101407f823b072a) (w 0x201c04287430162 0xa0422788030036 0x1c0418888150d9e 0x3cc0938061105e)) (q (w 0x20b602c81428f4f 0xc342178139053a 0x2c420280ff0f4e 0x1d0c140823b0146) (w 0x6c18888150d9e 0x21403c812300c2 0x209c380882f1006 0x113c0798127100e)))) (q (q (q (w 0x20ac11886548147 0xef405887430d9e 0x113c2ad80a30812 0x21409380610036) (w 0x221440180f3100e 0x20bc0cc82af0e02 0x1c0c380845f0e06 0x48e0ff81e48147)) (q (w 0xc4423886330b9a 0x1b3c204814f0cab 0x184227823f0162 0x1e4346882f024e) (w 0x19523d3c0f3100e 0x201c03c868d00c2 0x1956417814f01e6 0x1c141d489c70a11))) (q (q (w 0x20bc22781f90406 0xc74062826e902b 0x152c2ff86a1050a 0xce438387ad0842) (w 0x146428d85210906 0x19ac288847108da 0x17142e388110b46 0xc3c1b5881503ca)) (q (w 0x102420383bd07b6 0x1d0c367814f0caa 0x155c384845f0f4e 0x1c0c41380a30dba) (w 0x6c417868d0e02 0x113c093806107de 0x201c0428079070e 0x28e442880301e6))))) (q (q (q (q (w 0x205438287e7061d 0x1a3441781f90406 0x10241ed880700f2 0x113c0798127080e) (w 0x1cd42f58962818b 0x1b3c0a780c503ca 0x160420480b10e86 0x113c09380610036)) (q (w 0x201c4178803010a 0x1554384870101e6 0x258a18ec5590dba 0x1cd42f5852183fe) (w 0x1e4346882f0b02 0x156436e85550e12 0x201c07988850146 0x89c21882b68bff))) (q (q (w 0x1b3c26687430ad2 0x53c26385dd0f46 0x7940c785eb0bda 0x7fc40b82df0a42) (w 0x1b7418e83970bfe 0x1a34380870908c6 0x28c2aa8559105e 0x49c030801b0b02)) (q (w 0x3cc403808500f2 0x200427d40a3910a 0x1b7436787050462 0xa0c06283a30752) (w 0x119405889b10ab2 0x2424185ad061e 0x101c1de83db08ba 0xca445f848108fe)))) (q (q (q (w 0x49c2c088850146 0x201c042807f089e 0xca406240a381e6 0x24bc36e40c5900e) (w 0x117423285170462 0xca400d8261106a 0x201c04288bf077a 0x1714408844f024e)) (q (w 0x28c0a280c503ca 0x3160798061105e 0x1b3c13f82850be1 0x18445f80b1018a) (w 0x1fc0518009028a 0x1a344178127010a 0x316079880700f2 0xc3438385330a95))) (q (q (w 0x142c38284ef090a 0x1c0c4c884c70aaa 0x514238846f08be 0x6040be823b0e02) (w 0x4f411f81b702f6 0xe54188846302d6 0x1d0c0588409072e 0x2400d80c502de)) (q (w 0x113c042807f0146 0xc760798807024e 0x794101850b0e09 0xe5418e86330b9a) (w 0x6040bd80b10812 0x3140b7816b0e86 0x18400d882f0d1a 0x28c004814500f2)))))) (q (q (q (q (q (w 0x49c403808500fe 0xb3a00dc44f01e6 0x1c07740a3927a 0x234409840c58006) (w 0xad40a289d281e7 0x5be2e685a903c2 0xa0413e80e71481 0x10c60a78700863b)) (q (w 0xe7a290c3231099 0x15a61d68897068a 0x1d822c0c48f08f5 0x117c257401b8036) (w 0x17b623285be8b5b 0xda22f8c7e71315 0xd1419a45ff86f2 0x19561a183348c67))) (q (q (w 0x14123b0c45f0a25 0xdec26547a78932 0xc5c1c74801898a 0x201e1d384fa9007) (w 0x1ad2218c4310d9d 0x4fc524481585ce 0x20ae0c1854a902f 0x1c6a417c4dd0989)) (q (w 0x214c2da484d8b26 0x170242bc2df10a7 0x67e0cf85c18b36 0x2442332c6650719) (w 0x21660f981f10086 0xb42432c2410595 0x287442c4867822e 0xf9c298486b85a2)))) (q (q (q (w 0x13b2437c57d0af2 0x2216283850b0702 0x23ce06781150261 0xb3a488c1370449) (w 0x2249bc1310b0a 0x248a49ec07d0106 0x734167498b81fe 0x24ec198499185aa)) (q (w 0x26fe12a82cc936f 0x271e0c1817d03e1 0x14c24e9c2ef1209 0x6a440f485b90b6) (w 0x139451749fd83ee 0x6a427084c49493 0x210c16844e18aaa 0xc2c1e54a4f834a))) (q (q (w 0x26fa528c4070666 0x216c29749bf849e 0x216e3dc86dc8a5f 0x29562f181630115) (w 0x11ba528c80914a1 0x2c41214a578e7e 0x253e002894e94b3 0x253252dc24f0505)) (q (w 0x119423d4a5d82c2 0x298626c850694bf 0x2272531c3570715 0x2862439c873004e) (w 0x21cc004489d8ab2 0x1c40044873822e 0x47c09c4a6580d6 0x29a6010813094cf))))) (q (q (q (q (w 0x29a2535c08b0261 0x2192534c45901d2 0x1b42054c2cb0152 0xb240fb4a6d88be) (w 0xe0c27542c98b0e 0x22760d8889c8707 0xe0e2bc83830af5 0x29be3df816503e9)) (q (w 0xeda538c55914bd 0xede1c0834b09fa 0x290400e802303e9 0x24941bf844894e7) (w 0x15f43b88a7587ce 0x29de0e681cf0b0a 0x23b253cc1a9105d 0x29ee2a5854d069a))) (q (q (w 0xf8c18588ed0aa1 0xee253eca7b0a66 0x7540f84a7f861a 0x1140de4a81839e) (w 0x4f44e38a8383ea 0x13da4e3c18302fa 0x1e741c54a85890a 0x246441e43f187e2)) (q (w 0x29d42be483d89b2 0xbac2bc49198af2 0x213a53ac5570a4e 0x9542a54a878036) (w 0x10ea544c5270afe 0xed41874a8b86ae 0x204e409846a951b 0xf2c49480050665)))) (q (q (q (w 0x162c26784f4951f 0x2a460cc84ae89eb 0x792549c49708f5 0x23541ce4a958b96) (w 0xcd41bc889491ab 0x15fa54bc58511a6 0x160a54cc92505e6 0x12923a0c45f0e82)) (q (w 0x10543504a9b8696 0x296254fc707153b 0x15b42c34a5984a6 0x128428181f29543) (w 0x5644f44aa38696 0x2a7c37b4aa5827e 0x2aa61ab8716954f 0x1f8a555c25304f9))) (q (q (w 0x23323f1c27f015a 0x7c2556c403068a 0xf7c1e54aaf808a 0x1f6604087d89563) (w 0x17c2557caaf03e9 0x1544442854b07c6 0x272432d85168be3 0x6040fa465b8786)) (q (w 0x2a8c1cf4ab3830a 0xc242b44aa38c66 0xc241b487228ad3 0x2ade24d8884956b) (w 0xd1620183450aa1 0x1f5a3f2c0e10fc9 0x8f449b4ab980fa 0x15445534937822a))))))))) (q (q (q (q (q (q (q (q (w 0x14ac1874abb8816 0x18860ea86208a57 0x27aa448c0af1121 0x155c4b340418082) (w 0x1d9622c876492cf 0x1bda438c45710e1 0x115c47749eb953a 0x258e2c6896291df)) (q (w 0x21b24c2c3b31309 0x115c43c486d8b16 0x2a761d687a690f3 0x1ff2195c4570655) (w 0x162c42f47fd8b12 0x217e22889c88b17 0x20f24e4c1a91415 0x114c32e483d8aaa))) (q (q (w 0x25261a489488cbb 0x1d1a4a3c453128d 0x115c4d1474788ae 0x250e1a489429347) (w 0x1c924fcc58913f1 0x161444f472588ae 0xd1620e8344913f 0x1a02450c5551141)) (q (w 0xc398468188a6 0x1f6600187d88e63 0x1cba413c457104d 0x4f455b472f88ae) (w 0x229e2c488a6956f 0x1e0230dc4530c35 0x114430447818b1a 0x273622889cc8c13)))) (q (q (q (w 0xfc255ec45b0fed 0x7c52a43f188aa 0x241e22a890694ab 0x272a45dc5911175) (w 0x10744d149cb88a2 0x1f6622b87d89347 0x1e622d5c0070b55 0xfe41fd47998b26)) (q (w 0xfee22988aa87f3 0x2af2455c4551201 0x163448a49018112 0x27ce22b89f2922b) (w 0x273a42bc58d10ad 0x11542d749cf88a2 0x10b62c9842c8b5f 0x13aa551c8451545))) (q (q (w 0x117c23644eb839e 0x2b060e781bc957f 0x2b02561c4bd009a 0x2292560c1f1155e) (w 0x5140fa4ac581c2 0x120c4844ac780c2 0xd9e1bb83669213 0x5aa564c25104fd)) (q (w 0x1192565c243000a 0x49c1404acd8352 0x58c0ac87e0959f 0x2b3e56781f495a3) (w 0xcd23f1c7e30261 0x165a569c901156a 0x12442c4ad5809a 0x11ec49d84a495af))))) (q (q (q (q (w 0x2b16562814295b3 0x6da56dc15f13d1 0x6de26284c3009a 0x152a245c9390915) (w 0x2142904add891e 0xc740b080088a43 0x1a341d386ea95bf 0x2b8e121827a95c3)) (q (w 0x2b962a5825304fd 0x2b9e262880109dd 0x1202574c0e71299 0x3844a249b7936e) (w 0xc1b18596928b 0x23444a287ba95d7 0x3840984aed95be 0x2bc642f86f695df))) (q (q (w 0x11ec4db850302fd 0x2bd61ab84b295e7 0x2b7a57bc45910d1 0x6c44354af9800a) (w 0x2bf61ef840495f7 0xc257fc1a903e1 0x1ec04a435186a2 0x2c0606f827e80f7)) (q (w 0x21ba581c4b70a0d 0x13942be4b058aae 0x13942978988960f 0x2c2e11c81429613) (w 0x25b2586c3df0a65 0xd2c4d5496d8386 0x156457d49ab8942 0x1ce03981f695f7)))) (q (q (q (w 0xa02088c1110595 0x2c2c13f4b0f804a 0x15e2588c02302ba 0x15642624b138aae) (w 0x14be2978b12962b 0x17a62f488910af5 0x1014204834310e9 0x22464df890490eb)) (q (w 0x2c5e00f801d0501 0x2c661a583490aa1 0x1312299c2390a65 0x9fa573cae703aa) (w 0x58c13e4b1b81ca 0xa040af8b0a963b 0x194c3fe4b1f84fe 0x162433987fc8ca7))) (q (q (w 0x1ff64f385508ce7 0x32439c4b218a96 0x18a239cc28f082a 0x1345794b2381d6) (w 0x2243e481f5103e 0x11944a78163136e 0xa6414e814295e7 0x155c17582ce964b)) (q (w 0x1d743038390964f 0xa6c0ac82809653 0x1bb40a786cc9657 0x1ca639481e4965b) (w 0x144a597c23b04f9 0x195e22f8a910cae 0x195a41bc555106d 0x123c2df46578462)))))) (q (q (q (q (q (w 0x2cce1ab86ea9663 0x53c548881904d5 0xc1a40cc23108be 0x5dc246836f07a6) (w 0x12cc28b85130672 0x20640f0846d08e2 0x1cfc3c6845f0332 0x174c40885d71042)) (q (w 0xc1e0a7823104d6 0x174e004816d155d 0x175e36581990da5 0x53c0f085d51095) (w 0x1b7438187010332 0x172c1c645d58d9e 0x19bc2da45cb83c6 0x20661d8850a8cdf))) (q (q (w 0x7940f0803706f9 0x2a46100830086fb 0x9c259acb110501 0x149c3e1422f845e) (w 0x4a413f4b378f0a 0x1baa59cc25904a6 0x168c3d04b3b88b6 0x1b7409282ce8f43)) (q (w 0x19f43f985150462 0x2cdc22c86f70786 0x161400d8b390d9e 0x2ce612e82530a32) (w 0x2cf60998a370d69 0x254a220c3c30881 0xd5c38549538a32 0x2cfe1c7838d062e)))) (q (q (q (w 0x1d8c369814f0e15 0x60c10f4b4183ca 0x23de14688f69687 0x2d1655c87e515bd) (w 0x221a5a3c077140d 0x274421d48878282 0x239e0b288e68877 0x7840f1800f02ad)) (q (w 0x4e009815482af 0x55623d8ab315b1 0x55e2cc85bb02ad 0x274617782eb0285) (w 0x20c45a4c1b303e5 0x2cbe59789e89697 0x12ba3ebc06d0fad 0x2040f94b4d9042))) (q (q (w 0x2d463df89b6969f 0x2d4e043816103e9 0x134a549c15b1525 0x73c44244d38b62) (w 0x27742da45b18eee 0x27761088142910b 0x176c4254b55842a 0x2d6608187ba96af)) (q (w 0x1872403c20d100d 0x24d44924b5b8036 0x1cf25aec4e50afa 0xf4c291473d803e) (w 0x16ee2dd859887a7 0x138c24d84250aa1 0x14644a54b5f8546 0x2d8600d85b49297))))) (q (q (q (q (w 0xc0a5b1ca8705fd 0x2d960fc8a87950e 0x1f0230ec2310c39 0xe722eec5eb0bba) (w 0x271a317c7230c5e 0x24525b3c18914c2 0xce42464b698402 0x20625b5c46d08e2)) (q (w 0x66442948198906 0x2db6271830e90a7 0x145a5b7c5251365 0x11841e9c51307a6) (w 0x16642cf85b70cc6 0x215645688548b6f 0x14220c8c19103c1 0x126c0a14b7189b2))) (q (q (w 0x72c0ea84c896e7 0x142c273895696eb 0xecc54649578a12 0xad25bbc957151b) (w 0x8640a14b798332 0x2abc5394b7b8436 0x29ce0b1862904fa 0x2df653d825314f9)) (q (w 0x2d9a5bfc2550af1 0x9645bf4b67842a 0x2e0622f851696ff 0x14245c1c9351231) (w 0x2e1e2318836970b 0x2e2621f82d70afd 0x15325c5c28516c9 0x259429384a1069a)))) (q (q (q (w 0x23860c488e0971b 0x135a493c92709ad 0xed42854b8f86de 0xd4c1cd44918922) (w 0x2e4e22d85869723 0x12ca3a8c4850ea1 0x2e5622f88c90c76 0x2e5e2cf863916d5)) (q (w 0x2e66128825504f9 0x28060cc8a010ec5 0x78a2f8c5f10a0d 0x1ab25cdc1ff00ca) (w 0x74417b4b9d851a 0x2e861e1881c973f 0xbda5d1c1ff1065 0x2e9616782d5039a))) (q (q (w 0x1e025d3c1cf05a1 0x7d436147818a36 0x1840a281df1753 0x8241814bab83f2) (w 0xb9c3584bad8512 0xb4451c82d4975f 0x6c40394a398362 0x75c0e8877680e7)) (q (w 0x2ece04381f69763 0x1fcc1f989530a29 0x1d7433e82850c1e 0x7fc33b49538bea) (w 0x2ede1e183fa976b 0x293c5db8a390e05 0x1fac1738bb50d86 0x4cc09286eb0d6a))))))) (q (q (q (q (q (q (w 0x1e142c2812b08b6 0x28e609b868d0e12 0xaaa1f3c3e70a65 0x10a25dbc7370bd6) (w 0x15342a583e1069a 0x2eee21485509773 0xec424d821b0a15 0x2efe10781f2977b)) (q (w 0x27bc34d4bc1834a 0x5640fa49ef8ba2 0x80433b4bc38426 0x149c150854c978b) (w 0x2f260a7879a978f 0x50a5e5c17b0b7d 0x2f3613f829b052e 0x16140a081cf12d1))) (q (q (w 0x1c0dd8a1c92d3 0x25a41c185270482 0xc5c3a049698b0a 0xbbc5d34bcf829e) (w 0x2f1c1204ba78b0a 0x6ec2718007084a 0x2e9c2c282d112d2 0x7fc03285c292d3)) (q (w 0xc0c13381e48b87 0x254c2da85f30b9a 0x7fc36782270786 0x63c2e145b580ca) (w 0x16d416782d505ae 0x49409b86eb0d1a 0x16d6361845b0b0a 0x72c2928b8312ad)))) (q (q (q (w 0xbbc5d382d11312 0xbac4b445c38b0a 0x170c5af84d90286 0x18142648b3e92a7) (w 0x228c32c82bd08fe 0xf0c00285151232 0xe8c58c8a3502f6 0x141c2a882410a32)) (q (w 0xa8c24d854b0a0a 0x89c4a98a750286 0x170c37583ef0b0a 0x2bc413282fa8cb3) (w 0x182c2f583c30a2a 0x1cd428c840b1022 0x152c2a885c50b8e 0x63c151849b03c6))) (q (q (w 0xb3c16a82d713a2 0x7fc03287050cb2 0x1bac367868d0b26 0x116c2c28125026e) (w 0x16d43618a3907de 0x16d61778b068a2b 0x1a12297cba70a5d 0xbfc0ff8695051a)) (q (w 0x2edc34645c58602 0x1b0c09b85c78f52 0x2cd228ac5150f86 0x1e6a32cc29f01b6) (w 0x1bac34681ff00ca 0x1e6e0a286c30e6b 0x266c0bd8b5f0a0d 0x1c142e186590286))))) (q (q (q (q (w 0xa0411c879b0b26 0x494094813704fe 0x145451c845b053e 0x161429781428b87) (w 0xa6c14b814305de 0xa040a287348a5f 0x49409481370a5e 0x14543618a3908b6)) (q (w 0x241228ac5c30f86 0xdfc1dc452f8b0a 0x1aec173871a8b87 0x1cd62ca86448cb3) (w 0x1bda3cdc7ff0aa1 0x145628a890588b2 0x2ed24a9cb0b1799 0x1b74384868d05be))) (q (q (w 0x213c59e49698f0a 0x1b0c36e868d03fe 0x1ca4237484f8a2a 0x120c3808317029e) (w 0x1ca626c877511e2 0x26260a78a951005 0x14643e087f50881 0x2624380848f13b2)) (q (w 0x1c0c26c87290746 0x7fc16e81051402 0x1a3438286b500ca 0x164c09986eb0d9e) (w 0x16144b4884f0dba 0x116c28a86f70d86 0x171c3614729826e 0x171e09b87290f86)))) (q (q (q (w 0xada394c2f3160d 0x7fc03281e50bbe 0x1a3416e8bb48bbf 0x1b7409981370d6a) (w 0x15423fac5150d86 0x9f447a80fb1336 0x177a427c29f04fe 0xa043468105028a)) (q (w 0x4a409b82dd0dd6 0x89c09986b508b6 0x164c14f8705109e 0x1b0c3fa87c30dba) (w 0x28d228ac5c70a2a 0x13642648b71126a 0xa1414045c78b0a 0x177e0f28303028a))) (q (q (w 0x154228ac4590a29 0x6ac16847f5891e 0xbfc3ad8658909f 0x50c5858b268cb3) (w 0x1614176884e92d3 0x26261778142909f 0x1542500c2530285 0xc1994a358936)) (q (w 0x17262e481e69473 0x2a562c8820111ed 0x11ea583c5931789 0x286259ac18902fa) (w 0x3540044a198b0a 0x28d61518a34967b 0x1af2174c2e90285 0xa343794b5f973a)))))) (q (q (q (q (q (w 0x66457a4b838d9a 0x2e9e1e18516973b 0x8c43de4bb58462 0x41c084859a8f7b) (w 0x2f360e58142978b 0x53c55f4bd1830a 0x1b940cc871497a7 0x23ee24788fa97ab)) (q (w 0x2f5e37181990e25 0x15ea170c2e10dc5 0xa644ea4bd99772 0x2c7e58f8b7c93ab) (w 0x6da5edc5290851 0x14404a41b789b2 0x394076800897bb 0x25340138a4c97bf))) (q (q (w 0x4fc56d4be18f96 0x2f8e194840695b7 0x10ba3bfc7370efd 0xd0e20284090686) (w 0x14c25f2c4850efd 0x228a57ec83f15fa 0x2292451c02507fe 0x9c0b540d181a2)) (q (w 0x235c56589e8914b 0x240b3831c9597 0x2fa603f872e97cf 0x22025f5c07f0261) (w 0x62c1a8488186f2 0x113e227851486a3 0x213a28ac45b0a41 0x116c50b41138226)))) (q (q (q (w 0x200e22a88028a43 0x201a427c45314c5 0xa6457248078b26 0x1d6e2c9875a942f) (w 0x6da531c58f1509 0x155c05141b78aaa 0x2a1612a8ac88147 0x2cfa564c1411611)) (q (w 0x11545e74ae588a2 0x174e09e85d288ab 0x2b4a584c4531651 0x114c5454ad388b6) (w 0x25ae1a4896a88a7 0x196a545c5911745 0x164447b445188a2 0x23de10c8b768cb7))) (q (q (w 0x29fa594c2f316b9 0x3ac4394a7f8616 0x2cfe0e7814290e7 0x6ea5aec4e50a11) (w 0x41435c4b778396 0x2f3e26787029747 0x6645eb82030d21 0x2fb622f84508407)) (q (w 0x1c1c38487eb0ce5 0x2fc61d3880297df 0x225f9c1050d6d 0x58c56c4bf5847e) (w 0x6000823697ef 0xe7211bc08115d5 0x235a0f5c5e503d6 0x2a0c0f848ff91fe))))) (q (q (q (q (w 0x2bae11f8b1a9507 0x7c45fcc1a50285 0x1b45a44bfb84e6 0x10b614a842c80db) (w 0x2ff611f80e50e85 0x17941ce81d50fdd 0x6cc1b1808103e6 0xa0c058894c97ff)) (q (w 0xb4417789689803 0x1dc09c4c038aae 0x300c0d58968980b 0x300e5fa82ce92d3) (w 0x1a52603c5550995 0x1f43b24c09826a 0x303606b81389817 0x17a1f5c3eb023d))) (q (q (w 0x1344d2405f8752 0x2e061e18b80934b 0xc3a528ca5110d1 0x734564487d90fa) (w 0x303e2aa81b7106e 0x21f2608c1330fd5 0x15fa43ec30d0752 0x304e121825304a2)) (q (w 0x305610a815903e1 0x20ee39b85eb1075 0x305e41b81cd036d 0x283a058c0b111b9) (w 0x26cc1cc48dd84a6 0x12c02185968733 0x283e22f8af48087 0x8923a2c745056d)))) (q (q (q (w 0x21c40f4c198306 0xf2c3ed4c1b82c2 0xe7a195c32b000a 0x2f408f4c1d808e) (w 0x308611f80a2983f 0x2f72329c6531039 0x6c410e481d8432 0x308e10084f697bb)) (q (w 0x204a470c8e115b5 0xc1b4481388be 0x309e03e81f6984b 0x162a3c0c2e70f01) (w 0x201c36a458b85ce 0x2572614c6cd0d0a 0x72c5ee4c2b891e 0x14242628505030a))) (q (q (w 0x2f760bd8ab6898b 0x30b6598848f08f6 0x2832617c6750afd 0xda41d04c31835e) (w 0x1cde00d87369867 0xccc010801d080d 0xcce0758765080e 0x172600d814f0b91)) (q (w 0x2dd4341c37f0d05 0x126c4bb4c3586f2 0x2c0614f8b00986f 0x101a5e7cbcf0e09) (w 0xccc07581191472 0x41416e843a8233 0x1c0c35a8b330332 0x85c24843338036)))))))) (q (q (q (q (q (q (q (w 0x28e626c89348877 0xbf24d3c309134d 0x27bc18142fd8402 0x2ebe5d786f49873) (w 0x30ee347814f0d09 0x1202502c1651409 0x1c2261ec32f02ca 0x16344264bcf979e)) (q (w 0x7e416b886a909b 0x1f1a435c30305fe 0x301409847c78036 0x30fe24d8504980b) (w 0x6c1ab8665086d 0x1bce42e86f28ccb 0xfd221bc01b086d 0x6c1fb43f58036))) (q (q (w 0xfce00d83f287ef 0xe3221ec01b0879 0x6c1c7438d8036 0xe2e00d838a871f) (w 0x1cb21c8c01b0721 0x6c453472d8036 0x17d600d85f490bb 0x1cea30ac01b0c29)) (q (w 0x6c33e473b8036 0x229e00d88c88cfb 0x160a3aec01b0eb9 0x6c46145838036) (w 0x232600d88ca9187 0xdb2465c01b121d 0x6c48a436d8036 0x215e00d8856921f)))) (q (q (q (w 0x13d221cc01b0871 0x6c3a044f58036 0x245600d896e8e83 0x19ca2e5c01b0b95) (w 0x6c32d46738036 0x214e00d88528cb7 0x19da4b7c01b16d1 0x6c5ca46778036)) (q (w 0x19be00d866e96d3 0x22125cac01b1791 0x6c54a48858036 0x2c1e00d8b06952b) (w 0x2f9230ec01b0c39 0x6c5f74bc98036 0x1dfe00d877e97cb 0x1d425dbc01b176d))) (q (q (w 0x6c41d47518036 0x123c27287fc8037 0xb523fec77715ba 0x16140978b4517f6) (w 0x20ee0f8815903e6 0x1b0a5a2c5fb0eb9 0x183c1fa4bef83e6 0x2c3e0138b0e97f7)) (q (w 0x2a5c46980030bfd 0x7cc00f816c8bff 0xae42d38438952f 0x7c439e81f28b4f) (w 0xd5c57286fa8e7b 0x310659f850695cb 0x13ec27c81c90915 0x274e2ab89d29887))))) (q (q (q (q (w 0x172a622c2590549 0x29c22e5c3570332 0x2f76247855917ba 0x22241ee817f122d) (w 0x1b0a444c0eb080a 0xbfc14281f914e6 0x26da48bc3011522 0x83c50281f1159a)) (q (w 0xcb44978a22988f 0x8ec58d4a2382ce 0x1f7607287dc8477 0x27b622b80ed13d9) (w 0x15442a68499132d 0x44611f8110932f 0x2b7258dc1831549 0x782555c2991556))) (q (q (w 0x139450f4c4982e6 0x312e29288e8943f 0x313647881d51171 0x313e00287cb10d1) (w 0x1352628c4dd0eed 0x2f8a26ac19912c6 0x5e42454be388ae 0x312662481568917)) (q (w 0x177e2f985cd0bbd 0x27d608b855913e9 0xb2a56bc00715ad 0x6644644c53831e) (w 0x315e1738a9098ab 0xc840be89d7061d 0x22824ebc49708f6 0x316626c88f10752)))) (q (q (q (w 0x10f262dc1610ead 0x13a48dc5171236 0x2fd202fc39d00be 0x3176140827f02c2) (w 0x1192088c2ed0221 0x15644f84c5f925e 0x318614e827e93e3 0x1e76401879d128d)) (q (w 0x4c2401c1630901 0x155c50e4c638592 0x319e095858698cb 0xa02634c89f1241) (w 0x3a408a845910e6 0x1f1e1e187c690e7 0x95442087210a99 0x26e2635c58504ba))) (q (q (w 0xfca4dcc25104aa 0x182c17d82b704ca 0x187c30c85f30b52 0x26e436783c30872) (w 0xb5c0fc86f71772 0x102c35a8105087e 0x50c22c82550a9a 0x274450f89250dba)) (q (w 0x14242c285790aee 0x141424d87a70f0a 0x10e63e185930e0a 0x1bdc1e189071675) (w 0x1c0c21f845f08b2 0x72c0e888010afa 0x14940a1830f08c6 0x120c24d84390a4e)))))) (q (q (q (q (q (w 0x23c428287a70e02 0x1e143e185850a12 0x305a21cc5930e0a 0x2d1c361833308c6) (w 0x11242c9870514fe 0x16144d3891906fe 0x27443b886dd08b6 0x1494635844d0286)) (q (w 0x269c22489191896 0x1c143c287c30b0a 0x10e4390837f0b26 0xd4c22e88c28667) (w 0x199438184c9106e 0x8441e186c300ca 0x1a3428c81430396 0x1bac4ec818316fe))) (q (q (w 0x24d41a58b19076a 0xdfe1d18585153a 0x26cc38188ab0dd5 0x118c29283c3106e) (w 0x29dc38083330aee 0x24641d18bb105e6 0x164c38286f706fe 0x10e42c287850f86)) (q (w 0x14942278bba8667 0x141c4ec82150306 0x31ac19981430936 0x1f0c2c2837f1232) (w 0x10e42c987050f0a 0x2c6421443338dee 0x8540c1844f0aa2 0x1c0a1bfc49b0a0e)))) (q (q (q (w 0x171c24183171026 0x2ec40e685070e02 0x1bac1bf814303a2 0x14941e18a8d1366) (w 0x15f442085770a32 0x1f0c2c28333087e 0x10e42c987050f0a 0x1c02199c4590dee)) (q (w 0xdfe188831708fe 0xfd43068605109d 0xe8c26c870306fe 0x1b3c064817d0816) (w 0x15ec12a8143053a 0x152c27285850e42 0x1a844ac86f709fa 0x1c142718675084a))) (q (q (w 0x1f0c19987850b26 0x240c32e43b59676 0x117c22c86f71666 0x1bac1a084790e02) (w 0x14944d9830f08ca 0x1f0c1d184fd076a 0x136438184e3099a 0x1e1419985930e0a)) (q (w 0xfd62d78700876b 0x5ec0c1847b1576 0x50c232849b0a16 0x116437b87030a4e) (w 0x126c415850a8873 0x1c0447d826e8893 0x187c18883170bb6 0x10fc0648437139a))))) (q (q (q (q (w 0xa642bd83c30d9e 0x11fe2c2828504aa 0x153456e840b07e9 0x10e4224814308fe) (w 0x1bdc2c9870501e2 0x1c0c1c38b3308b2 0x28d45e3814287eb 0x13341fa4439884a)) (q (w 0x10e435083b509b2 0x164c38284e509c6 0x2cec3e187850666 0xed61e1843c8667) (w 0x241a1fac2550af5 0x11944ae443988be 0x11fe39a84d68893 0x1b0a262c5590989))) (q (q (w 0xccc2c345c783ca 0x187e4e481428c33 0x92418c8a53033d 0x22cc01d81c5013e) (w 0x144428b846b08da 0x19ac21e8af5095a 0x180c30b863b1022 0x27e1ab845f0c02)) (q (w 0x2fa0cfc7d90d85 0x248c06c8101014a 0x29420240bf8272 0x42c0a180e300b2) (w 0x1014090882c80b3 0x4cc02c80bd0796 0x2cdc1998785017e 0x126c3a3830f005e)))) (q (q (q (w 0x15442a689b30932 0x152459b814280b3 0x2a7424c80a589ca 0xb7435a40bf8f0a) (w 0x22440f410185f6 0x15540b681218fb2 0x50c53a8b7f0532 0x138c3c487470ffe)) (q (w 0x1e140c180bf061e 0x9263e180591366 0x1b0c41b88890ba9 0x8440e5857f1626) (w 0x7e42318249143e 0x14142a28789050a 0x60c05f830f09c6 0x16419989b30f0a))) (q (q (w 0x12645b640598f86 0x26cc02c850b0a12 0x1c1202cc7850f86 0x16602c82498b26) (w 0x100c50f83930fd9 0x2dfc1ee85790286 0xccc26c89a10aaa 0x1e14292854d089a)) (q (w 0x161a17dc2490f86 0xf2e3c283330ae6 0xfb407b80a10175 0x290c2ea40bb880a) (w 0x1b0c2008be101ef 0x1b0a2b9c39503e6 0xa9406e85d301ee 0x101c0758143050a))))))) (q (q (q (q (q (q (w 0xf2c05d83c70ae6 0x287c17781d1039a 0x9540a184e51532 0xa1422683330616) (w 0x312c17d85250a9a 0x1e1402c82490f86 0x1c0c18386ce8177 0x3de36180dd8e02)) (q (w 0xa64004816d155e 0x155c0a187470dba 0x15ec27284ff09fa 0x13c41e383dd0afe) (w 0xa1422685490a6a 0x312c17d85250a9a 0xc1e3c282490f86 0x1b3c22f85a51045))) (q (q (w 0x1b721e5c7010e06 0x1e1419983cb0b72 0x153414285490906 0x100c18880eb0182) (w 0xbec05d8307080a 0x9243e185251896 0x1663c2833300b2 0x15fc50f823b0285)) (q (w 0x87205dc2490f0a 0x2ec60942fb943e 0x126c13f8139088a 0x26cc28285430a8e) (w 0x3ac210841912b2 0x4c205dc2490f0a 0x14840448a4507fe 0x2a6409c43cb8e4a)))) (q (q (q (w 0x126c05d83cb043a 0x1e2428485050a86 0xccc4ac89b309c6 0x107421084190f0a) (w 0x2ee15780590492 0x1e1453a89891625 0x30d40f5821c8797 0x2ec4d0855506be)) (q (w 0x150c24d83cb0dba 0x138c3c485090a0a 0x106412489591366 0x1f0c02c87850666) (w 0x26cc292854880b3 0x16e40de40bb8a06 0x72c3c28333134a 0x92405d87848ae7))) (q (q (w 0x169a05dc7c30ae6 0x1ad41e182dd020a 0x13941e586dd0ae7 0x1e14292818f027a) (w 0x20456a45a5887e 0x169e0dc81bd0006 0x141c2e9c49b0795 0x23e40018ad48bab)) (q (w 0x19d42ea46038376 0xccc49285a50b4e 0x149402c86f7075a 0x1e1405d89b31896) (w 0x15fa2d2c7c30492 0x169a332c4e5039a 0x312c2d286650b72 0xccc12489b30a4a))))) (q (q (q (q (w 0x16963e180590f0a 0x138c24c836911a5 0x22e4284850b134a 0x1cd612a81428e4b) (w 0x1c9412447898a9a 0x1e1419980bb0b4a 0x1e2205dc7c300b2 0x11363b88579089a)) (q (w 0x26cc18788f111d5 0x149422645a5953a 0x1643e183330b4a 0x1e142aa824909b2) (w 0x7c436140bb8176 0xae43b98100889b 0x1eac36181991486 0x50c54c86b5020a))) (q (q (w 0x1b742a6828504aa 0x2ec28385d50936 0xea418785251052 0x1c0c3e183ad0f0a) (w 0xc3c292867505ae 0x1e143e183ad0752 0x24940cc85728203 0x17542bf86dd087e)) (q (w 0xc3c29288290cea 0x1c0c1d687850752 0x169654b81f08ae7 0x4043d585730d85) (w 0x16437b80bb1052 0xeb41d4830f0a4a 0x312c5c387850f86 0x1e141d683a9061e)))) (q (q (q (w 0x26d2080c0bb0f86 0x126448645738936 0x142445c850b09c6 0x287c39a467596e2) (w 0x15542ff47258f0a 0x13fc2a285790afe 0x17fe33a8499091e 0x1c942ff80a50a09)) (q (w 0x15cc199878500b2 0x1c02052c7c30202 0x1b7438181990b5a 0x1cd627f85508b5b) (w 0x15f44208a1f0285 0x249c32b47718f0a 0x3743678289050e 0x6fc10886c31596))) (q (q (w 0x1b7428c85270286 0x1c043b885570a9a 0xda41b583790e06 0x118c24d890b106e) (w 0x2a74478850511a6 0x40433a80a50e6a 0x1e142ae833309e2 0x2ec3e1853500b2)) (q (w 0x2ee17782d0814b 0x3da052c0a50491 0x3de14286dd138e 0x4063e185730e49) (w 0x1e1419989430491 0x7b452f4573814a 0xc3c1f18add0ffe 0x31644788c4d09c6)))))) (q (q (q (q (q (w 0x234c1ce8675091e 0x16405285730f86 0x1b3a32bc3330f0a 0xa6436e87359096) (w 0x1dce142878512ce 0x50c2728bb10afd 0x51430885db0ee6 0x11944eb847b1396)) (q (w 0x123c56e89310622 0x1c8402c86f70816 0xf8c3c283a91142 0x1b3a3b9c0a51366) (w 0x2b2c3c4c0dd0516 0x151c35087ab0d86 0xf2c0e886dd0a0e 0x4f427286650afe))) (q (q (w 0x14d427887850282 0x278a3ecc0a507c6 0x235c3c447ed802a 0x169c35087ab0d86) (w 0x15fc1e582510dba 0x126c27e85030286 0x13c43c283330a96 0x1c9c28347898a6a)) (q (w 0xccc12a81430306 0xa640b647278f0a 0x2b040f98143003e 0x372409c78516ce) (w 0x169c40986c3164a 0x15ec28085570dba 0xa142a387270afe 0x14d427887d90f12)))) (q (q (q (w 0xea421288a10e42 0x195c3b989b307c6 0xccc3c28059014a 0x15fa2d3c2490f86) (w 0x14142a1849b05f6 0xccc1d484e30cea 0xbee05280590f0a 0x1e141af88a10491)) (q (w 0x2d6232bc5a7014a 0xc4432a8609004a 0x18261e1840b0a42 0x272c4ce80c30fd9) (w 0xf0c30587f310be 0x1e242a387268fdb 0x18f425684cd0afe 0xcc3ec845f0fda))) (q (q (w 0xf8c21183690d42 0x15743a483a9079e 0x16441a9840b0f0a 0x16437b82490f86) (w 0x2942d389a90e02 0x108e32b87030ae6 0x242c1b4860905f5 0x1bdc4d486570846)) (q (w 0x16419987c30492 0x169c1a98573014a 0x2b740808a6680b3 0x109402583e307ca) (w 0x138c0208369061e 0x31644788c4d1352 0x1e143e182490ee6 0x1642d38573014a))))) (q (q (q (q (w 0xadc5bc8ba28083 0x1041d8824880b3 0xa6414280dc814b 0x50c29a88f10a9a) (w 0x85c36187c30dba 0x142428281850432 0x155c020856f0ada 0x29430c87850aaa)) (q (w 0x15fa17dc24909e2 0x50c59b854d0202 0x2ef43c285090432 0x10405282fb0f86) (w 0xc1c1f641018492 0x15242a685ff04ae 0x15c42b58143061e 0x2fc08084e509c6))) (q (q (w 0x10417d87c3177a 0xccc05286190f0a 0x20842d640bf8492 0x183436189650b7e) (w 0x19d44e5821709fe 0x22544ac83110dee 0x133427284e30286 0x119419980a50aae)) (q (w 0x186405f840b0aaa 0x1043e18bbd0f0a 0x30944c741018492 0xbee44a89590caa) (w 0x11ac03083110e95 0x18f42e6866b1682 0x2341ce43078c86 0xc1c2598353070a)))) (q (q (q (w 0x94446b82fb061a 0x1b0c2bf845f0332 0x150c2a387010286 0x7e410c82170906) (w 0x404284850511e2 0x1f0c36e8703177a 0x1e142aa85570082 0x92419980a50c32)) (q (w 0x26a44e2408d817e 0x92405f8943011a 0x1e141998041014a 0x1832046c6eb0083) (w 0x16bc4a384cd123a 0x1a32052c45f062e 0x10f41e885f9074a 0x9141e982b308a6))) (q (q (w 0x85c10886230286 0x66426b86c30c8e 0x20444278af5032a 0x18ac30385fb0c76) (w 0x1e142ae846b0c62 0x92427887c30a6a 0x2fe22f808d06ae 0x4061e282351235)) (q (w 0xace0ce819508fd 0xae615c8b8908a5 0x190c32085a90bf6 0x157408082b315ea) (w 0xf64288430786ae 0xefc31e861b0fe6 0x165415987ad15ea 0xc641838109020e)))))))))) (q (q (q (q (w 0x1e142ae80bf062a 0x117c046824909e2 0x26741ec88508567 0x12b431e87f30866) (w 0x4240ce82b8860f 0x4060838100833b 0xefc21e8307086d 0x4042ce86630bfa)) (q (w 0x11ac00b8315033a 0x16a433585fb08da 0x12b4321863d0c82 0x120c2a1849b0566) (w 0xdac27185090a0a 0x117c05286f712b2 0x92420587850aba 0x2341ab87c30a6a))) (q (q (w 0x266200bc7010e06 0x228426c89e506f2 0x1f0c3c280170aaa 0x150c1e540178492) (w 0x1e1426c8775187e 0x174a052c2490f86 0x9243e185050a86 0x23420585ae8203)) (q (w 0x138c4ac819d8dee 0x2943818101099a 0x1e1438080170dba 0x112200bc2490f86) (w 0x23c43ba84e312b2 0x1043c28017091e 0x1a3200bc2490f86 0x1c0a052c08d00ca)))) (q (q (w 0x2343c285550b96 0xace19985b88203 0x4042c342b98f0a 0xe8c19982b90dba) (w 0x1c0215cc01703f2 0x9243e187770f3a 0x1c02183c3a3011a 0x12b422e819d1856)) (q (w 0xd5c1c686010c76 0x1c0c1d1808d0082 0x13343c283b31142 0x2a3420c86f7060e) (w 0x92420582b90f86 0x19d802e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(9,10847144907794660253719),(11,14564327553),(12,109962371203209),(13,76473782453524444962553912),(32,1695873),(33,69521425946094034700296326),(44,94909310618569417463054383),(47,328069091987626677916016112658617287688331),(54,1058442681200550027),(57,8670811983992216232071),(61,62871780364736984255660168),(70,1056846),(79,12359800471727045754959),(81,76473192009122789901680778),(82,79173494628367),(84,56826413423925238221193367),(88,116010826260627),(91,65289853396423623583121544),(93,9335178504019824165018),(95,29412577170976154480912226680943722555),(98,963870386017198219),(104,828762948898070675),(105,999917329071677587),(110,579425458335341146192508026927),(121,999899732926120074),(123,579425458483207871248252993648),(128,75864854801109406781399054),(136,6899906537418346700947),(137,1004405532851937419),(140,38219808108603426351866514908080472210),(142,9335178535358522949788),(144,579420925823140137023766388902),(145,1360112928539418638),(157,222104838832168),(170,74962256293718159898493070),(171,6125540256393235927987932551790632),(183,1072111691360620170398830813226),(191,114363102478511),(200,11142099159290017587238),(206,977360842389839886),(207,7933036814229268684846),(208,32038452888361113923944458),(219,76473450479738993033724076),(245,4787230567801684267853193982386351),(257,594281947880267333963476230187),(272,131953275027600),(273,136904768684149),(279,11437247068317056942099),(283,71032878404550149321121931),(285,968375087236817043),(292,1966209),(340,136351858475160),(341,1441222253261217809),(345,16980074625),(348,977378434575884302),(356,8191196638075767971982),(368,8855274904080005603375),(372,851283145454321821),(381,616564870211069025041126121676),(382,11806492730052850417711),(398,101167352037514),(400,1121523315976560841),(405,118211392749703),(409,1826945),(417,74961592138866218084008086),(418,9187478466036227449016),(419,1121515067826962569),(424,128103306305670),(426,3099408829990284967942),(435,114912791191690),(438,1504253408134668358),(446,6125438744705404038538038238920710),(447,1044926378854178887),(449,76473782561672416254722220),(453,1504246261309063238),(454,1504246261309063182),(455,1504246261309030414),(456,1504245711217672206),(460,8892330559207405863110),(469,116562259992721),(474,190221350682650),(475,130307765969102),(489,112443752373287389384572978),(499,9298262516566905512115),(501,74054823978158554413744268),(504,26599578134329822517215302),(505,1540279456911474710),(506,9335178535359059796149),(507,1540278906820018198),(508,977399330801049742),(509,576519582350196815),(527,119311441690777),(530,136903761952921),(533,136354006220952),(534,4464621029226359152665),(536,126456051392551),(539,190221686292554),(540,32342603061380007003308111),(541,1085494517279613073),(542,190221015138330),(544,1666395639640449079),(549,16913244316),(550,96768433111086),(551,14966702233),(552,441401147832811542),(553,1558304301116940314),(554,38689574294818503111663663),(571,15235342503),(580,33853797224871843798024232),(581,36271648864101102483046444),(584,1085494517279621265),(610,72846488553454369890590864),(617,33853944816841031007174696),(618,7383589410300383433029353218605099),(623,9335178530411660304589),(624,1139539913509036205),(629,1080994218401956011),(634,563012083009781840),(650,132505044328583),(656,114363102445743),(661,1139545409590984885),(663,8228094636420958159018),(665,9298262511619103187123),(679,1121523865061097589),(692,76171219020329538498928782),(704,1121528813870399654),(705,3473536),(709,14020088508102268911645),(714,213856219643910),(715,69521425946094037854437510),(716,213308745809960),(717,222652312666118),(719,224853617901608),(720,229255959691314),(721,3449143),(722,8486322025807343861928),(724,3547451),(725,9224214310052397531275),(728,623997044324487282614945054891),(729,220455571390504),(730,9335178533709792370861),(731,7504798598752546588746912274677800),(732,16980361403),(733,162181455118376),(734,32038674276311596202786826),(735,8560329705972183711912),(736,164378196393990),(737,995410430440046736),(738,96723215973965199523151919),(739,1360182748199043086),(740,4722830383870988599310),(741,32341717509559933328547854),(742,3547439),(743,13355924648406880313355),(744,136349642858551),(746,75264635367615901505814657),(747,8633913996085943459883),(749,3547447),(750,1445688469694636058),(751,130872972157224901929197582),(752,11142189231282564939793),(753,69521425950599287017750671),(754,1062978720112394410),(755,13208332681418425950255),(756,76473782579670868758519963),(758,8634121188615428358312),(760,76171514199765411257778348),(761,3547457),(762,576491542320398358),(763,3099395317538511470598),(764,218258695880776),(765,3514715),(767,42041886283446800802382559208141193401),(769,579425459811504062688765771947),(770,3481935),(771,3514703),(773,3449175),(775,3514711),(778,4722929496600244346909),(779,3416411),(780,2048129),(782,576493741612130330),(783,8892389088408227872910),(784,130307833077937),(786,1441220604195176496),(788,1040432681274695830),(790,2941263),(791,72543740526655808182812814),(793,1049465171377447046),(794,69521425946094587946270859),(795,76473782548158868056817868),(797,3416427),(799,8523206506205483950226),(805,549710062648836114465542234251),(807,3481969),(808,8892375597952793968813),(809,4612231004565338030130),(810,1035947225669755014),(812,96723363809133164656787503),(813,8120623152),(814,12322906983028797079631),(818,9335151512112028033195),(820,3449209),(821,3449191),(822,623996742093032377856596476104),(823,576487143736950822),(825,68727597662268),(826,626472924403003990072066957488),(827,8590426160),(828,3383667),(829,9224435015574619799756),(830,3440768),(831,1441222253462618141),(832,576517383058546767),(833,132505983885488),(841,131953073455153),(863,138548934582331),(868,131951059410991),(889,1135043459364593742),(911,95667176218673),(912,14832836817),(913,999912930287362190),(914,8892267496166762283137),(916,9335178533709792256157),(917,136354877808745),(918,8389001245),(919,1040449725315334286),(920,64987400589598832329089163),(921,4722911482203211235376),(922,1396215944002863142),(923,3383424),(924,38690090808156164995727385),(925,576527280542253112),(926,8597218666330316988586),(927,3481959),(928,576519583088295974),(929,8486326530506415587462),(930,94907429023652301324623898),(931,972895730972352647),(933,8191331766408306016398),(934,8892366588004559020166),(935,75264524642109967228846280),(936,4722911480553876881456),(937,954876934080757899),(938,37480722275684918531293224),(939,1058448728514674830),(940,11142297321521979711530),(941,175929444204591),(942,3506304),(943,1080949679992578107),(944,1666395640982986802),(945,11142315338119512449038),(946,118209782169742),(947,1396182408629731366),(948,999917324843294791),(949,1053937981860438171),(950,132506722082992),(951,999917328803635350),(952,75566756119528323721527425),(954,1139543212648366288),(955,1121528814205984944),(956,1396146123604959254),(957,1044962122311065775),(958,1121523864993988761),(959,576527279736946744),(960,563016480049266717),(961,3416379),(962,2064513),(963,3099395317540793450536),(965,1040432131049119914),(966,3481903),(967,80273946493006),(968,13892706350),(969,9597206574),(970,3383607),(971,544999332492312601),(972,1441214006856900633),(973,75264192533135705326846096),(974,3800425643785501401102),(975,1040432131183337622),(976,1896047882407297046),(977,3416445),(978,1121530462063755417),(979,1121528814205796553),(980,16644489273),(981,113811266068650),(983,842269349062525062),(984,842267148361449518),(985,999895334879674507),(986,999901933358727307),(987,102814740201606),(988,12550627462),(989,113811198787734),(990,2213875032013177929754),(991,127008760782983),(992,1414163272303042586),(993,2031745),(994,1085494517078286505),(995,70374918905882),(996,1040432130981970062),(997,1035943925054292115),(998,1035930179346415677),(999,842269348726947979),(1000,1135035759427665981),(1001,13208413754460270542886),(1002,15704318051),(1003,842269899086766219),(1005,968389382498336903),(1006,8191327264458348617875),(1007,113810661916807),(1008,9150670557827942449320),(1009,74054897643535462034489486),(1010,102816686727315),(1011,132505715417264),(1012,72543740508641409404895374),(1013,16912711773),(1015,1135039063399211180),(1016,131955691233424),(1017,3449203),(1018,1121528813870317752),(1019,70730351734178520023285898),(1020,8634076139426088599690),(1021,136351858475181),(1022,75264524642086875202715821),(1023,833263249520951440),(1024,1126029114627170474),(1025,1040455772025577647),(1026,1126002723596443802),(1027,1657386792259280913),(1028,14564352146),(1029,1918659564040838266886),(1030,32340684347767820887670790),(1031,13872528070708245995576),(1032,3416435),(1034,10470006845),(1035,75264635363109004216041653),(1036,1085481321462112361),(1037,8191291231259122057351),(1038,72845455256518530608226440),(1039,8633913992245169733770),(1040,3481963),(1041,1396148323836420118),(1042,1445688469694529562),(1043,1053960524197863574),(1047,9224457533572756381866),(1048,1126029114626662539),(1049,1441222257623359536),(1050,8523413684433464967302),(1051,1139543212648317098),(1052,1058448728581857422),(1053,67404514350056843530068138),(1054,1139543212648267957),(1055,136355885293748),(1057,103915594293390),(1058,96218677321870),(1059,75566497644411818020651146),(1060,8633913992245169840270),(1061,1396148323836420134),(1062,16913399937),(1063,1504261104783188038),(1064,4280131072690821414986),(1065,4722848401019082522671),(1066,1085497268072161446),(1067,68723436568618),(1068,792729753094414482),(1069,10402971706),(1070,68727597629496),(1071,188022394642454),(1072,136905573990505),(1073,129204361674891),(1074,56826413423925238221193362),(1075,1126003273486385291),(1076,69521425950599287017750662),(1077,96723289783476537747570744),(1078,13577366650333239574576),(1079,9335178537559156818100),(1080,1040449725315760270),(1081,7932942225992777425031),(1082,8191349782456284315798),(1083,113813011087535),(1084,1085485721589465289),(1085,1080963428250878096),(1086,76473708761179823164465352),(1087,134704738697353),(1088,128657693171867),(1089,75264487681039784630943883),(1090,576493741612023834),(1091,136351858401432),(1093,1135044010866049236),(1094,113643749973274491781316633),(1095,136903694680169),(1096,9224218816401475289258),(1097,9335174029561080512725),(1098,8634076139976448901318),(1099,9298244509318241714380),(1100,1914089222441615402),(1101,13577380161132188794897),(1102,8670987641421523443850),(1103,1130521717258764434),(1104,1139543212648243404),(1105,119310837670039),(1106,1035937327380496551),(1107,3408000),(1108,1126003273486450845),(1110,127007620407462),(1111,175930249510941),(1112,9298244509318241820880),(1113,916185040805901156987932467227),(1114,73752592532275843088703636),(1115,13356005721448725102666),(1116,1121528813870252208),(1117,113650834045464184061886489),(1118,1126034609567867050),(1119,1040449725517127830),(1120,999913480378343563),(1121,522471439019425866),(1122,1085494518957400233),(1123,1035925232752582790),(1124,576493191252230170),(1125,114860719424489438734409757),(1126,69521425955105635693084872),(1127,999913480378728583),(1128,12282159242),(1129,69521425946094587946287304),(1130,69520909405732027682111622),(1131,8486331036855090659496),(1132,13208413754460270772294),(1133,824256049930616982),(1134,1139548159443640499),(1135,1121523315976634537),(1136,1040455771220271273),(1137,1121523315976364201),(1138,8560329705974331457736),(1139,1040455772629491847),(1140,1121530463808970968),(1142,1080992019110232231),(1143,1040450275608510671),(1144,1121528814205984976),(1145,999901931882307726),(1146,101167352135815),(1147,1121528812594897041),(1150,1878060425422848074),(1151,8486331036855090684078),(1152,1053956125547159690),(1154,1826902),(1155,264950604278852041717978906703),(1156,1085496714625130601),(1157,569519521350406864456052703371),(1159,8389091376),(1160,1080961228892078233),(1161,26297235985448174767718406),(1162,70376529608786),(1163,11806956639301940420668),(1164,9335178530960275210428),(1167,9224435015574619922637),(1168,2048215),(1169,118761685926041),(1170,139103053611165),(1171,37480832969660159670714408),(1172,999917878962192582),(1173,1085494518957547718),(1174,203424885801010),(1175,15772401851),(1177,132506990485703),(1178,132506990485680),(1179,6936818044360979538062),(1180,198465338834984),(1181,127008761258150),(1182,11745247375),(1183,75564763627951440673325202),(1184,9224214310052061986962),(1186,101167351947411),(1187,1540287703315832911),(1188,122060220801225),(1189,203426094538802),(1190,837770147146154130),(1191,127006076756103),(1192,9187519002281500024982),(1193,6899906536868456636566),(1194,136905572950073),(1195,9187564032779745624237),(1196,136903762043084),(1197,130306356682952),(1198,8560329705974532849870),(1199,1135044011470029001),(1200,1441222257891827768),(1201,175930249535536),(1202,1139547610493149365),(1203,1139547609687875765),(1204,9334894775043940892811),(1205,138555176919241),(1206,18438258805648117498970122),(1207,68727060521007),(1208,842273746773524627),(1209,1139539913106366621),(1210,16980467934),(1211,1121523865061089449),(1212,1121523315305275561),(1213,9335174030111171870889),(1214,118761685926086),(1215,8597223194669492920470),(1216,1747430194484248616),(1217,75264192600716640590938286),(1218,1085495067303846033),(1219,9335178535360200933549),(1221,118211594363033),(1222,1044962122311327951),(1224,1126002723126616218),(1225,1612347497450889286),(1226,1121515068766748853),(1227,9187564034978970435768),(1229,9187564044322335940742),(1231,9224218816399394660499),(1232,1139544862318485724),(1233,136903627759817),(1234,999913480378474635),(1235,14832705692),(1237,72544146395566073112510632),(1238,8191327264458147291283),(1239,9298244509318241714379),(1240,8670969628123868012742),(1241,132505379938511),(1243,8523413693231168536710),(1245,1040455772629557383),(1246,8523373161384344993938),(1247,1126002723596443818),(1248,114363102445710),(1249,114363102445713),(1251,1053944579802652841),(1253,188022394642502),(1255,414378999440523286),(1256,139100906021032),(1257,9334894774494990540970),(1258,1139547609419407541),(1260,76473782584192613549408465),(1261,2974031),(1262,1085466478122492072),(1263,8892375600151817486536),(1264,1121528813870399686),(1267,138554908549300),(1268,837770698043064486),(1269,117657945710681),(1270,972895730905047175),(1271,136351656902713),(1272,1058448728716075162),(1273,968387729405624455),(1274,129205167079563),(1275,100065289355292),(1276,175930250043445),(1277,213308745850927),(1278,6862977020473640075402),(1279,222104838873135),(1280,134702188298408),(1281,1126002723327918234),(1282,1040428282691068039),(1283,1085463728873414798),(1284,72846377854976078946623630),(1285,1085463729074946190),(1286,8486322025257252274310),(1287,1630361895893065770),(1288,1139540462862303419),(1289,1085463728604979342),(1290,1044962122311000233),(1291,1121523862846480534),(1292,8670987650768647307402),(1293,1040428282691272873),(1294,1126003273486385299),(1295,1139543210836074669),(1296,119311441510457),(1297,8523395674983093428359),(1298,1896072624640639014),(1299,1634898480936575074),(1300,8892330556458291241158),(1301,1630433364417462314),(1302,134702389682322),(1303,9150670557827942441133),(1304,1950085030084952078),(1305,13356577678601401155658),(1307,1441222253462552605),(1308,1139543212648112304),(1309,1135011021960126620),(1310,75564763632450092297044119),(1311,118207634620554),(1312,98416425255046),(1313,114912857038895),(1315,1040455773166624934),(1316,9335169526511208620205),(1317,69823804979453883109982342),(1318,69520097640890996886749318),(1319,9224214306203972616334),(1320,69521425950597084236365958),(1321,31131758528153741401669642),(1322,36890438121093283514052178030439293066),(1323,1914087023149891622),(1324,134704335896755),(1325,833266548525547670),(1326,6863013050369096958087),(1328,1139543212648366256),(1329,13577348635934797389872),(1330,9799082127),(1332,118210855911559),(1333,549707643542579569924284432518),(1334,1035927977034801206),(1335,1040455770549117063),(1336,1130531065322496166),(1337,1040432681274704047),(1340,9224457533572756398253),(1341,9187577558973266985127),(1342,76171514195260712118812839),(1343,117112015798416),(1344,130303873360038),(1345,8633913992795529773222),(1346,103916131229846),(1347,8590393392),(1348,9335174027362191507637),(1349,1441218404903411729),(1350,132505379938449),(1351,569519521424225368697598492872),(1352,1441222257086529583),(1353,1121523315976298665),(1354,66528037232687),(1356,9335151509361906786461),(1357,1117024664621293736),(1358,1121528814205788361),(1359,136349643120727),(1360,139104664404189),(1361,4726370957172189611122971573862534),(1362,837770698043023529),(1363,136353804386393),(1364,1135035757279961163),(1365,9187564043223428407462),(1366,70428415494743934782554318),(1367,96768768655499),(1368,16443400338),(1369,128104850071694),(1370,8634076139426289926282),(1371,9298280541963685331113),(1372,102816149790859),(1373,1044952773643403353),(1374,8634008580482332213386),(1375,1612347497450889254),(1377,130305752514731),(1378,828762948294213779),(1379,96768767614991),(1380,9335178537559492362413),(1381,69520097645399546329940136),(1382,124806315221163),(1383,828762948562706598),(1384,74962293209700666021634215),(1385,579425459516324614717687545990),(1387,96768768565387),(1388,9150666051479267508390),(1389,1040433780853498025),(1390,1121530463808970936),(1391,828762948495360138),(1392,113259362263121),(1393,56221839838157080735432850),(1394,827014676889547567651753648142),(1395,76171551088751611135533226),(1396,837770147146121351),(1397,968376736571383955),(1398,932346290217803914),(1399,999899732926161038),(1400,188030850367510),(1401,72846414748457077996708015),(1402,1630361895557521450),(1403,8486470663288824971398),(1404,828762948495294599),(1405,1058449279075877039),(1406,9150688564528863936662),(1407,1058442681200779430),(1408,1121514516997619865),(1409,8892389116999019921579),(1410,9335169523759611076788),(1411,7583793199),(1412,576504187979350030),(1413,842273747646120104),(1414,138554908500148),(1415,109413756493959),(1416,6899911046515666509959),(1417,1139544861982556347),(1418,1062978719843836074),(1419,101167351849095),(1420,136903225057464),(1421,837770147884556457),(1422,1040432681274720431),(1423,41875732781483902190681077404656787606),(1424,1135044010865787060),(1425,1040449723772100783),(1426,136901614297260),(1427,1139513522210095258),(1428,9335178533706839466141),(1429,824254950418882710),(1430,8486430115490425069607),(1431,837770698042949779),(1432,75264524642109965081100456),(1433,13825302603),(1434,127008761127081),(1436,16443498677),(1437,1826894),(1438,84122774159498),(1439,130304208887976),(1440,747786514375139103323181146126),(1441,1080965627274182828),(1442,2842752),(1444,1058442681200525451),(1445,9224430507023834407051),(1446,1914089222441812010),(1447,932341891634380939),(1448,8523413693231168536719),(1449,932345739992227975),(1450,132503232192687),(1451,1950091078002991142),(1453,576493741612089370),(1454,1139543210835968173),(1455,1116992773615460380),(1456,3539072),(1457,8590426168),(1458,11879317560),(1460,576519583088328746),(1461,891425031574052344718489354278),(1463,9335174032310597722319),(1464,1139543212648169648),(1465,1121528814004240556),(1466,1126029113016328365),(1467,1053939631262097546),(1468,11585037196439035723823),(1469,132503232192657),(1470,76171514195260712118804647),(1471,1139548160517415093),(1472,1666390692912095282),(1473,1117005969499996217),(1474,9335178533710866120880),(1477,12416589952),(1478,626472924366146514227314466984),(1479,13429788193594314154028),(1480,936862535235256395),(1481,2048207),(1482,4722830383871055749134),(1483,7261399777570449922909246547361830),(1484,103916131229862),(1485,1360130521329647633),(1486,13355924648407215857711),(1487,1135011022027235484),(1488,1666400589724704818),(1490,76171550850030591093735578),(1491,203416228519986),(1492,96768164479022),(1493,3288653839),(1494,1441222253194059793),(1495,1135020366264647741),(1496,1121528813870096557),(1497,932341341542989959),(1498,1666385744035799095),(1499,70372502659089),(1500,9187577548526832779416),(1502,1121528812259319953),(1503,788225053955334286),(1504,842269349196734606),(1505,824254950418817166),(1506,222655064268806),(1508,4722911480553876947000),(1509,70126220951324129169359015),(1510,98967926169768),(1511,138554573144173),(1512,128105185681579),(1513,13208350699117684908079),(1514,9150639005135377129515),(1515,8855491099955487432747),(1516,626473226929705878099173245080),(1517,75264672153005564112576664),(1518,76171588022775454071480489),(1519,118209782145162),(1521,1040450275608486038),(1522,138555109376060),(1523,1040432681274458250),(1524,1040449725315334283),(1525,999912927065718923),(1526,3948067150919813709846),(1527,96768432914478),(1528,100949475365900790123339790),(1529,1035913683047768091),(1530,842273747645841542),(1531,74962256293718160435437736),(1532,842272098110234792),(1533,1932092624492609558),(1534,69521167570066619963170950),(1535,623994324020014200917109104779),(1536,950361788238839958),(1537,75564800543959784178663558),(1538,8191142584434073731222),(1539,1139539913509257386),(1540,136349978918928),(1541,968374536943911051),(1542,100615784161424),(1543,76473708761182573218447534),(1544,16912687197),(1546,1085468127255675049),(1547,76473450479738993235148974),(1548,1080965627274166416),(1549,70729798237272470224715911),(1550,8191291231262612177035),(1551,4462655056206179551408873255616652),(1552,626468388938756412872705859722),(1553,13577380161132188991535),(1555,96218677297291),(1556,111230030769542853118722102),(1557,75264524642109967430238414),(1558,623997044324487282064853745838),(1559,626472924513770026206316077244),(1560,69520134529876093897367686),(1561,70730351734181820101673098),(1562,9224457533572421099693),(1563,1121528812863414441),(1564,11807033199947460640816),(1565,8486322008206566809616),(1566,1040455773166362759),(1567,1121528814205796521),(1568,8892375577609412894888),(1569,500916914189722934589693033385873897816104),(1570,1103483625746530456),(1571,69823362217046124644319377),(1572,6125540257300004097690147737665578),(1573,9335174030110903435477),(1574,1121528813870252205),(1575,569519521387291332208130965651),(1576,9187564045425672847533),(1577,846779546229489707),(1578,4722848400468722704410),(1579,11806492736653476880413),(1581,8670811988390866698375),(1582,6899911046515867697290),(1583,15235530939),(1584,1121496924475957398),(1585,8191196638075767931022),(1586,1139514072368496787),(1587,2048143),(1588,118210788769938)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2511208,get4 s2511208 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2511208 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc1e2bf85430ed9 0x6641c689db0965 0x305c381845f06ae 0x23412487850dba) (w 0xbc409c431583b2 0x1bdc2108307062a 0x1ddc38084630f3a 0xae40ce83b90702)) (q (w 0x1f0c20580410f0a 0x1c841d1808d0492 0x1c020cec0170692 0xfc4188831713c2) (w 0x1bdc1d1840b0786 0x2a341ab87c30832 0x5c1d988a10e06 0x119404682490f0a))) (q (q (w 0x29415cc3b31142 0x5c1248785033a 0x5c15c8784833b 0x25d423242b98492) (w 0x2a4c54489dc862b 0x1f0c3c2848f0eee 0x2a240a143a58492 0x1e142818211042a)) (q (w 0x11b21dfc2490f86 0x1840a2838d0c5a 0x199442183cb83e2 0xf2e1e581f287a3) (w 0x6f457a8a27155d 0xd5c1e883cb031e 0x26842ea870308be 0xc1c28384830a86)))) (q (q (q (w 0xc541d28701077e 0x1b0c15c83b90702 0xe8c3908349033a 0x1f0c124808d002e) (w 0x5e02087850666 0x181c2368ac70719 0x2bd431e86410cd6 0xf2a0cec35708be)) (q (w 0xd5c22f819d031e 0xae61888390833b 0x27a2183c3c307ed 0x2ab42a443158a8a) (w 0x260a1ecc8e90797 0x24cc466848f074a 0x1e141ec856b0ada 0x5c19984030082))) (q (q (w 0x119420280eb0f86 0xccc30c85550dee 0xef412480170f0a 0xacc36e43a58786) (w 0x2a843c242b38f0a 0x5c199804107b2 0x1414499891887e3 0x1524494856d0aea)) (q (w 0x5c19983dd0792 0x1e6a211c7850f86 0x15f429281d1151a 0x10ce3c280170aee) (w 0x14942e58a8d0149 0x15542a486dd0e06 0xefc36184330aae 0x141428383a303f2))))) (q (q (q (q (w 0x92400b87850846 0x2a3c1e444238f86 0x3741e381188867 0x197417986c30dee) (w 0xe8c2818143033a 0x15fc142872504aa 0x10cc1868525132e 0x155436e8703013e)) (q (w 0x5c02083330aae 0x120c29a83a509e2 0x123c380849b0932 0x1e143e182490846) (w 0x466292843281bb 0xccc08c80dd0aed 0x126400b80410f0a 0x1f0c1248423091e))) (q (q (w 0x3741ee843281bb 0xccc2118499091e 0x1f0c12480170082 0x10f418c8bc481bb) (w 0x19ac2fd866108d6 0x214431e86410a46 0x259c36e845f095a 0x1c041e783dd048a)) (q (w 0x126c247830f0286 0x1e142ae84830932 0xd5c3e185350492 0x88c42841198e06) (w 0x1f0c00b835708be 0xc3c19283c8833b 0x6743808c4b08f2 0x1364381811908ca)))) (q (q (q (w 0x37426684e509c6 0xe9412480170f0a 0x15ac2c340dd8f86 0x172c159411991d2) (w 0x2940fc83a30e06 0x60c0a182110d86 0x23a4293848f0aa2 0x4644788a8d0eee)) (q (w 0x1e143e18c4b0666 0xccc4ba8249002e 0x30fc3b841198f0a 0x130c31b837706f2) (w 0x1f0c02087850aaa 0x2fc47e862a8447 0xc5c483837108d6 0x2ab404f86f70cba))) (q (q (w 0x141428486dd0906 0x1e1419986190aae 0xd5c1d280170082 0x118c111870308be) (w 0x92406e81190e02 0x27c32e86f6817f 0x1041998483155a 0x40204fc701002e)) (q (w 0x149436188f7014a 0x15240fc83bf0286 0x1b7404f85071512 0x92400b87850aae) (w 0x2fc30c83a30f86 0x118c1118703074a 0x27e12480dd0232 0x1e142ab80f70aa1)))))) (q (q (q (q (q (w 0x18643e18535002e 0x5c04f849b186e 0x464231822309e2 0x10e204fc2490f86) (w 0x230c37b851910c2 0x117c04f843f07e2 0x5c111870306ae 0x4642318701074a)) (q (w 0x27e12487c301ba 0x11ac18b83d90ded 0x120c28c863d0cd6 0x117c0ce8851095a) (w 0x133426c870306ae 0x37408c8701013e 0x1043c283330f86 0x5e1d28249002e))) (q (q (w 0x1192020c0350b29 0x23204fc8df12f6 0x31340a14017802e 0x27c29386eb1366) (w 0x1542046c8e91896 0x29600b850b1716 0x29424d84e50285 0x3762ab8b92817f)) (q (w 0x25a207bcb730149 0xf744914101822e 0x14942a6857f054a 0x242c1b08765061e) (w 0x116c03f88c1073a 0x29424d84990012 0x46605f80f7143e 0x17fa0cec3150af1)))) (q (q (q (w 0x16144f487cb135a 0x14244638c65033a 0x5c5c58508833b 0xe5c05781308447) (w 0x1b2a124c929080a 0xa965a086df172a 0xe7c31980e30491 0x14942b6830f070a)) (q (w 0x74c2c282230a9a 0x1e3415280610932 0x4640ce86c30b06 0x118c41b80a50422) (w 0x7e407b81cb143e 0x74e00b80bf0a12 0x1494187837911a9 0x1840e985790afa))) (q (q (w 0x5c2c1878d054a 0x67436181f90932 0x20dc10880a50232 0x3dc0e58a1f08c6) (w 0x6744e980bf0a12 0x8440e580a50232 0x2fc07b8a1f0a12 0x15f444088ce8233)) (q (w 0x9042ab852f05a6 0x116c467419d800a 0x1494187837903a7 0x1b4a111c5790afa) (w 0x926237814f1326 0x16141cf83110e02 0x1e3415280610446 0x67433e85830cd6))))) (q (q (q (q (w 0x126424180170d86 0x20dc10881f9014a 0x46428481cb08c6 0x67605f80f7143e) (w 0x84450f85ff11fd 0x15142bc42238e8e 0x287c111858511ea 0x37412142238a12)) (q (w 0x464002819d0446 0x2fe05280bf01ee 0xf1c00488c117d5 0x19d444a83ed116a) (w 0x13fc12b85870ade 0x136424c84e3061e 0x29405f85270a9a 0x19ac12440f788b6))) (q (q (w 0xe7c33e87010622 0x48410e86c300f2 0x3dc5bf85090aaa 0x5c2ff874702da) (w 0xa640a0849b0906 0x2fc293854d04aa 0x23422d80dd014a 0x1b7433f86b4811b)) (q (w 0x149461740a5802e 0x2fe1d689b3124a 0xbfa06ec01716c5 0x136448c40f7802e) (w 0x48616b80dc8233 0x2fc052419d850a 0x17ac2a68285033a 0x155c00b873716de)))) (q (q (q (w 0xc61940bf9726 0x2ba20cec99b004e 0x2fc0464223800a 0x130c1bb867a811b) (w 0x30d40e6857c817f 0x1baa121c4e5106e 0x1cdc3264249811a 0x6c443542a589f6)) (q (w 0x23941a084788567 0x2d44559847a85a7 0x6a45df431595b2 0xc9630783f68633) (w 0x2a1a199c5851321 0x2b941c643718402 0xe162d088a686f3 0x160a1cbc0170ced))) (q (q (w 0xec428443a58c0a 0xf3e23282d2877f 0xba21ecc8990b05 0x124c28542e985da) (w 0x108e010833087e3 0x10e62a48c450aa1 0x2bea224c8210b05 0xdc223fc1d703aa)) (q (w 0x5f42df43718b26 0x130e2ac8a7108ca 0x2eca288c0170e6d 0x149c1c1452382ca) (w 0xb5c1cb452f8282 0x13fe27f847a8ae7 0x108a244c1770911 0xfc40fa847d0682))))))) (q (q (q (q (q (q (w 0x2daa1a0c49302b6 0x120c399426384c6 0x108e284850503f2 0x15f45828721013d) (w 0x1dd409f84d90ab2 0x11f623284630926 0x1fd22bac28f0e75 0xf622cecadd13ce)) (q (w 0x1dac16643d986ae 0xd5c21e45a1859e 0x169e36686d30786 0x7940f3820305c1) (w 0xb861d2865c8407 0x16b62f586671175 0x1d5c4f880231481 0x172e3f8811c8b5f))) (q (q (w 0x174e08282dd1109 0x18522eac2dd072d 0x2fec3ae45fd8a36 0x17ec1da45ff862e) (w 0x112622484b28c03 0x134a304c28d0dc9 0x6d449f437586ea 0x13943f044d393ea)) (q (w 0xb74412460d827a 0x8c44644615814a 0x78610081e08c33 0x92230dc2151435) (w 0xd3425046239142 0x18b6053899e8c57 0x6c40f9817b0ead 0xbc617888a88c63)))) (q (q (q (w 0x101a31ec1b510cd 0x289433e4641889e 0x30544ee81f08c87 0xb140fb46578472) (w 0x2e0437442c58b0e 0x1c02330c6ef0dda 0xb5c58346658faa 0x1ba61f38bb88ceb)) (q (w 0x21b2228c4510ded 0xc5c18347258402 0x1cce0738bf48e4f 0xb427183b30a19) (w 0x6341a780fd10fe 0x3f60d78656805b 0x1ae20c6c559105d 0xfac299434f8ec2))) (q (q (w 0xf9408f43b387ce 0xbb402a84290dd2 0x1ccc08b80d701d6 0x2c8424d81430932) (w 0xd921f2c23904ea 0x2dec04a83658762 0x8e40938139009e 0xd44186811701ae)) (q (w 0x6ac0c6800301ae 0x2c8424d81430e66 0x9d411c859d08c6 0x2fb436243e787ca) (w 0x1a2a1f5c6c10d8e 0x1cb22ffc68f0bfe 0x195e37f86b303fe 0x10a41f380510271))))) (q (q (q (q (w 0x3ac24c80d707ca 0x2c8424d81430e66 0xeca1f2c2750472 0x13a02ac2ed00aa) (w 0x1ac028809506ca 0x35c1a8811716f6 0x8e40a181ab0006 0x14cc1868055181a)) (q (w 0x6ac0c683e50a9a 0x167424d84630286 0x45c13a82391642 0x15cc16840518e66) (w 0x1942ff40558aae 0x198422d8602812b 0x1fcc2e681e3012a 0x23141f5867d16c2))) (q (q (w 0x63c15e81b508fa 0xb40fc821b00aa 0x30dc00b854b0816 0x144080813d0936) (w 0x89c07e80eb022e 0xc13c82750182 0x182c578402d8e66 0x1142028c0170cfa)) (q (w 0x1fc3e740558cca 0x3040758050812b 0x6d600b875c81fb 0x5c3828bcf1845) (w 0xeac36484fa857b 0xc3c1b0839b0746 0xaf40808893093a 0x1cdc326840b00fe)))) (q (q (q (w 0xc3198483002e 0x9d420585510e0a 0x3f4075802d0e66 0x9e439980950d86) (w 0xd465fd81b481fb 0x1b0c39b864d0579 0x238c080884d0906 0x9e404a80fd08f6)) (q (w 0x3f62328733005a 0x155c1b2c4830579 0x1cdc32685871576 0x11944db80550d86) (w 0x3ac00180c1002e 0xb407e812901ae 0x89c13a82790e66 0x1540d78c2680ab))) (q (q (w 0x19da02ac73304f2 0x18f207ec0170d26 0x1c1436185590cea 0xb413c805510c6) (w 0x2ac42a6402d8e66 0x2b8438240559012 0xece3648a8684eb 0xf96140859d02d5)) (q (w 0xf9e14e849b1641 0xbfc14283e50e09 0x5c39b8b070bd6 0x20ec36182d7027a) (w 0x6ac08982d11476 0xc2c2802d0472 0x2c7c1404113822e 0x8e40a1829d07ce)))))) (q (q (q (q (q (w 0x2c52089c113005a 0xcf424542ff8362 0xf8c3f38428867b 0x1fe21f2cadd0fea) (w 0x6cc3e443e7804e 0x116c07588d1046e 0xc02142378112 0x2b5c04988c08087)) (q (w 0x11461ff865487d7 0xdde1d08377073d 0x23b44d5830906d1 0x122e016828088fb) (w 0x12663898b810e19 0x274a24ec8dd0481 0x122c13e45338282 0x122e042813084fb))) (q (q (w 0x5760ae829d04f9 0x2361c389590119 0x2f5a2cec62d0261 0x155c17845ff8402) (w 0x180e2ac863c85e3 0x3420c6c1ad0319 0x145fe40d1852e 0x16362c689608c5b)) (q (w 0x2faa319c5931521 0x116c245463d88b6 0x19562c98c568917 0x2f7233ac5891119) (w 0x1c61046b38aae 0xbfe23f82fe8d83 0x18da23fc5890bf9 0x22456945898aaa)))) (q (q (q (w 0x18de2c787508bfb 0xd022c9c593122d 0x1c2694341842a 0x7160e284d489a7) (w 0x108a159c5590565 0x164400d44238b22 0x141c23984c68037 0x137450580470bca)) (q (w 0x11e10881a903e2 0x1142180c0170601 0x15541214451804a 0x11ce2c78bc88487) (w 0x2e3226ac1410ff9 0x394627458f8532 0x4662aa811881cb 0x1b0a269c55909a5))) (q (q (w 0x1d6c2c8c1f90f56 0x256c1ce45e58606 0x41435a46c58e46 0x1ba60d68a188d8f) (w 0x1786346871f0bc1 0x152a37fc13f14f9 0xe945f8462b8c56 0x1cce0ff868c8e47)) (q (w 0x190e38086650c85 0xe1239dc45914a9 0xd9c26447478786 0x6a402382110a12) (w 0x13bc33d404789ba 0x20c457381f289df 0x14245e885048e93 0x2fe40084db017e))))) (q (q (q (q (w 0x28622bbc9870aed 0x236a3a4c5850e92 0x2f3c1ec475182f6 0x1d8642686eb0e06) (w 0x1c62304c6090d95 0x16223b5c6d5051a 0xa342c640bf817e 0x1abc17386e68ee3)) (q (w 0x89c3cf46af8d7e 0x1afe22e84630a2e 0x277a3b9c0fb0f75 0x1a1a3c2c3e10e42) (w 0x7040d04687826a 0x70615b82b50076 0xc7c4d98c1d10f1 0x14142b788b08f13))) (q (q (w 0x272c07a83f68f37 0xc3fb40f58786 0x1b4c41987148f3b 0x1eb600b8a868f57) (w 0x114a3e1c0170f8d 0xd5c1c647c7968a 0x1f3e16e86b08f97 0x22123eac29b1549)) (q (w 0x2ac1e647d98332 0x1fb61d3889a8fc3 0xfd224cc4990df9 0x254a1fac58504b2) (w 0x302435e47fd9656 0x27ec0c885989003 0x8ba0c8c2870512 0x5cc236422f8196)))) (q (q (q (w 0xe0445c417382f2 0x117c36f48138eee 0x29b436948258dc2 0x2834013879c9053) (w 0x1e7622d808903ee 0x1622415c1990eb1 0x20b62aa84d9123e 0x16043bb817b1661)) (q (w 0x20c608c8774905f 0x316a419c0e70915 0x8e4156483b810e 0xa0c140802b030e) (w 0x1994519402b8052 0x1ada0c3c7050e06 0x2252420c71105ce 0x128418483230696))) (q (q (w 0x213649783688943 0x13140a184bd137d 0x28a41b48559031a 0xc1848323075a) (w 0x14242738368898b 0x2a1a273c003119e 0x2d4c36148519486 0x2d94273885110c3)) (q (w 0x128c14c892f0286 0xa142318017098a 0x1282262ca230312 0x288c0c484c5125e) (w 0x9f4497847c8313 0xe7a23ec00302ba 0x127c191834b010a 0xddc0ce432388fa)))))))) (q (q (q (q (q (q (q (w 0x24bc58b8161004e 0x19945d3419d84fa 0x1be44c986fa88fb 0x9ec188822708fa) (w 0x1cfc40880e70052 0x6040c58583114e 0x120c00b8ab50946 0xc5118323033a)) (q (w 0x1a5a23ec0850312 0xa224fc6951742 0x145425181810316 0xc8c0ce808501ce) (w 0x1a2a014c1891446 0x18043ae418b8cae 0x20dc26583530316 0x20cc081810f0586))) (q (q (w 0x15645118463002e 0x9ec0cec83b0d86 0xa401380250943 0x624511832308fa) (w 0x62600b83b28053 0x69460c4323850a 0x21c0b08bb303ea 0x20ca191c3230d86)) (q (w 0x1fdc012827b0586 0x21c0b08bb31076 0x2c4a1d9c3230006 0xf140c5880d1456) (w 0x145c419810f0a32 0x5cc16b824b0a26 0x1bec5db8b0708be 0x1b0c005868b0df2)))) (q (q (q (w 0x12642c188210e7e 0x5c1d988a71022 0x172c467400b9446 0x2c1c16b857b1102) (w 0x62e2ab8833021e 0x18dc2b0854b0e39 0xd4c46783a309f2 0x40c58383b51082)) (q (w 0x14640c58833021e 0xc8c014800b0e8e 0x1d742fd86930d86 0x204424c87370c9a) (w 0x288c00b83b3114e 0x7401287f88017 0x7c1f3418b8006 0x2c113818b04f6))) (q (q (w 0xed2005c3230006 0x132c16883530206 0x24bc005418b8ab2 0xddc42683a08017) (w 0x9ee001801d004a 0xe8413f819d06d1 0x272c1428311010a 0x9ec001868d176e)) (q (w 0x2c3ae860f0752 0x89c13f419d802e 0xf0c29d8285070a 0x5c3468707176e) (w 0x67637b827b033a 0x155c590828510a1 0x5c0ce8587142e 0x12820cec27b0052))))) (q (q (q (q (w 0x1ffc10e836902f6 0x142c28281d506f6 0x1b0c13d819d119e 0x2e00580290006) (w 0x1fdc01282c50505 0x2c04381611076 0x1a4c543400b8006 0x2e22d800a8053)) (q (w 0x1c04383842d0d41 0xec40cecaa70e0a 0x1b0a13dc6c30016 0x1cdc2d6419d833a) (w 0x1c1c3508017154e 0x2c09b827b033a 0xcb4073802a833b 0x2c03a819d02ce))) (q (q (w 0x2a1c1428ade8057 0x7d40fc8003000a 0x1d40158161002e 0xeac4e1402b8016) (w 0x2df42928a7a833b 0x2dec22d84e684f7 0x9ec0c6c3b1031a 0x2c4411c8463033a)) (q (w 0x2c13e88d7161e 0x62a0cec02b02ba 0x1bf416b818b835a 0x89c3ad8b630932) (w 0x17cc0da85fb08c6 0x5c453881116c2 0x2c231818d0d86 0x67414c8143050a)))) (q (q (q (w 0x139a0c6c02b02ba 0x75c26e82cd0b0a 0xec410c83bf039e 0x514073828283af) (w 0x117c2cf863916d6 0x2d8c24c8713048e 0x20440fe85830e7e 0x2a1c100870d114e)) (q (w 0x80437e818b002e 0x2d8c54385fb05ae 0x6340eb8463036a 0xa1414c8143037e) (w 0x57429a8017033a 0x62e005802b0d86 0x62c4dd845b18bd 0x7d45c5827c8317))) (q (q (w 0x1d4015818b02c2 0x50a005c0170016 0xc005802b93fa 0x2c58d808702c2) (w 0x1d6043816103ea 0xc03a829915f1 0x1c144b7870880eb 0x4d43af418b8dba)) (q (w 0x2d8c54382010dc6 0xa636180170052 0x39c11187e314f5 0x636005845b010a) (w 0x1d40c682850051 0x183c1f940298016 0xc5ef832a831b 0x6740058222833b)))))) (q (q (q (q (q (w 0x1452e41d782ce 0x7600e881a84f7 0x2141cf80270445 0x1f6a111c00b08b6) (w 0x88c4f680ed1012 0x25644f64223800a 0x1a32162c2230752 0xec4166c017176e)) (q (w 0xb1403a86c30446 0x15fc27e854a8647 0xb5c384892516de 0x175433b890f0d6a) (w 0xa141d686dd1486 0x2c03a86c30646 0x1d600b8223058a 0x75c03a819d0051))) (q (q (w 0x1d600b8b608053 0x1e5a0ebc0031835 0x204618422393d6 0x229432040818006) (w 0x14c4d2804e858b 0x13e03788c106c2 0x1322029c13f10f5 0x5940aa406f89ba)) (q (w 0x36c13d41558f7e 0xc8e2ef8b6081b7 0xc3a195c0790e5d 0x108449143ad86ee) (w 0xeb619483ac8767 0x840128c63129d 0xefe0b18803136e 0xa0c3a8824f1799)))) (q (q (q (w 0x1cf21e2c1e915be 0x1c1a1f3c1cd1762 0xfce36786a10e72 0x10b638187c70dd5) (w 0x163223ec3730ea9 0x22f42a54499852a 0x12862c281b1137e 0x9fa08cca390231)) (q (w 0x14a41f644a3853e 0x6e21f801a87db 0xd0430d84931605 0x313424782d2898b) (w 0x131610a84c48993 0x18a2265c24f0f3d 0x1343fb44e781ae 0x13455a44fd8742))) (q (q (w 0x16c229dc3350b2e 0x58c4b84561891e 0x46608c8b708b5b 0x131c0ea85010fdd) (w 0x21dc0bf8477180e 0x123c1ca847883ab 0x59403944779172 0x8b41e0851680e7)) (q (w 0x191432385950bf2 0x5dc27984d7124e 0xce401c8011038e 0x173455f81e70cde) (w 0x20442c1873f16c2 0x117c224836f114e 0x8b600b83228073 0x213a191c30b0f11))))) (q (q (q (q (w 0xa143d643a5874a 0xedc504867a8783 0xedc58188e4876f 0x102c21c8a9e876f) (w 0x212c0ed82b4898f 0x319c0fa44d78462 0x1406092880489e7 0x2bc22d8c1a50a65)) (q (w 0x4c22e5c6a10192 0x10122f1c4590bc6 0xc445c845f988b2 0x186e52c84048c03) (w 0x16da320cbcb08f5 0x140c54d46458fe6 0x2452323c479073e 0x208425683fb0abe))) (q (q (w 0x157e00b83570b06 0x50a32bc1a90e91 0xbf233bc213041e 0x137423242fd802e) (w 0x2d4226ec74f0eee 0x5c152467b88ca 0x8c414381c0854b 0x84457f41c182ea)) (q (w 0x30ec0328b2c8d17 0x17b62aa85ec8dfb 0xc12181c0170605 0x5c29f4305802e) (w 0x150600b85408a7f 0x13e229ec0170a79 0x5c27b44f9802e 0x159600b856489ef)))) (q (q (q (w 0x13ea2b3c0170acd 0x5c40744fb802e 0x17d600b85f48e3b 0x229a33ec0170cf9) (w 0x5c2c14737802e 0xfee00b83fa8b07 0x1a0239cc0171195 0x5c51b4681802e)) (q (w 0x1d0600b87408e7b 0x2d6a3a8c0171229 0x5c5844755802e 0x1e2600b88528ebb) (w 0x19ba3cbc01716d1 0x5c155466f802e 0x1f1e00b8b948557 0x2eb23edc0171109))) (q (q (w 0x5c22a47e3802e 0x187600b861c88ab 0x2eda3bfc0170efd 0x5c2e447ef802e) (w 0x1fe600b8c388b93 0x177a401c0171885 0x5c30c45df802e 0x19fe00b867e8c33)) (q (w 0x11222e2c0170b89 0x5c1ec4449802e 0xace00b82b287b3 0x1792170c01705c1) (w 0x5c32145e5802e 0xe1600b83848c87 0x1962391c0170e45 0x5c2e94659802e))))))) (q (q (q (q (q (q (w 0x1fb600b87ec8ba7 0x15d2402c01718a9 0x5c3d54575802e 0x202600b8b648f57) (w 0xfca3ecc0170fb1 0x5c21643f3802e 0x1d1e00b8746885b 0xe9201cc0170071)) (q (w 0x1c7c2e34017802e 0x6a409581f6874b 0x1d7c37145c782c6 0x37c210861a8e3f) (w 0x161414f87a51602 0x1a0c1e8857e8c37 0xe8c1dc84830a8a 0x24d428387010cca))) (q (q (w 0x84427287770a12 0xf462aa87031666 0x1c0a2a2c72b100d 0x1c143a0846f1212) (w 0x160c39183170e7e 0x7b4562873b0dee 0x2a940588701028a 0x1a3431487e50502)) (q (w 0x7643c9808900c2 0x20c03e800901c2 0x1c8e22c84068d07 0x25c414e82990055) (w 0xae07080070502 0x1bdc18b8a570b05 0x1cee22d84590dd6 0x1cec09883c11289)))) (q (q (q (w 0xac0a281630e02 0x185435a475f81c2 0x216c085818f050a 0x7cc0818115128a) (w 0x1d7c39d81f90262 0x1c040a280e1000a 0x37230ac02b02c6 0x1b7435a873b85ba)) (q (w 0x1a345e081350ebf 0x31023d2c7ad041a 0x1e943828a0b0422 0x56414282990286) (w 0x1e9630a84830056 0x182c2a8840b128d 0x1bac2f1867d0dee 0x1e9457680b1128a))) (q (q (w 0x58c38086150906 0x185607080070056 0x69408883331809 0x1436e885b047e) (w 0xf44594411181c2 0xb7c05287050e12 0x3742f981f9041a 0xa1434680750f5a)) (q (w 0xa640a18111055e 0x1e4c341829f053a 0x76430a80770112 0xf462d1867c8223) (w 0x161c6318027113d 0x20c074800508b2 0x1a0e59981868c2b 0x223d2c28b01b9))))) (q (q (q (q (w 0x45408b880f8c2a 0x1e0614687809037 0x1c0a41dc2ed0285 0x1bc2426c9210ab2) (w 0x9d438484f50f96 0x155c22c813100c2 0x157a27ac1b50c0e 0x1e4c427c4a70cca)) (q (w 0x123c2f183bd0e12 0x1164071813109ea 0x14f227ac4830aae 0x1c8a2f1cb830de6) (w 0x146c2058aa90572 0x1444333853d0efe 0xae625381b50c0e 0x178c3c9c5110ccd))) (q (q (w 0x13d4383828d0572 0x1843dd81d90906 0x155c22c813100ee 0xae640d826101c6) (w 0x834171845f0911 0x196c06e8751040a 0x102c19f8405077a 0x1bcc3c985e30a7e)) (q (w 0x1dc3dd86890dea 0x38c2ab84590262 0x81629a881b04c2 0x1c8c18883570721) (w 0x122622c813100c2 0x1224205885d0e11 0x155c10281b50c0e 0x1f2a102c81b01c6)))) (q (q (q (w 0x181c4ac876d04ea 0xf1c4454489836a 0x83437844f5880a 0x7e4244876d0d12) (w 0x1c1c27a89590f5a 0x1dc03087bb040a 0x38c2ab84590262 0x1a82102c2b91036)) (q (w 0xa3414587070efa 0x161c15c8205050a 0x8164078459109a 0xa140f781210595) (w 0x1b3c575823f12e2 0x81400480e30262 0x81640d861508b2 0x2ae415cc1f9072d))) (q (q (w 0x302c3674489840a 0x9c227ac2051036 0xb2c11384f507a2 0x7dc0a2848905ae) (w 0x6bc03e87b50182 0x81622c881b040a 0x1eca244c7a10cf9 0x28843fa44f5821a)) (q (w 0x212a29fc2850f52 0xf4413745e387a2 0x7e456b87b30182 0x18560a284590f5a) (w 0x185630a8809155d 0x27da378c9ef0f59 0x8143658c290baa 0xa2c35045d59816)))))) (q (q (q (q (q (w 0x14443d6864d0baa 0x120c22c87b301b2 0x364244869c8bab 0x5c0d044898182) (w 0xe5c36e86190f9e 0x4dc13a8225037e 0x7e410281d90d42 0x13d40818ad70a7e)) (q (w 0xc440a284890262 0x263414582870512 0x185423c8a1508f6 0x98403e803308b2) (w 0x1242ea41a1840a 0x2abc0fb8a4703f2 0x123c1e88271028a 0x1a7403e81a10462))) (q (q (w 0x30f414589ef0012 0x3ac06c80e30182 0x185400441a1840a 0x6860718c3d0342) (w 0x1f43e481b315e5 0x15ec271852a87a3 0x117c5a644898afa 0x10cc466452b8b06)) (q (w 0x173403a44338b0a 0x175625d87028a7f 0x158205ac0b5023d 0x47a0f4c58103d2) (w 0x2ccc25840b98172 0x63c26685831042 0x2240dd44b18baa 0xea41bd89a5073a)))) (q (q (q (w 0x73c25d858509da 0xb743de45618962 0x1b743d486cf020a 0x2d5c36e45d58d6a) (w 0xa144e586cf0c22 0x17541248add0816 0x58c31f86f70172 0x15bc2b8838710e2)) (q (w 0xfc02480070ad6 0x1141d083110d8a 0x188455781451586 0x6f42588585134a) (w 0x73c2b085570372 0x174c35a40498976 0x1d0435b40b98dba 0x1d04380456b8d72))) (q (q (w 0x2abc0a280490e06 0x26941d086210622 0x6f40dc8ac3008a 0x12ec2c285610aae) (w 0x6f2024c4b1039e 0x13a41c08557134a 0x73c258804909d6 0xe12024c5850976)) (q (w 0x16a41158b79049a 0x121455f41b980ea 0x13e419e84f68703 0x12c609f858e867b) (w 0x6d225dc7210afd 0x2f4c36544e98c1e 0xf4a275c6e10dbe 0x8c440245618cbe))))) (q (q (q (q (w 0x15c6274885e8adf 0x56c109807703e9 0x1b5432a86ac8427 0x175628885ea8b1f) (w 0xb7c06e4305860a 0x188627287a68c2b 0x84436180650f8d 0x155c2da463f83f2)) (q (w 0x1b1611883848b6b 0xd24564879b0afd 0x139454c82f3069a 0x2c121a4c141107e) (w 0x1c021a6c14105de 0x173436e87031056 0x84436185ed00ea 0x9842a1865103f2))) (q (q (w 0x16d42bf8525027a 0x252421945ed89ca 0xb8436f46518b0a 0x1bdc3a382310dc2) (w 0xb861d183870ca2 0x4f43bb82111661 0x1b0c22084ea8ca3 0x10cc10884830dee)) (q (w 0x1424282866b0fe6 0x1944170867d0f4e 0x11942f68249070e 0x1ca44b985190a4a) (w 0x139413085b50afe 0x188449242e185e6 0x1164494443385c2 0x5c32e83110dee)))) (q (q (q (w 0x160c30287030e02 0xe1c2218463105a 0xc1b344438492 0x119442a8b7502d2) (w 0x194449282110ada 0xe8c221877711d2 0x98412483870866 0x10ce17084e5027a)) (q (w 0x1bdc33e860b0b95 0x10cc2058959084a 0xd22170c2e1088a 0xb841798ac90aaa) (w 0x2494499892a8693 0xbcc564855508ca 0x1742219c4e505c2 0x8c4221c5f51246))) (q (q (w 0xe8c00b44458182 0x182437086db0846 0x10144778261088a 0xf0c36286dc802f) (w 0x15fc1708519069a 0x108e27282f30866 0x1bdc2018311002d 0x15542c2834d0846)) (q (w 0xf7c28c83491592 0x15fc17081410a62 0x5e27282f30866 0x100e20280c10885) (w 0x100c211c7470ded 0xf7c00b86e50462 0x10cc2bf85190a62 0x1614272834d0282))))))))) (q (q (q (q (q (q (q (q (w 0xd2417082f31592 0x1b94415870e802f 0x17cc2e687ab0cb6 0x183436181f900ea) (w 0x2b242aa80171492 0xbcc2728261069a 0x155c3af801785c2 0x1b6a170c2610f52)) (q (w 0x1772179c6b10e76 0x1b84082867f05ba 0xb7430e43498d72 0x1b84082c1050807) (w 0x15542ab80170d72 0x20845078bf28867 0x12ea221c5830c32 0x63c22182490a86))) (q (q (w 0x5c09e85a507ce 0x155423282e10ca2 0x141c284843304c2 0x19ac5e943e789ca) (w 0x1b0c2b7867d17e6 0x5c283848307ce 0x155423282e10ca2 0xf9e219826109ca)) (q (w 0x6645f9814f0cdd 0x7e410886c30ade 0xb84328801707ce 0x984272855508ca) (w 0x98c1e942e18866 0x16cc2cf865f0c72 0x1b72131c2870512 0x2e12170c55705c2)))) (q (q (q (w 0x98c40480dd05ae 0x13940df855d09e2 0x19f43f9866b05c2 0x10ce0fe8b9687cf) (w 0x90c2c483870c45 0x150c54e87848487 0x139412486ef0887 0x23dc31f8690888b)) (q (w 0x111417084e5170a 0xbbc5088b130a4a 0x13941f3845f104a 0xf9e23182430a6a) (w 0x2b241a686090241 0x20245c2444589ca 0x1bda25dc2ef09ca 0xfec1de83c30766))) (q (q (w 0x92422186ec8767 0x12ec14586a30766 0xbbc5088b13087e 0x90c1f386df0e16) (w 0xb842728261088a 0x100c35b42ef88c6 0x41417743b397e6 0xf9e22f86b8820b)) (q (w 0x2b2428c8243069d 0x98a121c4e50af2 0x37441b828d07ce 0x41412182d7039a) (w 0x19f433587f30766 0x13c423182ef0462 0xb8400b81bf0aba 0x7360fc8776820b))))) (q (q (q (q (w 0x2b2428c892d0ca1 0x372121c4e50af2 0xd3e38382ef851a 0x8c412182d71762) (w 0x1fcc08282e104c2 0x269c2be42438cfa 0x123c5d884651062 0x1b721d9c4e50ca2)) (q (w 0x4141d9834d0486 0xb8400b84e504c2 0x9b4009826a802f 0x4160718a3e8027) (w 0x4fc0b4893d1691 0x85c40942438012 0xb86084861884db 0xf221a6cab30285))) (q (q (w 0xf0c1fd43b387b6 0x110e064857087cf 0x146c42e82650709 0x1aac35483c30ae2) (w 0x110c36742658d36 0x1bdc55382650887 0x8c416f865284cb 0xa5c15086cf0e0e)) (q (w 0xb7c33944458786 0x171c23244bb8e0e 0xa6c0b189b70286 0x113c22d8459129e) (w 0x2ed43f9867c8a0b 0x6a4023874908ba 0xa8c38186cf0286 0x161422285050976)))) (q (q (q (w 0xf0c1fd844f08b6 0x10da0d4c4590dee 0x33428e89cb1226 0xe143058617020e) (w 0x19f439b87c30bea 0x6a2083c2310786 0x116c37587091822 0x6a430a86aa8353)) (q (w 0x22e20d4c6dd050a 0xf3e2478119079e 0x7d40f88acd16a1 0x11140a28734888b) (w 0x116c0a1867d0b46 0xa7c404844f08b2 0xa8e15182a1050a 0xf3e1e78bb10285))) (q (q (w 0xa8e36e82a30d41 0x50a22ec1f90781 0xa6c25dc163088a 0x271c25b886e8a0b) (w 0x14141538b351436 0x4cc17a42a78b0a 0x116415385050ff6 0xc52153c44f08b6)) (q (w 0xf220f8c1f1096e 0x129447242f587ba 0x42c0f989a7096e 0x116c22c80b3025e) (w 0x7c40b28243019e 0x116c22c85850706 0x7c60a0813f089e 0x4cc36783e70691)))))) (q (q (q (q (q (w 0x46421f84590dee 0x2dfc12b82f503e2 0x9541fa8259049e 0x161422e82a7052e) (w 0xa8c3508459050a 0x4cc17941a98352 0xa1422d81a90d3e 0x7c60d884648353)) (q (w 0x90e0c18b351436 0x1f22151c5850a01 0x2242153c79f0586 0xb0e5fc81f3173e) (w 0xa9c16185b10285 0x1614087812d025e 0x4b6151844f0486 0xa9e1e183fb0e05))) (q (q (w 0x9ac3ca85eb0565 0x11140a282a70d9e 0x27443f58a3b05ee 0x89c168828508b6) (w 0x113c151824305aa 0x116437b812d0b0a 0xa8c22782431076 0xb0e2c2812d05a2)) (q (w 0xb0c3c581d10285 0x113c121858505a2 0xa8c5fc812d0546 0x1ba096c44f0486) (w 0x119430181ad06ce 0x161462684c91762 0x1a82037c45b08b2 0x4b60d48b3b025a)))) (q (q (q (w 0x119425084c50285 0x1bc3fa848f1856 0x1c140d4c45b08b2 0xa1c40141ad889e) (w 0x8343f187ad072e 0xc4c09b82750d1a 0x182c2f5864d1396 0x119c367867d0a22)) (q (w 0x116427386f708b6 0x6b422781a90a6a 0x1c1410682a4835b 0x120c09b82750d1a) (w 0x116c0d6840b0aa2 0x116c375844f0352 0x131423283408353 0x28040928b26835b))) (q (q (w 0xfa408e41258282 0x16142bd82f104be 0x45c2d5411d85d6 0x1b4c3c087148487) (w 0xf0c1fd87170d72 0x116437b81330fd6 0x6a459d844f09ce 0x59427f8a6e8547)) (q (w 0x2c4c08e823d0012 0x90c15182eb024a 0x113c0d6858509ce 0x476232845908b6) (w 0x694092c12b1415 0x113c0d6811d0286 0x1d5a08ec45908b6 0x4bc08a800902ca))))) (q (q (q (q (w 0x11c0d881431406 0x116c22c81ad023a 0x161422784e70486 0x4763ab8464808f) (w 0x4be041815502ca 0x6b6227812b0ead 0x56c0a1812b149d 0x2408a8a03035a)) (q (w 0x6b622785850362 0x50c3f582eb126d 0x4ac0998a4f054e 0x56c0048115019e) (w 0x4bc0d68465062a 0x116c0d48b3b008e 0x139c12184590dee 0x4b43508585089e))) (q (q (w 0x4be16d85b6808f 0x3c4023818f0171 0x177439e40b98266 0x1b3c35a86c705ba) (w 0x2e40f981f90dba 0x139c023812b0266 0x2e6078812d089e 0x1192078c5190709)) (q (w 0x4ae00489b70366 0x6a6041816503ed 0x1b7436784030d69 0x204c18741ad8d8e) (w 0x6b436e42a3884e 0x29fc04f888a835b 0x2a9c24788b9098e 0xf3c44542a78dee)))) (q (q (q (w 0x123c45c829914fe 0x2aea161c9790fea 0x201c3d68483050a 0xbce288864d041a) (w 0x1c1437582f58d1a 0xa0a17bcaa70586 0x29cc557824f11a2 0xa543f7424f82c6)) (q (w 0xc4e350868d0e0e 0x1a3406080650bbd 0x1a4c03a80510dd6 0xb0c189405183b2) (w 0x12ea161c2f700a2 0x93e22d8459049e 0x1614361816309e5 0x2e422d84590586))) (q (q (w 0x1a8422186f68587 0xa9c179870485ef 0x116c375868d05ee 0xa9e22c82c30172) (w 0x1b3c346828b0fdd 0x102c17b42c38d42 0xbce05c8459054e 0x1f9c45c8a7f0545)) (q (w 0x29cc14e824e8547 0x93c02886c2849f 0x10ac20582f30546 0x116c05c8459054e) (w 0x15c406085de80a3 0x1a3417b806500ea 0xa143f7424f8dd6 0x102c553868d0fea))))))) (q (q (q (q (q (q (w 0x7641108905049e 0x7e405c845b08b2 0x9640a1422180a2 0x85410887f511d2) (w 0x93c17a8704849f 0x116c2058aa70dd6 0x1b0c02880b908b2 0xdfc07a42598442)) (q (w 0x120c3d681630c16 0xa9435082f70cfa 0x9d448287050dd6 0x7e405c845b08b2) (w 0x96411086c300a2 0xc7411c83d08547 0x58c22c8b1d0286 0x2e422c82f70782))) (q (q (w 0x84410a825903f2 0x14411086c30546 0x1ce039800880a3 0x119429781550011) (w 0x90c175893700e6 0x85c03b86770b0a 0x4d40d6407380a2 0x142039c05100e6)) (q (w 0x1cb435a4155826a 0x7e403981550e12 0xbac49b800880e7 0x2f0441c81430ec2) (w 0x63c22d81ad0fae 0x1b720aac07703e6 0x10e20d6c9ef0bc6 0x13b459f83f50f0a)))) (q (q (q (w 0xf9424784dd076e 0x161413688b90eee 0x1b3a10ac43b03e6 0x1dc0fa8145035a) (w 0x6b605c805100e6 0x1194472848307e5 0x10ec10a81ad1072 0x7d40a2813502aa)) (q (w 0x2e422d8073140a 0x84c03b84590dee 0x1c12039c12900a2 0x1b3c03a85f30f32) (w 0x1cc36180b90d42 0xfdc0be837e80e7 0x183c37584c71576 0x1bdc1e181b50ae2))) (q (q (w 0x55624786f70192 0x2b741e1823101e1 0x55409680470d3a 0x116437b80b908b6) (w 0x15c2039c6cf00e6 0x1b3c06480f1954e 0x1aa400d8106825b 0x11c34f869b0d3a)) (q (w 0x27bc55386f70b0a 0x116c05c807304ca 0x1bdc039812d08b2 0x50a00dc0b908b2) (w 0x4642448465118a 0xb5c0fc8ac90922 0x244a023c0dd0f5a 0x10fc21b87070e3a))))) (q (q (q (q (w 0x272c06380c3008e 0x19f433483c30ae2 0x1ce1b88704808f 0x6d42fd860f008e) (w 0xa5438340478dd6 0x1c22023caa7008e 0x19f433482950cea 0x11e37b80470e0e)) (q (w 0xb4400489d10225 0x784199818f047e 0x4f42c2870510b6 0x59c03a85cd055e) (w 0x11c037827d028a 0x116c05c80510036 0xf92083c58508b2 0x15dc0c541138432))) (q (q (w 0x16141c285191772 0xac42c9412d88b2 0x1c1436e81e1025a 0x44c03a85f30b9a) (w 0x50408389e9028a 0x2e402880470786 0x116c00d858508b2 0x31440394107920a)) (q (w 0x1c140a281e08227 0x13244db8199025b 0x1b7408984650e06 0x173400d8459129e) (w 0x1ca089c45b00ea 0x144023811300de 0x6c2c284590172 0x2024083828508b6)))) (q (q (q (w 0x2b6a037c107050a 0x2d0c0bd807384fa 0x4a450b4107843e 0x41c247821b0286) (w 0x14400d804703b2 0x161422c845b0172 0x2c941f2410780de 0x102c59c854c8227)) (q (w 0xc3427782bc8253 0x28042a68bd90852 0x9fc5428483092a 0x4a457880c1142e) (w 0x6d430788e30286 0x41c08985830c9e 0x144023806f164a 0x116c00d85850172))) (q (q (w 0x25fc50b410788b2 0x44e0948af10182 0x50c039c15f00e5 0x183c59281070226) (w 0x1614023806f036a 0x14405c845b08b2 0xc09540478036 0x311c0158b2515be)) (q (w 0x58c0fb845908b6 0xae02880770036 0x6cc18e88d10995 0x50c0158bf708ca) (w 0x84c6238a1303ee 0x116422d816300ee 0x1a8200dc01b00a2 0x6c05c86c3008e)))))) (q (q (q (q (q (w 0x161a015c5b90037 0x7bc2ce40478036 0x3da028c115143a 0xcb4480406f851a) (w 0x17cc3fc40b98f72 0x1ebc1fb88f30c22 0x2404188832d0786 0x6c05c81310182)) (q (w 0xc4427483068173 0x273a089c901020f 0x24c0bf83530fd6 0x2e2094c225026a) (w 0x4c40608129091e 0x7e40c28311022a 0x7d423d84810012 0x22400d809503ee))) (q (q (w 0xd4205cc46511ce 0x4a60ad84390816 0x4a2095c3250369 0x45447981310182) (w 0x11d418880890036 0x1dcc07c85508253 0x243da8117018a 0x6c23a87070252)) (q (w 0x2e605c846511ce 0x2ae4281809300a5 0x11e41a687f70a42 0x22400d84650172) (w 0x1eba05cc01b125e 0x1f2404a88d10b5a 0x3e604481630016 0x1c2d780c10225)))) (q (q (q (w 0x22400d81150262 0x7c447341138dee 0x11d444b41298a46 0x17c32383610726) (w 0x4dc0998465044a 0x45c42280c50ab2 0x25455c87b50486 0x44c09480090f5e)) (q (w 0x22400d80b90a6a 0x4c202fc0f90dee 0x26da044c01b0f6e 0x20c02f801b18be) (w 0x8f400440958056 0x20c3db80b98596 0x15c207cc1ef00fa 0xecc00480b30182))) (q (q (w 0x1bdc3db854d0816 0x95412e825104b6 0x44e3f586728167 0x17cc089806f0db1) (w 0xba4059870700ea 0x58c0a180f905ae 0x20c03e809502b6 0x23cc00440958056)) (q (w 0x59406e80b393de 0x6c07cc1f51572 0x6a4004411385ae 0x45408b82c10253) (w 0xb5c15c811282ab 0xe5c0fc80f88227 0x14409440f98036 0x15640d887570c06))))) (q (q (q (q (w 0x14f413786d680a3 0x120c33e86690b46 0x1464296830b11ca 0x8f405082a904be) (w 0x2cc060800911e6 0x6c02884650112 0x1b3a050c165028a 0x89c33e85a304e2)) (q (w 0x1ed408b82cb0182 0x6c0a280a1035e 0x3c44798b3c8143 0x7dc0d7801b0dee) (w 0xed41ab8bae8167 0x4c4081810f0f56 0x1d42f987370c2e 0x4a406080b28253))) (q (q (w 0x7e400d80510dee 0x2852050c0a103ea 0x3e405081431566 0x17c089805108ca) (w 0x28600d802b012a 0x7dc2c0818f0ec1 0x222059c46500be 0x2260b2801b0f6a)) (q (w 0x3e61ec856307f5 0x44e36c87790d55 0xf0c37580f90e05 0x1bdc33e85a30226) (w 0x1fd207cc0c1028a 0x3e43b082a101f6 0x63c05c40f98112 0x2e60b287b701f2)))) (q (q (q (w 0x4dc07d87f50449 0x3e655c80c50542 0x4a63a78c2b12bd 0x71c1ea83370f0d) (w 0x15c42b2856707ee 0x23cc1b581130786 0x182c2d18009061e 0x51439b87a30cfa)) (q (w 0x5d42a685190a52 0x9141cb80dd050a 0x102c2b841138036 0xb5c05c415b8182) (w 0xc2c24a888a8173 0x3e40ad80b90226 0x2cc0b280890182 0x1bdc2328a930286))) (q (q (w 0x554501408980be 0x6c431880510286 0x284044801b0ab2 0xefa028c0950056) (w 0x2540288163023a 0x1b0c015801b00be 0x17e14280dc80a3 0x1df2044c0ed04f5)) (q (w 0x1d4c1cc4095853e 0x1b8a050c4570646 0x10043f040b386e2 0x3e627e81f68173) (w 0x892089c0eb0fc1 0xfbc1e6411d9636 0x17542f241558156 0x1fbc39886c282cb)))))))) (q (q (q (q (q (q (w 0x1a344cb85490a06 0x8244b641678762 0x3742fa82b10a3e 0x1fbc22487510de2) (w 0x1c0c350828b0cca 0x20d20bac7070d9e 0x1a340b381750342 0xe7c1ef83b108ca)) (q (w 0x1340b287050142 0x1e3c019836306c2 0x3a41fe8401020a 0x1a8414581550dee) (w 0xef406083870d9e 0xd4c089845b0156 0xcc06c87e08067 0x2e409383a08067))) (q (q (w 0x1d2a019c45b0066 0x28622b83ff0836 0x28c2055c49b0ef9 0x2e633780750dfa) (w 0x50414c8b1104f9 0x23bc0198be28227 0x16340e0896282ab 0xb5c08c416585be)) (q (w 0xa34181806f03f2 0x5d639f858282cf 0x50a0bdc1c30b79 0x2552089c11302ba) (w 0xe142fa85710a32 0x5fe2ac846482bb 0x50a038c0710261 0x6c43188a4f1406)))) (q (q (q (w 0x111c1ee8874830b 0x10141f083428343 0x1c6432d86d4835b 0x8040fe89268363) (w 0x4d453541f1838e 0x3840858007000a 0x18cc3b580dc8413 0xdc2109c5110bd6)) (q (w 0x19c2ca42158f52 0x854382406780d2 0x91c126874680d3 0x87e416883c842b) (w 0xefa110c29d1549 0x155c05d42258036 0x9161b685f68177 0x1d7421b843d006a))) (q (q (w 0xf0c208840d06aa 0x10f40208612806b 0x1061aa84170722 0x165436e82151301) (w 0xd640308757060a 0x514133814b1756 0x11bc1c5838f0cca 0x19ac19f833b08d6)) (q (w 0x32c2c186050cfa 0x1c0418b812b019a 0x27c436e414b8786 0x11040818703044e) (w 0xf5c3e183fb0e8e 0xd40a5804107aa 0x4ac06480cb019a 0xc5c30b88110c0a))))) (q (q (q (q (w 0x6c38087370b06 0x116437b86cf0786 0x17643078726806b 0xa2c380843104de) (w 0x1bdc36786a10192 0x113c361801b08b2 0x90c44e4035806a 0x116c01a86ea8083)) (q (w 0x32e0ba846c806b 0x9f2020c5850081 0x52e14e89770302 0x37205fc21f017d) (w 0x9a41fb41818e3e 0x14fc3b1421f8e82 0x93622f87128487 0x177a128c28b0555))) (q (q (w 0x314c0f3425580c2 0x1d406e85cd05ae 0x6162ac818484b3 0x1bda05fc555017d) (w 0x26f40aa425b8b96 0x97e11a880484bb 0x1c5209ec13d02d9 0x1c5c36986e10ee2)) (q (w 0x99e218864282db 0x1a4461d87410d1d 0x11cc3b487d284d3 0xa860b18aaa84db) (w 0x6320bac175157d 0x15d42fa81b50a1e 0x2bba0c6c28f0192 0x60c0a1428f88b6)))) (q (q (q (w 0x2462151c1f515c6 0x3b44f942a785ae 0xaa61ad85ce81db 0xee15a803b056d) (w 0xb6c39f87f304c5 0x160c33e87ad08be 0x1c4c32d890f072e 0xe601c852a8557)) (q (w 0x4f60de813d103d 0x144a157c3170eb9 0x256447442b788d2 0x13542f842bd9026) (w 0x16145a542c1891e 0xbd6265862885e7 0xa0217bc4e10cad 0x86c1f8430594b6))) (q (q (w 0xc1e060826e8437 0x28639780a102a9 0x90e38182430db9 0x2f32185c81f0d85) (w 0x60e0fa81f70306 0x7d60fc85090d91 0xc4e28d82df0ac9 0x154218ac2170d85)) (q (w 0x31a218ec2851442 0xfe42044323865e 0x1d02192c459080e 0x1b0a008c00f0022) (w 0x69436143338422 0x10dc0848244866f 0x30c0638355076a 0x6c38083170e4e)))))) (q (q (q (q (q (w 0x1a8420784130dd6 0x17ec30786070786 0x116c22c86f7036a 0xdc12380008213) (w 0x283c5c080dd055e 0x3d406180c706ae 0x1ba418b87270e06 0x6c080870108c6)) (q (w 0x183c13086a10dd6 0x1cdc408863b036a 0x50c08486dd0dee 0x1164553840b13aa) (w 0x19c4fd400188b6 0xd543618215055e 0x31c15987ad01ba 0x1c9c38180f50186))) (q (q (w 0x6c380884f062e 0x1a8420784130dd6 0x17ac0da860f0786 0x1b7422c86f70a22) (w 0x4384845b0212 0xc5c00d87008003 0x116c22c86f70dd6 0x3241e180678256)) (q (w 0x1bdc35080010d9e 0x324033400188b2 0xf0c36e814b0d9e 0x437b86a10212) (w 0x62058459154e 0x1c02033c2df0f49 0x31e37580c38d02 0x4482801b08b6)))) (q (q (q (w 0x32616d8c488003 0x1fd207ac1850d85 0x1b0a084cadd17b6 0xbe40e0412b9416) (w 0x6164708bf68297 0x7e436e890f0e11 0x50c068800905e6 0x29e405f80d71656)) (q (w 0x36c2c2801b08c6 0x31a0e0c001089e 0x1bdc00d80c7806a 0x1ff20e0c1c108b2) (w 0x113c020821581ae 0x29e40e080418002 0x118c000844f0b0a 0x244417941c18036))) (q (q (w 0x2400080d71656 0x35c595814301a2 0x118c17b80db0002 0x31c000844f0036) (w 0x116437b801b0382 0x31c17f8040818f 0x6c2318001089e 0x31e3ea80008083)) (q (w 0x492020c45b0081 0x42278a2f039e 0x50c06b830481a3 0x2a0428340db8002) (w 0x120c0a280db0422 0x199418b846b0e82 0x19ac37587030e02 0x1bdc020801b0cfa))))) (q (q (q (q (w 0x422780c708b2 0x85422740c788b6 0xa7c62e40db8002 0x7cc06880d700fa) (w 0x113c06d81a50422 0x35c00040d18002 0x6c06880c681b7 0xd601a8680818f)) (q (w 0x116406386f70dd6 0x31e22d801b0e02 0x29ea068c0db0505 0x514321872b053e) (w 0x1d44113851901a2 0x1c1433283c31702 0x437b87030e02 0x6c06387371022))) (q (q (w 0x1bda000c04108b2 0x6c3808459006a 0x157a000cb3b0002 0x17ac0b2401b8786) (w 0xd639b87830a22 0xf0c23f404192de 0x3460c18628818f 0x9aa009c5bb0025)) (q (w 0x17fc0f240db844e 0xb7c3ec412583ce 0x58c17a80d082cb 0x60e14a867e81a3) (w 0x2820d2c00112e9 0x61436140a180c2 0xb641058012830b 0x100460041c185b6)))) (q (q (q (w 0x7060e0806e839f 0x220f3c1950569 0xed20f9c163165e 0x9ec36142119666) (w 0x9161088702842b 0x2c40a2828504d9 0x2244348a511802 0x155426f42478002)) (q (w 0x3e600080f884db 0x1b0a11ac23514a5 0x2a540e040f981f2 0x1b44118865b051a) (w 0x168c28885eb0e1a 0x2e3c22441c18cfa 0x198c1e982b1095e 0xb6416d859f0c92))) (q (w 0x12ba13dc67d0fe6 0x5d20cac195038e 0x1eb413d817702e2 0x11f20bac45f01ba) (w 0xbe453184fb0392 0xdc424282910526 0x75c36141c7960e 0x393))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,223),(5,963884132261617799),(8,58830784421895),(9,6287799533827022899667315317899304),(11,139104395567159),(12,109962371203209),(13,563008783870779471),(14,999913480378310791),(20,136903090692231),(21,16980435131),(22,1121499123834839191),(25,14161666199),(26,563008231497457710),(28,37480648475195075696345126),(29,1414163272303001611),(32,563012082942304311),(33,8486502190685306970251),(35,2048231),(36,16846266539),(39,8191291231262745960587),(40,1040449174217523246),(41,131953543487632),(42,136903359135890),(44,94909310618569417463054383),(47,1515580),(51,68723436609561),(52,136355549462575),(54,1058442681200550027),(55,175929981108279),(56,999883789739106439),(57,1121523313157791913),(58,432),(61,62871780364736984255660168),(64,8486434621845811880075),(68,968376186748395655),(70,9335174030109829619916),(74,1121523864993980569),(79,9335174030110903435433),(80,1040449725315358735),(81,76473192009122789901680778),(82,175934343970872),(84,56826413423925238221193367),(85,9187564034427402395801),(88,116010826260627),(89,1080966169043075119),(90,66497856869814173953056908),(91,65289853396423623583121544),(92,69520835506133846121111594),(93,1139513521673158810),(95,1139543212648317134),(97,126449743487055),(98,963870386017198219),(99,563016479713746973),(100,50180425797706665224329715836525076522),(101,57181517660198),(104,1040432130981806222),(105,999917329071677587),(109,1396214294534086694),(110,491576),(114,69521425950597086451187859),(118,968387731620216967),(120,1117010365533315094),(121,999899732926120074),(122,1058448727105191982),(123,21475328056),(124,8634008580481728233518),(126,131953073455164),(128,1139513522344231051),(130,14429642890),(131,13355376662),(132,616566985868110800645122334872),(136,136901480013971),(137,1121499123834781831),(140,1139543212648005808),(142,72542412189929220768891024),(144,1548344),(145,1360112928539418638),(146,91282754872004453815599118),(148,76171514199764864320848078),(149,1085462629361762350),(150,1360219040068788266),(151,61479310120980861655055242699146149928),(157,222104838832168),(158,4746653355894328169277149863297158),(165,94904587815235734427017262),(170,127008090284239),(171,6125540256393235927987932551790632),(173,14563860567),(174,9186870406958606073878),(178,563008781253206042),(179,11807055750386760491063),(182,96723363845204846522581098),(183,1072111691360620170398830813226),(185,1612345298024603689),(186,896306069570746412210724495416),(189,32038784983802034270830602),(191,16846184635),(192,1080966175620202552),(193,1441218405171699737),(194,74962256293718160636829742),(195,13356577748428913426506),(196,131951059468335),(197,138554572750895),(198,544983939262373913),(200,117276946601783268303298598),(202,13355924648405873598509),(206,118211393020039),(207,7933036814229268684846),(208,9298158933777355210902),(210,2072811),(212,127005338452103),(214,74961592165889465115672726),(216,1117024661197946928),(218,428),(219,76473450479738993033724076),(220,481930244065239087),(224,8855473083358559125563),(226,901317066687058524539715969067),(227,111225750742073848474951727),(228,8634008573885799260206),(230,1121528814205984817),(231,7933050320630373081254),(233,114363102478471),(234,71032029764230423021699239),(240,1360149213027319846),(243,11585037196439035723821),(244,623997044324487282064853688491),(245,4787230567801684267853193982386351),(248,4575283464424284102703),(249,69822329100303203287777414),(250,1062963870932803631),(257,747788327911460538984306098190),(258,14429937839),(260,8191282210867271409811),(264,1558358727949213722),(265,1117024661197520943),(266,837770146072289326),(269,1085494517749325969),(271,846783329437295936797848035379),(272,1121498574078992553),(273,7895891077219287007257),(274,8523413693231168676015),(278,824241198402494478),(279,11437373171306787553299),(282,255033481667318745497812131850),(283,1058459724167897239),(285,968375087236817043),(289,1053944570607689742),(290,1558374127755780122),(291,487322569096890848313996048740833207132263),(292,1139547611097399374),(294,1080992560946405475),(295,9187564043225642967215),(296,1441182120482643985),(298,15975704609037249544239),(300,56523849801459286612951054),(301,1540348730506149943),(302,1040449725315334290),(303,481917598875992083),(305,61484056214735868069710193856604463148),(306,1135043459901997208),(307,1053968768856555567),(308,70730646769464014830690320),(310,1139539913509298381),(314,131955220938833),(317,7342539321923554608827506421620776),(318,1121499123901980838),(327,932345738515603598),(336,9187564043223428407471),(337,3772981326741708165829318463864974),(338,62129386946608),(339,9335178530960275210301),(340,13355924648407215857675),(341,72544182757564033626726448),(347,13651113089833116254247),(348,1450044),(350,9187577559523090161840),(352,9298280541963484070064),(353,100065759854639),(354,569517707998417786829486104726),(356,8191196638075767971982),(358,9664135215),(361,8560329705974331482318),(368,32439284350987),(372,103916399558813),(375,8120664119),(376,139100771729565),(378,1040432131384664214),(381,616564870211069025041126121676),(382,1441214007192518703),(384,21475328048),(385,21475295280),(387,1396198901371297830),(389,8633913987295756763182),(393,1711436585998581819),(394,132503030603822),(396,1058442131310518414),(398,1121523864993972281),(400,1121523315976560841),(401,1040449721490096263),(402,968387732626915470),(405,1040449725315334289),(409,132503030833198),(411,102815948431406),(414,7464223873909382567510261274902572),(417,74961592138866218084008086),(418,9187478466036227449016),(419,1121515067826962569),(423,16643489847),(434,13577938677313428070447),(440,7583760431),(442,33853944816850376856010792),(443,999912930488664206),(444,100953940049993599566864398),(446,6125438744705404038538038238920710),(448,13208413754460539248678),(450,7785300018),(454,1504246261309063182),(456,1504245711217672206),(459,491568),(466,11142617126028152455182),(469,116562259992721),(470,69823657405504043890573454),(474,190221350682650),(480,1515568),(482,55314887182995331025617034),(485,616567892525618061064776859854),(498,75264524642103368145567896),(501,8191286710067577102475),(502,75263749811297729922900116),(527,119311441690777),(529,14362247218),(530,136903761952921),(534,128656685629466),(536,126456051392551),(537,59485386977857125768472550465236992038),(544,1666395639640449079),(548,58830449360938),(549,16913244316),(550,96768433111086),(552,126458401448087),(553,1558304301116940314),(554,3948067150369521066031),(571,75264524642109966758838415),(581,113809789468807),(588,1441220608355950617),(590,9335178522162370076818),(591,111834936590338226538299408),(593,1121496924475826326),(600,9335174029561080242357),(609,75868655510502512621174958),(612,75264524642109967228846253),(617,1058448728984338571),(619,777520038636113978410867761199),(629,886435798775119776134115835951),(634,999895335081001099),(635,1657386792527921200),(636,1657386792527724592),(638,70730351734178520023523470),(648,413),(650,132505044328583),(661,59380809392170),(663,76473782584190414391574709),(665,1139513522277163178),(669,4746653366775841281560113031790726),(670,1693419988130267192),(672,1693419987324829752),(674,13577920657409239015441),(679,1121523865061097589),(688,120906233110589793607516210),(692,76171219020329538498928782),(693,8634112140176970268700),(695,481917599413035034),(696,5906292758),(697,1548336),(704,1121528813870399654),(705,424),(709,14020088508102268911645),(710,175930249535544),(711,96722920826066617038716975),(712,113810862383150),(714,213856219643910),(715,69521425946094037854437510),(716,213308745809960),(717,222652312666118),(718,75566054927062595078873230),(719,224853617901608),(720,75566497648920365718945964),(722,8486322025807343861928),(723,104580717400733504317603866),(724,3547451),(729,220455571390504),(731,7504798598752546588746912274677800),(732,16980361403),(735,8560329705972183711912),(736,164378196393990),(737,995410430440046736),(738,11807033199946923212847),(740,463901001343385614),(742,3547439),(744,136349642858551),(745,3959767069),(747,8633913996085943459883),(749,3547447),(751,15975704609030874193934),(752,91280319496422627664584742),(755,13208332681418425950255),(756,76473782579670868758519963),(761,3547457),(764,118761685926038),(765,3514715),(766,70730646913613844569997446),(768,936862531476611143),(769,129205234262155),(771,3514703),(773,3449175),(775,3514711),(780,32439284351002),(781,9261387039519393898649),(782,32989308706842),(783,8892389088408227872910),(785,9335174030111171772494),(786,1441220604195176496),(789,75264635363109005356892328),(790,8486470650642897944723),(791,72543740526655808182812814),(793,175929444237359),(794,69521425946094587946270859),(795,544997684231667760),(797,3416427),(798,113809789468811),(800,8560329705972183736494),(802,8539201488538781780368222090264616),(805,549710062648836114465542234251),(810,1441220607818981405),(812,11807051246232075173935),(813,8120623152),(816,111834272426525270594928690),(818,15705358435),(820,3449209),(821,3449191),(822,623996742093032377856596476104),(823,26391433527334),(825,68727597662268),(828,3383667),(829,8634116675671562698895),(830,420),(831,175925820325917),(832,56630755123279),(833,109417084915129658791018603),(835,102265117949968),(837,1085496714558021798),(855,138550948626493),(857,9261387053816064991401),(863,13651613032277540520018),(864,76473192009125538680750227),(867,10469466139),(868,131951059410991),(888,136351656902704),(895,76171514195260712118722727),(913,118761685827734),(914,13577366650333239574575),(915,1540287703248658454),(917,136354877808745),(918,8389001245),(921,9664077871),(923,416),(924,14021083914122044071965),(927,3481959),(928,58830784872486),(929,8486326530506415587462),(930,94907429023652301324623898),(931,7785340978),(934,8892366588004559020166),(935,75264524642109967228846280),(936,7785431122),(938,32989308665882),(940,11142297321521979711530),(941,175929444204591),(942,43435675926542),(945,11142315338119512449038),(946,118209782169742),(947,1396182408629731366),(950,132506722082992),(951,999917328803635350),(952,1441220608355950647),(954,1139543212648366288),(956,1396146123604959254),(957,1044962122311065775),(959,66527433523256),(964,481918149437308975),(966,3481903),(967,80273946493006),(968,13892706350),(970,3383607),(971,58830784905258),(972,1441214006856900633),(974,8634112168222034092202),(980,16644489273),(982,458800),(984,842267148361449518),(985,999895334879674507),(986,999901933358727307),(988,12550627462),(989,113811198787734),(991,127008760782983),(992,1414163272303042586),(993,6174728218),(994,1085494517078286505),(995,463901001410535438),(996,1040432130981970062),(998,1035930179346415677),(1000,1135035759427665981),(1005,32989308600346),(1006,8191327264458348617875),(1007,113810661916807),(1010,102816686727315),(1012,72543740508641409404895374),(1013,16912711773),(1014,1657386792527716369),(1015,3758481425),(1016,131955691233424),(1017,3449203),(1018,1121528813870317752),(1020,1441288232415461424),(1023,833263249520951440),(1024,136347495137296),(1026,481917599077490714),(1027,1657386792259280913),(1029,1918659564040838266886),(1030,32340684347767820887670790),(1033,1121528813870227632),(1034,10470006845),(1035,75264635363109004216041653),(1036,1085481321462112361),(1038,72845455256518530608226440),(1040,3481963),(1041,1396148323836420118),(1042,1053968769124950074),(1043,1053960524197863574),(1044,1053968768856514614),(1045,91277847448039477437923375),(1047,75264524664630714949877934),(1048,9335137998015416565948),(1049,113811735658631),(1050,8523413684433464967302),(1051,1139543212648317098),(1056,1135033560404377661),(1057,103915594293390),(1059,75566497644411818020651146),(1060,8633913992245169840270),(1061,1396148323836420134),(1067,68723436568618),(1068,792729753094414482),(1070,68727597629496),(1072,932345739991900206),(1073,129204361674891),(1074,56826413423925238221193362),(1081,7932942225992777425031),(1086,76473708761179823164465352),(1089,75264487681039784630943883),(1091,136351858401432),(1093,1135044010866049236),(1095,136903694680169),(1097,9335174029561080512725),(1098,8634076139976448901318),(1103,1130521717258764434),(1105,119310837670039),(1110,127007620407462),(1111,175930249510941),(1113,916185040805901156987932467227),(1115,13356005721448725102666),(1116,1121528813870252208),(1119,1040449725517127830),(1122,1085494518957400233),(1126,69521425955105635693084872),(1128,12282159242),(1129,69521425946094587946287304),(1131,8486331036855090659496),(1132,13208413754460270772294),(1135,1121523315976634537),(1144,1121528814205984976),(1145,999901931882307726),(1152,1053956125547159690),(1159,8389091376),(1164,9335178530960275210428),(1175,15772401851),(1180,198465338834984),(1181,127008761258150),(1184,9224214310052061986962),(1186,101167351947411),(1189,203426094538802),(1190,837770147146154130),(1191,127006076756103),(1192,9187519002281500024982),(1195,9187564032779745624237),(1196,136903762043084),(1198,8560329705974532849870),(1199,1135044011470029001),(1201,175930249535536),(1202,1139547610493149365),(1205,138555176919241),(1207,68727060521007),(1214,118761685926086),(1218,1085495067303846033),(1221,118211594363033),(1226,1121515068766748853),(1229,9187564044322335940742),(1233,136903627759817),(1234,999913480378474635),(1239,9298244509318241714379),(1240,8670969628123868012742),(1241,132505379938511),(1243,8523413693231168536710),(1248,114363102445710),(1249,114363102445713),(1260,76473782584192613549408465),(1268,837770698043064486),(1271,136351656902713),(1272,1058448728716075162),(1273,968387729405624455),(1276,175930250043445),(1278,6862977020473640075402),(1279,222104838873135),(1283,1085463728873414798),(1287,1630361895893065770),(1289,1085463728604979342),(1291,1121523862846480534),(1296,119311441510457),(1302,134702389682322),(1310,75564763632450092297044119),(1312,98416425255046),(1313,114912857038895),(1315,1040455773166624934),(1316,9335169526511208620205),(1317,69823804979453883109982342),(1318,69520097640890996886749318),(1320,69521425950597084236365958),(1321,31131758528153741401669642),(1328,1139543212648366256),(1330,9799082127),(1332,118210855911559),(1341,9187577558973266985127),(1343,117112015798416),(1345,8633913992795529773222),(1346,103916131229846),(1349,1441218404903411729),(1350,132505379938449),(1353,1121523315976298665),(1354,66528037232687),(1358,1121528814205788361),(1359,136349643120727),(1361,4726370957172189611122971573862534),(1363,136353804386393),(1366,70428415494743934782554318),(1367,96768768655499),(1370,8634076139426289926282),(1371,9298280541963685331113),(1372,102816149790859),(1373,1044952773643403353),(1374,8634008580482332213386),(1381,69520097645399546329940136),(1383,828762948562706598),(1384,74962293209700666021634215),(1390,1121530463808970936),(1391,828762948495360138),(1397,968376736571383955),(1398,932346290217803914),(1400,188030850367510),(1403,8486470663288824971398),(1406,9150688564528863936662),(1411,7583793199),(1413,842273747646120104),(1414,138554908500148),(1420,136903225057464),(1424,1135044010865787060),(1425,1040449723772100783),(1432,75264524642109965081100456),(1433,13825302603),(1447,932341891634380939),(1450,132503232192687),(1454,1139543210835968173),(1455,1116992773615460380),(1467,1053939631262097546),(1472,1666390692912095282),(1473,1117005969499996217),(1483,7261399777570449922909246547361830),(1484,103916131229862),(1485,1360130521329647633),(1486,13355924648407215857711),(1490,76171550850030591093735578),(1492,96768164479022),(1495,1135020366264647741),(1496,1121528813870096557),(1497,932341341542989959),(1498,1666385744035799095),(1502,1121528812259319953),(1505,824254950418817166),(1506,222655064268806),(1510,98967926169768),(1511,138554573144173),(1513,13208350699117684908079),(1514,9150639005135377129515),(1515,8855491099955487432747),(1522,138555109376060),(1523,1040432681274458250),(1524,1040449725315334283),(1527,96768432914478),(1529,1035913683047768091),(1530,842273747645841542),(1535,623994324020014200917109104779),(1536,950361788238839958),(1537,75564800543959784178663558),(1538,8191142584434073731222),(1543,76473708761182573218447534),(1546,1085468127255675049),(1547,76473450479738993235148974),(1551,4462655056206179551408873255616652),(1557,75264524642109967430238414),(1558,623997044324487282064853745838),(1563,1121528812863414441),(1565,8486322008206566809616),(1573,9335174030110903435477),(1574,1121528813870252205),(1584,1121496924475957398),(1588,118210788769938)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2511208 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1416b8b191061 0x29840fc87ad072e 0x149454641d78eea 0x13642aa877513b2) (w 0x1fd412787fe855f 0xb4c2648c2b1172 0x2594598424f891e 0x22e410d8143042e)) (q (w 0x312a10bc48f189a 0x85c54682d30832 0x14941874217891e 0xa2410583028437) (w 0x8ee14c823a8417 0xace18c8bc30285 0xaf44ac8b0d0809 0x93a15ec0011026))) (q (q (w 0x123c0eb8465042e 0x7e414282c083af 0x161a160c9630b1a 0x72c08c42d38002) (w 0x46660b8837036e 0x85a0dbc41d12bd 0x85e24782af08ca 0x117c0ba819504c5)) (q (w 0xabe01a8716832b 0xaaa179c8570e21 0x10641d64195832a 0x1e5a155c00102aa) (w 0x10d415d42f786a6 0x1d42d4822b0372 0x294c5e2825e8373 0x13441ae81b90276)))) (q (q (q (w 0x18ec414852b0966 0x1b440a881490e6e 0x54600083ca8293 0x8ae20581550e01) (w 0x1dba12fc9a30555 0x41d042ab8002 0xbfe000839c8577 0x34a098c0010261)) (q (w 0x43f440d38002 0xc16000864a8607 0x234a18cc0011199 0x42dc433b8002) (w 0xd060008634867f 0x22521a4c0011361 0x4079434d8002 0xd46000892e81e7))) (q (q (w 0xb221aac0011559 0x447942c98002 0xd16000834486b3 0x2ad21adc0010ad1) (w 0x4551435d8002 0xd9e000859686c7 0x2bf21b5c0010c5d 0x40f5436d8002)) (q (w 0xd0e000834283d7 0x29421bfc00117fd 0x43d943838002 0xe3e00089a48717) (w 0x30121c9c0010f69 0x407243998002 0xbee00082fa81cb 0xfaa1cec0010fb9))))) (q (q (q (q (w 0x42ce439f8002 0xdde00083768743 0x13a021c0010085 0x400e404f8002) (w 0xeb6000853a803b 0x13d21d9c00109f9 0x44a843b78002 0x68600081a0877f)) (q (w 0x8220d6c0010359 0x403842098002 0x1c61158aa68003 0x146c42582b70a79) (w 0x10540c6422b8462 0x5660ac86c2831b 0x1b0a0b4c1d902d1 0x58436141b38366))) (q (q (w 0x21e04386c282c3 0x22a041c0830d85 0x7640dd408b83b2 0x8760ec821c8377) (w 0x1b0a0fbc1f70d85 0x58c36141af835e 0x1f603e86c282c7 0x1b0a03bc0770d85)) (q (w 0x7b436141ef83de 0x83e10786c283db 0x5aa0d3c1a70d85 0xc14361416b83b2) (w 0xc1642186c2856f 0x1b0a1e4c8630d85 0x7642df43cb9106 0xf3e3e286c2879b)))) (q (q (q (w 0x1d0a1e8c1d91499 0x240436143d383b2 0x28e0ec80a287ab 0x292a1ebc1d91069) (w 0x292436143d983b2 0xb2616486c287bb 0x1b0a1efc9fd0d85 0x2abc36143e190b2)) (q (w 0xfa63dd86c287cf 0x1b0a1f5cadf0d85 0x2b4436143f195da 0xfd60ec899a87e7) (w 0x1b0a1fbca070d85 0x2ae4361407b80f6 0xfee3e486c287f3 0x1b0a1fec5fd0d85))) (q (q (w 0x1dec361436386c6 0x100e59186c287ff 0x235a202cacf0d85 0x764598440783b2) (w 0x10365d986c28813 0x1b0a207c1d91595 0x76431641eb83d6 0x104e0ec8c0e8823)) (q (w 0x1b0a20acc150d85 0xe2c361437f86fe 0x4660ec81188717 0x1b0a036c06d0d85) (w 0x76461643938726 0xe661cc86c2882f 0x211a20dca930d85 0x187c361441d83b2)))))) (q (q (q (q (q (w 0x3960ec80e4884f 0x1b0a215c9f10d85 0x7643604435957a 0x10e60ec85a0886f) (w 0x130a21dc5a50d85 0x7645bb443d83b2 0xe7e1cf86c28887 0x1782222cb4f0d85)) (q (w 0x8dc361444783b2 0x3f60ec80fc846f 0x1b0a227c6bf0d85 0x764417445796aa) (w 0x116e3ce86c288b3 0x1b0a1e2c3c50d85 0x284c3614225844a 0xb160ec82c488bb))) (q (q (w 0x1902040c0810d85 0xecc361446983b2 0x7560ea86c28767 0xe92236c68b0d85) (w 0x7a436143a583b2 0x6a60d486c283d3 0x1b0a088c1110d85 0xedc3614205840a)) (q (w 0x11ce42486c2876f 0x82223cca830d85 0x47436141d983b2 0x82615086c2823b) (w 0x1b0a150c2a30d85 0xbd4361413d827a 0xace15986c28547 0x1b0a110c2210d85)))) (q (q (q (w 0x3443614247848e 0x7ce0f986c281a3 0x572044c0890d85 0x86c2a6415d8786) (w 0x7e45d4421b892a 0x176c42587ad028a 0x63c2c842f580ea 0x11fe09a869688fb)) (q (w 0x1e5433c86690455 0x1c243b885eb0bde 0x69414686dd0e02 0x252c1aa422b8e0e) (w 0x1a821aac5510a9a 0x3341be44898266 0x12460a78271045e 0x224c18744958562))) (q (q (w 0x5ea250c9a312b2 0x1b7c3e38759006e 0xb6c24885b682f7 0xdc4125817b0462) (w 0x17ac1008b070416 0x1d42ed85cd0a22 0xd52248c67d0fe6 0x26c2e043558842)) (q (w 0xdc00681c30346 0x1d64425826b04de 0x16da006c14f0f8e 0xb6c42582d9028e) (w 0xbf400686df0462 0x53c065400d8402 0x82c143817a806f 0x1b8c0598201160e))))) (q (q (q (q (w 0x1d42e685110bd6 0xe14241854e8137 0x17e418883bd08de 0x176c13880c10e46) (w 0x32e33e866b00ea 0x1aac1cb81330d5d 0xbd401a814b0516 0xd438441478f22)) (q (w 0x1b740d284a7006b 0x5ee21080ca8297 0x1aac0a781a38dee 0x1e6414287110922) (w 0x17ac29a837112de 0x1a9a17ac2310a22 0xb7c03380fd026e 0x26c0d282f50e36))) (q (q (w 0x26e0a5822b094e 0x53417ecbc50275 0xe1c1368622870b 0x1d42d4814684db) (w 0x16540cb82e0828f 0x5ec37b822f019a 0x644142828b0d56 0x1c440a7884b04e2)) (q (w 0x8c403a85db0b9a 0x1c0451080ca832f 0x2642ca80cd0dee 0xec0ed859904e2) (w 0x7f414282870c3a 0x163416f885703f6 0x8c40a38197121e 0x984231826d0dba)))) (q (q (q (w 0x14442f5809b094e 0x8ac03a85a90bb6 0x92c14484948133 0x17341cb87ad0eb2) (w 0x1422065c0750bb6 0x136c1d4835f03d6 0x2fc01a86dc828f 0x26c2318099094e)) (q (w 0x2f1406686f6806b 0xa1c30e89ff06aa 0x243c13886a1050a 0x8c4033858d05be) (w 0x98436e87090862 0x1d42ed85110bd6 0x8ac04c867d0fe6 0xd404d84630232))) (q (q (w 0x1a3410687ac806b 0xb640b8801280cf 0x3743d6884b05b6 0x4e11880750bb6) (w 0x6cc1e481d50889 0x2a54371404b8096 0x6c204cc14b0dca 0x4d40c0409b8d92)) (q (w 0x2a5414682610136 0xb6c322409b8296 0x2c1c33e8289050e 0x26c38c837112de) (w 0x52c01a8467094e 0x189204cc0990462 0x17cc2ed85a909ae 0x11fc357409b85be))))))) (q (q (q (q (q (q (w 0x59c03787711516 0x1b7428885eb0296 0x270a04cc0990e0e 0x53413841678762) (w 0x86c2a84171819a 0x257446f4181884a 0x80427b4197892e 0x75608187548363)) (q (w 0x2c1c1058287025d 0x6940c5412f86e2 0x694384414b8296 0x14442f582c083d7) (w 0x26401a81eb0dba 0xf2a01ac14b034a 0x67c1f389ef0126 0xeb409e814501b2))) (q (q (w 0x1144012882304e2 0x186408183e90182 0x1e4422d818f0766 0xd403a85db04c2) (w 0x70438740998462 0x81c16c880a8297 0x1eb406e8153013a 0x1d42ed884b1046)) (q (w 0x27628885eb0416 0x1ea438286eb0552 0x1c0c0a5845f0a2e 0x18ec33e87f304c2) (w 0x1c320a5c2310e6e 0x1cdc31d866b032a 0x5420a9c67d0fe6 0xef428c809d1442)))) (q (q (q (w 0x145c28982a90dee 0x1c0437586651702 0x52c29a870302a6 0x1fcc130855d0132) (w 0xd439b863b0cfa 0x2f204cc6dd0462 0x1fc41b5811f00a6 0x67c026803f1752)) (q (w 0xeb409e814501c6 0x4d4060802504e2 0xb5c35783e90266 0xecc30c82b50206) (w 0x9843c8845b031e 0xd403a85a90bb6 0xfe04c86dd0462 0x26401f8683055d))) (q (q (w 0xd439b863b0dba 0x266126870c807f 0x20342d982330ac1 0x7840e18011013b) (w 0x121c3198287024a 0x1b8c059814f090a 0x1b7c41284eb0dc2 0x173428885eb04c2)) (q (w 0x19f43f9866b00ea 0x68a059c03f006a 0x1a94248814f050a 0x17ac389870b001a) (w 0x1fcc11885db0a22 0x173433e803f0166 0x1c5429a803500ea 0x17ac3898a950f32))))) (q (q (q (q (w 0x3601a803f0a22 0x53c41582f91095 0x78205ec2310f12 0x1c3408fc20b070a) (w 0x1e2416c82db017a 0x8c400681990ade 0x173428885eb0166 0x157401f80750bb6)) (q (w 0x1841cd86da801b 0xc441a983890746 0x179c45b8725024a 0x1b8437186e7029e) (w 0x144432686df104a 0x19f433580750b9a 0xfc01a87370c76 0xbd40b640b3801a))) (q (q (w 0x14442f582610e26 0x2cc006803f006a 0x66405e82f2827b 0x2cc09e814b8462) (w 0x17342ed803f001a 0x4cc35e400d80ea 0xa341a785d105ba 0x55201fc4670026)) (q (w 0x12ac38140b39442 0xfa40818619076a 0x1bdc5da815d0182 0x6d42fd82610166) (w 0x4c33e87f30462 0x4dc34640b388ce 0x546403813d8d42 0xa2c288864d0dd6)))) (q (q (q (w 0xc7438284830026 0x2cc233801304c2 0x1bac0a8870482a7 0x110428c854b0906) (w 0x193405981530dee 0xd433e87f30a22 0x119c009828b050a 0x2ce00686dd007e)) (q (w 0xcf20a8c55b008d 0x2d7a0a9c4cf05ca 0x8043ad87f90266 0x84c16e85110bd6) (w 0x4d4364415d84c2 0x57435d87190cb6 0x576130821305ba 0x14442f5812f0e25))) (q (q (w 0x4be33e87f30462 0x173428885eb023d 0xb642b7819900ea 0x1c14118878905b6) (w 0x119c0ae8535025e 0xd4059800d0aba 0x10438b400d8dba 0x47c38d40418e26)) (q (w 0x1e2442b82d905b6 0x3402081990ade 0x14442f586dd0462 0xd405980750b9a) (w 0xe9c254838c801b 0x1065cd87ed00ca 0x2ce3c8847307d1 0x47e0a281f908f1)))))) (q (q (q (q (q (w 0x4be01a87670cb6 0x1c3c22f826302e9 0xd3c16d812f0e2a 0x176c00b855d09e2) (w 0x1cdc31d866b00ea 0x1b74118867d0fe6 0x1b7401f800d006a 0x4be5e28618807f)) (q (w 0x212c0a681db0276 0x176c3f7868705b2 0x196c0fe81fb00ea 0x29414680dd007e) (w 0x57628885eb051a 0x1c5437280bd0e1d 0x1d42ed85cd007e 0x2e0a0b6c03502ba))) (q (q (w 0x2e6c37887630142 0x4d434a81ff0fde 0x2002050c0750b9a 0xa2417e41958fde) (w 0x28437b8171032a 0x8c42b782db05b2 0x1c543728261069e 0x1d42ed803f17aa)) (q (w 0x46c0b6803502ba 0x1af416e834e807f 0xfe0ae86e5007e 0x1d62050c9390919) (w 0xf9208dc19303f6 0x27c0be818112b2 0x1164204846909c6 0x119404fc48f08f6)))) (q (q (q (w 0x5b60f3826282bb 0xd4425811f0f59 0x3403a85db002e 0x5c601a8702823f) (w 0x16a422f827b02d9 0x1cdc31d866b00ea 0xa2433e87f30462 0x1f345f987c082db)) (q (w 0x13c40b686a30266 0x1d42d485350aba 0x47c145800d007e 0x2b7208fc6dd02e2) (w 0x514293884b050a 0x119420d847b0286 0xd408f848f002e 0x3436e80750bb6))) (q (q (w 0x4bc4ff411f807e 0x1eb40a682d903b6 0x1d42ed884b01ba 0xea097c6dd023e) (w 0x8bc065859505f2 0x6440bd86f7019a 0x53c05e82710d4a 0x1d42d485db0b9a)) (q (w 0xee14582850462 0x1d8c337800f1789 0x1e2416d82f90276 0xec3858199100a) (w 0x8c409782870512 0x1b7403a85cd006a 0x47c0ae811f007e 0xfc006803504c2))))) (q (q (q (q (w 0xd3c16f8708801f 0x1c4201fc00f0dba 0x2adc21d40bd82da 0x243c42b81f9031e) (w 0x5d400940bd817a 0x18ec28885eb0b1a 0x8c415780bd0e6e 0x3427882610dba)) (q (w 0xfc29a8035001e 0x1eb417184328027 0x19ac28885eb01ee 0xa245cb40bd8cfa) (w 0x53c08d80bd050e 0x1b8441286df0dce 0x1d42e6800d09e2 0xd4007867d0cd6))) (q (q (w 0x1c2c01d809a801b 0x4c006814b0e2e 0x17342ed803f0a6a 0x3601a800f00ea) (w 0x542009c33312ad 0x360068035001e 0x14c150400f8d9e 0x240b0886107be)) (q (w 0xfa43c881350216 0xee3578be4806b 0xdfc0078237006a 0xc4407c403f834a) (w 0x1cac1c0846b028a 0x1c0438386650e06 0x19f433587910e0a 0xf14206403f807e)))) (q (q (q (w 0xc002816110c2 0xd61db803480a7 0x1e44007823701a1 0x1b3a05ec03f0137) (w 0x3405e8465030a 0xacc09c403f807e 0xdfc1f8829f0532 0x3c11b81a5006a)) (q (w 0xed205ec03f0f22 0x1fcc0da85fb1166 0xf0c39b863b0cfa 0xeac02b807a8197) (w 0xc340188139041e 0x128430d89a3006a 0x12c40a1802901d6 0x15c2018c2d30442))) (q (q (w 0x30406b82771576 0x1341f481f706c6 0x1bdc1fe83670086 0xc63c880290062) (w 0x1abc1cb847d0fb5 0x3ac3b280350206 0xd4c0c340358f22 0x1b7431d803506ce)) (q (w 0x2f401887910e6e 0xc6007803f0052 0x6cc5e6829903e5 0x58c11083fb1752) (w 0xe3c049811c806b 0xd45d4830b034e 0x3c014816307f6 0xc601f80310f22)))))))) (q (q (q (q (q (q (q (w 0xd621a835d0669 0xc3a01fc4650309 0x10e0db8959132a 0x6dc4ac839d061d) (w 0x15441f1830e80af 0x12e41b18a9d0a96 0xa6402183670982 0x51c0d28029084e)) (q (w 0x25940a1409385a6 0xd4026812b06c6 0x2f601881c906ce 0x50c1b0823b0011) (w 0x10641d4801305fe 0x72401880bd011a 0x4e420f80b6811b 0x1d941cf810d005e))) (q (q (w 0xbe187879101d6 0xa5c08583f70271 0xbc1f88009037a 0x209c05981590286) (w 0x1e4401880eb0eca 0x32c381402f8392 0xd9c1a986dd0cca 0xba059c1c90dee)) (q (w 0x2cc075882710fa 0x69401883dd0f22 0xec403d402f801e 0x221c09c805d062a) (w 0x34c08582830032 0xfa41f88009015a 0x8dc192831f061e 0xfa4025819d0f22)))) (q (q (q (w 0x31c35a4019846e 0x42c02ec7070e12 0x8dc1f4804b0012 0x3c01786dd0dee) (w 0x14e007823700a6 0xc344c5842f0bf1 0x641f8831f015e 0x14c0ce83250012)) (q (w 0xfa402587910062 0xb4a00cc00f046e 0x6601780190ab6 0x24c2ad808d0491) (w 0x1e4400c82d30442 0x660078031070e 0x140c15b402f8136 0x1e44185404b87ce))) (q (q (w 0xffc523893b0096 0x58c018802f08ca 0x71a00cc00f0032 0x1c14380802f92de) (w 0x129c288864d0dba 0xf42018c7070032 0x3ac3b283d3015a 0x14e04b8a528097)) (q (w 0x6643cb83a30c01 0x1c0c100863711b2 0x1c1438387010cca 0x19f433580310dba) (w 0xbc385407b8032 0x144432686e10e26 0x1b7c0298008805f 0x92c0e187630336))))) (q (q (q (q (w 0x2f540c480fd005e 0x1fc10186c903c6 0xc403d806100f2 0xbe00c80750b9a) (w 0xbe017808500f5 0xf4c08182271009 0x1fba018c0eb0eca 0x4d4099868513de)) (q (w 0x4dc34d4053801a 0x1ab416e81830b8a 0x3436b86cb00a6 0x14e00c85110bd6) (w 0x19cc14981fb06e9 0x16344b189f90626 0x118c209870905be 0x1ee38384a709e2))) (q (q (w 0x144433885eb0032 0xd9a046c6dd005e 0x1c040cc803105ee 0x23436e80318e06) (w 0x90a049c01900a6 0x18403c809b8e66 0x640468093015b 0xb6c11a866e8127)) (q (w 0x66440280630522 0x1a3404d82cd072e 0xec452187010e06 0xbc073848b0206) (w 0x6404680530126 0xda40e940638dba 0xbc28a887d00c6 0xbe04680930006)))) (q (q (q (w 0x18e38481650e05 0x1b74031802f0e0d 0x234073848b0206 0xbe04980530032) (w 0x6c415283730389 0x192423085130a72 0x55c2cf82b10c4e 0x17ac32685cd0fe6)) (q (w 0x19f416c82db0526 0x2c1c1b8851100ea 0xb6406440538402 0x1d458383710b9a) (w 0x14c38240638402 0xbc2338019001a 0x14e38386dd094e 0xab402d8a850169))) (q (q (w 0x3fc0d08139110e 0x2bc4d9815f0692 0xcac12e8c010162 0x3ac45f83db17d2) (w 0xbc0d2832902aa 0x4cc11186a080b7 0x17438482df0a36 0x69402d86dd0dee)) (q (w 0x14e383800f00a6 0x1dfc34681f91031 0x1a8414a87ef0f5a 0x174c35a813300e2) (w 0x1c0c0cc80630e0a 0x6400686dd0e0e 0xbe017805308ce 0x1c0c382819900c5)))))) (q (q (q (q (q (w 0x92c0a94053801a 0x1760c5801880b7 0x5243374063834a 0x1b542eb86d30402) (w 0x1bda038c019001a 0xac403087470096 0x29ec0f081250a32 0x2c1c14289e9028a)) (q (w 0x1c4258802906e2 0xbc00c80750b9a 0x9ec0f8816e8097 0x5cc1b781b9050a) (w 0x264295844902ea 0x12c3868bd70e26 0x19f439b866b0c76 0x1c400c853500ea))) (q (q (w 0x157401786dd00c6 0x3a44f9404b80ba 0x2514147405d810a 0xdc42ef828500c2) (w 0x6402986dc80e3 0x12e031804b08ce 0x804070807100e9 0x1c60ff85de80c7)) (q (w 0x1ce434681350d69 0x19c42d485fb03fe 0x144403a81b5121e 0x6436e81a50e12) (w 0xa40568030811b 0x6436e802f001e 0x290c45c4031811a 0x514337409383f2)))) (q (q (q (w 0xc404984650b02 0x23436e87030332 0x6601780190096 0x3ac4a681630705) (w 0x1c02017c0190112 0x343678019048e 0xa1403b80668063 0x19ac018840301a2)) (q (w 0xbc08887070cfa 0xc600686cf01d6 0x2a7c35082950a81 0x1514395868d026e) (w 0xf0c227404b8e0e 0x58c01f83c911a2 0x34367804b030a 0x1444333864d0dd6))) (q (q (w 0xc437b867d0fe6 0xfaa01fc0190e0a 0x834142868d00da 0x1c24487858d03f2) (w 0x1c9a025c111034a 0x1d040a2894d0182 0x643758701062e 0x3436781b50c1e)) (q (w 0x119411240678e06 0xfc088804b00ce 0xc437b85110bd6 0x3436786dd0e0a) (w 0xa5424440318032 0x2c1c16e86b506e2 0x51409a8446807f 0x1bac38284b113d2))))) (q (q (q (q (w 0x12e00686cf0032 0x12c23381a500a5 0xb7435a803f0e0e 0xdc458385cd050a) (w 0x1b74382818b00ea 0x39c10a40318062 0xe0c013894c807f 0x6407580e518d2)) (q (w 0x2ac16282808097 0x50a029c29f0842 0x58c110846508da 0x123c00783ff0412) (w 0x6405f40678062 0x4cc01d406d8062 0x1c2424c86a08077 0x14442f586dd0e0e))) (q (q (w 0xee231806d0076 0x29436382dd0e89 0x35c09986dd0d6a 0x16a428885eb001e) (w 0x13341f9406d80ea 0x63c25681f9089a 0xa5450783570f5a 0x1c0433286a10e06)) (q (w 0xc403686eb0e0e 0x642c18821001e 0x2e74381403b8076 0x1b74375807b0cca) (w 0x144433885eb0062 0xec00c85831042 0x1b607f82ac8077 0x1dc22e81630d9d)))) (q (q (q (w 0xcc2006c031001a 0x143453f88ad0686 0x124c14d88c5096e 0x50c22b8415079e) (w 0x2407082a31802 0x6423683c903e6 0x1de0b1894f0062 0x73c2fc82a300d9)) (q (w 0x120411280eb0806 0x58c03b8465118a 0xec00c800d001e 0x694381400d8062) (w 0x174c16e819917ca 0x3409a86dd0d6a 0x26c48781ea8077 0x1bac346806503fe))) (q (q (w 0x64006803b0dba 0x1c8c2a3876c801b 0x4c3a682ab0772 0x30040a180f303da) (w 0x8ec08580b1078e 0x3ac01783b715ee 0xfc11080670032 0x4d40068031001e)) (q (w 0xfc08880088027 0x1c0201dc00d001e 0x304036c6eb0e4e 0x6d4307803b076e) (w 0x19c00c80130dee 0x170c60f4013801a 0x50c6268bb114fe 0x57c0988a17007a))))))) (q (q (q (q (q (q (w 0x2534086848f077e 0x4d4075800907a2 0xee00c81d90062 0x6d4060860f00d9) (w 0x1bdc00c81d907a2 0x10a4445403d8076 0x694478896b14fe 0x4d41278465096a)) (q (w 0xec01e848f008e 0x3c00680310266 0x1c201dc0130032 0x1bac01ec68d00ca) (w 0xec073813500ea 0x4e00c8013001e 0x2416e81d50715 0x89c08886dd0d6a))) (q (q (w 0x3c01f80d70946 0xe6201dc00d0026 0x3ac0178af7015e 0x11c2017c03f0032) (w 0x2fbc0a281b30cca 0x1cfc0fc8285080a 0x160c03e839701ba 0x1bdc00482dd062e)) (q (w 0x1b7437586b50e02 0xfc00c802f0222 0xec0068013001e 0xee0ba86b8805f) (w 0xbe0068067005d 0x103a01fc0190dd5 0x30dc2a6840704a6 0x102c06140658062)))) (q (q (q (w 0x374142803f00ca 0x464357804b0dee 0x1ada033c4630062 0x14442f5867f0076) (w 0x15aa01dc5831042 0xa02036c6b7062e 0x1b72038c06502b6 0xc427882850076)) (q (w 0x89c02c403b8a6a 0x1b406082dd04fe 0x102c0a286dd0ae2 0x1d42d4806500e2) (w 0x3742ae86ae80b3 0xfc02c82850076 0x4c033804b0dee 0xbe007800d005e))) (q (q (w 0x85c35782b90579 0x3ac30d8a170272 0xc4023848f0032 0x34009802f001e) (w 0xe5c25a81cc801f 0x75c357855b0252 0x11c00780310032 0x360068013005e)) (q (w 0x8f4006400f8472 0x66175800c8027 0x32017c5590019 0x45c0064031858e) (w 0xfe15f800c8077 0x32023c10f0019 0xb44006404b822a 0x196167800c80b3))))) (q (q (q (q (w 0x32033c5570019 0xb2c006406d85aa 0x1de19b800c80e3 0x3203dc1af0019) (w 0x6ac0064089847e 0x24e176800c811b 0x3204cc33f0019 0xd44006409b8f72)) (q (w 0x28e051800c814b 0x32055c2c90019 0x2a400640ad86b2 0x2be432800c8153) (w 0x32058cb0b0019 0x104400640b387f2 0x2de575800c816b 0x3205ec3930019))) (q (q (w 0x1f9400640bf9806 0x31e5d2800c8187 0x32064c41d0019 0x10ac006402b8056) (w 0x336359800c8197 0x32068c8730019 0x40400640d3886e 0x3de174800c81cb)) (q (w 0x3207cc4390019 0x134c00640ff887a 0x42e301800c8203 0x32086c27d0019) (w 0xe84006402d805a 0x4464a0800c821f 0x3208ac2f10019 0x20400641178a66)))) (q (q (q (w 0x2e005800c8103 0x3208cc7b10019 0x144006411b840a 0x4765fa800c80a3) (w 0x32089c1130019 0x28f4006411f82fe 0x3d607a800c824b 0x3205dc0bb0019)) (q (w 0x21c076400d84b2 0x56408640878016 0x205438440ed853a 0x1b4450786cc825f) (w 0x50c14c810c8277 0x3b6076807703de 0x46603b81130231 0x9c01280ab07d1))) (q (q (w 0x1e4404083d5006a 0x87a01ac11b014a 0x1bac18b8b810786 0x1fcc36787010e06) (w 0x1bdc01a867d0c16 0x3c201ac11b014a 0x26c1f480c101ae 0x20608d80870dee)) (q (w 0x21e07380830261 0x32c041807d0239 0x14dc3a8407d81ea 0x1cfc1e1868108d6) (w 0xc5c381858308be 0x294055c6f70e02 0x46c04087070dd6 0x3b40794081806a)))))) (q (q (q (q (q (w 0x30c1f5407b80f6 0x1c416b805f0187 0x1c202fc07b023a 0x2cc01681f90ae6) (w 0x21c02f40b3817a 0x20401a807b0166 0x2fbc041800880bf 0x12c01d87ad03f2)) (q (w 0x12c0618119050a 0x20401a805f0076 0x17e09d86d2806b 0xaf405480a707c1) (w 0x4ac4b584770e9e 0x50c6268bb10666 0xac23281e9019a 0x1ee01a80a505a6))) (q (q (w 0x1e441f483050151 0x1c2440a8be48103 0x1dc0d480088107 0x21e025803b006a) (w 0x1a341068bcf09f1 0x193409a82750e0a 0x162c35a40a78a22 0x1fac38187090e0a)) (q (w 0x2942888671014e 0x1dc04380810056 0xd408d80510282 0xb5c17786ce8103) (w 0x1c41138746814f 0x45c384851b014e 0x14403b87070dee 0x504043807b0236)))) (q (q (q (w 0x20408d803500a2 0x1f43c8867a80f7 0x14403b808707f6 0xd403d81630236) (w 0x1c2c02d8710806b 0x8a4143826a80a3 0x5dc0c980a080ef 0x78a03dc7c70b92)) (q (w 0x18403ec5830f1a 0xe601c87408103 0x196c3d681790139 0x2f4c3f9801103ba) (w 0xe40c9867d0cd6 0x1d42ed814f00ee 0x8cc00a859a8023 0x1ec146876704de))) (q (q (w 0x440f2820113fe 0x1d42ed85cd00ee 0x2f4c19c80390336 0x53c3a0867d0cd6) (w 0x82c100837c8023 0x173428885eb160e 0xa74039401580ea 0x2c1c326805a80e7)) (q (w 0x1c8a02dc51106e2 0x108404a80df08ea 0x6600c852e80ef 0x92c1728bcf0679) (w 0x14d41b88b070402 0x1ee01a85110c9a 0xa1408686ff02d5 0x1c2043c03506e2))))) (q (q (q (q (w 0xec440e409584e6 0x5ac09f8b20813b 0x1c1a050c10d07ea 0x19343808705038e) (w 0x67400540a78a22 0xb4c07f87f48017 0x432054c035091e 0x3a400040b3853e)) (q (w 0x1ac0628130817b 0x32e00480c3826e 0xd40458a410261 0x1c1421881e0819b) (w 0x173401a8111031e 0x63c04040df80ea 0x3b602c810f0103 0x2ccc1c840f185ae))) (q (q (w 0x18cc0308baf0fa2 0x2407187050262 0x119401a83d70622 0x1d42f981b50c0e) (w 0xa141b2855081e7 0x4c41eb86591146 0x17cc32680f300d6 0x26401a80750a22)) (q (w 0x29423280bd026a 0x65c0b440bd8dee 0x2942328035136e 0x6ea05ec0bd07de) (w 0x32408882410282 0x8c012848081e7 0x29423280bd0002 0x22c08281308047)))) (q (q (q (w 0x36416140bd806a 0x3d451085f881eb 0x1b243d6828500aa 0x8c01a80bd000e) (w 0x4c40408110817b 0x1419780e9113e 0xd401186c9017a 0x65c1b283cc8047)) (q (w 0x119401185110c9a 0x8e04c8035014a 0x804040c0f1160d 0xd401780df0e0a) (w 0x10c40f240bd8046 0x38c100813100c2 0x37e03a85cd0e0a 0x1541a28a210631))) (q (q (w 0x4d432c828501be 0x1c0a02ac0750be6 0x1bac36780df88aa 0x804583837100a2) (w 0x14d402a86f70e0a 0x2f4288864d0132 0x153202ac0350046 0x2bc516813f0c56)) (q (w 0x1c40668007017b 0x6240c782d7050a 0x1b2401180b901fa 0x1c2066c03500aa) (w 0x63c16b8285017a 0x1405c80fd0312 0x8c02a86c9019a 0x4bc5834023806a))))))))) (q (q (q (q (q (q (q (w 0x2f602380558e0a 0x8e04c80350046 0x3ac2ef82010e09 0x2e62066c76500c2) (w 0x194063818f025a 0x1ac098802d00da 0x234058406d826a 0xc0416b805900ca)) (q (w 0x17342f9806d0d92 0x1ec384405980ea 0x2402c802f0e0a 0x8c04c807308ce) (w 0xa1432c4059806a 0x22407081d904fe 0x4c4364825480db 0x16403dc0e70002))) (q (q (w 0xd403a85f300da 0x1c1202cc0230132 0x2640118059010e 0x8c01a807500f6) (w 0x16603b80b28047 0xd404c80bd0045 0x97c03f80088047 0x119408383d680ef)) (q (w 0x2431e81010182 0x8c01a80770dee 0x1c2402d870280ef 0xe5c16b80ed005e) (w 0xd403b87050402 0x16e04c84670a6a 0x47c23284bf0221 0x1f7c04282bb0902)))) (q (q (q (w 0x8c02d8005065a 0xd4583870480b7 0x64120806505ae 0x1a6200cc067034a) (w 0xa2c35586a70caa 0x10c433740658cb2 0x1ee09a86c900ef 0x196032858f0db1)) (q (w 0x205a043c135026e 0x2be03880af145a 0xa14057818f00ed 0x1b2407e818905ae) (w 0x1d42f989a3010e 0x6402d8023006a 0x1b3c447803680ef 0x4cc42087d108be))) (q (q (w 0x18f408080c501f6 0x3f40c482850012 0xd400c80770196 0xe9200cc05b0046) (w 0x1e403a85cd0862 0x1c14071813100c2 0x1e43648080806f 0x6940518a410262)) (q (w 0x1c14003803500ce 0x1d0418d801480ef 0x14421886cf0e06 0xb5c12580ed005e) (w 0x1934583820106e2 0xdc37b80770a22 0x16c0118535006a 0x5600c8705012e))))) (q (q (q (q (w 0xbc15d837706d1 0x12f41538b068033 0xd41d783690e0a 0xd2c5168552806f) (w 0xc0c1dd8115050a 0xd401b81390312 0xddc15d80190222 0x1d42f98064806f)) (q (w 0x63c00e803700f6 0x35401280190222 0xc002848b010a 0x8c01a805b002a) (w 0x2643f587c2802b 0x8c02e801d8dee 0x5404d80470206 0x7840c78070802b))) (q (q (w 0x43431e814504f2 0x18c16b82850012 0xa401a8b0706e2 0x8c38280750b9a) (w 0x54014809b002a 0xd403480158046 0x4dc04580ac8047 0x1ea43d64029800e)) (q (w 0x1bdc54f8570806f 0x19c036800880a3 0x4f202dc035017e 0x1c1c38182950082) (w 0xb5c02d810b0dd6 0x181c2f985cd0c9a 0x1d42888371160e 0x8c00a8035036a)))) (q (q (q (w 0x18c00440418e0a 0x2a9c578405b806a 0x18f4031c0c101ae 0x1d430780cd00b6) (w 0x10400a8035036a 0x8b2020c7050046 0x4c400086c900c2 0x8c01a804101ce)) (q (w 0x16e1e080d08083 0x2f9c37b8211014d 0x1542fd82850aba 0x80402d81b50f5a) (w 0x12c0048103006a 0x10402380230076 0x240058705002a 0x8c020803b0096))) (q (q (w 0xd404f84168017 0x1a842188778802b 0x36403a85db0d9e 0x119400a83830182) (w 0x2c01a80090202 0x1a3c22a86908047 0x17c05c81ff0d12 0x199400d87028083)) (q (w 0x44403387090dd6 0x11941278041031e 0x18ec00481010186 0xd401186f70e6e) (w 0x120c133401b8016 0x24445c80a50a16 0x38c098808b011e 0x37c3804023800e)))))) (q (q (q (q (q (w 0x119400a86eb0d9e 0x6c01186f7014a 0x2200dc00b006a 0xc1c09840238202) (w 0x1a341c8806b03be 0x1c0c32d8a8b1666 0x1c1c3d486cf0012 0xd41eb83110dd6)) (q (w 0x176c2f981b50c0e 0x8c232801b00ea 0x1a3409a88148083 0x1c0c545806f0022) (w 0x1c1c36787010cca 0x1d42f980350082 0x1ad2011c0230036 0x1d42f98709115e))) (q (q (w 0x22c09a89ef0132 0x38c0988029000e 0x1b3c0c686a08083 0xa402086f70e0e) (w 0x6e01a801b0046 0x140748a6918d1 0x2a9c05487008047 0x30412d87270816)) (q (w 0x2e6c3468001026e 0x1d437b860f0b9a 0x4440c78023036a 0x140058035005e) (w 0xbe36786eb0036 0x1efc13280d50261 0x1bdc22a87010252 0x1c0c07980670046)))) (q (q (q (w 0x1bac367802f08ca 0xd400d8003000a 0x3ac1c1401b8016 0x1bec01c86f88047) (w 0x3040928571031e 0x89c211402f828a 0x152c28c802f18c2 0x30dc14e840b021a)) (q (w 0x394033855d0936 0x2ac383402f8056 0xbc020c6eb0073 0xd406980090046) (w 0x72c5ae40238056 0xe8c01c81130176 0x181c3f9866106f2 0x8463481b50cfa))) (q (q (w 0x324098822700c2 0xac011800301ce 0x8e01a806701a6 0x285c07b80951641) (w 0x160424780450272 0x24532807300b2 0xbe07587650706 0x318424789850285)) (q (w 0x2d411d80570116 0xd401780070112 0xbe3b280eb0016 0x1bac3818b330eb9) (w 0x1840758c690622 0x50c54280708073 0x2dc44388c50376 0x1c0448029016a))))) (q (q (q (q (w 0x3ac3b2802f0072 0x2940118465006a 0x1c2003c00b0036 0x23440a1808d0242) (w 0xf43304029805a 0x4c4113811d00d6 0x19f43f9802907a6 0xa1414c829d00ea)) (q (w 0x119401a81290142 0x2c00d80a50046 0x183c0314029800e 0x1ccc0f2402f836a) (w 0x173423289b7028a 0x20a01cc04100ea 0x4c40308039026a 0xd40038029005e))) (q (q (w 0x2c00d80a50046 0x43414282cc800f 0x8c3df80408047 0x4c4010801f18d2) (w 0x1c00280e70002 0xd400d80a508ca 0x1e2b980ec8003 0x6e36782510d41)) (q (w 0x50c021825707d9 0x19b45de8347013a 0x24027844b061e 0xc7c228840101c6) (w 0x4dc1d881670262 0x11941ec813500f2 0xea4021401f806a 0x1c4046838f0286)))) (q (q (q (w 0x15342a88a2d0936 0x1fbc1cb828505ae 0x1144004826903fe 0xd423283d90622) (w 0x1e3c1bb402181c6 0xe1c010897d12b2 0x2940058099003e 0x86000803301c6)) (q (w 0x36401089ef0599 0x2c01a8099003e 0x48a010c001014a 0x1d42e6868d0862) (w 0x4c4030846507b2 0x30ec06d800c8047 0x176c0ff82f90d0a 0xa62e2803700ea))) (q (q (w 0x26400f80210045 0x2940058001006a 0x1bdc0838166803f 0x290c39640218182) (w 0xcd44e087090d6a 0x3bc093835b0266 0x8740e880708047 0xdec24d85090886)) (q (w 0xbe1a6833b135e 0xba00dc01b0d19 0xbec4af402f866a 0xbe01780338612) (w 0x5401180cf0035 0x1d42f98465006a 0x2c00f80990042 0x1ad2011c001014a))))))) (q (q (q (q (q (w 0xd42e282e70266 0x2c01080750be6 0x26400080230e12 0x1c1a010c01f01de) (w 0x33c55389ef10ba 0x7c01187090042 0x6c01a40218132 0x10c452181e48037)) (q (w 0x21040cd8a528047 0x7940df824b0fa2 0x50c3d6839700fa 0x26bc1bd849b03ea) (w 0xcd419d8013069a 0x4cc0118033005e 0x2c01a80150036 0x1d42e685f308ca))) (q (q (w 0x2404b80610132 0x8431e813100f2 0x4e00080a5003e 0x1c11381ff093d) (w 0x1e33e87f30192 0x6e02484430a11 0x89c24f87a90fdd 0xf5c1ca801b00e2)) (q (w 0x11942e282d7000e 0x19f43f980750be6 0xa409880790c7a 0x18403c80090026) (w 0x264010863d0262 0x7c37b80750be6 0x294000800b006a 0x3cc0128018800f)))) (q (q (q (w 0xc00280850916 0x401a80a5000e 0x9dc0848b208007 0x162c08321091e) (w 0x1c40a180930271 0x13414c829d0762 0xd6c1b380a10682 0x264028802d000a)) (q (w 0x3ac06b88d100fe 0x119400580350182 0x160018001014a 0x9fc0a282850019) (w 0x4c408e80610506 0xc01a80050c7a 0x400188330002 0x3a402583228003))) (q (q (w 0x183c553825a8007 0x10fc3e14005836a 0x171416b80f9093a 0x19c00b8005026e) (w 0x1bdc2d380750be6 0xc04181b50bf6 0x11c0818035002a 0x2c000809b0096)) (q (w 0x42001c0a508ca 0x1574381870108be 0x1fac21640058d9e 0x160818047000a) (w 0x12003c2450ded 0x401a80a50006 0x3ac19180088007 0x20a002c04b0076))))) (q (q (q (w 0x2c01580050252 0x11940018001008e 0x24645ae4005814a 0x6b2006c11309ca) (w 0xdb42f4857b1316 0x3c01f803101a2 0x2463480270506 0x3e075804b0076)) (q (w 0x14c00682190271 0x2c01a800f0226 0xfc0188327008e 0x2463480270506) (w 0x2e075804b0076 0x17ec5d784530fa1 0x2c3f581b501ba 0x40c00480d1050a))) (q (w 0x402580470076 0xe00280a50006 0xc0da85fb000d 0xe0008103014a) (w 0xc02e809b0001 0x11c081801c8007 0x30002 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h48 h55 h57 h59 h61 h79 h80 h95 h96 h97 h109 h112 h119 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2511208 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u32 Z1191 32),Z2211,Z3682⟩,⟨Z342,(R (R Z1392 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z3885⟩,⟨Z615,(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2901,(R (R Z4135 u48 48) u112 112)⟩,⟨(R u82 Z1000 82),(R u98 Z1943 98),(R u63 Z3235 63),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1232 u96 96),Z2259,Z3756⟩,⟨(R u65 Z434 65),Z1436,(R Z2696 u114 114),(R (R Z3931 u48 48) u112 112)⟩,⟨(R u80 (R u79 Z751 79) 80),Z1778,(R u57 Z2971 57),(R u80 (R u79 Z751 79) 80)⟩,⟨(R Z1046 u17 17),(R Z2010 u119 119),Z3331,(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1285 u81 81) u121 121),(R u45 Z2339 45),Z3808⟩,⟨Z512,Z1481,Z2746,Z4023⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),(R Z3096 u59 59),(R u82 Z910 82)⟩,⟨(R u18 Z1077 18),(R u57 Z2074 57),Z3524,(R u18 Z1077 18)⟩⟩,⟨⟨Z300,Z1341,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3848⟩,⟨(R u79 Z550 79),Z1510,Z2788,Z4060⟩,⟨Z960,Z1882,Z3195,Z960⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2154 98),Z3593,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u32 Z1199 32),(R Z2222 u123 123),Z3718⟩,⟨(R u79 Z346 79),(R u32 Z1399 32),(R Z2670 u50 50),Z3906⟩,⟨(R u45 Z638 45),(R u98 Z1735 98),(R (R Z2909 u119 119) u128 128),(R (R Z4140 u48 48) u112 112)⟩,⟨(R u82 Z1011 82),Z1971,(R u63 Z3265 63),(R u82 Z1011 82)⟩⟩,⟨⟨Z139,(R u57 Z1239 57),(R Z2271 u112 112),Z3784⟩,⟨(R u65 Z446 65),(R Z1443 u96 96),Z2710,Z3938⟩,⟨(R u80 (R u79 Z757 79) 80),Z1789,Z3007,(R u80 (R u79 Z757 79) 80)⟩,⟨Z1053,Z2040,Z3339,Z1053⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1297 18),(R (R Z2377 u109 109) u112 112),Z3817⟩,⟨Z522,Z1493,(R Z2750 u119 119),Z4030⟩,⟨Z924,(R u98 Z1836 98),(R (R Z3118 u123 123) u128 128),Z924⟩,⟨(R u18 Z1094 18),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3540,(R u18 Z1094 18)⟩⟩,⟨⟨Z319,Z1355,Z2598,Z3860⟩,⟨(R u79 Z556 79),Z1532,(R Z2801 u114 114),Z4103⟩,⟨(R Z964 u81 81),(R (R Z1903 u97 97) u109 109),(R Z3201 u61 61),(R Z964 u81 81)⟩,⟨Z1156,(R u98 Z2161 98),Z3613,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1212,Z2231,Z3724⟩,⟨(R u80 Z388 80),(R u32 Z1407 32),Z2679,Z3913⟩,⟨Z650,Z1746,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4157⟩,⟨Z1025,(R Z1984 u55 55),(R u63 (R u32 Z3271 32) 63),Z1025⟩⟩,⟨⟨(R Z191 u66 66),(R u57 Z1248 57),(R u45 Z2280 45),Z3791⟩,⟨(R u65 Z452 65),Z1452,(R (R Z2724 u55 55) u61 61),Z3949⟩,⟨(R (R u79 Z776 79) u95 95),(R Z1794 u97 97),(R (R Z3015 u114 114) u121 121),(R (R u79 Z776 79) u95 95)⟩,⟨Z1064,Z2047,Z3489,Z1064⟩⟩,⟨⟨Z276,(R u82 Z1319 82),(R u63 (R u45 Z2394 45) 63),Z3830⟩,⟨Z541,(R Z1497 u95 95),Z2757,Z4044⟩,⟨Z936,(R u98 Z1841 98),(R (R Z3122 u123 123) u128 128),Z936⟩,⟨(R u82 Z1113 82),(R u34 Z2122 34),Z3572,(R u82 Z1113 82)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1367 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3873⟩,⟨Z565,Z1536,Z2859,Z4110⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),Z3212,(R u18 Z971 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2191 u59 59),Z3617,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1224,Z2252,Z3737⟩,⟨(R u1 Z417 1),Z1424,Z2690,Z3918⟩,⟨(R Z669 u109 109),Z1765,Z2965,Z4163⟩,⟨Z1038,(R Z2005 u119 119),Z3323,Z1038⟩⟩,⟨⟨(R u1 Z207 1),Z1262,(R (R u45 Z2299 45) u61 61),Z3800⟩,⟨Z504,(R (R Z1471 u31 31) u61 61),Z2734,Z3956⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),(R u34 Z1802 34),Z3086,(R (R (R u80 Z829 80) u96 96) u112 112)⟩,⟨(R Z1071 u81 81),(R Z2059 u112 112),Z3496,(R Z1071 u81 81)⟩⟩,⟨⟨Z293,(R u82 Z1329 82),(R u127 (R u79 Z2427 79) 127),Z3839⟩,⟨(R u79 Z545 79),(R u32 Z1501 32),Z2781,Z4049⟩,⟨Z948,(R u45 Z1867 45),(R u127 Z3165 127),Z948⟩,⟨Z1129,(R u34 Z2134 34),Z3578,Z1129⟩⟩,⟨⟨(R u79 Z335 79),Z1381,(R (R Z2641 u119 119) u123 123),Z3881⟩,⟨(R u80 Z597 80),(R u32 Z1617 32),(R Z2883 u55 55),Z4118⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),(R Z3225 u128 128),(R u18 Z985 18)⟩,⟨Z1182,Z2197,Z3635,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1192,(R Z2217 u123 123),Z3683⟩,⟨(R u79 Z343 79),(R (R Z1393 u95 95) u123 123),Z2647,Z3886⟩,⟨Z618,(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2904,(R (R Z4136 u48 48) u112 112)⟩,⟨(R u82 Z1007 82),(R u98 Z1948 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1233 u96 96),Z2265,Z3763⟩,⟨(R u65 Z440 65),Z1440,(R Z2697 u114 114),Z3934⟩,⟨(R u80 (R u79 Z752 79) 80),Z1779,(R Z2991 u50 50),(R u80 (R u79 Z752 79) 80)⟩,⟨(R Z1048 u17 17),Z2011,Z3333,(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1286 u81 81) u121 121),Z2374,Z3809⟩,⟨Z516,Z1490,(R Z2747 u119 119),(R (R Z4025 u48 48) u112 112)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1827 98),Z3111,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1081 18),(R u57 (R u45 Z2076 45) 57),Z3536,(R u18 Z1081 18)⟩⟩,⟨⟨Z303,Z1343,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3849⟩,⟨(R u79 Z551 79),(R u32 Z1513 32),Z2793,Z4061⟩,⟨Z961,Z1894,Z3197,Z961⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2157 98),Z3594,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1200 32),Z2223,Z3719⟩,⟨Z349,(R u32 Z1400 32),(R Z2671 u50 50),Z3907⟩,⟨(R u79 Z645 79),(R u98 Z1736 98),(R (R Z2910 u119 119) u128 128),Z4153⟩,⟨(R u82 Z1012 82),(R Z1979 u55 55),(R u63 Z3266 63),(R u82 Z1012 82)⟩⟩,⟨⟨Z172,(R u57 Z1242 57),(R Z2272 u112 112),Z3786⟩,⟨(R u65 Z447 65),(R Z1445 u96 96),Z2719,Z3939⟩,⟨(R u80 (R u79 Z759 79) 80),Z1790,Z3010,(R u80 (R u79 Z759 79) 80)⟩,⟨Z1057,Z2041,Z3341,Z1057⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1299 18),(R (R Z2378 u109 109) u112 112),Z3823⟩,⟨Z528,(R Z1494 u95 95),(R Z2752 u119 119),Z4034⟩,⟨Z926,(R u98 Z1837 98),(R (R Z3119 u123 123) u128 128),Z926⟩,⟨(R u82 Z1103 82),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3542,(R u82 Z1103 82)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z1363 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨(R u79 Z557 79),Z1533,(R Z2802 u114 114),(R (R Z4105 u48 48) u112 112)⟩,⟨(R Z966 u81 81),Z1905,Z3208,(R Z966 u81 81)⟩,⟨Z1158,(R u98 Z2163 98),Z3614,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1214,Z2232,Z3725⟩,⟨(R u80 Z399 80),(R u32 Z1412 32),Z2680,Z3914⟩,⟨Z652,Z1751,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4158⟩,⟨Z1027,Z1985,(R u63 (R u32 Z3273 32) 63),Z1027⟩⟩,⟨⟨Z194,(R u57 Z1251 57),(R u45 Z2283 45),Z3792⟩,⟨Z455,Z1464,(R (R Z2726 u55 55) u61 61),Z3950⟩,⟨(R u80 (R u79 Z804 79) 80),(R Z1795 u97 97),(R (R Z3016 u114 114) u121 121),(R u80 (R u79 Z804 79) 80)⟩,⟨Z1065,Z2053,Z3491,Z1065⟩⟩,⟨⟨Z277,(R u82 Z1323 82),(R u63 (R u45 Z2396 45) 63),Z3833⟩,⟨Z542,Z1498,(R Z2776 u50 50),Z4045⟩,⟨Z937,Z1852,(R Z3123 u128 128),Z937⟩,⟨(R u82 Z1114 82),(R u34 Z2125 34),Z3574,(R u82 Z1114 82)⟩⟩,⟨⟨Z332,Z1369,Z2624,Z3874⟩,⟨Z568,Z1546,Z2872,Z4112⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),Z3213,(R u18 Z972 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2193 u59 59),Z3619,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1227,Z2253,Z3738⟩,⟨(R u1 Z420 1),Z1428,Z2691,Z3923⟩,⟨Z671,Z1766,(R u57 Z2966 57),Z4164⟩,⟨Z1039,(R Z2007 u119 119),Z3325,Z1039⟩⟩,⟨⟨(R u1 Z211 1),Z1264,(R (R u45 Z2300 45) u61 61),Z3803⟩,⟨(R Z506 u66 66),(R (R Z1473 u31 31) u61 61),Z2735,Z3957⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1810 34),Z3087,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1072 u81 81),(R Z2063 u112 112),Z3498,(R Z1072 u81 81)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1331 82),(R u127 (R u79 Z2428 79) 127),Z3840⟩,⟨Z546,(R u32 Z1502 32),Z2782,Z4053⟩,⟨Z950,Z1868,(R (R Z3175 u109 109) u121 121),Z950⟩,⟨Z1130,(R u98 Z2145 98),Z3579,Z1130⟩⟩,⟨⟨Z336,(R Z1388 u95 95),(R (R Z2642 u119 119) u123 123),Z3882⟩,⟨(R u80 Z598 80),(R u32 (R (R Z1627 u16 16) u31 31) 32),(R Z2884 u55 55),Z4119⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),(R Z3226 u128 128),(R u82 Z997 82)⟩,⟨(R u32 Z1184 32),Z2198,Z3639,(R u32 Z1184 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1196 32),(R Z2219 u123 123),Z3684⟩,⟨(R u79 Z344 79),Z1394,Z2652,Z3901⟩,⟨(R u45 Z628 45),(R u32 (R Z1632 u16 16) 32),(R (R Z2906 u119 119) u128 128),(R (R Z4137 u48 48) u112 112)⟩,⟨(R u82 Z1009 82),Z1955,(R u127 Z3255 127),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1234 u96 96),Z2269,Z3765⟩,⟨(R u65 Z441 65),(R Z1441 u96 96),(R Z2699 u114 114),Z3935⟩,⟨(R u80 (R u79 Z754 79) 80),Z1780,Z3003,(R u80 (R u79 Z754 79) 80)⟩,⟨Z1051,Z2018,Z3335,Z1051⟩⟩,⟨⟨(R u65 Z232 65),Z1288,Z2375,Z3810⟩,⟨Z520,Z1491,(R Z2748 u119 119),Z4028⟩,⟨Z917,(R u98 Z1828 98),Z3112,Z917⟩,⟨(R u18 Z1083 18),(R u57 (R u45 Z2083 45) 57),Z3538,(R u18 Z1083 18)⟩⟩,⟨⟨Z310,Z1344,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3854⟩,⟨Z554,(R u32 Z1515 32),Z2794,Z4063⟩,⟨Z962,(R (R Z1899 u97 97) u109 109),(R Z3199 u61 61),Z962⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2158 98),Z3595,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1202 32),Z2226,Z3721⟩,⟨Z382,(R u32 Z1401 32),(R Z2673 u50 50),(R (R Z3909 u48 48) u112 112)⟩,⟨(R u79 Z646 79),(R u98 Z1739 98),(R Z2911 u128 128),Z4154⟩,⟨Z1021,(R Z1982 u55 55),(R u63 (R u32 Z3268 32) 63),Z1021⟩⟩,⟨⟨(R Z189 u66 66),(R u57 Z1245 57),(R Z2274 u112 112),Z3787⟩,⟨(R u65 Z449 65),(R Z1446 u96 96),(R (R Z2721 u55 55) u61 61),Z3944⟩,⟨(R u79 Z763 79),Z1791,(R (R Z3012 u114 114) u121 121),(R u79 Z763 79)⟩,⟨Z1058,Z2043,Z3456,Z1058⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1306 18),(R (R Z2379 u109 109) u112 112),Z3826⟩,⟨Z532,(R Z1495 u95 95),Z2753,Z4038⟩,⟨Z934,(R u98 Z1839 98),(R (R Z3120 u123 123) u128 128),Z934⟩,⟨(R u82 Z1107 82),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3543,(R u82 Z1107 82)⟩⟩,⟨⟨Z329,(R (R Z1364 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨Z558,Z1534,(R Z2804 u114 114),Z4108⟩,⟨(R Z967 u81 81),(R u34 Z1910 34),Z3209,(R Z967 u81 81)⟩,⟨Z1161,Z2166,Z3615,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1215,Z2233,Z3733⟩,⟨Z402,(R u32 Z1413 32),Z2681,Z3916⟩,⟨(R u79 Z656 79),Z1752,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4160⟩,⟨Z1032,Z1991,Z3317,Z1032⟩⟩,⟨⟨(R u1 Z205 1),(R u57 Z1254 57),(R u45 Z2294 45),Z3794⟩,⟨Z491,(R (R Z1469 u31 31) u61 61),Z2731,(R (R Z3952 u48 48) u112 112)⟩,⟨(R u80 (R u79 Z805 79) 80),(R Z1796 u97 97),Z3071,(R u80 (R u79 Z805 79) 80)⟩,⟨Z1069,Z2056,Z3493,Z1069⟩⟩,⟨⟨Z281,(R u82 Z1325 82),(R u63 Z2399 63),Z3835⟩,⟨(R u79 Z543 79),(R Z1499 u95 95),(R Z2778 u50 50),Z4046⟩,⟨(R Z940 u17 17),(R u45 Z1854 45),(R u127 Z3152 127),(R Z940 u17 17)⟩,⟨(R u82 Z1115 82),(R u34 Z2128 34),Z3575,(R u82 Z1115 82)⟩⟩,⟨⟨Z333,Z1370,Z2630,Z3875⟩,⟨Z575,(R Z1547 u96 96),(R Z2880 u55 55),Z4113⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),Z3222,(R u18 Z981 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2195 u59 59),Z3620,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1229 u96 96),Z2257,Z3739⟩,⟨(R u1 Z421 1),Z1429,Z2693,Z3924⟩,⟨(R Z694 u16 16),(R Z1768 u33 33),(R u57 Z2968 57),Z4167⟩,⟨Z1043,(R Z2008 u119 119),Z3327,Z1043⟩⟩,⟨⟨(R u65 Z221 65),Z1267,(R (R u45 Z2302 45) u61 61),Z3805⟩,⟨(R Z509 u66 66),Z1478,Z2736,Z3959⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),(R Z3093 u59 59),(R u82 Z906 82)⟩,⟨(R Z1074 u81 81),Z2064,Z3517,(R Z1074 u81 81)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1332 82),Z2488,Z3845⟩,⟨Z547,(R u32 Z1503 32),Z2783,(R (R Z4056 u48 48) u112 112)⟩,⟨Z951,(R u45 Z1872 45),Z3177,Z951⟩,⟨Z1132,(R u98 Z2148 98),Z3589,Z1132⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1389 u95 95) u123 123),(R Z2643 u119 119),Z3883⟩,⟨Z600,(R u32 (R Z1628 u31 31) 32),Z2897,Z4120⟩,⟨(R u82 Z998 82),(R u98 Z1938 98),(R Z3227 u128 128),(R u82 Z998 82)⟩,⟨(R u32 Z1187 32),Z2200,Z3641,(R u32 Z1187 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u32 Z1197 32),(R Z2221 u123 123),Z3686⟩,⟨Z345,(R u32 Z1395 32),Z2654,Z3902⟩,⟨(R u45 Z637 45),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2907 u119 119) u128 128),(R (R Z4139 u48 48) u112 112)⟩,⟨(R u82 Z1010 82),Z1958,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1235,(R Z2270 u112 112),Z3774⟩,⟨(R u65 Z443 65),(R Z1442 u96 96),Z2700,Z3936⟩,⟨(R u80 (R u79 Z755 79) 80),Z1781,Z3004,(R u80 (R u79 Z755 79) 80)⟩,⟨Z1052,Z2021,Z3337,Z1052⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1293 18),(R (R Z2376 u109 109) u112 112),Z3813⟩,⟨Z521,Z1492,(R Z2749 u119 119),Z4029⟩,⟨Z922,(R u98 Z1829 98),Z3117,Z922⟩,⟨(R u18 Z1089 18),Z2094,Z3539,(R u18 Z1089 18)⟩⟩,⟨⟨Z316,Z1349,Z2594,Z3858⟩,⟨(R u79 Z555 79),(R u32 Z1516 32),Z2795,Z4064⟩,⟨Z963,(R (R Z1900 u97 97) u109 109),(R Z3200 u61 61),Z963⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2160 98),Z3596,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1211,Z2227,Z3722⟩,⟨(R u80 Z387 80),Z1404,Z2678,Z3912⟩,⟨(R u79 Z647 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u57 Z2922 57),Z4156⟩,⟨Z1023,(R Z1983 u55 55),(R u63 Z3269 63),Z1023⟩⟩,⟨⟨(R Z190 u66 66),Z1247,(R Z2275 u112 112),Z3789⟩,⟨(R u65 Z450 65),Z1447,(R (R Z2722 u55 55) u61 61),Z3945⟩,⟨(R u79 Z765 79),Z1792,(R (R Z3013 u114 114) u121 121),(R u79 Z765 79)⟩,⟨Z1063,Z2044,Z3488,Z1063⟩⟩,⟨⟨Z244,(R u82 Z1316 82),Z2382,Z3829⟩,⟨(R u79 Z539 79),(R Z1496 u95 95),Z2755,(R (R Z4041 u48 48) u112 112)⟩,⟨Z935,(R u98 Z1840 98),(R Z3121 u123 123),Z935⟩,⟨(R u82 Z1109 82),Z2117,Z3559,(R u82 Z1109 82)⟩⟩,⟨⟨Z330,(R (R Z1366 u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z3868⟩,⟨Z562,Z1535,(R Z2805 u114 114),Z4109⟩,⟨(R Z969 u81 81),(R u34 Z1911 34),Z3211,(R Z969 u81 81)⟩,⟨Z1167,Z2170,Z3616,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1218,(R Z2249 u48 48),Z3735⟩,⟨Z406,Z1423,Z2682,Z3917⟩,⟨(R u79 Z658 79),Z1763,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4161⟩,⟨Z1037,Z1997,Z3318,Z1037⟩⟩,⟨⟨(R u1 Z206 1),(R Z1256 u17 17),(R (R u45 Z2297 45) u61 61),Z3799⟩,⟨Z501,(R (R Z1470 u31 31) u61 61),Z2733,Z3955⟩,⟨(R u80 (R u79 Z808 79) 80),(R u34 Z1801 34),Z3085,(R u80 (R u79 Z808 79) 80)⟩,⟨(R Z1070 u81 81),(R Z2058 u112 112),Z3495,(R Z1070 u81 81)⟩⟩,⟨⟨Z289,(R u82 Z1328 82),(R u127 Z2425 127),Z3837⟩,⟨(R u79 Z544 79),Z1500,(R Z2779 u50 50),Z4048⟩,⟨(R Z941 u17 17),(R u45 Z1866 45),(R u127 Z3154 127),(R Z941 u17 17)⟩,⟨(R u82 Z1120 82),(R u34 Z2131 34),Z3577,(R u82 Z1120 82)⟩⟩,⟨⟨(R u79 Z334 79),Z1375,Z2636,Z3880⟩,⟨Z594,(R Z1552 u96 96),(R Z2881 u55 55),(R (R Z4115 u48 48) u112 112)⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),(R Z3224 u128 128),(R u18 Z983 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2196 u59 59),Z3632,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1230 u96 96),Z2258,Z3741⟩,⟨(R u1 Z423 1),Z1430,(R Z2694 u114 114),Z3928⟩,⟨Z722,Z1777,(R u57 Z2969 57),Z722⟩,⟨(R Z1044 u17 17),(R Z2009 u119 119),Z3328,(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z226 65),Z1273,Z2329,Z3806⟩,⟨(R Z510 u66 66),Z1479,Z2745,Z3960⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),(R Z3094 u59 59),(R u82 Z907 82)⟩,⟨Z1076,(R u57 (R u45 Z2070 45) 57),Z3521,Z1076⟩⟩,⟨⟨(R Z299 u66 66),Z1337,(R u57 Z2499 57),Z3847⟩,⟨Z548,(R u32 Z1504 32),Z2787,Z4059⟩,⟨Z952,Z1881,Z3194,Z952⟩,⟨Z1135,(R u98 Z2151 98),Z3591,Z1135⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z1390 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z3884⟩,⟨(R u80 Z610 80),(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2898,Z4123⟩,⟨(R u82 Z999 82),(R u98 Z1942 98),(R Z3229 u128 128),(R u82 Z999 82)⟩,⟨(R u32 Z1190 32),Z2205,Z3642,(R u32 Z1190 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
