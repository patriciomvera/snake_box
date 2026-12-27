import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12483584058) (lf 90119) (lf 90119)) (lf 56628540137479) (lf 53331750395921) (lf 8389566549)) (node (node (lf 9731956875) (lf 15033213024) (lf 9731956875) (lf 9731956875)) (lf 1941677) (lf 14430134423) (lf 3440927)) (node (lf 47832447000599) (lf 1396146674501828646) (lf 6376054815) (lf 3408225)) (node (lf 10478164982626875818004) (lf 56630687883271) (lf 1080992018976014504) (lf 95667175669776))) (node (node (node (lf 10134560903) (lf 16912769148) (lf 10134560903) (lf 10134560903)) (lf 3825541159) (lf 132506252353737) (lf 13872528070710125068344)) (node (node (lf 82209907356971112272592904) (lf 16913309820) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 96218677297294) (lf 66526426767385) (lf 3457327)) (node (lf 100615985488007) (lf 12416639157) (lf 15101296856) (lf 3391851)) (node (lf 10551960966121102983190) (lf 7047159881) (lf 62129722712109) (lf 100065759117336))) (node (node (node (lf 110512261177481) (lf 123157516910646) (lf 110512261177481) (lf 110512261177481)) (lf 32438747504683) (lf 6241820755) (lf 8658034801)) (node (lf 3422773267) (lf 11879653521) (lf 14765670602) (lf 3359035)) (node (lf 972878684850667668) (lf 12550758555) (lf 1941733) (lf 3424627)) (node (lf 18143888220177) (lf 15772262603) (lf 139104396091565) (lf 100066027552796))) (node (node (node (lf 11476885643) (lf 12483231802) (lf 11476885643) (lf 11476885643)) (lf 8633859947400709554314) (lf 52232775721031) (lf 3514795)) (node (lf 29139004497941) (lf 837769598330101922) (lf 15101304989) (lf 3260743)) (node (lf 10671595675) (lf 1515697) (lf 1908841) (lf 3416479)) (node (lf 1417379) (lf 15906480331) (lf 132506990739664) (lf 102265185058846)))) (node (node (node (node (lf 1335431) (lf 15033720928) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 62128917192721) (lf 112434676557187076642734132)) (node (node (lf 10671497359) (lf 131956428636256) (lf 10671497359) (lf 10671497359)) (lf 25841409253391) (lf 53332287348821) (lf 3195173)) (node (lf 47830836371463) (lf 12416639143) (lf 53332690051105) (lf 3539297)) (node (lf 10537312397) (lf 15503794375) (lf 1630362445917274154) (lf 123154966773776))) (node (node (node (lf 11208351879) (lf 117659421818926) (lf 11208351879) (lf 11208351879)) (lf 11879653543) (lf 1728595) (lf 14020102025498824900700)) (node (node (lf 97316511015049) (lf 138553901154406) (lf 97316511015049) (lf 97316511015049)) (lf 26941189333009) (lf 123709622509721) (lf 3309875)) (node (lf 7896026202252887867526) (lf 101717107875993) (lf 7181492323) (lf 3244397)) (node (lf 87421577519247) (lf 13490512009) (lf 68727060930637) (lf 123155503644696))) (node (node (node (lf 900812294652502150) (lf 128655075131446) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831894059) (lf 14564368595) (lf 3187075)) (node (lf 10403094675) (lf 8855234388183685070992) (lf 14094516378) (lf 3506491)) (node (lf 1269787) (lf 1532061) (lf 57731273482279) (lf 3252619)) (node (lf 1335331) (lf 15772246155) (lf 9298240007367613317292) (lf 123155772080156))) (node (node (node (lf 24740957921293) (lf 1876035) (lf 24740957921293) (lf 24740957921293)) (lf 3288703019) (lf 52232641470487) (lf 3244303)) (node (lf 117108525703317) (lf 3825639475) (lf 14832738461) (lf 3342667)) (node (lf 102815008776339) (lf 680003) (lf 66527500755017) (lf 3359103)) (node (lf 1876137) (lf 15906611405) (lf 1085497268139327664) (lf 10604027934)))) (node (node (node (node (lf 89070240874630) (lf 15436374118) (lf 89070240874630) (lf 89070240874630)) (lf 127005875364007) (lf 15101206729) (lf 1892535)) (node (node (lf 11745222795) (lf 15436914790) (lf 11745222795) (lf 11745222795)) (lf 1360112928808026126) (lf 53332287348761) (lf 3211559)) (node (lf 118207768879251) (lf 31339772813337) (lf 53332287299617) (lf 3408231)) (node (lf 18144022454295) (lf 15503777927) (lf 130307900137643) (lf 131951059927056))) (node (node (node (lf 13356032135) (lf 126455514972206) (lf 13356032135) (lf 13356032135)) (lf 12416589993) (lf 12470386349580669698066) (lf 16980549869)) (node (node (lf 936828446616682632) (lf 16107110512) (lf 936828446616682632) (lf 936828446616682632)) (lf 11879702701) (lf 1008925627905638600) (lf 3424567)) (node (lf 31337759301653) (lf 1531963) (lf 128658163130530) (lf 3408241)) (node (lf 10671538318) (lf 15638143177) (lf 110016824881924623227781164) (lf 128653061865496))) (node (node (node (lf 2885902347) (lf 12482797626) (lf 2885902347) (lf 2885902347)) (lf 90068884532266470469812234) (lf 14832836821) (lf 3260675)) (node (lf 12013723795) (lf 3959857203) (lf 68725987057741) (lf 3178821)) (node (lf 32437539397651) (lf 1482909) (lf 1612345298024710182) (lf 3449251)) (node (lf 811043) (lf 6241755211) (lf 13577380161132188991568) (lf 128653330300956))) (node (node (node (lf 17043571204107) (lf 123159664394326) (lf 17043571204107) (lf 17043571204107)) (lf 11879686315) (lf 12617996333166656798742) (lf 3277079)) (node (lf 17044108140563) (lf 12148170901) (lf 139103322218701) (lf 3342675)) (node (lf 12550660251) (lf 1679561) (lf 108807456308923179341512744) (lf 3473791)) (node (lf 1026919682631073954) (lf 13624729743) (lf 203417436569682) (lf 131951999451166)))) (node (node (node (node (lf 4764852231) (lf 16107462768) (lf 4764852231) (lf 4764852231)) (lf 8486285992611741450374) (lf 15101206673) (lf 66528306077753)) (node (node (lf 11745353871) (lf 16108003440) (lf 11745353871) (lf 11745353871)) (lf 792729753094504590) (lf 53332287332377) (lf 3457325)) (node (lf 100615582834823) (lf 66524279119897) (lf 106390194929471083827036192) (lf 3211625)) (node (lf 17044242358287) (lf 5973286983) (lf 129207784521898) (lf 86871619387416))) (node (node (node (lf 84122371432583) (lf 138550143057966) (lf 84122371432583) (lf 84122371432583)) (lf 15637881001) (lf 14430134419) (lf 25636634718)) (node (lf 1204243) (lf 11879702673) (lf 1008925627771322520) (lf 3178809)) (node (lf 84628054252200188107210772) (lf 172627285327898) (lf 893029) (lf 3506545)) (node (lf 53328528793629) (lf 1663051) (lf 139104127639757) (lf 86871887822876))) (node (node (node (lf 10403029131) (lf 15369453626) (lf 10403029131) (lf 10403029131)) (lf 129205167055019) (lf 9003002018649834406036) (lf 3350935)) (node (lf 14161436819) (lf 3691405331) (lf 68725718491165) (lf 3293509)) (node (lf 10404224881745549475850) (lf 2072733) (lf 128108608413863) (lf 3187075)) (node (lf 1859747) (lf 7315529805) (lf 132507057856721) (lf 10603487262))) (node (node (node (lf 25840603750411) (lf 128657222615126) (lf 25840603750411) (lf 25840603750411)) (lf 1450157) (lf 14564384967) (lf 3375389)) (node (lf 30238650343447) (lf 1499191) (lf 139103053652125) (lf 3490135)) (node (lf 1286173) (lf 1876173) (lf 132506789404841) (lf 85771570872336)) (node (lf 56628540153895) (lf 13960265870) (lf 2007157) (lf 11678277678))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362001443) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88859811084653856798556166) (lf 62127843418129) (lf 8389566517)) (node (node (lf 87420906365063) (lf 15369764960) (lf 87420906365063) (lf 87420906365063)) (lf 1433647) (lf 14430036119) (lf 3490079)) (node (lf 30238650327059) (lf 1396146674501828630) (lf 1843297) (lf 3440993)) (node (lf 10478164982626875817996) (lf 12027664485213765386246) (lf 1925227) (lf 100065222246416))) (node (node (node (lf 11208302727) (lf 100067235512366) (lf 11208302727) (lf 11208302727)) (lf 3825606697) (lf 123709085524113) (lf 13872528070709319761976)) (node (node (lf 82209907429028706310520840) (lf 128658296356966) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1450033) (lf 123709622509781) (lf 3506479)) (node (lf 118208171532423) (lf 101717107974297) (lf 15101296848) (lf 3441003)) (node (lf 10551960966121102983182) (lf 14027399367) (lf 68726792478797) (lf 102264782405656))) (node (node (node (lf 110512261243017) (lf 12214640694) (lf 110512261243017) (lf 110512261243017)) (lf 58827026571307) (lf 7852433491) (lf 8658034785)) (node (lf 5570256915) (lf 16174686377) (lf 120960373571738) (lf 3391803)) (node (lf 7969822186296669536392) (lf 102816283967642) (lf 2007269) (lf 3473779)) (node (lf 53328528777241) (lf 15772262603) (lf 139104127393965) (lf 102265050841116))) (node (node (node (lf 13624369291) (lf 138550948364346) (lf 13624369291) (lf 13624369291)) (lf 8633913990596238000266) (lf 52232775720983) (lf 3547567)) (node (lf 86321931657363) (lf 819754100241744018) (lf 16980353237) (lf 3342663)) (node (lf 10537361555) (lf 1507504) (lf 66528037642343) (lf 3441021)) (node (lf 1482915) (lf 14832771277) (lf 132506990739632) (lf 10603749406)))) (node (node (node (node (lf 1204363) (lf 1876003) (lf 1204363) (lf 1204363)) (lf 100616656707719) (lf 15101206733) (lf 139104664330421)) (node (node (lf 11745239183) (lf 15033368672) (lf 11745239183) (lf 11745239183)) (lf 1360113478899417126) (lf 66526426882133) (lf 3227941)) (node (lf 47832447049751) (lf 12416639127) (lf 53332555800657) (lf 3309923)) (node (lf 14832345237) (lf 13490512007) (lf 1630361895557480490) (lf 15369109520))) (node (node (node (lf 13355835527) (lf 123156980039726) (lf 13355835527) (lf 13355835527)) (lf 12416524455) (lf 5839167571) (lf 1711438235534524524)) (node (node (lf 114910844559503) (lf 131957099724906) (lf 114910844559503) (lf 114910844559503)) (lf 62125695688745) (lf 119311441666201) (lf 3424565)) (node (lf 7896026205551489900678) (lf 12416622745) (lf 106993846205060452603936802) (lf 3342701)) (node (lf 87421510402190) (lf 14564335817) (lf 68727060930605) (lf 10201374744))) (node (node (node (lf 1138699) (lf 131953610063926) (lf 1138699) (lf 1138699)) (lf 58827026554891) (lf 14832804051) (lf 3195139)) (node (lf 12013707411) (lf 1466419) (lf 1810525) (lf 3522875)) (node (lf 17044376608787) (lf 2072763) (lf 1612345848116297798) (lf 3375481)) (node (lf 319523) (lf 15772246155) (lf 1974385) (lf 10469810204))) (node (node (node (lf 918828891648401546) (lf 16107044931) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315234859) (lf 47834326425623) (lf 3375377)) (node (lf 954862087250813074) (lf 7852204085) (lf 16980353181) (lf 3162451)) (node (lf 10671579283) (lf 811075) (lf 66527500754985) (lf 3383707)) (node (lf 1482925) (lf 14027415751) (lf 7852548179) (lf 15369224222)))) (node (node (node (node (lf 1105927) (lf 15704342563) (lf 1105927) (lf 1105927)) (lf 127005338427527) (lf 16174948553) (lf 1761463)) (node (node (lf 96217938911367) (lf 15704342629) (lf 96217938911367) (lf 96217938911367)) (lf 97318524510351) (lf 66526426882121) (lf 3309863)) (node (lf 87421443301511) (lf 66524279136309) (lf 106390194929471084095537232) (lf 3424615)) (node (lf 18144022454287) (lf 1035945575462789254) (lf 129758144512202) (lf 9664659472))) (node (node (node (lf 7305658333200028598407) (lf 128654538260526) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653513) (lf 14430150867) (lf 16980484317)) (node (node (lf 936845489248256140) (lf 138554572243056) (lf 936845489248256140) (lf 936845489248256140)) (lf 132503030849709) (lf 1008925627905638552) (lf 3473719)) (node (lf 31338296188951) (lf 32439015923739) (lf 1876069) (lf 3441009)) (node (lf 87421510402190) (lf 14564270217) (lf 139104396091627) (lf 131951596797976))) (node (node (node (lf 5033385995) (lf 117660227125306) (lf 5033385995) (lf 5033385995)) (lf 102816082665643) (lf 16443449557) (lf 3285391)) (node (lf 14161207443) (lf 3557187603) (lf 53332555702301) (lf 3195205)) (node (lf 32437539397643) (lf 2072757) (lf 128108608643239) (lf 3473785)) (node (lf 1368227) (lf 7315497035) (lf 13577380161132188991536) (lf 131951865233436))) (node (node (node (lf 25839664226315) (lf 14362124374) (lf 25839664226315) (lf 25839664226315)) (lf 1417387) (lf 12617996332616565440534) (lf 3375385)) (node (lf 30238247673875) (lf 1515701) (lf 123709890863261) (lf 3359063)) (node (lf 12550627475) (lf 1745097) (lf 108807751456828358694338600) (lf 3506559)) (node (lf 1368103) (lf 13960298694) (lf 203417436569650) (lf 10604183582)))) (node (node (node (node (lf 4764917767) (lf 983075) (lf 4764917767) (lf 4764917767)) (lf 8486322021408760414342) (lf 16174948497) (lf 66527500640313)) (node (node (lf 6420178585566483398790) (lf 983141) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 96768768688294) (lf 66526426865689) (lf 3359023)) (node (lf 118207768879239) (lf 66524279021593) (lf 106390194929469984315408416) (lf 3309929)) (node (lf 52228882915343) (lf 7047028807) (lf 1941613) (lf 10200834072))) (node (node (node (lf 92918464454791) (lf 102266795671606) (lf 92918464454791) (lf 92918464454791)) (lf 15637749897) (lf 117661972979858) (lf 8658067577)) (node (lf 1812127763) (lf 16174686383) (lf 14832787659) (lf 3211577)) (node (lf 84628054252200188107210760) (lf 1414162721943142426) (lf 958565) (lf 3539313)) (node (lf 18144022437905) (lf 58829040082955) (lf 139104127639725) (lf 10469269532))) (node (node (node (lf 10403045515) (lf 126456320278586) (lf 10403045515) (lf 10403045515)) (lf 129204361715851) (lf 1761367) (lf 3416479)) (node (lf 7748434236364146507923) (lf 3959840787) (lf 15101305045) (lf 3342661)) (node (lf 87421711769747) (lf 16980025501) (lf 15504007367) (lf 3219847)) (node (lf 368681) (lf 7315628109) (lf 132507057856689) (lf 10940039198))) (node (node (node (lf 25840603750407) (lf 131955757547606) (lf 25840603750407) (lf 25840603750407)) (lf 11879686285) (lf 14564384919) (lf 3490077)) (node (lf 47830836387863) (lf 31339772796951) (lf 9298167940976408625308) (lf 3539287)) (node (lf 51129505521691) (lf 1876181) (lf 132506789159081) (lf 86871082516496)) (node (lf 30239724199943) (lf 13557612686) (lf 8389599349) (lf 12214255651))))) (node (node (node (node (node (lf 1138823) (lf 14362632278) (lf 1138823) (lf 1138823)) (lf 88859811120682653817520134) (lf 62128917192777) (lf 68727597867093)) (node (node (lf 9731956871) (lf 126458870415456) (lf 9731956871) (lf 9731956871)) (lf 26941189349415) (lf 972895731106496662) (lf 3522847)) (node (lf 47830836371475) (lf 1396146674501730326) (lf 53332690051161) (lf 3490145)) (node (lf 10537361557) (lf 12027736542807803314182) (lf 1630362445917470794) (lf 102264245534736))) (node (node (node (lf 13355786375) (lf 102266258800686) (lf 13355786375) (lf 13355786375)) (lf 7046832169) (lf 132506252353681) (lf 2072701)) (node (node (lf 82209907429036952849072136) (lf 131956831289446) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 26941189365777) (lf 119311441764505) (lf 3522863)) (node (lf 118209782210711) (lf 12416639145) (lf 15101264080) (lf 3457387)) (node (lf 10551960966121102950414) (lf 14564270279) (lf 68726792478765) (lf 10201096216))) (node (node (node (lf 756688309946753158) (lf 15369420854) (lf 756688309946753158) (lf 756688309946753158)) (lf 58827831877675) (lf 6241853525) (lf 8657969249)) (node (lf 5570453523) (lf 132503030800529) (lf 14765670554) (lf 3440955)) (node (lf 972878684850667656) (lf 1532085) (lf 1892455) (lf 3539315)) (node (lf 53328528777233) (lf 1925323) (lf 8855504637150434525356) (lf 10469531676))) (node (node (node (lf 13624500363) (lf 14362001475) (lf 13624500363) (lf 13624500363)) (lf 8633913991695749628042) (lf 48934106488855) (lf 3383707)) (node (lf 117108257235091) (lf 837768498751226002) (lf 14832803997) (lf 3162443)) (node (lf 10537361547) (lf 581699) (lf 62129454243913) (lf 3473789)) (node (lf 1417385) (lf 15906513101) (lf 132506990543024) (lf 117658348077086)))) (node (node (node (node (lf 1335435) (lf 1335397) (lf 1335435) (lf 1335435)) (lf 127004935774343) (lf 16174948557) (lf 134705476960436)) (node (node (lf 96217938911371) (lf 138553498501216) (lf 96217938911371) (lf 96217938911371)) (lf 1360113478899417102) (lf 53332287348809) (lf 3309861)) (node (lf 84023517438318590189256710) (lf 828762948696850582) (lf 53332555800609) (lf 3342691)) (node (lf 990878240020267148) (lf 15503909063) (lf 130307900334283) (lf 126453501706256))) (node (node (node (lf 11208417415) (lf 11677769774) (lf 11208417415) (lf 11208417415)) (lf 11342766217) (lf 5704933395) (lf 1711438235534524508)) (node (node (lf 114910844559501) (lf 15704457322) (lf 114910844559501) (lf 114910844559501)) (lf 62125695688721) (lf 123709622493337) (lf 3359031)) (node (lf 7896026205551422750854) (lf 12416524441) (lf 1053968771944571042) (lf 3285391)) (node (lf 10671571094) (lf 15638077641) (lf 68726792233005) (lf 15369175064))) (node (node (node (lf 2885804043) (lf 12214796342) (lf 2885804043) (lf 2885804043)) (lf 58827831861259) (lf 16443416787) (lf 3219847)) (node (lf 14161191059) (lf 32439284441139) (lf 68725987057749) (lf 3350935)) (node (lf 17044376608779) (lf 12550840477) (lf 1612345848116297766) (lf 3408249)) (node (lf 352291) (lf 1679437) (lf 62129722695761) (lf 15369207836))) (node (node (node (lf 918828892453707914) (lf 983107) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315267629) (lf 12617996333166656897094) (lf 3490065)) (node (lf 954862087519248530) (lf 11363716797751741530132) (lf 139103322218709) (lf 3277139)) (node (lf 102815008776331) (lf 630857) (lf 66528037642313) (lf 3408255)) (node (lf 1876141) (lf 14027415695) (lf 7852548147) (lf 126454441230366)))) (node (node (node (node (lf 1543626759) (lf 15704809578) (lf 1543626759) (lf 1543626759)) (lf 6715398561535624495238) (lf 14027399313) (lf 15436791990)) (node (node (lf 10671480967) (lf 15705350250) (lf 10671480967) (lf 10671480967)) (lf 97318524477583) (lf 66526426882073) (lf 3309867)) (node (lf 100615985504407) (lf 66524279136297) (lf 106390194929471084095537184) (lf 3457383)) (node (lf 52229017165851) (lf 1646665) (lf 129758144512170) (lf 138548129792016))) (node (node (node (lf 1122313) (lf 131953073193006) (lf 1122313) (lf 1122313)) (lf 15637815465) (lf 118211795902611) (lf 139104597410012)) (node (node (lf 936845489248256136) (lf 16912449656) (lf 936845489248256136) (lf 936845489248256136)) (lf 11879702697) (lf 977398781112287384) (lf 3506487)) (node (lf 31337759301641) (lf 172627285393450) (lf 827491) (lf 3457393)) (node (lf 18144022470681) (lf 15638012041) (lf 132507057873101) (lf 10201530392))) (node (node (node (lf 5033517067) (lf 123157785346106) (lf 5033517067) (lf 5033517067)) (lf 129204361732267) (lf 14564368533) (lf 3293443)) (node (lf 12013756563) (lf 32439284424723) (lf 68725987057693) (lf 3227973)) (node (lf 32437673615379) (lf 1417373) (lf 15638257863) (lf 3506553)) (node (lf 1400995) (lf 5167996941) (lf 13577380161132188794928) (lf 10469965852))) (node (node (node (lf 17043571204103) (lf 15369683030) (lf 17043571204103) (lf 17043571204103)) (lf 11611234445) (lf 14564384979) (lf 3490073)) (node (lf 47830433718291) (lf 1482901) (lf 139103322218653) (lf 3408215)) (node (lf 12550627467) (lf 1876169) (lf 108807751488355205353373736) (lf 3539327)) (node (lf 30239724216359) (lf 114362766901390) (lf 203417436438578) (lf 138549069316126)))) (node (node (node (node (lf 4765048839) (lf 1335416) (lf 4765048839) (lf 4765048839)) (lf 1384489) (lf 132506252353741) (lf 13872528070710125199448)) (node (node (lf 1187857) (lf 1876088) (lf 1187857) (lf 1187857)) (lf 96768768688270) (lf 66526963769417) (lf 3408175)) (node (lf 100615985488019) (lf 11511025036863824265240) (lf 123709890961617) (lf 3342697)) (node (lf 52228882882575) (lf 5973352521) (lf 68727060930667) (lf 10939990040))) (node (node (node (lf 92919001325703) (lf 12214362166) (lf 92919001325703) (lf 92919001325703)) (lf 8560118009301034123400) (lf 1744981) (lf 8658067569)) (node (lf 3422740499) (lf 11879686289) (lf 14832722075) (lf 3277113)) (node (lf 828746454143238280) (lf 12550824107) (lf 1876195) (lf 3359091)) (node (lf 53328528793625) (lf 1486229663507824650) (lf 130307900154029) (lf 10940022812))) (node (node (node (lf 11476787339) (lf 128655343566906) (lf 11476787339) (lf 11476787339)) (lf 129205167022219) (lf 52232775721043) (lf 3449251)) (node (lf 1220629) (lf 92484965266054652776169490) (lf 15101305037) (lf 3162439)) (node (lf 87421711769739) (lf 16979959965) (lf 15503777959) (lf 3375485)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 132507057660081) (lf 95668115193886))) (node (node (node (lf 9961448974183116652550) (lf 14362280022) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 15906250925) (lf 14430134471) (lf 3359007)) (node (lf 30238247673863) (lf 31339772698647) (lf 6510338135) (lf 3318163)) (node (lf 51129237069845) (lf 125358554317000) (lf 1080992019110461608) (lf 9663963152)) (node (lf 56628540203047) (lf 1712209) (lf 8121131093) (lf 12215148598))))) (node (node (node (node (node (lf 1204359) (lf 15033172003) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 53331750363153) (lf 68727597867061)) (node (node (lf 96217938927759) (lf 128657893703776) (lf 96217938927759) (lf 96217938927759)) (lf 26941189349391) (lf 1777753) (lf 3178789)) (node (lf 30238650327047) (lf 1396146124410372118) (lf 53332690051153) (lf 3514795)) (node (lf 121506572230805) (lf 14430052551) (lf 1630362445917470762) (lf 117657408552976))) (node (node (node (lf 10134610055) (lf 11677491246) (lf 10134610055) (lf 10134610055)) (lf 7046897705) (lf 8855446076609772716176) (lf 68727329366109)) (node (node (lf 114908697059469) (lf 15436021862) (lf 114908697059469) (lf 114908697059469)) (lf 62125695688749) (lf 123709622509769) (lf 3277107)) (node (lf 7896026205551489900690) (lf 12416639129) (lf 1859683) (lf 3178861)) (node (lf 10551960965571011592206) (lf 15638012103) (lf 59930564993069) (lf 117657945423896))) (node (node (node (lf 900812294115631238) (lf 126456051843126) (lf 900812294115631238) (lf 900812294115631238)) (lf 32438747488267) (lf 7852466261) (lf 3162371)) (node (lf 10134659219) (lf 16174686353) (lf 14765605018) (lf 3473723)) (node (lf 972878684850651272) (lf 1532077) (lf 57731273482311) (lf 3342709)) (node (lf 53328528744465) (lf 1663115) (lf 9298226494919463764140) (lf 117658213859356))) (node (node (node (lf 15944059559947) (lf 15033172035) (lf 15944059559947) (lf 15944059559947)) (lf 1417261) (lf 52232641470535) (lf 3326217)) (node (lf 99516339658901) (lf 1482805) (lf 16980353229) (lf 3244363)) (node (lf 12550643867) (lf 614467) (lf 62129454243881) (lf 3539325)) (node (lf 1482921) (lf 14027432077) (lf 132506722107568) (lf 123155906297886)))) (node (node (node (node (lf 1335443) (lf 1876131) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 14027432081) (lf 1892567)) (node (node (lf 10671480971) (lf 15435874405) (lf 10671480971) (lf 10671480971)) (lf 1360113478899384334) (lf 66526963769431) (lf 3326245)) (node (lf 87421443301523) (lf 1515577) (lf 53332555735073) (lf 3359079)) (node (lf 1302559) (lf 14430036103) (lf 130307900334251) (lf 128652524994576))) (node (node (node (lf 13355901063) (lf 15369355310) (lf 13355901063) (lf 13355901063)) (lf 15637749927) (lf 5839151123) (lf 1711438235534458972)) (node (node (lf 792713258540826760) (lf 138554169589866) (lf 792713258540826760) (lf 792713258540826760)) (lf 62125695672337) (lf 123709622395033) (lf 3408183)) (node (lf 1253401) (lf 833265998702641304) (lf 126459139874978) (lf 3375473)) (node (lf 10671571086) (lf 14027399305) (lf 110016824868412175078228012) (lf 126454038577176))) (node (node (node (lf 5033287691) (lf 138550679928886) (lf 5033287691) (lf 5033287691)) (lf 90068884478223274941366282) (lf 14295916693) (lf 3227907)) (node (lf 10403111059) (lf 3691421747) (lf 53332555767837) (lf 3547567)) (node (lf 32437673631771) (lf 16980074677) (lf 1612345848116068390) (lf 3424633)) (node (lf 417827) (lf 5436448843) (lf 62129722695729) (lf 126454307012636))) (node (node (node (lf 1171471) (lf 16912449603) (lf 1171471) (lf 1171471)) (lf 11068532859376786292748) (lf 12617996333166656897046) (lf 3522833)) (node (lf 1237015) (lf 1482931) (lf 123709890928797) (lf 3293523)) (node (lf 10671579275) (lf 11953940565911115726914) (lf 66528037642281) (lf 3441023)) (node (lf 1876149) (lf 14027382927) (lf 7852417075) (lf 128653464518686)))) (node (node (node (node (lf 2617368583) (lf 16107044899) (lf 2617368583) (lf 2617368583)) (lf 8486322024707362447522) (lf 16175079633) (lf 66528306077785)) (node (node (lf 11745222791) (lf 16107044965) (lf 11745222791) (lf 11745222791)) (lf 96218744414351) (lf 66526963769429) (lf 3326251)) (node (lf 118208171548823) (lf 66524279136281) (lf 106390194929471084095471648) (lf 3178857)) (node (lf 18144022421519) (lf 5436416071) (lf 129758144315562) (lf 85772107743256))) (node (node (node (lf 9740205152083657170950) (lf 11677925422) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12416524425) (lf 14295916691) (lf 1056863)) (node (lf 936845489248239752) (lf 132503030849705) (lf 1008925627905540248) (lf 3522871)) (node (lf 48929945346057) (lf 172627285393434) (lf 860261) (lf 3482023)) (node (lf 18144022470673) (lf 8560262142083443769480) (lf 132507057873069) (lf 138548666662936))) (node (node (node (lf 9597722763) (lf 12483076154) (lf 9597722763) (lf 9597722763)) (lf 102816082649227) (lf 14832803989) (lf 3326211)) (node (lf 14161240211) (lf 3959873587) (lf 68725718556701) (lf 3260741)) (node (lf 32437673615371) (lf 2072749) (lf 15638257831) (lf 3539321)) (node (lf 1466531) (lf 6241787981) (lf 13577380161131920359472) (lf 138548935098396))) (node (node (node (lf 25840603766799) (lf 126458199326806) (lf 25840603766799) (lf 25840603766799)) (lf 15906218155) (lf 119311441748119) (lf 3244315)) (node (lf 17044108140551) (lf 2007221) (lf 139103053717661) (lf 3424599)) (node (lf 6862900449933387776138) (lf 1745101) (lf 132506789404873) (lf 83572547584016)) (node (lf 56628003282983) (lf 13960298638) (lf 203416228479026) (lf 11677319203)))) (node (node (node (node (lf 9597689991) (lf 16912449571) (lf 9597689991) (lf 9597689991)) (lf 3288670247) (lf 123709085556881) (lf 13872528070710125199416)) (node (node (lf 82208726765350394861289480) (lf 16912449637) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 96768768655502) (lf 66526963769369) (lf 3440943)) (node (lf 118208171532435) (lf 11511308765289616048152) (lf 123709823844560) (lf 3359083)) (node (lf 10551681742394114621454) (lf 7047094345) (lf 62129722712141) (lf 95667712540696))) (node (node (node (lf 92919001391241) (lf 117659958689846) (lf 92919001391241) (lf 92919001391241)) (lf 1400875) (lf 5973385299) (lf 8658067553)) (node (lf 5570224147) (lf 16174686381) (lf 14161633435) (lf 3326265)) (node (lf 972861642219094152) (lf 12550824091) (lf 1908965) (lf 3391859)) (node (lf 53328528793617) (lf 1679563) (lf 139104396091597) (lf 95667980976156))) (node (node (node (lf 13624270987) (lf 131953878499386) (lf 13624270987) (lf 13624270987)) (lf 6862972516324592599178) (lf 48934106587159) (lf 3482023)) (node (lf 15944596496403) (lf 102816619585683) (lf 16980386013) (lf 3211591)) (node (lf 102815008792731) (lf 1135009372759752860) (lf 1044962122311188646) (lf 3391869)) (node (lf 1384611) (lf 14832738507) (lf 132506789224625) (lf 100066161770526))) (node (node (node (lf 87420906365067) (lf 138552827412566) (lf 87420906365067) (lf 87420906365067)) (lf 1417357) (lf 118211661586583) (lf 3408159)) (node (lf 47830433718279) (lf 30239992635415) (lf 6510338079) (lf 3375457)) (node (lf 10477894764999764770828) (lf 1630279) (lf 1049465172316979368) (lf 10939924496)) (node (lf 56628003266567) (lf 62128917192781) (lf 8121131061) (lf 12482723875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22de1b2836b0a95 0x22e60e581d10a99 0xfda45dc3ab06f9 0xa3245ec3fb0746) (w 0x1dac38748bf80ee 0x230e3b5867c9183 0x222a462c7510d3d 0x1eba463c8850ac6)) (q (w 0x127c3d948c9893e 0x2212465c8b11112 0x1d3a464c8a71192 0x1d4439948cd8ea2) (w 0x12ac1be48cf8e9e 0x234e3b5869a91a3 0x23563a787510e05 0x1bfa46bc5630c39))) (q (q (w 0x1da431c48d99186 0x1dac3a548db8cca 0x19743a7862091bb 0x23863b5876891bf) (w 0x1464471c6390dfe 0x152c460874a91cb 0x1b02473c56311ae 0x23ae37f88e98ed6)) (q (w 0x23b645284090f19 0x23be3f884090ef5 0x1544478c65f0e29 0x2386470874a91e7) (w 0x237435648f58c72 0x23de1e284c091bb 0x23e6013805f0021 0xfe41eec3dd1175)))) (q (q (q (w 0x23f63b5872e91f7 0x18e42eb87698ed2 0x103c20a837c91ff 0x240646a8620881f) (w 0x240e1f683af0065 0x1ca2482c6630d09 0xdbc2d786d50e92 0x19b6383866c8b5f)) (q (w 0x1cba483c1fd0515 0x1dcc31c48d391a6 0x18e433187749213 0xdfc1fd46858d0a) (w 0x24361bf83f89217 0x243e3ee82590fc1 0xfea488c1130361 0x92414648fb91f6))) (q (q (w 0x245620c83f89227 0x174a48bc8fd0e1d 0x16742b18623119e 0x3e40d249198c76) (w 0x16cc2f0491b837a 0x247e20b85e0923b 0x1484291844907b9 0x248e26384c51243)) (q (w 0x16cc2c9492589be 0x24a61a48862924f 0x1492495c32b03e1 0xd64494492d895e) (w 0x1d7c3b087009253 0x24c620b8524925f 0x6c2499c1170359 0x45c41f4935822e))))) (q (q (q (q (w 0x6ba49bc1ad022a 0x201400849398132 0x24f6332875c9277 0x1c1249fc3590fe9) (w 0xb0c1b149418e0e 0x251621085249287 0x145a4a3c65d0d61 0x59400848d991b2)) (q (w 0x1d84361494982c6 0x25224a6c67f1297 0x424a7c1671002 0x202400849519042) (w 0x2556400801092a7 0xd8c4abc27906bd 0xdbc32c86da92b3 0x10441be495b8d1e))) (q (q (w 0x149427884ed12bb 0xe341f9495f8a42 0x257626e895c92c3 0x18e24b1c4390021) (w 0x102c291476f8ede 0x12bc256837d09e2 0x13b41be496592be 0xcb4495496789e2)) (q (w 0x139c1df84c69257 0x129625288d092d3 0x254a468c65f0d41 0x23c008496b811e) (w 0x25ac27e880512db 0x6b4087811712d7 0x264415496f835e 0x258e4b184c892e3)))) (q (q (q (w 0x20a24b9c30f0609 0x25d64b884fd0132 0x21fa4bbc40b06f9 0x424bcc7f50a02) (w 0x25ee1be880f901e 0x1ab24bec16f0021 0x2374182497f8ed6 0x260644588410c42)) (q (w 0xc144c1c6610d69 0x150c31a49858d06 0x13041ee89878a82 0x1bda4c4c4df0a46) (w 0x262e34086f78ea2 0x1dac379498d88e2 0x1a024c7c74b0de7 0x1ff40084991928e))) (q (q (w 0x265639b87709327 0xa3c350c6390d42 0xc9c08a813c932f 0x1a9633186a49333) (w 0x139c1be499b851e 0x267e16b8306933b 0x210441f848f1099 0x268e37986fe9343)) (q (w 0x1a0a4d2c7610ebd 0x1d6c34446618cc2 0x6ca341c1dd0d76 0xad40f849a78132) (w 0x136c1be49a9868a 0x20144d488289357 0x26a613c885310ea 0x5b44d6c08f035d)))))) (q (q (q (q (q (w 0x26c615881f0935f 0x26ce45088211072 0x20e24dac9871245 0x7c24d9c9b3056a) (w 0xdba4dbc875100a 0x20840f849b98da2 0x196434749bb9142 0x1cfc2fa465983ba)) (q (w 0x1bd637a868f8cb6 0x13124dec3c7098d 0x2340d749bf81a6 0x270e08781ac9383) (w 0x13f43f349c582d2 0xad44d849c78a02 0x215427e88529363 0x272e4a586ae9393))) (q (q (w 0x273e18389cd866e 0xf1c00849d185ae 0x2406480851a93a7 0x6b24eac2d7066d) (w 0x276608e89d782d6 0x67a4edc4df0989 0xe1c1fc49dd9322 0x18fc31d888a93bf)) (q (w 0x1f9c32187f293c3 0x1904322888a93c7 0x2104321884c93cb 0x22341ab81f093cf) (w 0x1ac24f4c8091106 0x62c07648c5918a 0x20a20c5c2f508ae 0x26a4f5c7dd0a02)))) (q (q (q (w 0x27b61fc83f300be 0x27be3f5850110e9 0x1f74414898d0349 0x62e063818a93e3) (w 0x27ce0a381450a42 0xbd4064818501d9 0x26644f981ad08aa 0x13024f9c327022a)) (q (w 0x158c2a749f5878e 0x1fcc280887c93ef 0x245e48b85d693f3 0x3b24fdc7f90021) (w 0x61e0648457030e 0x271c43884ff0fc9 0x221427f87ec93fb 0x280629487ee93ff))) (q (q (w 0x280427f8529110d 0x1fd426a851a9407 0x3b2502c7e70f72 0x13fc44142f185e2) (w 0x13fc3ed4a078fd6 0x190c4534a099012 0x74c10c4a0b910a 0x178c1d6857e8433)) (q (w 0x53c3e74a0d8bca 0x1dca507c85b0fda 0x1a140d247738e0e 0x222432188b09423) (w 0xec42f349e593ca 0x197c39a4a138756 0x285624788368e6b 0x15dc1db4a179052))))) (q (q (q (q (w 0xa042cb4a198826 0xf942e44a1b84e6 0xddc2134a1d8a82 0xbc4a94a1f86e6) (w 0x33c292816f07f2 0x1882510c1b1035e 0x19743a78a238bf6 0x167431b85d50e66)) (q (w 0x4042fd89808e67 0xa7c0f983091082 0x18dc24a87330546 0x13f404c888b061e) (w 0x1dac38f4733938e 0x25f2513c74b144b 0x6c40d78113021e 0x222c24a87a91453))) (q (q (w 0x271c27e80991012 0x28b61c883f89457 0x86a517c8091451 0xa7c11583090062) (w 0xc3c44289190546 0x12dc51043099012 0xff41fc83090712 0x28ac51787a90e66)) (q (w 0x13f404c888b08b6 0xacc1314309938e 0x4a4016829f0542 0xc2c067816f02e2) (w 0x22240d881af1452 0x116c4e380990612 0x13f4443888d1012 0x12de12483388613)))) (q (q (q (w 0x1cce0a4817110aa 0x24660f281eb065d 0x1254332874b1445 0x28a439987a90d82) (w 0x271c1878637035e 0x221c44688091116 0xc2627e83091056 0x1d3432d875f0c59)) (q (w 0x125426585fb0c42 0x43c06987a9098a 0x13f4445830f0c6e 0x5ac0d689c702d6) (w 0x2234184809512d6 0xc2622d89c709fa 0x1b14510c7510e81 0xb5c19b85f31447))) (q (q (w 0xf9413b85c69457 0x20ac2f385e30536 0x231c0f981fd1112 0x1abc30f83010ac2) (w 0x1cfc332865b0e96 0x220c31b85f30e7a 0x17ec44388850a52 0x20aa517c88b111a)) (q (w 0x28c60fe88890576 0x1abc30f8301118e 0x1cfc332865b0e96 0x18dc2f98a2f0e7a) (w 0x17ec44388850a52 0x1c7a519c88b111a 0x28d62e988fd91fa 0x178c4444a378b0e))))))) (q (q (q (q (q (q (w 0x171a51cc59b0b3a 0x13042f385e307c6 0xee421488c71112 0x1d342c285f10c3e) (w 0x199432d871f0e7a 0x28e4315875d0ebe 0xd84179832f0472 0x14a444186371232)) (q (w 0x22342fd8887110a 0x184c187860f1116 0x24aa51dc30910e2 0xb5c42a8a3b068e) (w 0x220c404830f1466 0x21c430988410c1e 0x289c30f4a338612 0x18dc2ce88c70b0e))) (q (q (w 0x1dac39e4a3b9116 0x28fe2cd85e2947b 0x179c2f183e50b8d 0x161a520c1e90472) (w 0x16742b185d111fa 0x1fbc4ff8a010fe2 0x11f41fd48fd8c6e 0x17ec3164a438992)) (q (w 0x291e32d875f148b 0x42524c38f0065 0x12942424a4b812a 0x44426483bf07e2) (w 0x158c2e84a4d8872 0x1fc43978a4f8b3a 0xdf439e84130cca 0xff421484330be2)))) (q (q (q (w 0xe3c08d83f9090a 0x294625285fb0c6e 0xb5c3f081670685 0x162c2f9823f0596) (w 0x1d2c332871f0e7a 0x29443cc849f0c42 0xe3c1fd83b9077e 0x17ec30987df0c6e)) (q (w 0x28943ae4a5389fe 0x1674314858514ab 0xe1c1fc84130fe2 0x131426584e506fa) (w 0xf1c1df80110872 0x294c4a48a430772 0x27fc5048a070c6e 0x13fc4fe85fb0c1e))) (q (q (w 0xb5c1a187e09487 0x162c2f9823f0596 0x1d2c332871f0e7a 0x29343cc849f0c42) (w 0x18dc1dc83c70022 0x294e27f86130fbe 0xdf42098a4f0fe1 0x293e31b83e307fa)) (q (w 0x1cbc527847d13d9 0x1cf404080910cca 0x10e421985f10022 0x294c26484c70852) (w 0x295e27f85fb1292 0x293c2f88a3d0e5d 0x131c1f984290866 0x1fc251ec5fb0992))))) (q (q (q (q (w 0xa8c156859b0bca 0x1a6c38f828f0b0a 0xedc219837c949f 0x187c2438561090a) (w 0x293c332874b0c42 0x18dc1dc83bf07da 0x1d843574a4f80de 0x17cc1808a598e7e)) (q (w 0x59c3f08a5b85ae 0x1dec0fe8a4f147a 0x21400f80270fba 0x290c52b838f012e) (w 0x184c3ef8a09140e 0x27f42fd860f13fe 0x1d743164a4389fe 0x1cf452ec66514af))) (q (q (w 0x13ea530c63714bf 0x1214260845107c6 0xfcc53085f10852 0x16c04d838f004e) (w 0x11f42644a6193fa 0x24f439e4a3d947a 0x297e52f85f294c7 0x2982532c63705ae)) (q (w 0x16c0088097010a 0x29943f081731412 0x1fd44fe86130fbe 0x299e1c783fa94c3) (w 0x5cc53081750022 0x27fc5048a07147a 0x17ec53287e10c1e 0x1fd44fe86130fbe)))) (q (q (q (w 0x29a646a851a94c3 0xff424f81c31201 0xe3c52883f90f32 0x135427f85fb0c6e) (w 0x23f452081f09203 0xd0c11f82f306c2 0xff408880d11232 0x13ec22883f9090a)) (q (w 0x440b98439098a 0xf1c50383bf1202 0x29943f08a0914c2 0x1fbc52187b909aa) (w 0x28043f985fb061e 0x184c3ef860f13fe 0x28cc27f87f513fa 0x166c2f087f091fb))) (q (q (w 0x18a42b085631483 0x19943a5875d0c3e 0x36c16585f30e7a 0x115c47e848307d6) (w 0x10e40b984c509f6 0x281c31b89010022 0x17ec53287e11412 0xefc1e386130fbe)) (q (w 0x290c3dc84d514c2 0x183c4ff8a010fea 0xc3c3f987ef13fa 0x294a47eca3309fe) (w 0x293a528c00702e6 0x7c3ee877b03fa 0x4447c8097010a 0xf1c47e83f114a2)))))) (q (q (q (q (q (w 0x135453287e114c2 0x28042fd8a430f72 0x184c30787df13fe 0x281c50487f50fde) (w 0x13fc18787f313fa 0x135453248f99466 0x58440087bd11fb 0x17ec294896f02e2)) (q (w 0x1ff44088815065e 0x28cc00881df03c6 0x184c47c8095011e 0x11442424a4f8c1e) (w 0xefc1f884fb14d7 0x5ac21c84c9098a 0x13ee47c8a4f023e 0x47c27d815b0359))) (q (q (w 0xeda27dc8f9149e 0xbcc19782370472 0xfb4272837d0966 0x132426283bf07e2) (w 0x5ac0d6830b01a6 0x29b6179835e949f 0x29b2537c74b0c45 0x34448c82610686)) (q (w 0x293c40280990616 0x25449d816b12de 0x23e41848875011e 0xcd4474874a949f) (w 0x5ac52781ac94e3 0x23c04a84fb1276 0x6ba27dc8f90612 0x47c0084a4f82e2)))) (q (q (q (w 0x6cc1e38a738246 0xff41fc4a758992 0x29e62a085c694ef 0x29ee2f385e3081a) (w 0xff419c88eb0a35 0x20a426a81c30492 0x21e43e389c907f2 0x48c017802d0542)) (q (w 0x58448c801104c6 0x33c0a4817102de 0x18dc0d881af0616 0x127c47c830909f6) (w 0x184c19748eb9466 0x28ce0ef81e3100a 0x6bc067812312f9 0x26943a6497d8362))) (q (q (w 0x23ac4be87a694fb 0x23e418484fb1466 0x6c408b880491d7 0x23e418488eb1452) (w 0x20844be44fb89f6 0x275e08f89d691d7 0x28ce047809512a2 0xc2427d887f11d6)) (q (w 0x275c00844fb91f2 0x29fe047809511d7 0x29d60d9848114e9 0x207443e8a7f12f9) (w 0xc2618488f909f6 0x7cc0fe829f1055 0x23e606882e289f7 0x924165834310a5))))) (q (q (q (q (w 0x1ab41488301047e 0x23141804a818d36 0x231616b82490522 0xd0c541c27304c1) (w 0x2a1e0b8808f150b 0x2a0a544c809138e 0x191a545c34300ba 0xc3438a8d8eb2)) (q (w 0x90c1258a8f83ba 0x8f42b0861e9523 0x222433282c30e96 0x2a441488a3b0d36) (w 0xd1c1a281f1043a 0x254c009801f0052 0x17ec545805b02e6 0xb6416788551116))) (q (q (w 0x220c4468529118a 0x18dc43388811012 0xa0c2a2806f0612 0x188211ec2cb039e) (w 0x16842ba4a938bfa 0x18b254ac53703ba 0x159c2d884cd0c02 0x12645498a9503b6)) (q (w 0x161c2c583bb06de 0x19c4001810d0496 0x1b4438b87270c96 0x192432686530d0e) (w 0xe0c36e86df0dc2 0x14dc1b2839b0036 0x1c4c182854d0aa2 0x1d2c3ae87210d62)))) (q (q (q (w 0x1a7c332865b0cba 0x13f431b869b0d3a 0x1e12086c52909fe 0x420edc7e10112) (w 0x28243bd8173010a 0x76c1a1805b02e2 0x4c54843bb89fe 0x5c414187e30136)) (q (w 0xb2c0e7834300b6 0x29fc4e44499847e 0x193627f87e11002 0x12644068a870fd1) (w 0xeec04e82a90c9a 0x434148828f047e 0x1bc46282d9059e 0x13fc16581cf0506))) (q (q (w 0x2a1c42e410d847a 0x205427f82d70fde 0xb2c141810d110e 0x8f624f8620821b) (w 0xa3c1518545145d 0xc04358865d0d3e 0x22d2154c06f021a 0x1a1c0ee85ff0c06)) (q (w 0x89421886eb0c92 0x15341b4853b0886 0x2e429485f70be6 0xd0c0eb82ef05c6) (w 0x196c39f82f902e2 0x1acc32f87150d5e 0xa3c134823f039a 0x1a7c14882a909fa)))))))) (q (q (q (q (q (q (q (w 0x43418086b10cba 0x29fc43c43bb80de 0x193224cc4fd102a 0xa4424c82490776) (w 0xc04358865d0d3e 0xeee154806f021a 0x17cc24cc5fb0fe5 0x13fc1dd87f51402)) (q (w 0x1abc32d873f0552 0x1932086c10d0602 0x13545328a6114a2 0x290c2fd80110f72) (w 0x1f743f980970122 0x281c27f87f50fde 0x1ab2154c9fd1412 0x132c07c830514ba))) (q (q (w 0x5cc52684c50f52 0x10e444585fb0c6e 0x180e3b0873e8777 0x254c1dd8a5b10a9) (w 0x222c2fd80970122 0xaa4446882b0fce 0x4344fe8a071406 0x193608f81ac8777)) (q (w 0x26404a87f911d5 0x19c64ba8653811e 0xc0a086c10d0776 0x22221ddc5f314b2) (w 0x9cc51d85c70bca 0x21541a1823f0526 0x3e41dd82cb05ae 0x13243d483bf07da)))) (q (q (q (w 0x221c5038545149a 0x10e4446888b0bf6 0x1f9c048809712a6 0x27f450182a91056) (w 0x1b8608681fd0ce2 0x20360b98a2b10a9 0x2444a986e10292 0x20ac44585fb012e)) (q (w 0x19c450182a9111a 0xc0a086c10d03fa 0x1d2c357862108c6 0x1cf439f86650cb6) (w 0x237431042a98c6e 0x17d4234845d0606 0x2152154c6370552 0xaa416582d71512))) (q (q (w 0x21c444585fb0132 0x2234442860f13fa 0x2645434463821a 0x27f4402885308d3) (w 0x11a442d467189fa 0x19c4307881113fe 0x27fa234c2cb05ae 0x1b86307881114fe)) (q (w 0xc0c46ec0ef0359 0x18843a586650d5a 0x25449d816b0c6e 0x1e9a475c4fd011e) (w 0x28be24f8a2b92de 0x25449d816b11d6 0x21f44fe84fd011e 0x118c23484fd0dc2))))) (q (q (q (q (w 0x17ec43e4469821a 0x17ec45446e190fe 0x11a4370860f114e 0x436086846309fa) (w 0x184c3fe8a7f0fbd 0x11a627f810d08c7 0x18dc3a58a2f0c41 0xa42475c9fd09fa)) (q (w 0x19c40f98a2f8492 0x1cf42f982cb061a 0x14a447586650d36 0x21dc0b5811d0bf6) (w 0x254308893b10fa 0x21fc4ba883f011e 0x13f423489fd10f2 0x11a6086806f0612))) (q (q (w 0x119c18681f30aa1 0x1cf42f985f10596 0x25bc3d4470f8e1e 0x19943a58621092a) (w 0x254c0b5811d0e1e 0x17ec294808f012a 0x222c44289fd10e2 0x221c42086110c26)) (q (w 0x18dc0868469111a 0xb7c543410d8612 0x23ae08e81ac88d3 0x2544a9816b0c2a) (w 0x28ee2a289fd011e 0x25bc528c3170f51 0x17cc52c830694b7 0x1cfc3b0871094b3)))) (q (q (q (w 0x29862fd888a94bb 0x210452dca5b1115 0x5ac51d88850c22 0x27f4047809512a6) (w 0x196c36187329477 0x6b4151828f0d3a 0x25c408b81fd06c6 0x2214309884100de)) (q (w 0x67a4b8c8870c1e 0xa440db86a30cc2 0x4c0428a910f12 0x5cc0b380110f92) (w 0xb5c16c82fb10aa 0x2204433880700de 0x4e02d81491012 0x196c548869d0521))) (q (q (w 0x296439f8103020e 0x201c03780130be6 0x254a009c88110ce 0x4a17dc149101a) (w 0xbec04b882b03fa 0x18aa009c52900b6 0x153415185611472 0x1d7434e8711051e)) (q (w 0x1cf439f86650cb6 0x2a2c42a42fb8c6e 0xbec2f982cb05ae 0x2024037882b03fa) (w 0x254a17dc8870a52 0x293417d80970122 0x1ea44b887e70026 0x17ec18a8313062e)))))) (q (q (q (q (q (w 0x183c420888b110a 0x22344438a3b0c26 0x4e08683091106 0x28243cc8a4d0021) (w 0xbee04c8091140e 0x5cc26a8a650fc1 0xbec4a480110f72 0x26404b80911412)) (q (w 0x2a409e42fb89fe 0x4408880c906c6 0x16c50487990136 0x7840f1835e8d47) (w 0x5c40b581610022 0x4f2351c05b0d46 0x1154076480d830a 0x4f40a2834512e3))) (q (q (w 0x2543cc880d02ee 0x1a8c003801f004e 0x185417d84ff0612 0x43418b82f90a8a) (w 0x11a17dc05b0026 0x25bc3ce46a38766 0x29344e9480d94fe 0x281c5048799147a)) (q (w 0x12940a2480d901a 0x281c3cc8a3d077e 0xbe42a2861509fe 0x7c01381ad0a52) (w 0x13fc18482fb101a 0x14a408683170026 0xbee17c85450c2a 0x185417d8a330fe9)))) (q (q (q (w 0xbe400984ff0a8a 0x208453f887e85f7 0x183c4088a7e901b 0x25bc0b5893a9043) (w 0x20843d38095011e 0x27f430789fe9043 0x43418b82fb1042 0x21f2086c01309fa)) (q (w 0x19c217dc8a70c1e 0x3bc0688a5905ae 0x13f404780951276 0x5ac410c1ad13fa) (w 0x25404781fd1276 0xbec29489fd12ea 0x274e00984fd021a 0x1fcc519c81d14fd))) (q (q (w 0x43400984ff13a6 0x21e453f87ee821b 0x17ec40649d3902a 0x1fd2519ca33101b) (w 0x28cc43e44998932 0x1612406c499101a 0x20340864a338772 0x4c27e84ff13a6)) (q (w 0x7cc165830c821b 0x23c4ec893a901b 0x27f441f89d3812a 0x13f427f810d08c6) (w 0x191c00140138026 0xe8c1c9410d8c92 0xfec1fb861108c7 0x1400583c70252))))) (q (q (q (q (w 0x48408e80108c8f 0x127c46f87628c93 0x1b8417d862d062e 0x6ba46fc87f0c6e) (w 0x252c3884a3b82c2 0xa841588262947b 0x1622532c29f149b 0x132433283b90e3e)) (q (w 0x2a1e31780d30eba 0x2a2600981af13f9 0x20a44e8c1fd13a1 0xd8c13c82630542) (w 0x52440280ef005a 0x5bc0b5893b02e2 0x2a5e4d28730952b 0x135446f8a950361))) (q (q (w 0x21fc4028a290f4e 0x179a46fca3b0f8e 0x21ec2b088290576 0x235c30e824907fa) (w 0x1c043a683390a36 0x1d7c332865b0d82 0x17ec24f862d0eba 0x20fc308887d10ee)) (q (w 0x5240b889c911be 0x1f1c26a81c31512 0x201443f8a290f4e 0xc2431b887110f2) (w 0x1d3600989fd1476 0x184323c6470365 0x254c51c8a8691bf 0x6cc0f8802d045e)))) (q (q (q (w 0x237c1318171068a 0xa7c14e823f04e6 0x220c40489fd0c6e 0x157446348df910e) (w 0xee42c4823f0542 0x174c1fe83f707f2 0x196c38f87310baa 0x18bc3ae875f0cca)) (q (w 0xa8c15d88890b3a 0x1cc6443863711be 0x6ca46fc02f07f1 0x191a4dfc16b137e) (w 0x29341b1464782de 0x6bc0b881b1005a 0x1cc426589bf12a6 0x13f44048a290c8e))) (q (q (w 0x13f4446830913fa 0xaa2398c0130e9a 0xaa616b85fb062e 0xd8a51cc4fd1116) (w 0x272c1834a4d8612 0x20342f94a87866a 0x197434e87410516 0x1b0c36282490cb6)) (q (w 0x14a40b8873310aa 0x222c44281b30bf6 0x1cce4fe86110242 0x21045278a3910a9) (w 0x254c52682a30e66 0x1ea4443888d137e 0x28a432387311056 0x13f4404801313fa))))))) (q (q (q (q (q (q (w 0x254a399c3090e9a 0x24f4387480d82d6 0x22142fd85290c5a 0x18dc30886491116) (w 0x6ca387c4fd1012 0x5c41a1834511f2 0x1c3c4208a3910aa 0x1cc454187330996)) (q (w 0x221c51487a90c8e 0x1d3427e8809111a 0xc264fe80130612 0x118e1fd846307ed) (w 0x1a72387c5290b15 0x1cce36187318ec2 0x19223a6c2a11055 0xc0a47cc1150c8e))) (q (q (w 0x754150493d85ae 0x28e65328a2983a6 0x23f210bc1d3042d 0x1ef440085290bf6) (w 0x207440a87fd1022 0x23f64a889530022 0x29360f281e706bd 0x7540eb834311f9)) (q (w 0x29d4091811f001a 0x183c30980130366 0x244be4a658612 0x5bc0b8816b11fa) (w 0x184c0098a3b14ca 0x20da47ec3090c1e 0x1312532c8610492 0x1942644a8382e2)))) (q (q (q (w 0x18b452a858a9513 0x295631b8343047e 0xee452a82cb14bd 0x18dc26284c90996) (w 0x16142ce888894ab 0x19741be87230826 0xfe43a083b9077e 0x11f421985f107f6)) (q (w 0x297e44585fb0852 0x121c2528a510c41 0xa8403b882a94a3 0x2a56077802d033e) (w 0x260403b81f30e99 0x1ea407c8317033e 0x2a542428487094a 0x222c30988410c6e))) (q (q (w 0x7f4182474d871e 0x1ea415083171056 0x1214077811b005a 0x19743a586b114a2) (w 0x1d3433e86810cca 0x222420d8789036e 0x162c2c2823f0b3a 0x17ec30988410c6e)) (q (w 0xfec1dc83f91116 0x28c427d467d871e 0xc5c30f8305118e 0x1214077811b0f52) (w 0x196c3a586af14a2 0x19f438f87210cca 0x254c1c783fb077e 0x5cc0b381750f92))))) (q (q (q (q (w 0x183c31b8a550292 0x222c2fd86131082 0x52419b44fb94be 0x184c420885505ae) (w 0x1ac6265862c8cfb 0xfea3a6c637098a 0x19f43a648c7877e 0x199432e875d0d8a)) (q (w 0xb5c2f9873d0e82 0x17ec52f84fb10aa 0x221c420888b0fce 0x281c3098013111a) (w 0x183c47e89ff1406 0x1c0c28d44fb8612 0x1ee432e84d50386 0xc5c3108a430e9e))) (q (q (w 0xefc1fe84a50f32 0x121c23c83fb07f2 0x184c3ef8a070c6e 0x19f627f87f30bf6) (w 0x1ee43a6c4d50c59 0xb5c3f08a5502ce 0x1f723a7c4ff0c6e 0x26060f981fd0542)) (q (w 0x1544077837f0909 0x26043578711060e 0x1d3c2f9873f0cb6 0x1fcc2fd86130fbe) (w 0x1ac4260474f89fe 0x1d3c11f858b0772 0x27fc31b87230ec6 0x13fc3f985fb0c1e)))) (q (q (q (w 0xc5c3cc46b18cfa 0x12141df811b1202 0x443dc838f07f6 0x29540b9816702ea) (w 0x1d042f982d70fc2 0x282450386b10cba 0x184c3ef860f13fe 0x19f427f87f30bf6)) (q (w 0x16142ce87f08cfb 0x19741be87230826 0xfe43a083b9077e 0x11f421985f107f6) (w 0x1fcc2fd867d0852 0x13ec27f87f50fde 0x23f450389ff1406 0x4e00983090c1e))) (q (q (w 0x59c4a4809704bd 0x141c28284c7140a 0x1d7431484cb0a12 0x1fcc2fd86370dfe) (w 0x164c13b859b0fea 0x14bc1e2859900ba 0x183c5038a0909fe 0xdf2184c01313fa)) (q (w 0xfcc2e484fb8826 0x131c23e843307d2 0x33c00845058992 0xb5c19d4507804e) (w 0x19f60fe82908a13 0x1a6c3608509121e 0x1f7c03783090cca 0x52411f89ff0c26)))))) (q (q (q (q (q (w 0x164c2cc82770a0a 0xf143078a090a5e 0x27f450384ff0026 0x198e33186ca8613) (w 0x1f84358c7670a12 0x4426581730c52 0xfec23e838f0982 0x14140a4830900c2)) (q (w 0x17ec2cd8277047e 0x1f7c3f985930b32 0x184c30783c50a5e 0x27f45038a090fea) (w 0xc2627f80130c6e 0x13542c9859b0c5d 0x21d443f87c70a5e 0x18dc1fd838f0722))) (q (q (w 0x5ac0b0801109fa 0x1d32365c3090026 0xf14365474d8c6e 0x1d740ea801300c2) (w 0x164a365c6c10cca 0x29d41e288750a5e 0x17ec2cd82fb0a8a 0x18dc26a874d0c5e)) (q (w 0x29d43e3474d89fa 0x1d3453a887e8e9f 0x13f40098a3b0e9e 0x1d740ea86cb0612) (w 0x1322365c6c10cca 0x2544b1474d878a 0x1740ea8013078a 0x23f618486cb0e9f)))) (q (q (q (w 0x75447e816b1495 0x23f618486cb00ba 0x9dc2f985270b25 0xa0c1e2825f0dc2) (w 0xc2427e801312ea 0x1d0416b833103aa 0x1b2c02e86c50cba 0x8f618b823c8d97)) (q (w 0xc22365c8fd0d95 0x2a24008474f8e9e 0x48c08f88fd8902 0x754184874f0366) (w 0x2406069843a8e9f 0x1324263844b035a 0x5243a783c512c7 0xc2400986cb0a12))) (q (q (w 0x34c0d646cb847e 0xf140b889628e9f 0xc2427e801310a6 0xc24365864d12c7) (w 0x28160d683089303 0x2604502812311f9 0xc240ea86cb12c6 0xf1404a8a6691fb)) (q (w 0x23f4030816b0022 0x1b2c4b183090026 0x29a411e46cb83aa 0x3bc0d948fd893e) (w 0x4404c8a669303 0x5c4030816b04be 0xf142c982770a0a 0x184c30788450a5e))))) (q (q (q (q (w 0xaec50e4a0583aa 0x83c1fb8a31853e 0x5ac12f893b0132 0x9dc4b1833100c2) (w 0x20fc308852f0b26 0x28141e2887503aa 0x4c36584fd0612 0x4744d3825e9487)) (q (w 0x131c225843b0016 0x164c13b8a430992 0xf1419886110a5e 0x281443a8963107e) (w 0xc2427e80130d96 0x7f42a846cb83aa 0x1d742658628940b 0x1cf40b58665098e))) (q (q (w 0xb5c04a85f312d6 0x156c370883f07f6 0x149c297859b0c22 0x258c1e285990b2e) (w 0x18dc43a880510fe 0xc2436584fd0026 0x76429e852e8613 0x258e474875c8dc3)) (q (w 0x1b84521c3c50b31 0x1b2c00983090c1e 0x1b2e04a81b08613 0x2152528c4d50c51) (w 0x295616582d70686 0x297e03080630b31 0x17d4265842911ed 0x19743ae87410c5a)))) (q (q (q (w 0xcdc36086c50cca 0x2234009863705ae 0x166c31546c18612 0x9dc518825e94d3) (w 0xfdc2cc85930062 0x1b841e2809507f6 0xc2440480130c22 0x210453086c09463)) (q (w 0x5bc42a89531462 0xc24446817102d6 0x1ac431446c18292 0x13040b984cb10aa) (w 0x18dc1c7847d12a6 0x21044468a610292 0x166411f8a5f0c26 0x1b841e285930b36))) (q (q (w 0x1b044fe860f0612 0x29ac26046b18026 0x2874209837d0866 0xfec1f9850707ca) (w 0x16642c982770d62 0x183c3708a5f078a 0x202400986c113fa 0x1412283c3091106)) (q (w 0xf142cc859304ee 0x2102282c60f0dc2 0x1412358c61314aa 0xc2400988830a0e) (w 0x17402f85988d83 0x1d3e3a784c8943b 0x27f404a83c512d6 0x1b0628380130d82))))))))) (q (q (q (q (q (q (q (q (w 0x27f2480c4811201 0xc2444180130a0a 0x112c48043098a0e 0x6cc2648901898e) (w 0xf1428386c10612 0xab42eb40138026 0xd2c42a43098812 0x16cc2ca450785ae)) (q (w 0x28c62fc86348d83 0x175a52ac6c30a11 0x272c1804a618812 0x29d62d9863494d7) (w 0x1ea2544c3170f4d 0x213254ac79909fe 0x222c27e887d0c26 0x210427f87de9533))) (q (q (w 0x97c04980109537 0x29cc0d6817102d6 0x7542dd897d00ba 0x183c37085990b26) (w 0x2a7e16b85f6953b 0x2a86030805d035d 0x14ba551c6110a5d 0x138c4ce4aa583b2)) (q (w 0x1322553c4c1133b 0xdf2554c1730872 0xe1c2dc84c109c6 0x2a941fd859308fa) (w 0x4c4fe8a070c1e 0x13f44a94aab878a 0x2ab6241802f1276 0x6c40b7816b07f6)))) (q (q (q (w 0x2aae1e28aab035e 0x25ac3a7c16b0e9d 0xf140098095153a 0x18cc263496b9556) (w 0x183c5038aa50b26 0x4c1e2896b13fa 0x25c1a0825e953b 0x2aac2cc805d1412)) (q (w 0x281c55285930b76 0xf144b589fd0c1e 0x422ddca9d0026 0xeac2424aaf9412) (w 0x2ac61be838707e6 0x10e406784c109c6 0x16e454e85bb155e 0x2a942cc859300ba))) (q (q (w 0x25ac4fe8a070c1e 0x16ee00983c51556 0x98c4b5c34b0025 0x28242dd8a9d84e6) (w 0x13ac4a484c4954b 0x3e44ee83029293 0x44424249dd862e 0x53c4ee4aab894a)) (q (w 0x1f2435881b513bb 0x210444587e710aa 0x15841db46b18c26 0x1d2c09d8623006a) (w 0xc0c35686650ce6 0xc5c24f81c505ae 0x1fcc3dc877b0fc2 0xdf435884ff0fbe))))) (q (q (q (q (w 0x3bc06784c509c6 0x184c0098637090a 0x281c21c8aab152a 0x1024520403593fa) (w 0x1bfc390851b0b0a 0x1ab435786650cb6 0x1fc209dc4ff0c6e 0x1bfc28d84090576)) (q (w 0x1a1a1dbc4ff0c6e 0x10c40ee86eb0eb2 0x1cf42c585f7048a 0xa6c1db86650e3e) (w 0x4ec18081f303f2 0x17fc2fe837d0762 0x131452984cb09c6 0x1f643f484870772))) (q (q (w 0x1ee40e287f30fc6 0x184c3ef82d71292 0xd4c4d8413b89fe 0x273418081f30536) (w 0xc5c16b813b0292 0x1f7c3f9877b0fc2 0x281c4e384ff0fde 0x183c4ff8a030c26)) (q (w 0x4c50489fd0b76 0x4ee04583ed077e 0x1f240da82d713b9 0x210444587e710aa) (w 0x252454a813b076f 0x184c03780131412 0x7f4462413b93fa 0x22c09d80348ce7)))) (q (q (q (w 0x1f8418b86730fba 0x13fc3f787df0fe6 0x25ac5558a95076e 0x16ec1df83ed07e2) (w 0x183c4ff8613140e 0x252455280b900de 0x282455789fd0872 0x139c55840358026)) (q (w 0x132426080cf09c6 0x4c5578439006a 0x22ea01aca0713fa 0x13041f984e309ce) (w 0x1ab618b86728277 0x1f7c3f987e10fba 0xedc358c4ff0fde 0x2a1417782e2876f))) (q (q (w 0x4c25e84eb076e 0x27fc3098a090b76 0x5da1dbc9fd0c1e 0xedc262896b06b2) (w 0x4ec1df84a5152a 0x1bc503801308ea 0x25c4fe838f000e 0x1ab4415413b806a)) (q (w 0x221c420888b10aa 0x1cc439f43b78d62 0xb5c12485f70cfa 0x1f7c3f087dd0d5b) (w 0x1ab441546b18fde 0x13fc443884110aa 0x28c2356ca030d62 0x1ab2358c5f10b36)))))) (q (q (q (q (q (w 0x4ec24284290696 0xd41c78097004e 0x27fc30985bb0026 0xd603789fd0c1e) (w 0x1ab4545834f05c5 0x24402f84c90852 0x1bc01a800b00b6 0x184c50485bb0026)) (q (w 0xd64fe860f13fe 0xdf431a84130b89 0x13fc3ee413b8c1a 0x1dc3c446ad9056) (w 0x25260b984c48e3f 0xe3c1be8aaf09c6 0xfdc1fc83bf070e 0xd450389fd0026))) (q (q (w 0x121408d8aae9363 0xefc1f584a51556 0x27d24e3ca0713fa 0xfec23e8387133a) (w 0xe1c4ce49dd878e 0x1fba520c3fb0982 0x2a1a529c88709fe 0x2a1e3f082d70492)) (q (w 0x3bc54384ff0e3d 0x105454a8485076e 0xe1c1fc89c707ba 0x294c4ee84e306fa) (w 0x184c54d81fd0b76 0x25ac30789ff0d5a 0x281c01a8a41077e 0x1c921dbc01313fa)))) (q (q (q (w 0x271e363871f8e6e 0x2a1e12485090b16 0x2a1c3f04a9590aa 0x13140a48a9509fe) (w 0x4c52083b9076e 0x183c4ff8a03140e 0x27f43098a9b006a 0x25ac35685bb14a6)) (q (w 0x7940f3813a876f 0x12ec1be8903042e 0xfec1fc8aaf077e 0x120423e84390866) (w 0x183c30985bb076e 0x27f4503803513ba 0xbdc31a43b78026 0x4ee1a9813a8d5b))) (q (q (w 0x183414e827d0c69 0xfe409d81eb04e6 0x11f421984bb0277 0xe1c09d4903877e) (w 0x9e414e413b86fa 0xd0415049ff84e6 0x33c557802d1472 0x16ec31a8453090a)) (q (w 0x27f4503803513ba 0x280e26283b70026 0x177414e834104c5 0x28241f58a030b8a) (w 0x4ec48184c513ba 0x16ec4fe8a07077e 0x4c01a83b713fe 0x280e114829c8277))))) (q (q (q (q (w 0xe3c51c82630436 0x27fc09d83f91362 0x277430786131412 0x281c01a83b71206) (w 0x4ee00985bb13fa 0xa84114802d0435 0xf742428a9d053a 0x138c1be838707f2)) (q (w 0x16ec1df89030276 0x277430786131412 0x4c4fe8a07006a 0x11f4520413b876e) (w 0x281c01a813b07f6 0x290201ac01313fa 0x11f40b7816b101e 0x4ee1c784830366))) (q (q (w 0x28e41dbc0610541 0xd409d80129207 0x26c617b860c8277 0x28f428449fd8c6a) (w 0x14a40fe82490aa2 0x204451487f91002 0x5c400888150ffa 0x183c30985bb071e)) (q (w 0x18c0b5814906fe 0xd424181b30276 0x209436389d48277 0x1774392829d0cbe) (w 0xa042e2858504c6 0xf7422986350b36 0x16ec0048123090a 0x261c01a81710292)))) (q (q (q (w 0x12fc1fc83bf0026 0x4ec1dc8063097a 0x4451489fa940f 0xd4031816b140e) (w 0x2a1c400897c940f 0xd40b88149140e 0xa74419497d8772 0xc0413185dd03fa)) (q (w 0xc5c4e682810b8a 0xf7422987b10c6a 0x29cc16b8485094a 0x20544568a0990ba) (w 0x5c40a485bb12fa 0xefc0098987006a 0x18c25e84bf07f2 0x2a1c503497d8276))) (q (q (w 0x16ec4be88a310b6 0x5c40a483b90c1e 0x9242c4497d806a 0xa7432f88310e4a) (w 0xcdc13185dd0d8e 0x18d42cd82810b8a 0xb5c24283dd08a6 0x14a4408885b14e6)) (q (w 0x5c40a4860f0b76 0xefc0098987006a 0x18c25e84bf07f2 0x25f64be813b0772) (w 0x20544568a091145 0x52430785bb12fa 0x4c4c3803502e2 0x12f425f83f9077e))))))) (q (q (q (q (q (q (w 0xce24bec13b00c6 0x12da503c589138e 0xa7432f88230d8e 0x161413185dd0e4a) (w 0x18d42cd82810b8a 0x14a424283dd08a6 0x1ff4423883b14e6 0xefc1fc897d1092)) (q (w 0x5c425e84bf130e 0x16ec009814900c6 0x4ec3078613006a 0x166c31a497d8772) (w 0xd44be81ae9413 0x28a63b0872092fb 0x25f41fd4a538d5e 0x14a42a8413b8276))) (q (q (w 0xcec361865b0e22 0x21dc41481fd0492 0xc41c882d71206 0x5bc0b8893b1392) (w 0xd44df84c70292 0xfec2dd887906fe 0x271c2c3497d8276 0x20a44e3c2490672)) (q (w 0x21dc2cd89030a52 0x272430886350062 0x5c441f844d1276 0x25f421d814902de) (w 0x267426089bf098e 0x16ec009887910ea 0xfec1fb83a3006a 0x14a44e3497d8276)))) (q (q (q (w 0x166c48188851056 0x272431a80310722 0x5bc0b8844d0022 0x26fc263843b0292) (w 0x220c443899d0982 0xe8c4be84fd1012 0x16ec00983fb07ee 0xd24bec13b006a)) (q (w 0xd44df8aad0362 0x6ca4e3c97d078e 0xb5c0a4884111f2 0x197c36383350672) (w 0x20ac12485890e4a 0x98c2e285dd053a 0x4c31a859b0502 0xf1c1df83b9006a))) (q (q (w 0x221c441880912fa 0x27244e383f90b76 0x113421d465f8276 0x18c631880128e4b) (w 0x8ec30a88f90065 0xb0c2f18579045e 0x220c318835703e2 0x271c1a5865f0c16)) (q (w 0xf1c40489bf0022 0x4c01a813b12fa 0xd5c009403389fa 0xec16080ae8477) (w 0xefc11d806d03e2 0xd44df80111106 0x109c4be83c71012 0x5841b9860b0066))))) (q (q (q (q (w 0xd2c32f8725098a 0x4c1df89c707f2 0x4ec4be89bf09fa 0xd2c32f89b1006a) (w 0xce27e88830026 0x25f401984bd035d 0x104c1fc4033806a 0x8ee2ee85c48077)) (q (w 0x18c6089810f0021 0xd232fc52905f5 0xc5c17d4725835e 0x26c64cf893d03fa) (w 0x1abc32d86c30671 0x28e441482491362 0x5240b58011005a 0x18c441f87a70e4a))) (q (q (w 0xf1c01a80ef11f2 0x20142dd887912fa 0x4ec4b589c90066 0x1c8a019c0350362) (w 0x208209dc7410ea2 0x2a6417d865f03fa 0x25d42dd887910e2 0x201404a801102d6)) (q (w 0x18c601a8033011e 0x4ee2f8813b0b15 0x29c232fc6630669 0x184441f823d05ae) (w 0x92409d852910ee 0xee421480d90ce2 0x25d431b84c7098a 0x5ac2dd887910e2)))) (q (q (q (w 0x23c40280950022 0x4ee31880350066 0x21ec392c5770bc1 0x20fc47e83fd0812) (w 0xa32410c1c70c22 0x19240d648d391a6 0xd44e9803291f3 0x1d2c3b58a8091fb)) (q (w 0x20fc11e831703fa 0x18cc410887711fa 0x18dc09d84cb133a 0x21e44ba806f0026) (w 0x2243c388750b76 0x201404a801102d6 0x18c401a8033011e 0x7cc2af413b90e2))) (q (q (w 0xdf42e288c50aee 0x36421b82810ce2 0x1bc2dd84c50c6a 0x5ac4b4803312ea) (w 0x157a318c013006a 0x28642bb8045045a 0x7d40fd8a90808b 0x199434d8a81051a)) (q (w 0x1024156851b0dfe 0x2674259804510f6 0x18dc31884cb09c6 0x21e44ba806f0026) (w 0x2e4401886510e6 0x23c04a801102d6 0x2243c381c7025e 0x17fc2fc80350066)))))) (q (q (q (q (q (w 0x14c4438849f0276 0xc5c40285bb10ea 0xbec43b8611107e 0xe244ce84c6808b) (w 0x4c43b804507e2 0x254008816b10ea 0xd4019808f100a 0x2543a78010808b)) (q (w 0xd4019808f100a 0x4ee39887208173 0x214a259c58b051a 0x25d400982490696) (w 0xd401985bb10f2 0x16ec29488788a37 0x23e441f4631808a 0x1c8432d869d0cfa))) (q (q (w 0xee428d86310b16 0x21e403780450172 0x440b589750b76 0xcc0478805012a) (w 0x440b58a2b006a 0xd4402808f012a 0xd2c42d40458066 0x121205cc60f0026)) (q (w 0xfc44ce885f1426 0x10e426484c5055a 0x4c4b5885903b6 0xd408f8033031e) (w 0xd40b582a3008a 0xcc03781fd051e 0x20ea1f8c0450172 0x184c00983f10696)))) (q (q (q (w 0x23c52543f1808a 0x25b401a451b8ffa 0x5c41a146318066 0xd40eb88010ce3) (w 0xd404a86308d37 0x1612318c69b0066 0x217c1dc85e10b36 0x158c21c84c907da)) (q (w 0x7f4294854d0ac2 0xcc4b5883b10c2 0x196c39080b90c26 0x1a7c32e87130d3a) (w 0x5ac022863107e2 0x8fc01a82490c62 0x2e440a8a7e8173 0x11401980350b76))) (q (q (w 0x11432680348173 0x1a7432d8a5487e3 0xd40b583f08d37 0x2a2c0f582e287e3) (w 0x174132826102e2 0xca132c61303aa 0x6b2398c0351496 0x16c02f84c90902)) (q (w 0x14223a7c033006a 0x1e74361896f0292 0x19cc34e83170cb6 0x207440a88110cfa) (w 0x18c43a787310012 0x2e41f8851b04ca 0x1bc01a85bb0506 0x11430786130066))))) (q (q (q (q (w 0x9963ac86ea8173 0x2e432943f18da2 0x1160198035008a 0xbe405cc5450c29) (w 0x152a28dc04508b6 0x196c2f387110ac2 0xa8c15687211112 0xee41f684b30b16)) (q (w 0x1bc21484670992 0x14a40b580890f12 0x210423489c90492 0x25400882830a36) (w 0x13f44438809011e 0xcc22d89750b76 0xcd2318c035008a 0x17dc3a0865d0d8a))) (q (q (w 0x11a44e482490a52 0x44141851b1082 0x221c404808f012a 0x116c4ba85bb09fa) (w 0x18c401a80450066 0x28342e081f08ca7 0xc3444483250642 0xa340f982a3055a)) (q (w 0x220c03780130522 0x19242a280890f12 0x210423489c90492 0x25400882830a36) (w 0x13f44438809011e 0xcc22d89750b76 0x194c1658035008a 0x194e3ac86e48c93)))) (q (q (q (w 0x19761b783bd0da2 0x1f241ca833902a6 0x17f426384eb133a 0x161c2f883b907a6) (w 0x1b0c390873f0b16 0x18c4324869d0cb6 0x11a44e485290492 0x4c28d8a991082)) (q (w 0x221c441888110ce 0x5ac4ba82830b76 0x13f404a88090022 0x11422d8033011e) (w 0xb5c19a4013806a 0x210422d896b1392 0x13f400988850c22 0x2722234c6c3008a))) (q (q (w 0x16ec443824912d6 0xd422d803312ea 0x1ea228dc04509fa 0xb5c4b783030202) (w 0x196c357896b1392 0x210452d851b08d2 0x5ac00988850c22 0x202404780950022)) (q (w 0xcc022845b09fa 0x136c4ae4013806a 0xd629085250067 0x27ea022c4170a3d) (w 0x5ac234c0950132 0x146e0d881ad00b6 0x2a122ddc0951221 0x188a318c34303aa)))))))) (q (q (q (q (q (q (w 0x16743174649892a 0x129c1df837c8cb7 0x16742ea46738946 0x1b0e3a887128cfb) (w 0xdf2372c38d07f5 0x137426046eb89ba 0x1c86228837c8e27 0xfca398c09907ed)) (q (w 0xf7c262473f870e 0x179411a857e8e83 0x129c1be474f8bc2 0x105c2f2476b8946) (w 0x20061d2837c8ffb 0x14a4332873d0be1 0x1cf626e876a8ccb 0x1882402c4db0dd5))) (q (q (w 0x20862fd8809892a 0x1612462c9cb0605 0x96c15046b18d62 0x23f61e283f291f3) (w 0xfea488c41112ed 0x1e74008495d8132 0x25ae15183628f3b 0x142628482d71189)) (q (w 0x1b42462c2f306c5 0x1b461b78003151a 0x25b616682d5151d 0x158c0fe89170a99) (w 0x77c00849178c6e 0x25be488852283bf 0x6ba4bac42106f9 0xf8c290497780fe)))) (q (q (q (w 0xddc25a897d8a4a 0x171431a49b186e2 0x6c24e3c37d08a6 0x256c0ee49c9819e) (w 0x274e13c836292b7 0x286629183ab0a41 0x1302515c4530c69 0x112421d4a4b8892)) (q (w 0x14b629e852c94ab 0x1060f4804106f9 0x146252dc0d30251 0x23c0d84a718812) (w 0x1ce6383873894e7 0x29fe41180770f05 0x6823a0c7410991 0x148a540c50101f6))) (q (q (w 0x23843104a85883e 0x2a1e2fd88e18c72 0x14ba545c8e30a29 0xa0431a452f8c1e) (w 0xc0c4c881a4951b 0x171e1f485c6952b 0x161254cc2c30bc5 0xea40244a9b8b3a)) (q (w 0x1462012c237004a 0xdf254ec4711346 0x179a552c4af095a 0x10744ba4aad8ac2) (w 0x178413e85c6883b 0x53c0d049758bce 0x1ddc0db8796955f 0x2ace167895a9563))))) (q (q (q (q (w 0x27b2501ca030541 0xfda4f6c3f90052 0x11a55ac06300b6 0x16e42c94ab7846e) (w 0x1c1639c87049573 0x1ce62b284050ba1 0x6824c1c9830df1 0xd8a4c6c10b131a)) (q (w 0x8a410c4abb8582 0x18e43b986f8957b 0x18e255fc4710ee7 0x13545454ac18eda) (w 0x1d7c3b0876c9587 0x1d86314875f8c72 0x18aa36dc6db06dd 0x265438a476d8eba))) (q (q (w 0x20d42b1854b0c72 0x1be638386f88e2b 0x1dd24cac10b157d 0x18e419d8abf8cc6) (w 0x24ae4958362958b 0x2b1e46b88cf0ba1 0x1dd435bc6cf0d6d 0x6ba564c6390606)) (q (w 0xc5c5644acb80be 0xff42e84acd8202 0xfdc01583f2959f 0x2b4618783628057) (w 0x179c569c23906c5 0x105c0154ad58586 0x2b6635b830695af 0xe4a56dc0890fb9)))) (q (q (q (w 0x235a1c9c3f30056 0x42c0d04add91ea 0xfa41f2851e95bf 0x1da63b4863895c3) (w 0x24aa571c5630a95 0x6f43c0879f058e 0x1fe641787f9037e 0x1c0e38186f708dd)) (q (w 0x18a236ac6d506dd 0x1c4a495c5d1152e 0x1b641b747138786 0x16be13685ae8db3) (w 0xdba572c1b90a29 0x5d426443f187e2 0x2afe55f863895cf 0x20d2574c10b0605))) (q (q (w 0x1c544184aeb95ba 0x2bae57588308e2b 0x20aa576cabf066d 0x20a427e88f709b6) (w 0x2bc6085882295df 0x2bce29184510a49 0x18b257ac4db11ed 0x32c1784af792c6)) (q (w 0x14b60ec852c85e3 0x852172c1d705c9 0x150c306421583a6 0x14c60ec85308a87) (w 0x97a171c1d705c5 0x754131425f83aa 0x9860ea826084c7 0xb8210dc1d30435)))))) (q (q (q (q (q (w 0x15042e242e183ae 0x15f629f857c8b8b 0x17222c0c53f0b01 0x14fc2bf45c98a82) (w 0x11a604784688aff 0x14ba306c1d91545 0x734127452f83b2 0x235e32088d6849f)) (q (w 0xef22b8c5370ae1 0x734128436786ce 0xef629b857284a3 0x18222b9c5370ae9) (w 0x73c16e45758a76 0x16c629c85b085bb 0x812218c3690861 0x72c10142058396))) (q (q (w 0xe161b283848407 0x14aa1c1c3650705 0x13fc48d452b83a2 0x8f6321823c8c13) (w 0x23e211dc5410475 0x190447348f9811a 0x191e047864691cf 0x148248dc64514e1)) (q (w 0x7345484a7189de 0x2a7627e8a9c9523 0xa4f8c9eb13e1 0x195c00146558caa) (w 0x192e32580028caf 0xa327c64f0005 0x1a1c0ee40038ca2 0x1a1e34481dc8ca3)))) (q (q (q (w 0x772344c68b03b9 0x1a6413741dd8d1a 0xbb635582ec84df 0xdba345c6d306dd) (w 0x1dd431c436f8dae 0x18e63b886388d1b 0x9ba176c75105d9 0x1c1c33a426f8e6e)) (q (w 0x19ee383867a8ceb 0x1b72337c6cf0cdd 0x1d6c32546998eb2 0x1a1e3ad86868c97) (w 0x193a345c75b0d15 0x1d24344464f8e92 0x1aae3a486d48d13 0xdba001c72d0005))) (q (q (w 0x1bf4377436f8e5a 0x195637e86548d9f 0x199a369c6fd0db1 0x1b3434b46678d9a) (w 0x1afe36686be8d2f 0x4232bc6cd0cad 0x78c00841d383a6 0x7660ec801083c7)) (q (w 0x420e4c1c90021 0x75c00841d583aa 0x7860f0801083af 0x42366c7db0021) (w 0x206400846d59022 0x1b663de80108daf 0x4236ec81d0021 0x1dfc00846ef902a))))) (q (q (q (q (w 0x2600481f08023 0x7c2006c00d03e1 0xdac295400f801e 0x14f429841f18a6a) (w 0x8ee1f2823a8a57 0x2652298c50115bd 0xdfc1f946fd8a02 0x1cb62bf85e68e0f)) (q (w 0x1cde53c827d03ca 0x240eb47498e9e 0xfa42f24751801a 0x1d6e53e88d68eb3) (w 0x1dc62b4856b12b5 0x18c23bac6cf0d51 0xfd23bfc00b01ae 0x1da42ea47bd86fe))) (q (q (w 0x18844c7846e8fb7 0x20561df83929023 0x6ba40cc5bf0e9d 0x68c3ee481d8292) (w 0x179c13e8a78931f 0x1c7c31c49958bc2 0x29e641988351536 0x195a551c2810b89)) (q (w 0x69456fc109020a 0x6bc02b818c95f3 0xbd40754afb82ba 0x3ae0d6818d018e) (w 0x18aa57ec4f31509 0x244fd4a97952e 0x238257fc00d001e 0x16743ed4b01862e)))) (w 0x2c0e1df83f68fb7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(9,1835103),(18,109413823348873),(21,13960298631),(25,125359426871505),(26,15302664408),(29,132504641650830),(32,954875282531164297),(34,132506252443864),(92,14362787943),(117,66498742214450520209424524),(134,14351864145614343323654),(157,2973999),(195,121508115734677),(197,14832296085),(228,80273610948643),(233,91819019944070),(234,94018043199622),(235,98416089710726),(236,124804368777350),(237,837748149664858128),(238,14905419600110310195234),(239,92918531571846),(240,95117554827398),(241,99515601338502),(248,194620672491619),(257,10847144907794660253702),(258,10847144912192706764806),(266,819750800968704134),(267,1035927981531660455),(268,1035923583082487942),(269,1035927981128999046),(285,1067481768574460076),(286,13872496542762679066649),(295,10994736874783114616842),(296,10994736881380184383498),(303,837765199746654346),(304,1053937981860438154),(305,1053944578930204810),(306,3187027),(311,15680218877804174196748),(340,37783396402912796736938009),(366,11289668611578937106450),(368,102266796671155),(369,100067639189650),(370,102266662445202),(374,15532680958410100195348),(376,116560246309013),(381,8053899350),(388,111225898279992692725637137),(435,181424519471114),(439,14794739153262386675778),(449,1468220762355195910),(450,1468229558448218118),(457,1035945575999684808),(475,788221204657979531),(477,4280086008654115258390),(478,13282196222757367775272),(494,1026940026280878283),(504,12507342888122402275394),(519,125358554357905),(526,1085492869623087313),(536,1522263958689046546),(561,1035945575596540038),(564,87420973473838),(588,138549069258782),(594,1026940026482163865),(601,32342381569822541354450958),(603,1414189110826229786),(637,1085492868750647500),(642,1135036314016211098),(643,1139533857469947955),(644,2176968032516248387606),(653,10671538222),(661,1917155),(662,15705358563),(663,15302680791),(664,10551929453568162258970),(673,16443408564),(696,13282160193960348811304),(697,13282196226605859799080),(698,13724936103172250435636),(702,131957033582760),(703,128108541313192),(704,131957033337000),(727,2515288693821595292415957181939761),(728,13429788193594314162220),(733,10671562887),(738,1080994218401956012),(739,9298226494919463903404),(740,1135039063399170220),(769,3416435),(772,10551974489564368805902),(774,15302680759),(792,8633918497494601515146),(796,28455207006),(803,117658415726731),(804,113643749955250747422998553),(805,14499438098204019736582),(806,118208171557011),(807,14647012050793696149510),(808,14315123789751604543522),(809,3187019),(810,14942159955973048975366),(811,15089733908562725388294),(812,15089887040847405711394),(813,14020102025498623565916),(814,30226244885684920770904074),(815,238048227246122),(816,3514655),(817,3547451),(818,1860050424959918162),(819,3350793),(822,3514641),(823,3547409),(824,102816283967647),(825,1026944424662982859),(826,3514649),(829,3514653),(830,111225898334040836727767088),(833,11548112178695171801122),(834,19261292638),(835,14499591230488700059682),(836,14647165183078376472610),(837,14499591248083033849922),(838,28992077918),(839,229255959691314),(843,3350827),(844,3187015),(845,1364623126377611290),(848,20335034462),(849,977373487780929670),(850,3547439),(853,14647165200672710262850),(854,139104060407989),(856,916185046192899879411166888010),(859,3547447),(863,3350841),(864,1139543212648317098),(865,3449191),(869,10671538311),(870,711649014735487006),(871,3318099),(872,2028448957264014187361744988487686),(873,14942313105852063088706),(874,1035908187906162790),(875,1080944184179867760),(876,702641815480746012),(877,15052993570294320398402),(878,80273610948728),(880,1884387),(882,127008023068814),(885,1026944424931393736),(887,1053922586415644778),(889,3383639),(890,188574029463602),(891,3449175),(892,3514711),(894,4722762847470307696671),(897,13023824702788267032598),(898,3023201),(899,13960298567),(903,1630361895893024810),(905,129207717478605),(906,4868347809887468241382469941116974),(911,3481963),(912,1026942225639637192),(914,1085497268072218825),(918,8892366585804931596456),(920,114362766712991),(921,2580783),(922,3481969),(923,623994626325274099665864327368),(924,111225898279994892151955529),(926,1026944424931434711),(927,118211460284617),(928,14094540954),(932,623994626214575619725585907912),(934,15772303514),(935,8892393619499203035336),(936,8412526043962317013138),(940,1085489020191482032),(941,14056963983500848717912),(943,25569525854),(944,4722929496601989464156),(948,24764219486),(949,1026944424662982860),(950,1855553423610380396),(951,28186771550),(952,20106703344301110340738612848971055138),(953,23019389022),(954,2777395),(959,8634026588833729331347),(974,684627416971264024),(990,114362766442567),(1005,38690238422652149052342320),(1020,72844200873391524008960031),(1022,132506990682288),(1024,1026940026280837319),(1026,125359426871496),(1028,113643749955257344492765209),(1030,8264857502584044306528),(1031,125903880405126),(1032,2596448045819238029366478682652694),(1034,1035945575999709384),(1036,76473450457222095885148360),(1038,10671472667),(1040,113643749973274491781316633),(1115,196819561537603),(1116,196819561537571),(1117,1026940026280878284),(1118,13557637262),(1119,11142049619144025038865),(1120,3383655),(1121,3383583),(1122,1482928),(1123,13758939278),(1124,1035951069798907993),(1125,1080987066072694873),(1126,3449209),(1127,3088753),(1128,3481903),(1129,1661854653933240334),(1130,3088737),(1131,13872496542763753201752),(1132,86745150360733360006496288),(1133,27717009502),(1134,10671570967),(1135,114359343890567),(1136,4722911482202540408888),(1137,23690477662),(1138,4722803383716452892704),(1139,36574286196931022469922886),(1140,3383611),(1141,100615985512595),(1142,8855473062466563088465),(1143,8855148803293056737310),(1144,3481959),(1145,1914086473058533414),(1146,25301090398),(1147,15772385490),(1148,1058442130840871051),(1149,1026940026280788110),(1150,15772287174),(1151,4722875446808451612720),(1152,116012033982615),(1153,8633913992245169840270),(1154,3547423),(1155,11142297321521979711530),(1156,28723642462),(1157,13557153863),(1158,13959807047),(1159,8670739917045080899614),(1160,125359426797777),(1161,11142315338119512449038),(1162,123708346867854),(1163,2454451367624186462040841685172271),(1164,101717040799896),(1165,106389641527148872540094481),(1166,1139543212648366288),(1167,132506990739681),(1168,1026944424864276683),(1169,125359426863258),(1170,139103523578010),(1171,1139543212648317130),(1172,10537107514),(1173,316950433269073898775002185808),(1174,123709018415257),(1175,3121505),(1176,16175079640),(1177,118208171557017),(1178,118208171548814),(1179,716157013415608374),(1180,11745353882),(1181,963850593868234838),(1182,1396148323836420118),(1183,86871955701790),(1184,3514721),(1185,16174743721),(1186,132506252411081),(1187,3449143),(1188,120960373448851),(1189,3416379),(1190,2580767),(1191,86322065752122),(1192,1134987379708313724),(1193,1008886590141939808),(1194,837749804301860922),(1195,1135009372759793820),(1196,1135009373028253852),(1197,2028448957264014187371642338213922),(1198,111063963394207),(1199,139103523578072),(1200,127008023118026),(1201,3121467),(1202,139103523578009),(1203,1139536065151606984),(1204,16980222106),(1205,1507377),(1206,16616688732438838669006218255830958086),(1207,125359426863316),(1208,977380085656101010),(1209,1396217593001721878),(1210,76171219020335037466517712),(1211,87421510361227),(1212,1135024764445753439),(1213,7822338331537795268742),(1214,15101264077),(1215,3383607),(1216,87421510336535),(1217,2810167),(1218,1292563883072208918),(1219,16980418780),(1220,1139534415347220690),(1221,2810143),(1222,232759326963731764560974307354),(1223,708154296573985244559505047566),(1224,2547999),(1225,819735405792378934),(1226,9298244509318241714380),(1227,4722789847626051534862),(1228,824246153252077704),(1229,1950085030084919310),(1230,139103523545288),(1231,1396148323769171990),(1232,1008923976489705526),(1233,2892119),(1234,3416445),(1235,96217939001494),(1236,963867632808181806),(1237,1026944424931328200),(1238,10671571083),(1239,12550660235),(1240,123709421101208),(1241,1135006074023149614),(1242,139103322210458),(1243,963869287847886934),(1244,14315123807345938333762),(1245,1135006073687965820),(1246,14765211787),(1247,120956950569102),(1248,96217939001483),(1249,87421510426771),(1250,102815008759955),(1251,5132043911673302753455253155807404),(1252,87421577486478),(1253,2580791),(1254,170978017951770),(1255,2176963526167573512214),(1256,3800295021801906585622),(1257,1507501),(1258,172627285434394),(1259,14429708435),(1260,12282224787),(1261,139103322128538),(1262,1139536064479871115),(1263,118211460276366),(1264,15033442429),(1265,123155906568222),(1266,16107962497),(1267,123157517180982),(1268,1008905283852796000),(1269,963865988372881454),(1270,7674737343058112921744),(1271,125908443971679),(1272,4340866506070945600072466783453198),(1273,1013410532143865992),(1274,14765670539),(1275,13208413754460270542886),(1276,117658348355679),(1277,783706608773414958),(1278,1139540463399436500),(1279,11745468558),(1280,1053929181136314398),(1281,96218677321870),(1282,13208332681418425950255),(1283,3984978645767281786906),(1284,139104597278829),(1285,126458870636646),(1286,8892393619499202773160),(1287,8486340030308973068315),(1288,4722789838828884639758),(1289,132505715417264),(1290,783679667449815086),(1291,963865984279191598),(1292,15101296841),(1293,15772237997),(1294,129207784038539),(1295,1080987070167130256),(1296,3449203),(1297,3039547),(1298,3383659),(1299,3088747),(1300,3416427),(1301,1139540462862541013),(1302,127007552815239),(1303,11142315338119445266446),(1304,139104060407925),(1305,1630414672786972770),(1306,13392912720395093475376),(1307,316946806196440125910934749226),(1308,8633913992245169733770),(1309,10671595662),(1310,2941243),(1311,132506721845357),(1312,9335079440223668093070),(1313,15772434602),(1314,1711438235534565468),(1315,1878071421747273820),(1316,7932847631706153353351),(1317,120960843423946),(1318,138550948733084),(1319,12550660238),(1320,114852675792886373586575389),(1321,2974007),(1322,119311374639250),(1323,1855553423610380380),(1324,4280086008104023801878),(1325,7896156823134823178374),(1326,3039591),(1327,129207784136843),(1328,111225898279992692725645329),(1329,3121523),(1330,837765196256469035),(1331,118211057139847),(1332,1711498159119638644),(1333,1418664672638681126),(1334,1135009373095297180),(1335,15200693644016407478328),(1336,123709555384477),(1337,10671538315),(1338,1139544862318485724),(1339,13288718417),(1340,4868357713407782542439067643625518),(1341,9298244509318241452204),(1342,3121529),(1343,6715398548333900587023),(1344,10551929440923711389721),(1345,120960373448863),(1346,123709823754385),(1347,4722929499349828960312),(1348,7895891077217273716791),(1349,4722803383716721393696),(1350,139104597278893),(1351,2028404384168011861222355525255174),(1352,2170465435547780508135207559380998),(1353,13872528070708245995576),(1354,232749654376493142173167042574),(1355,1661898639633449068),(1356,132506990739625),(1357,13356005721448725102666),(1358,316941969755201819257287737366),(1359,1666385743700254775),(1360,11476918411),(1361,131957302051020),(1362,1026944424662892697),(1363,1139536064144818376),(1364,118211057508499),(1365,68916704763853643288092819),(1366,132505111232617),(1367,86441664356061815668711446),(1368,5756068777307792465944),(1369,16617053857906804222962008682089742370),(1370,13959913611),(1371,900821639964467334),(1372,1139539913509281994),(1373,12349415569),(1374,1035925232752582790),(1375,21140340830),(1376,27918336094),(1377,38690238350587407785787421),(1378,4722789853673566847002),(1379,2596448045819939095722619451408464),(1380,4722789852024635015190),(1381,111611101790347),(1382,38690090763120168722120729),(1383,13577744960948678787176),(1384,1441849),(1385,15637807273),(1386,16174940329),(1387,132506252296327),(1388,1950088878576943126),(1389,783706059352424478),(1390,38690090862213657397018712),(1391,123615875086320927760375818),(1392,130307229155533),(1393,13208413754460270772294),(1394,871548476862227120910640603165),(1395,115462278439051),(1396,11437373169657520209951),(1397,4868347809887468241392365545914414),(1398,576512433309761562),(1399,71032288068205192730632238),(1400,6715398516997282324503),(1401,15101239504),(1402,129207717503186),(1403,1418704259755442268),(1404,67962582286409492337299852447543574538),(1405,990879339733221515),(1406,123708816728209),(1407,8412526041213537943598),(1408,38690090862203211029602329),(1409,13960323214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x524582c4290989 0x148a584c46f160f 0x19840d04b0b882e 0x166c3144b0d9212) (w 0x20460808810961f 0x26aa588c2a315a1 0x166c2c949ab905e 0x2c5613b85c89627)) (q (w 0x11ba58bc5930b32 0xa40e94b198202 0x204618b88109637 0x131a58ec6d30e35) (w 0x26ac2904b1f878a 0x2c8e04181b09643 0x14a446b8a271535 0xa8c0524a278bf6))) (q (q (w 0x2c96187813506c6 0x2436238806f1219 0xdfc593c3c507f5 0x2ad401589fa9653) (w 0x18444114ab5897e 0x2c062fd8aeb1602 0x2a02595c3fd0a45 0xb5c5664b2d8376)) (q (w 0x27ec41281211046 0x1f740b581710362 0x10641f68781165a 0x52434689050a46) (w 0x1e7c26084c500c6 0x128c22484ad1052 0x26ac417837d1642 0x46c4fd4b21906e)))) (q (q (q (w 0x8d45694b2f9556 0xb430a855f0b02 0x6c2598c1b10242 0xfac5984b338242) (w 0x11a44f58523082e 0x27d40b5852b13f6 0x27ac26084c515de 0x2c8429084a30892)) (q (w 0x26ae4d5882f06fa 0x16a62d585a912b5 0x18641b182a30bad 0x9e41644aef861e) (w 0x2bbc3114b2186c6 0x1d2c30e872f0e96 0x2cc60a488dc95df 0x2cd60b7816b13f5))) (q (q (w 0x18d259bc0fb1421 0xf1458b4b399546 0x2cee17b8542962f 0xd8c13c82330591) (w 0x18d259ec9f3064e 0x20bc57f4b3b9676 0x2cfe113857095ff 0x13de27b84f906f9)) (q (w 0xd4c1b1832d15fd 0x175c151835709f3 0x1cae32c872a9683 0x2cec515c4511455) (w 0x2d162ce86289687 0x1efa3fcc7f90fb9 0x2bfa5a3c1c306b2 0x17825a4c32d0656))))) (q (q (q (q (w 0x178a5a5c3a70746 0x13e25a6c5e5075a 0x1e7c0e28781058e 0x113459d44f9968e) (w 0x2cfc3104b478c6a 0x1a2c38c8b3f8c3a 0xd4c1608afe8e33 0x1e045a7c35706c6)) (q (w 0x10c25a9c1c516a3 0x2d562f985f1018a 0x2d5e2da83c30b25 0xd8a5acc3510019) (w 0x2d243cf4b5b858e 0x16ba5a9c1c316a6 0x158c2e885d707b6 0xf6c1e885848b5f))) (q (q (w 0x2d761f88b5487a3 0x13141a0827304bd 0x2d2c597848496bf 0x2cbe4178b5f133a) (w 0x2cbc21984bb1675 0x164c2ca83c30796 0x2cbe2d9860f0dc2 0x6b25a2c5fb1689)) (q (w 0xf2c2634b4b82e2 0x1c0c28a4b5f82ea 0x1f7426a8ae48e07 0x2b960b381710f7e) (w 0xd0c5b0c2ef05c5 0x236646c81a096c7 0x2d961d583b11239 0x2d9e26380d70875)))) (q (q (q (w 0xddc26e83c30e26 0x2dae552852096d3 0x1e7a5b6c41d0a45 0x149424384af1602) (w 0x3643bf4b019072 0x51a5b7c43b0eff 0x14820c5c1450316 0x26525b8cb6d0946)) (q (w 0x17d25b9c3710aee 0x3b25bac4c50852 0x31e0a28147018e 0x3b627484e506f9) (w 0x164c2cc83e91629 0x2dde4718516962b 0x13342688b1d0779 0x145c28c82250742))) (q (q (w 0x1cd44a085d10baa 0x6b21dec6391212 0x189c2c24b1d82c2 0x131c21483b90be2) (w 0x13543df8161098a 0x145c497862e96f3 0x1bc0d7492f89aa 0x10a41dc86b096f7)) (q (w 0x2d4a358c4c5098e 0x18412f4b5386ae 0x16f62c985990b7a 0x22ee22883e31175) (w 0xce25bec5b50bc1 0x2d9c2604b7f829e 0x29409b81a496cf 0x4de1e18ab8814b)))))) (q (q (q (q (q (w 0x14821e1c3fd0a49 0x28842f84ab989be 0xf742914b818ede 0x15842a74b8396ce) (w 0xdcc1bb89aa970b 0xd6c1ae8afe970f 0xd761fe85e686b7 0x6825bec41d16f9)) (q (w 0xf8c1be4b8981f2 0x1c1e1dc87069717 0x2d9a5c6c089035d 0x2e3e58b8b1506ee) (w 0x2e4647b844916cd 0x1efc3c081611719 0x6f40e181c70fba 0x197602a865c9727))) (q (q (w 0x2e561f983a50725 0x263a5cbc44911ed 0x2d9a5ccc06f08d2 0x2cd44c74b9b877e) (w 0x11b421484c90292 0xfdc015837f00de 0x9dc12f498f87e6 0x21404089fa973b)) (q (w 0x2c662488b18973f 0x2be25d0c3771735 0x2e3a57cc1a3029a 0x43c2344b8f878a) (w 0xdf42dc8b3a9747 0x166402e83f6974b 0x28ac2584ba78792 0x2e5a258c5b316ca)))) (q (q (q (w 0xe241f94b6588a2 0x97c55489fa972f 0x166413b8ba70056 0x2ad25d4c3c50b26) (w 0x23dc2638ab581ae 0x2e644854bab878a 0x10a40a480d708da 0x242e1e288f7098e)) (q (w 0x1a2a46ac8d50a29 0x1b7a5d6c6df07fe 0x2eb41c14baf8d16 0xd4c57f4bad8a2e) (w 0x10241878b509763 0x1d2c41c85130c46 0x2bac46d85fb0dfe 0x2bae41888350ac6))) (q (q (w 0x2ea25a8c3571761 0x1bfc2898ba987fa 0x2ec6417852f11b6 0x20aa587cb0f1071) (w 0x14445a04bb19762 0x14445d485168a23 0x1cbc3ae8a451072 0x20bc29788db0dfe)) (q (w 0x20d42b1849f0f3e 0x295a5a0c60f1062 0x20e452bc5fb11b6 0x121c59788371753) (w 0x2ec45a0849f0f3e 0x20e2597c82b106e 0xff456a8b51148a 0x1bfc3078aeb0a26))))) (q (q (q (q (w 0x2eb2575c8db0eba 0x153441c801d0a22 0x20d438a8563168a 0x14a422d8827105a) (w 0x236c3ae872f0dfe 0x125c24e876f0d86 0x20c4575849f0f3e 0x7e42a645118c1e)) (q (w 0x168c559456b8ad6 0x17ec31485f30b4a 0xb5c1a588248e2b 0x15ac38a88390be6) (w 0x2bac24e84970d86 0x236c3ae876f1442 0x208c30788310a52 0x20b441387f70c26))) (q (q (w 0x1bc05187808e2b 0x9a41f983fb0836 0x161c1dc83cf07aa 0x199c2d380370b0a) (w 0x1b7c371868b0d0e 0x15341bf801d0706 0x1c542ff86170a96 0x125c24f85110ad6)) (q (w 0x1b0c5148aeb093a 0x236c3b78ac10cd6 0x20c459788330a52 0x116c309860f1046) (w 0x20ac3fb8827105a 0x58c3df4037906e 0x1f7421481b90992 0x2e7c1bf808908da)))) (q (q (q (w 0x10241fb83f30f02 0x1be428983c507fa 0x236c4848a8b0dfe 0xf562f783028147) (w 0x20d2288c10b0349 0xdc50b88290146 0x2c3c2f040a39056 0x18741fe8561123a)) (q (w 0x1bfc3a5875d0a26 0x286c28d87f88b4f 0xfcc1bf847101de 0x236c2d34667878a) (w 0x104c333898e8b4f 0x241437983c5133a 0x199e41787090dfe 0x9e41ad84f90f7d))) (q (q (w 0xff448e85e5046a 0x29d433385150a26 0x17e42fd88390b66 0x20a441b80a30b4e) (w 0x28e4158037142e 0x2d3a1adc30f169d 0x77413384f99692 0x1884369856f0bfe)) (q (w 0x1e041ad8a930c46 0x10241ff84051072 0x2e4c2898b450f3e 0x2a2c37f874b0eba) (w 0x209c416883511b6 0x2d42133c8330fee 0x238c28983fd15aa 0x20dc05182671752))))))) (q (q (q (q (q (q (w 0xde4158037142e 0x1c82051c0190709 0x5cc5cc426787be 0x741c1435b8292) (w 0xf842f045a78a9a 0x13ee20684fa8ccf 0x6ba345c4130e7d 0x1cda38ac3fb00c6)) (q (w 0x199c4ca473787c2 0x1cde39b874e8ccf 0x19723fcc5791531 0x28a439a85870e72) (w 0x14a4560863914f2 0x20d42ce8827105a 0x28c508465d9066 0x28e3b786f708e2))) (q (q (w 0x55c2c4804f0345 0x2b7c0514739849a 0x101436d89b90d32 0x28e26884cd0a16) (w 0xefc2a585611329 0x238e1fc83f706fe 0xff40378b031329 0x247622d8a9d13e2)) (q (w 0x1464037837f14ed 0x1bcc4a081a508e2 0x1d5c3a58755120a 0x15841cd891c8eab) (w 0x20b43aa87190c3a 0x1d562e5818f104e 0x20c23abc0a9008d 0x2c5a48ec65d0c1e)))) (q (q (q (w 0x59c30786e10b7a 0x24742dec3c5098e 0x1efc26884cd0996 0x20ac01b883909aa) (w 0x2e7c1c883fa923b 0x35c0b28a1f13f6 0x2e3c2638b670dc2 0x27c65d588f7078a)) (q (w 0x20942368ae51609 0x439c8699070a 0x146420280a31372 0x132c3fb8827105a) (w 0x20ac01b84d1099a 0x198446d86ff0b3a 0x2b0451489090df2 0x27c4419865d142e))) (q (q (w 0x132c41a891d1052 0x13543df84d1099a 0x641c882b006e 0x1bfc48286f31215) (w 0xff441585190e12 0x28e01b84cb1756 0x10cc4148385942e 0x23dc206841306fa)) (q (w 0xdc265882f1756 0xe7c1f847399056 0x20dc2fd861d16aa 0x1bfc3a586030a32) (w 0x20c429488db1582 0x1334413882d0c1e 0x20e4415803709a2 0x2d721f8c8291066))))) (q (q (q (q (w 0x180c41b85fb093a 0x183c41885291582 0x209c416882907e2 0x20ac01b84d1099a) (w 0x1c621f8c8331072 0x1d2c28c861d073e 0x10dc26247198dfe 0x18445788754904b)) (q (w 0x13342a288370bf6 0xfc4415803709a2 0x1d5600088390e72 0x152c086839f1371) (w 0x68c084846b009a 0x10a42628149161a 0x189c2f985f1018a 0x263c1dc858b0b0a))) (q (q (w 0x180c361851907fa 0x1bfc33086f91452 0x236c4848ac10ede 0x20b43aa88310a52) (w 0x133426587f7104e 0x20cc415803709a2 0x441c873907e2 0x1ce41f8845b142e)) (q (w 0xef2000c82b0002 0x1bfc204891b091e 0x20d432e859d11b6 0xef64198827105a) (w 0xdf4234841313bd 0x20bc48e84330872 0x58426383bf098a 0x13543df80010fba)))) (q (q (q (w 0x20ac01b88390996 0x2244c0846e87e3 0xef448487810df2 0x237423743bd82c2) (w 0x20dc2fd87190de6 0x172c413882d0a8a 0x10a41f88829077a 0x58426383c5098a)) (q (w 0x1efc00087dd0996 0xdc26684d109aa 0x2de21dec82b1072 0x14a45608a290c06) (w 0x58426383c51066 0xdc26584d50f7e 0x285c1de47199056 0x1f741f887191062))) (q (q (w 0x641588390002 0xef61bf877308d9 0xfc61bb85bf1675 0x183c41483851055) (w 0x68c0b587dc870b 0x16fe03781491732 0xfe438cc3fd11c9 0x16fc3ee8b350722)) (q (w 0x184441186850a62 0x52430788291056 0xdc2658429098a 0x1e040858ada8e73) (w 0x1bfc37c891b08de 0x1d5641a88db1212 0x179c3b9c2290429 0x10dc1be85770abe)))))) (q (q (q (q (q (w 0x14443ee8469012a 0x1bc41785bf098a 0x208c1f983bf07f2 0x184441187550d0a) (w 0xdc265882b07f2 0xe14295860f1052 0x183c41483bd0e72 0x285c41587190e72)) (q (w 0x20d21c2c82b0c1e 0x152c2b085cd0bc2 0xff41fc859b06fe 0x1b0c28c85bf0b0a) (w 0x1dbc37f86611452 0x14a446d89091582 0x131447b83b91066 0xdc265882b0982))) (q (q (w 0x2ad21dec3851062 0x180c28c86b107fa 0x236c56086ff1452 0xd6a234c8330a52) (w 0x1c2412f83fb120a 0x20a428c8a5f08fa 0x286c1fe84c70b32 0x20ac5d583c50146)) (q (w 0xe1437080370996 0x20ac1de8469077a 0x20c400080370996 0xd0412f4001870a) (w 0x286c263859914be 0xe1437084cb078a 0xf941be40a3806e 0x185c2d3854a86b7)))) (q (q (q (w 0x26e434c826516aa 0x209c4168837093a 0x180c36183d1142a 0x14a4560876f1452) (w 0x20c441580a31066 0xdc0008445070a 0x18d41f28aa28003 0x246c38285d68147)) (q (w 0x17ec31543858812 0x236c3ae8837077b 0x2eac41988350b3a 0x2bfa1e8c0370996) (w 0xf441a88ad506aa 0xdc41c84d50f7e 0x16f44f843d19056 0x167446d876c88d3))) (q (q (w 0x27c441b88330bf6 0x1efc26588350c1e 0x20e4415803709aa 0x28ec5d181ac8b4f) (w 0x1e7c0df87dd02c2 0x11a432e45bd9726 0xf4420d85a71062 0x426585bd0f02)) (q (w 0x13543df84d1099a 0xde41580371072 0x13e20d5c15b0355 0xdc5c9879f06ae) (w 0x1e021e8c82b0002 0x2d4c3df83d10b7a 0x601b80011056 0x24443b584dd0a45))))) (q (q (q (q (w 0xde4178001170e 0x13744d58b01106d 0x20bc0008b871222 0x45c389110a46) (w 0x23f44ca43d1905e 0x24444d583b1074a 0x2e6a234c82f170e 0xf4423484f989ba)) (q (w 0x14940008b87006e 0x20bc0008b871222 0xf464b38ba4806f 0xdc234c4df0a45) (w 0x44178b871222 0xde33183388003 0x20d42d3c4df1615 0x18ec320882b1072))) (q (q (w 0x600088370c86 0x1fc2dec16f035d 0x145452387008b7f 0x197604481b08c2f) (w 0x1a661d882350b01 0x181630386050b51 0x6c411980a91641 0x56c4c94701828a)) (q (w 0x1c6612c83428e13 0x16a239cc59d146d 0x1c222b7c56d0ade 0x9741a1470982ba) (w 0x1d562fd884c84bb 0x1e060aa81570cad 0x1efe27984ef06f9 0x264a3eec2ef0685)))) (q (q (q (w 0x1fde422800f001a 0x1dca411c5fb0be1 0x1fda14ac029052a 0x52419c47738012) (w 0x155e2ab829a8fef 0xa82413c09107f5 0xa82415ca030436 0xf145c8482d8062)) (q (w 0x1bae22886ea9063 0x35e26380d70981 0x1312419c15f035d 0xfe241ac4510892) (w 0x21143b948378132 0x20e620c85228ee7 0xb0446ec32d06c5 0xfe41ef88009217))) (q (q (w 0x137455243df87ee 0x247630789a09003 0xa7a4c0c49f1099 0xd443b9498f8116) (w 0x157410d49ab86aa 0xbc241812893bf 0x27c6117821a8907 0x264a4fdc8cd11ad)) (q (w 0xa6a50ac0850102 0x2243c14a178412 0x9fc0354a1b8812 0xcb43b9406b831a) (w 0xe241be427f8656 0x150e2268542943f 0xd8a51bc2bb0bc9 0x7143dc4a478466)))))))) (q (q (q (q (q (q (q (w 0x12dc4b1865a94f3 0x2a4e4ce84c492c7 0xfca54ec2d70be5 0x166c2c34aa38826) (w 0x297652e85f09567 0x2ad60f282b31419 0x174c2a682850b0d 0x18dc39a88f10e3e)) (q (w 0x19f412488d2850b 0x2b6e142876491a7 0x2e2a068c0d103ad 0x2b7e26484c70896) (w 0x79413143a38746 0x18451c882b0436 0x74c1504ae59056 0x23c38a4aeb83aa))) (q (q (w 0x2bc616b83008e2b 0x2032580c7330671 0x254599480d82de 0x29ae53583369607) (w 0x1cce14687330669 0x164a34dc69b0519 0x1e72582c599173a 0xfda587c7a7023e)) (q (w 0x17da1d1c3fb0746 0x7dc5474b2f8852 0x288c2fa4b3383fe 0x2cd615687849447) (w 0x2d061b28baf0705 0xa2a48bc2ad122d 0x28a43884b498d4a 0x2d3e14085c88e23)))) (q (q (q (w 0x2d460b084eb098d 0x2d4e090811d1275 0x2d76263844b0875 0x2c0944ae795ce) (w 0x2d742644b79800a 0x2e1e53e862a96bb 0x254a5c5c1fd1109 0xe2c01d4b918226)) (q (w 0x26541d383f88077 0xff4556438b8826 0x2e4e2778910955b 0x161a5ccc0951459) (w 0x19225cdc2490a52 0x167431546498c6e 0x2e7e17782e4973b 0x19e0338069151d))) (q (q (w 0x16625d1c5290be5 0x21025d2c59507c2 0x42c2374b8b9716 0x1fc40a787d29753) (w 0x135428a4bab90be 0x2a560858a94975b 0x2d3e5d28b4f0b29 0x2232fc65f0d19)) (q (w 0x25525d7c2b50562 0x2ec642c800d0012 0xa6a5d9c16b1385 0x3400481d503a6) (w 0xa6c02d8b1a83a7 0x3c5d84b1b853a 0x2ed612b81d49763 0x1b320e9c00f03a5))))) (q (q (q (q (w 0x3c3f58009001a 0x24c0f14bb78fd6 0x23543104bb9811a 0x2eee06c84c891ab) (w 0x2ef6118822b0535 0x255255ac5c11569 0x127c3cb4bbf82de 0xb40d84bc18faa)) (q (w 0x2f162d985e29787 0x19325e3c15b0c99 0x17ec3ca464d82d2 0x2f2e29488469793) (w 0xf40a289710279 0x8cc09e49718226 0x75e0eb8342979b 0xac415a8345001d))) (q (q (w 0x2f4612c8598979f 0x18525e9c52b0abd 0x74a5eac52b0abe 0x2f5e1a38345177a) (w 0x14825ecc59d0fdd 0x29ea5edc4cb090e 0xa7a5eec29b04b2 0x108c1be4bdf8426)) (q (w 0xb414f441f883e 0x18f43154be1804e 0x20404286cc97c7 0xa7c02e826297cb) (w 0x8ac0f28bbd17cf 0x158c2e94be98462 0xdcc20e8b7297d7 0xbde17b8a7496e7)))) (q (q (q (w 0x13125f6ca210bed 0x29742a54bef82ce 0x2fc6124858694bb 0xfda408c4951021) (w 0x22c1fb4bf3878a 0x190c45a4bf58832 0x18e24f0c9e1111a 0x1e8a479c52911e6)) (q (w 0x1e9a5fbc861092a 0x16025fcc7a10c26 0x125436e4bfb875a 0x12543d44bfd8f3a) (w 0x12444454bff891e 0x1e9a600cbff0f6a 0x1e62601c871093e 0xc941b14c05893e))) (q (q (w 0x21f2604c2b5180f 0x18aa600cc011806 0x12443d84a6394c6 0x17414d4c0b910e) (w 0x303e1d78046981b 0x184c3f2848f0fe5 0xd541a88bb69823 0xf408d81449827)) (q (w 0x3036606829e982b 0x305e1b88aa51289 0x306616182bf176d 0x8d611a822f053d) (w 0x2e221c5c3710715 0x132c2624b89836a 0xb0c15f87729837 0xaf41608772983b)))))) (q (q (q (q (q (w 0x30862708922983f 0x308e29184a31221 0x264a612c76b0a49 0x16f2613c10f0226) (w 0x14f43064c29811e 0x14be29e852e8c1b 0x171a11dc27d0475 0x4945a945c78a82)) (q (w 0x9fe193827e96a7 0x24724efc03113bd 0x2ffc601491d8c22 0x2f960448be497ff) (w 0x19f2601c115184d 0x3c3a8467d8c7a 0x291631d8a448ea3 0x2ea2613c63d0cb5))) (q (q (w 0x44c5914ba98a02 0x2ad60f68ab49857 0x1442616c0130001 0x18f44b145118a02) (w 0xf7e22883de92c7 0x2b724b8c1e712e1 0x18ec5434add8c82 0x24ae31e892a950f)) (q (w 0x16a240ac3711029 0x14dc2b745a98a72 0x181629c86048adf 0x1dc2599c1cb1665) (w 0x4cc59247718a6e 0x2bbe3208aee964b 0x49e09380070255 0x2d12095c4fd1631)))) (q (q (q (w 0x22ec1ef4b198c82 0x25c60038970968b 0x234a497c63f125d 0x19042d748d38c7a) (w 0x30be13b85c48b5f 0x1f6327866900f9 0x19a644681b90fad 0x5da5d8c8591761)) (q (w 0x1532618c005000e 0xf141d14c338a52 0x27764ee8646986b 0x1566018855913e1) (w 0x30de26a89410a29 0x19461cc27704c5 0x10a426145918b22 0xa6c6068c389877))) (q (q (w 0xc9419081d29873 0x1bc0f9829e987b 0xc941908afe987f 0x14fc2a085e295ff) (w 0x8441038a0c9883 0x9c5cf830c9887 0x56c4754b9f800e 0x22a42b188b4988b)) (q (w 0x31261a98bb6988f 0x6b2625c4cb1489 0x19412f4c4d822a 0x2baa032c5950b26) (w 0x96c0d8811d0242 0x2e942e44c4f8526 0x3c5754ba58b2a 0xac415a8baf001a))))) (q (q (q (q (w 0x35606a830c98a3 0x2ebc006800f0da9 0x1b72629c2b50562 0x3156004800d001e) (w 0xf242314c57913a 0x17ec43f43c9800a 0x316e12a829a98b3 0x30f262ec737098d)) (q (w 0x17ec4504c3d8a7a 0x17ec4a84c5f913a 0x24006800f0dba 0x3c0ec4c6198be) (w 0x318e29e8009001a 0xd8a632c5fb1165 0x158c30f4c67856a 0x37c070806698d3))) (q (q (w 0x195a06fc1830302 0x195a070c14d0296 0xb045db418381ee 0xd8c1a3834518d7) (w 0x31be105830c98db 0x1652382c7050cf9 0x1dea638cba504fa 0x10a460d4c73855a)) (q (w 0x31d624a8adc9837 0x135452bc63b14ad 0x31e63ae8a6898ef 0x2c6a63dc2b5142d) (w 0x295c3f94b1b82e6 0x1f9c26a801318fb 0x1ee41a587f518ff 0x8cc0c54c818692)))) (q (q (q (w 0x31ea0c5c3630a42 0x124c30e4c8384b2 0x321631d85a90ade 0x17ec2b18adb0c55) (w 0x17ca56dc59d0c7a 0xa545ea4a6394c6 0xc3c1b183c507f2 0x184426485fb0c42)) (q (w 0x12ec25e87b50c76 0x25d43d94bd587e6 0x23f45ea87af0ac6 0x1374375876b074a) (w 0x189428e84870f5a 0x7f44cd4bd58ac2 0xab42e987a10e76 0x1ddc2b1859d11d6))) (q (q (w 0x2243cf87b30f3a 0x12f41e3806f012a 0x2e541fc883712ea 0x18ec31287ad0f5e) (w 0x23f43d885010f32 0x2f54292473b8f4e 0x174c2ea83fd0026 0x941fc499b8c76)) (q (w 0x22420c80b506c6 0x266c15182ad0eee 0x1d943b18735119a 0x167400984cb1632) (w 0x140430787a6804b 0xee4019873097ab 0xa8c14e823f0b12 0x1cd446680991336))))))) (q (q (q (q (q (q (w 0x1d943b1879f144a 0x1eb458c80250eba 0x2f543cc80130996 0xca012c7b10b3a) (w 0x1e7e00987318f5a 0x2dcc3d980250f69 0xdf43db838911fa 0x1e7c26d84dd09be)) (q (w 0x4a012c0130f5a 0x1cec3da479f8a4a 0x943cf83a50762 0x13743d684db06fa) (w 0x9600984df0f6e 0x9400984dd1849 0x4c3d680330f5a 0x5bc56584c8804b))) (q (q (w 0x116c0918b0e8e77 0x474090879c9337 0x34007879c9597 0x2c3e3d680090f5a) (w 0x5242148a230675 0x1bba511c4c70982 0x2254007800d0012 0x3c00481d497ab)) (q (w 0x32263528912990f 0x1482503c249140d 0x294c1804c8b92ce 0xb5c29481fd17e2) (w 0x323662081d294a7 0x323e08580f90f4d 0x324641d82491091 0x254a649c64316ed)))) (q (q (q (w 0x3256006800f0012 0x325e36c81c50021 0x3266006800f0012 0x326e0e281c30eed) (w 0xa7264ec64311c9 0x3ec4294c9f84c6 0x20fa650c7a30fc2 0x328e64787a101f6)) (q (w 0x32960dd81bd0f11 0x3252653c00d0021 0x2436a4c959106 0x32a6448800d001e) (w 0x229a5a4cb490d19 0x179a655c84d03fa 0x18f431c4cad8836 0x2e260a78b88995f))) (q (q (w 0xc1a658c0270359 0x77205dc0bb05aa 0x32ce29d822105d6 0x228a65ac947133d) (w 0x244c4248cb783fa 0x16745f84cb9851e 0x1f1c2798aa49977 0x157a65ec4a910ea)) (q (w 0x1dc0d14cbf8426 0x330e03b87e49983 0x2b72662c4cd0da5 0x57449d4cc78bf6) (w 0x9d41314cc9835e 0x134426686da84eb 0x33162688cc49997 0x10ea1dec59d0779))))) (q (q (q (q (w 0xc4c32c4ccd81d2 0x18643154ccf862a 0x59c58f46198ba6 0x56e0ad89c299a3) (w 0x161a4e1c0851459 0xf1406b4cd38e3e 0x335e62c8adc99ab 0xd2461384d50f8d)) (q (w 0x336e04b8a3899b3 0xaa0aec15d12ed 0xf1c1fb4cdd878a 0x55c0864cdf8102) (w 0x338e1e28ad699c3 0x32ba672c14f0f8d 0x1a32673c59d19a6 0x158451f4037806e))) (q (q (w 0x16d41e08596947f 0x33ae20c852499d3 0x13be29084ef083d 0x6aa676c0611275) (w 0x2ecc49d41ab821e 0x33b2677c093011a 0x33b6067829d17c2 0x26da678c355136d)) (q (w 0xd8c1aa8cf3865a 0x33de61087c699eb 0x33e643a8149029e 0x205267ac35119e9) (w 0x2a9401a4cfb8816 0xce44e5899e99fb 0xa7414f823f03e6 0x34060f9829a99ff)))) (q (q (q (w 0xd4415a82b1136d 0x1a5c1274d0399ea 0x13441d085ab0db6 0x175c2ea8335088a) (w 0x198c4728b770cfa 0x1a3420481570e6a 0x4c4388aed195e 0x93e31e887310ca)) (q (w 0x21f2222c37709f1 0x328c27cc93d062e 0x251c2228cfd0f4e 0x93c67c83370d8a) (w 0xaec15c887b0f0e 0xb5c14188750546 0x93e429883f0fca 0xc1c03781f30531))) (q (q (w 0x8fc3d38ca30c12 0x198c3e383351a06 0x1a340a789050d6e 0x4c438863f15da) (w 0x21f214cc83f05ae 0x1bc0cf46098c76 0x111467e8ca319fe 0x33e419b86c90cc2)) (q (w 0xb5c43a824f0532 0x93e429883f0fca 0x340214cc35119e1 0xc3c536830104e6) (w 0x25340d3469786c6 0xd443e34cf18672 0xac43c389b7036e 0x2732682c2b50572)))))) (q (q (q (q (q (w 0x18943e38697029e 0x1a5e3f28cf510a6 0xcdc31d81951591 0x24f4357894b10fa) (w 0xc3c16b86971946 0x1f941278d0506c6 0x6ba0cac853107e 0x23e2127c14919de)) (q (w 0x43c4e7893b03e6 0x16ec0d8814901de 0x2dda34bc0991272 0x4c438840909aa) (w 0x3bc4e748f98c7a 0x26448181b103e6 0x214c12789390d2e 0x1b144a384f8849f))) (q (q (w 0x6bc0778149066e 0x93c3d380990362 0x214c41f82d7032a 0x8ac04c829e832b) (w 0x13e6083810c849f 0x1a8a34bc40b1549 0xbd40a0813d0046 0x2d344ce402385e6)) (q (w 0x27c601489f0939b 0x147a677c23f1a01 0x110c2ba4cf59222 0x180c0a48b748aeb) (w 0x214a5bacac115da 0x4a682c83f05ae 0x30044704d0789be 0x33b40d74d098026)))) (q (q (q (w 0x12b420f4ced8362 0x296a685c5210a46 0x6b40d784c5004e 0xb5c5764a5b8292) (w 0x26da687c83f1a1b 0x21fc15a82b106a6 0x2f145f44d11832a 0xd6443f4d138472)) (q (w 0x343a68bc1951a2b 0x1f1c0a7887d0c86 0x214c00988711a2e 0x344e68983629a1f) (w 0x343c3f2809919d9 0x98c6804ced9a22 0x35c4a383c5060a 0x25c0cf893b0d02))) (q (q (w 0x53c67f806f0122 0x1f1c0da8ca310a6 0x1e9c18b87e506b2 0xd4c1ab89b711ba) (w 0x21f4688819510fe 0x1904634419f907e 0xd5c12789b699ff 0x21fc0cf88c506c6)) (q (w 0x33b20cfcd11032a 0x65443f819f09be 0x67e2048b76832b 0x15ca127c357136d) (w 0x15ce2a685510736 0x1adc16a80bb15d9 0x158465640bb8d1a 0x284c1f4837c85ab))))) (q (q (q (q (w 0x136c20e4a138bca 0xb5616382d499db 0xc02680c2c71959 0xc1a687c31503ea) (w 0x2dd2688c2910332 0x316416b8a570996 0x4c429883f10fa 0x2dd643f88710c7e)) (q (w 0x21ea670c15519c1 0x1ff62cd859d0ffa 0x25b227cc10309f1 0x90412381fb03ea) (w 0x23dc3fe887892db 0x291431584290996 0x23a4510875d0bea 0x1ccc19a82a30d8a))) (q (q (w 0x148a3fec63b05ae 0x106467587a71002 0x1dc2848787062e 0x197c3fe819d0336) (w 0x21fc43a863b18b2 0x20fc43e82d70fca 0x166c2938a628337 0x31641e285970b32)) (q (w 0x21f416b887f0c76 0x66c11f824910f2 0x20a441f885316ea 0x92432f419b832a) (w 0xa3c5888304833b 0x6bc0d6806f01de 0x197e18783028a13 0x25ca3fec06f051d)))) (q (q (q (w 0xa8c0d8836301de 0x2006148828b00de 0x1abc0d7894b0fed 0x924148880100de) (w 0x275459883068fef 0x1a7434f894b128e 0x110436784309003 0x17d4522870b0186)) (q (w 0x296430189a503e2 0x6b428480ef0d5e 0xa8c3fe45098292 0xc3c07783630362) (w 0x1fdc2848a6b139e 0x142662c82d710fe 0xa8c4a3865f06c5 0x197e19a87330d8a))) (q (q (w 0x52443a815119ed 0xc4c0f883ba8d9f 0x43432a86510e16 0x197c12382410d9e) (w 0x6bc0d6806f01de 0x200c43988650292 0x2a2431043bb85ae 0x14845b48487154a)) (q (w 0x23343ae8a450996 0xeec4ea86c511d2 0x197e31d887510f2 0x107431084ad1511) (w 0x1484291887b090e 0x291431584cb0b3a 0x1b1447488cd0eba 0xb5c43a8249066a))))))))) (q (q (q (q (q (q (q (q (w 0x2004284441d8c76 0x7d432f450985ae 0x2e420e850903f6 0x21f462c887f107e) (w 0x1ccc15687868173 0x2dd220ec06f0112 0x20a4429819b0172 0x2f1443d40b9832a)) (q (w 0x17cc2ba85f68337 0x26da284c74703e2 0x15d61a9835711ba 0x197e18283170f4e) (w 0xa8c2b085630335 0x5400d828f0a9e 0x6640d987e48337 0x1cce037814901de))) (q (q (w 0xa2c14882a30cbe 0x2a3a145c2490672 0x91c12083130336 0xcd46878301060e) (w 0x7f4401887310ca 0x1b0c145887905ae 0x2ec4a586a50d6e 0x7f4560868d0ede)) (q (w 0x66e1a9824e8177 0x1e9c14782a30ae9 0x2bc418383170e66 0x17fc2f9424f85ae) (w 0xa2e38581dd03e2 0x19540a883590f8d 0x90412781fb0516 0x67419a8d0f048e)))) (q (q (q (w 0x1a9435b82d713aa 0x2b04346894b0c06 0x200c43988650176 0x654414883f10a6) (w 0x21f432180130172 0xa8c14740bb90e2 0x1ec03c865482a3 0x14263868508849f)) (q (w 0x1f9232fc4250a45 0x114450947339946 0xc0c4b28ca28e8f 0x21d44ea86c5128e) (w 0x1fde41f87e519f2 0xa8c2ba84df14b5 0x5240d7806f051e 0x1ff643a89648aeb))) (q (q (w 0x1acc468857514d5 0x15d6414883f0602 0x21ec359c4170bcd 0xd8c0cd8239083a) (w 0x1bc0a4869b0546 0xc0c07781b1035a 0x20fc19a86c5128e 0x3cc32a441d8fee)) (q (w 0x251c51083030516 0x19542ff81dc8d37 0x1b144ea86cf0776 0x92412382410d36) (w 0x200c4398865083a 0x1e9c3fb887d107e 0x7f40fd81f50ffa 0x20a43fb883f0aea))))) (q (q (q (q (w 0x107611c86b28777 0xeec18b89650f4d 0x214c43a887d1a0a 0x2ec05c8195107e) (w 0x287403083a28173 0x9f42cb40bb8b32 0x92419a419584e2 0x9f62948ce684e3)) (q (w 0xd721ddcc430535 0x132c545435d8546 0x1a6e39585b08aeb 0x1a94489806f0361) (w 0x2b04514858a8d9f 0x1c742b9472b8a52 0x295c5ed8adc8ae7 0x1fde27085228e3b))) (q (q (w 0x244a3fecaa50a3d 0xc32400c2491602 0x259617781e70046 0x25ce05c83250531) (w 0x25cc1b182c10531 0x2e4192819a92e7 0xd8c160819a9427 0x17ec3eb4a139426)) (q (w 0x296e2bc8cac94b3 0x566327867702b1 0xd961b2836908e5 0x280a327c09717bd) (w 0x25c15046778122 0x2a2603b8a1094c7 0x74a580c0770ef1 0x123c4584b3198a2)))) (q (q (q (w 0x2dd628b85150812 0x116c65181010f31 0x2f7e0068c86978b 0x265a621c0e10db5) (w 0x2be436d499783fa 0x134c26786da990f 0x33de0a78b0c995b 0x187267cc249006d)) (q (w 0x329a682c53b0a6e 0x632653c009001e 0x22aa272c4e501d2 0x22b2687c85f1226) (w 0x1a841484a6594ca 0xb161628a5a8d43 0x4fa52dc56f0bad 0x63268bc45108ae))) (q (q (w 0x3c36c418d9176 0x1b5a68cc00d0012 0x346e0068009001e 0x205c44b886b12b5) (w 0x23a43ae8a44912f 0x178c1408a7a91d3 0x347616b8a6a92b7 0x24aa341c683063d)) (q (w 0x6e43e1492b8b3a 0x34860fe8c329a3f 0x68a0a8c15106c5 0x123c4704d23829e) (w 0x217c63488609a4b 0xd4c6314d2790b6 0x6fc3bc4d2986ae 0xd4c62b4d2b8372)))))) (q (q (q (q (q (w 0x1fc2697c3571a5b 0x53c25b4c7398e6 0x34c643087d50fe6 0x22aa699c6690fe9) (w 0x1e5269ac85f0492 0x7ac1644d37855a 0x29e43bd41eb83ce 0x2cd442f4a799a56)) (q (w 0x2e942a08bde966b 0x34ee2a080649a73 0x1e1a63cc8db18f1 0x21ec3e3887f11f2) (w 0x34fe0db87c89a7b 0x77a672cce510a5 0x53c01b43cb8796 0x350e54487869a83))) (q (q (w 0x35160de81b90f2d 0x35143cc81c30f71 0x35262d987f89a8f 0x29268dc8991a35) (w 0x1e1a052c9050cde 0x329a337c7a7038e 0x71c3bc4d4b8f16 0x346264dcc9b0f2e)) (q (w 0x1e126a6cb0f0386 0x127c45a4d4f80ee 0x13543ea4d518f6e 0x355603b81a49aa7) (w 0x355e45984d50fa5 0x356615e82c71a35 0x35526a9cd531169 0x1dc3bb4d5581f6)))) (q (q (q (w 0x1f926adc1a31502 0x1e62660c7871982 0x1dda6aec1bf038e 0x357e6ae877b037a) (w 0x315a4a1c3251285 0x1f326b0c9bb150e 0x35366a68b0f0386 0x21fc43e8c590c59)) (q (w 0x81610f82049ac7 0x1dbc58686f71611 0x1bdc486421f81f6 0x2c12486c76f1422) (w 0x2e9e5d38b09878a 0x18742b08a690bc1 0x3596265821e94d3 0x243647283fd1219))) (q (q (w 0x87e2ba81bd043d 0x1922bac491037a 0xd5c3708d678b66 0xf226b5c6111ad3) (w 0xab44694a1d943a 0x12e2469c0770812 0x53c4b144b986ee 0xd545ac496389aa)) (q (w 0x34c669888ac96b3 0x21da6b6c1650985 0x300466bc87b19ae 0x2a1c4594d6f90fa) (w 0x296446b87ce9ae3 0x218c12488ae9ae7 0x1d2c3ae8a689aeb 0x17ec47288db07fa))))) (q (q (q (q (w 0x21fc43e8c011ade 0x4bc28186130c22 0x22c26bbc575037a 0x229c4568a6504fa) (w 0x16745cd427d916a 0x1e3c3c887950f0a 0x35ee309887c9af3 0x35c44584d7d893e)) (q (w 0x1e445e488d69aff 0x1f1a6c0c79311da 0x361626a8d838692 0x21845328b7f0fa9) (w 0x29be46d8a6e96ff 0x2cea6c3c35305c9 0x161c2cd874f06e6 0x14a42658a2907fa))) (q (q (w 0x2a2c56088e50492 0xd2c6b3885310f2 0x18341ab887510ee 0x6f414186130c22) (w 0x15d46be8d770aea 0x362e2b18a6e9b13 0x1f1c0ff84cf1681 0x17344b9854d0a96)) (q (w 0x10241ff8bf10f0e 0x14a42028a290d86 0x2b043b788e51516 0x21dc43d885310f2) (w 0xff45d3497390e6 0x184c4b98ba791ca 0x35f414186e1037a 0xd2c6c485750c22)))) (q (q (q (w 0x30dc36445759aee 0x2d6c1928c1292e7 0x35de2bc8a7a986f 0x29a26bec1e50586) (w 0xff43a5875d0932 0x127c3fa8c9d11b6 0x1dea534c5750fe6 0x29a46a38d5d186e)) (q (w 0x2b72534c575025e 0x1fc430887ed0932 0x15d43f9849f14d2 0x30de1ac8d4694d3) (w 0x35761ab86ad176d 0x166c6ae82c30bc9 0x35ac3f78a0117e2 0x35763f687e10506))) (q (q (w 0x7741538a0917d5 0x17f42ff831b0da6 0x2b742028a6f0bf2 0xf5c6ae87f10ac6) (w 0x327454583fd0996 0x29a43f487d90fc6 0x28a446d872f093e 0x1fcc30887ed1582)) (q (w 0x29a40978c370aea 0x30de2818c8094d3 0x346a2bac57514d2 0x12da534c35106aa) (w 0x29a45d587d312e6 0x25ce459885f1156 0xd446c4c35517a9 0x1e2c1a88ca69b1b))))))) (q (q (q (q (q (q (w 0x363e0df8d2b194f 0x1926c8cce51981 0xd441aa8c631a72 0x296e52d85d49a73) (w 0x1e4a55fcabf1a61 0x67e4588d53033e 0x192184c5630611 0xb0c4dd8c6118f2)) (q (w 0xa0c1a8836306aa 0x29e41418ba698f3 0x1f5403b8d229b27 0x364424788610f26) (w 0x364c3428d2394f2 0x1741e4468598f2 0x2e3a638cc7104be 0x1a16309860d0d0a))) (q (q (w 0x2d6c1b182bd18e1 0xa0c34286130c1a 0x234c3c646858c22 0x229442d88a91146) (w 0x1e442ce8bea91a7 0x1f3a638c7950f1e 0x216c45488a312c6 0x31945d14963914a)) (q (w 0xef44514c799156 0x1dc21dec8a51152 0xba41e985a50856 0x2fc45c085f30c3a) (w 0x14a42fd8a870e56 0x2fe460087b50492 0x1e8c3db87b10f5e 0x236c3a5879b0f4a)))) (q (q (q (w 0x2fe656086031452 0x244c01b81991219 0x2ec46c7848f0492 0x1a9462b82991b1a) (w 0x343a6c9c3550d1a 0x234c63880770612 0xa0c6c982c304fa 0x1a3435288db0e5e)) (q (w 0x14a41de48d38546 0x36345d889bb1976 0x2d6c4858d5904fa 0xd441b1835511a6) (w 0x28a446d875d0506 0xbc418648d39582 0xec41da89ed0286 0x14fc3a48373074e))) (q (q (w 0x2eac0d142f1932a 0x258c6c080770612 0x3bc1fe881505e2 0x3644691890d193a) (w 0x1d2c397828314f2 0x2afc484866111b6 0x140c2ba8bf911a6 0x1a14308861305f2)) (q (w 0x218c6ba8d4085e3 0x2a2c4b98d7309aa 0x1f4a1dac8db0e96 0x1d2c1da81b91ae6) (w 0x135443f43b591b6 0x258e24787c71ac6 0xbc45ad890b076a 0x1d745fc88d3157e))))) (q (q (q (q (w 0x1844342861311b6 0xbc62ba850305f2 0xed63dc84d518f9 0x1a161a88c1906c5) (w 0x1a143f88c1115b9 0x18443f687f30932 0xbc43fa83b505e2 0xc841aa8b0e85e3)) (q (w 0xbc42ba8327064a 0x1a1663b8796876b 0xc9c3db87b5076a 0xd64178c57505e2) (w 0x234e67c87b0876b 0xf1430983c91609 0x1b8446983c98c22 0x19840d1806f0c22))) (q (q (w 0x53c6a282831212 0x1e8c3cc83b50f2e 0xab41c248d38aea 0x25ce1608d18870b) (w 0x1bc1e449ed86a6 0x53c48486610346 0x1b841da88610faa 0x2dfa55fc2830c22)) (q (w 0xa0c55f868d0cc6 0x123c5d34abf876a 0x2e9e5098d9096ff 0x1b84484866116fe) (w 0xed417886130506 0x1ac25bfc611157e 0x283c0a787d10a52 0x92438746b18292)))) (q (q (q (w 0xfdc3c7878d0772 0x68a387c06f00ee 0x321a387c70f0d62 0x1e142678077080e) (w 0x1c3c3ff88510f86 0x101e1eb83fd0996 0x2f545d886b119f1 0x101c485835706a6)) (q (w 0x2a2c4728d050996 0x180c3098ba7091e 0x2b043a586611452 0x18445bf88db1212) (w 0x234c1da82f1157e 0x1f341ab89ec880f 0x101c0dc8d2b06c6 0x234c19383b505e2))) (q (q (w 0x132c1fe8d5c880f 0x28a46088a8b11ca 0x101c17886111582 0xd5c1a98c6a8d63) (w 0xc243f9470f86c6 0x1fb43f888db0e5e 0x1dec53c86110d62 0x234c19384070e1e)) (q (w 0x1ed2178c2f1076a 0x16743b043b58aea 0x1dc2008c86880f 0xd141a38c548803) (w 0x122420087931216 0x24241ce86611af6 0x354c3ea8a8b16ee 0x21b440d889b113a)))))) (q (q (q (q (q (w 0xe761da82f10692 0xe740dc83490fa9 0xd24342439d85e2 0x15d43db839d05e2) (w 0x350c247890c876b 0x15d60ea85988803 0xf145af80d70056 0x2a2c47284cb07fa)) (q (w 0xf145898a508d0b 0x123c3e38c5910fe 0x1a1646d875d0d0a 0x1354358c7cd1a31) (w 0x26ec4db848f1516 0xbc41a48347068a 0x355a469c613073a 0x2a2c4728d810812))) (q (q (w 0x34f2486c8db0e96 0x27b6281890d091e 0x239426583fd18b9 0xc3419f89631516) (w 0x3bc53d822f0af6 0x236c20086850eba 0x184437082f10692 0x7a40f28613073a)) (q (w 0xc9c46982c31216 0x234c48589ed076a 0xe7417883490c26 0x19f2117c611076a) (w 0xd2453c433f91da 0x25ca1cec2f1045e 0x1f341b18345068e 0x8bc1ce81b90692)))) (q (q (q (w 0x8be17883b5064e 0xff4204802b0021 0xbc41a5822e873b 0x2c22117c2f1186e) (w 0xbc637082830c8e 0xbc21dac59b00c9 0x1006308822f0c26 0x1a9451d806f1225)) (q (w 0xb0c5d88bd50d1a 0xd441b183550546 0x22bc39588a88c8f 0x2d9c26a83b91aea) (w 0x15fc30e837314b2 0xff440a89950ac2 0x23943a584cb1aa6 0x140c60088db1516))) (q (q (w 0x191c52686859936 0x8bc30884010c26 0x1ecc248887a8803 0x1de420487d28c8f) (w 0x234e6058878902b 0x258e3d1849110a5 0x1b5a12fcaa104bd 0x31c4184837f0e2a)) (q (w 0x269437b83bd08e2 0x18e4560876f0e6a 0x9f42818c011ade 0x49412f8ba50506) (w 0x8a418680ef0242 0xd5415186110c1a 0xd441b18b2105ca 0x10041178283188a))))) (q (q (q (q (w 0x127c18487768e2b 0x67c46488cb0e6a 0x140c308890d0c72 0x67e38a8c9b0802) (w 0xe163ca83851165 0x2a2c47284d51029 0x22cc62383848803 0x1c560908b22870b)) (q (w 0x1b746008cc70da9 0x1b5c4a886130c22 0x140c5ad8c4502ba 0x2056117819f0e2a) (w 0x254436c8c770db9 0xc3408e85bf1197 0x86415e835f05de 0x2054526861106c6))) (q (q (w 0x8bc141819f0e2a 0xc340148abc833f 0x18441a8836305ca 0x205608a81b1188a) (w 0x20541b1896512ad 0x354465490d822a 0x205452686110432 0x6c402d890d1856)) (q (w 0xa0c0cf8115035a 0x10041c240d5845e 0x67e64d85031802 0x2bc05983af0091) (w 0x1b746c586d68093 0xbc434240b38daa 0xbc61aa8d608433 0x315c630849f11c1)))) (q (q (q (w 0xc841878355161e 0xe1606a8325064e 0x18441928219045d 0x86606a8327070a) (w 0x300410c82f1033d 0xc3c28186110c26 0x35419283270642 0xbc43098c00833f)) (q (w 0xbc64ec822e8433 0x16402482bd1ac1 0xbc4465807f035e 0x67c10c87151802) (w 0x140c1178321064a 0x184c06a830f064e 0x16608b899a8093 0x32ca06ac1151595))) (q (q (w 0xbe45e2419f8396 0xbc61608d588433 0x314a1c2c37516e5 0xde45be44019122) (w 0x20560148b9e8d0b 0x29420c5c32d0315 0x19045f548cb8c7e 0x8e0f3802292e7)) (q (w 0x2832184c6410611 0x23c4ee499b9882 0x28362808a9493bb 0x25b2179c2f312c9) (w 0x14044c64965839e 0x14e629c869a92db 0x2dd227fc4ff11b1 0x14a456d44fd89fa)))))))) (q (q (q (q (q (q (q (w 0x23662808af88d37 0x296a052c1bb0149 0x70406f498d8c76 0x29361ba8c1681bf) (w 0x1d1a3edc63d0fb5 0x17c57347479882 0x1ac42ce88ca94a3 0x2f5468d89bb18c2)) (q (w 0x48408e81d49197 0x22c463c88a4823b 0x21ec632880894b3 0x1b62404c7b31162) (w 0x23ac03f80d50386 0x35638a81af035a 0x9c528811d03ad 0x5c40d781ad11d6))) (q (q (w 0x75e1178049023b 0x75c0928b4b0091 0x9dc5ef4049845e 0x75e1a58048824b) (w 0x13144b485c5168d 0x2c7a13bca8b0996 0x77a528ca8b0996 0x5bc0b582e518de)) (q (w 0xf2c2cc4a5b83ce 0x1834172830d0416 0x4840ef420b83ce 0x9dc0b7816b14b6) (w 0x1241ab822f03ae 0x6bc0a4803684ef 0x2ec45ea80890492 0x75c11782771642)))) (q (q (q (w 0x1241ab83530506 0x300408a870084ef 0x361a380c363090e 0x4540d6830d0192) (w 0x8a41198c9b1332 0x296e1b183590582 0x2f5408a86cf0d19 0x9dc52d8d4d1762)) (q (w 0xd4c1ab82a30e02 0x8bc281835906c6 0x9de14181d70092 0x3400484090021) (w 0xd5c4c38d1b001e 0x1b3e54588e50996 0x2fc40a485ed0675 0x17340d786631452))) (q (q (w 0x2243468ac111ca 0x2f546928a6f0492 0xd5c68d8bb118ae 0x140c60086cf1426) (w 0x1b3e1ac8d4c8bdb 0xc8419385ed06ae 0x8bc13b830f064a 0x82a13bc1d70092)) (q (w 0x2c140b583cb0242 0xa0c3068a5114be 0x2241e4420b845e 0x97c1058b211a52) (w 0x1c040eb827706ae 0x1241418503045e 0xa3c0f9830c8417 0x2bb4352806f0596))))) (q (q (q (q (w 0x4540a4868d0362 0x2c845d88d4d01aa 0xd4c151820b14b6 0x8bc141835906c6) (w 0x356024835703ae 0x1844185865d11d9 0x1844059420b91ca 0x158c367820a8167)) (q (w 0x346c62b8c0114de 0xc3c1928321064e 0x8bc281835701aa 0x2dec48940d58092) (w 0x1a3401b86a50292 0xb0c5d88bd50492 0xd5c1b183530546 0x166c5cd86d48417))) (q (q (w 0x18d4007800d0012 0x28a42658611130e 0x34945608a8b0bf2 0x2ec462b89b717aa) (w 0x30041908325061e 0xa0c6b5820b064e 0x8bc02481d701aa 0xc9c1ab86cf0a06)) (q (w 0x35ac10583250642 0x124117828301aa 0xb04603404983ae 0x126309804881ab) (w 0x18aa0ebc59d110d 0x269426b861d0ade 0x2b0452b8319119a 0x82e2fd8a870ede)))) (q (q (q (w 0x1dc2117c5a103b9 0x168c2d2842b05a2 0x14a45f88b810be6 0x288431c871f0bf6) (w 0x2cdc3db425f8ede 0x12645e485fb00ee 0x1e446aa87f084ef 0x1dc59b430b8f66)) (q (w 0x17b63bc87970797 0x1eba367c6110fd9 0x21f2380c78d0796 0x1fcc3c987b50796) (w 0x158c38086ce8797 0x1d2c482861d0616 0xf2c46d868d04ee 0xc2e1e5861119ae))) (q (q (w 0x53c165834317ed 0x356c2fa823f0292 0x2414510845f051a 0x1a343b78a1111a2) (w 0x17ec03b82ad0c72 0x1e643db87b30eee 0x330222fc4950f2e 0x241407b84031886)) (q (w 0xab43468d43014a 0x21ec24d84a100ee 0x21943e387e50f0e 0x117c3d3880310e6) (w 0x29ea052c3cb0616 0x1f841a383451832 0x1f642b087ef04be 0x23f2185c7f50fc6)))))) (q (q (q (q (q (w 0x100e238837f082e 0x28604f835d0141 0x284037841717e5 0x3d407f813500ce) (w 0x18443f6830b0806 0x1e643dc877b0632 0x1bdc33587d90fc6 0x89c2b08d050ede)) (q (w 0x238446d874b0c3a 0x93c0848a108143 0xb7435386a90006 0x17cc1b481cf05d2) (w 0x73e3b78a211702 0xa3c34a82a504a1 0x66432a87770522 0x1524238810901f6))) (q (q (w 0x7441b585290a8e 0x53c3088701039e 0x17b46ad814b029a 0x1bdc470861d0142) (w 0x9dc3a588d1120a 0x236c31c868d0ede 0x295a050c0a505f2 0x198446c86db09b2)) (q (w 0x1e94249848b1212 0x1ddc03b879b0f56 0x1e5c3cc87b7092a 0x2a3a050c0a1092a) (w 0x27c66082a5029a 0x4d4336866100ce 0xc6418d80f701e2 0x200c5438a111212)))) (q (q (q (w 0x1e1c03b886510e6 0x13646b1409f8fca 0x128466080e10db6 0x3dc330875d0936) (w 0x284448488db013e 0x1f1c3f2878700ee 0x21fc401887310ca 0x1eda04fc0a10f4e)) (q (w 0x2a243c240a1892a 0x17b407bc14f1942 0x24243308d911ab6 0x198407b8d5a826b) (w 0x2aba07bc9090bda 0xab43c7414b81f6 0x25ca0e7c2491a6a 0x2432127c59d0ed2))) (q (q (w 0x2b746008277864e 0x222c44685fb023a 0x184444242a59112 0x12414182a50617) (w 0x23ac03f8952854b 0x1c544068715035e 0xd1c1a28c9480ff 0xed4315431b9286)) (q (w 0x97c1b1888704f2 0x3004684861d061e 0x21c440388670506 0x1d2c445888d0bf6) (w 0x215444288db0eba 0x184437080490636 0x1fc152831b04ee 0x12d203fc0490506))))) (q (q (q (q (w 0x77a13bc52515e6 0x286425a845515f6 0x93c43c42a58a42 0x93e43f887710f6) (w 0xc3409084e10549 0x8a41af8c4505ca 0xd8c590827903d6 0xa0c08e807f167a)) (q (w 0x295c5ed8a868453 0xb9647a8808854b 0x1edc623849514dd 0x1ec41e1867c86bb) (w 0x238439a8487092a 0x93c1ae85fb195e 0xd741528d3686bb 0x9f614182e504fa))) (q (q (w 0x9f2172cbf710a5 0xa0c03f8b3d171e 0x8a418786e1023a 0x2a41b142298c22) (w 0x45419389f30362 0x2b7430886d48153 0x1b5c4a88bfd0bf6 0x16fc4ec893b0dba)) (q (w 0x1fc11480a90e2a 0x26dc24a88e08453 0x9f65878c6118ae 0x6c400f80a9008d) (w 0x250c08a8a4d13e6 0x48440a81b08153 0xd762708b0a8243 0x2bcc21d873b03c5)))) (q (q (q (w 0x6bc02f84c2876b 0x11240f183c382de 0x10846768521096a 0xd741af81ef076a) (w 0x2a41b1812104f2 0xec413b43b593b2 0x105c201c5250bd2 0xc8413e82bf0502)) (q (w 0x2a408e83b5061e 0x1fe03f82291286 0x4765378a87188d 0x1ed43f981bb0795) (w 0x2cb43db42298f26 0xf2e0dd8778876b 0x205c455825f10bd 0x121c46b861d10d6))) (q (q (w 0x295c2fd84cb0a42 0xc3c192827c84bf 0x117e3708b8e8843 0x18ac2ce88870c22) (w 0x17ec46d875d0917 0x124445888d1112 0x126e55887988927 0x12863fa81b50fad)) (q (w 0x151e3f881b50fa5 0x18445b283bd0ac6 0x286424384b50c3a 0x132c3a5875d0a42) (w 0x12842fd8a5711b6 0x8a41a480a50936 0x26da052c49300fe 0x15266b08b0f092a))))))) (q (q (q (q (q (w 0x6d452b84951ac9 0x2c3c5db89bb136e 0xd1c1a483450d62 0xd1462b45ed81aa) (w 0x3542f6866d868e 0x2e0a052c07f014a 0x62c25784ad0dd6 0x184444845ed83d2)) (q (w 0x1484685848715ba 0x26ec6308a570996 0x17b45908c571a36 0x2941938345068e) (w 0x3252052c2830926 0x2b74185449386a2 0x22344448c010bf6 0x1fd2185c0491116))) (q (q (w 0x5246bc825f076a 0x19449183bd049e 0x7a42e4835f09c2 0xa8c13c81eb0dc2) (w 0xa0c1b186111642 0x28a446d875d0e96 0x26c448486611582 0x1fc052830b0452)) (q (w 0x1edc2508134849f 0x108415283550fea 0x8a4127830f0642 0x4d603f80a50616) (w 0x93e52b84cb1071 0xd443eb84a1155d 0x1edc43189bb01f6 0x9e412787f510fe)))) (q (q (q (w 0x52a127c9090cc2 0x1edc43187d70942 0xa941aa87f510fe 0x23141b1830f0842) (w 0xc2c4848661049e 0x4d406a807f014a 0x97e0da8aae849f 0x1f541aa835118ad)) (q (w 0x21843f980fb04be 0x354127887d0f6a 0x2944848661026a 0x17ec245413580fe) (w 0x1d74024888d1112 0x17b4164424f91b6 0xa96193836304f2 0xd7c2ce8d3917a9))) (q (q (w 0x342a164c27905e2 0x18ac26582c903de 0xb263ae85fb148a 0x107c178caa50a49) (w 0xc2e68584db09ba 0xa9406a82c91142 0x29446d8283049e 0x29609a832706c6)) (q (w 0x222c44e830b0549 0x4d40248283014a 0x7943068064814b 0x9e424987c880cb) (w 0xc3c330836304be 0x215454380fb1212 0x1f9c18d8c010f52 0x250c4458871111a))))) (q (q (q (w 0xc842a48c56826b 0xb1c04f424f861e 0x306462b8b0f036a 0xd8c1a483450d62) (w 0x4d44a18347049e 0x93e024807f014a 0x304c3dc81c1013d 0x250c03f87990ef6)) (q (w 0x6d41e5425f814a 0x1fc04f82a58936 0xb1c12f835d013f 0x4d41638229014a) (w 0x8a603f80a50092 0x3da04fc09f04bd 0x1ed43f987930376 0x100c212809f10fa))) (w 0xd8c21083550502 0x4d41278229118a 0x27e052807f0092 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677712430),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(9,1835103),(17,815243352043864208),(18,121506236194840),(21,13960298631),(25,125359426871505),(26,15302664408),(27,576512433309696026),(29,132504641192071),(32,954875282531164297),(34,132506252443864),(36,824229107063308335),(44,968361341193633816),(50,8707921650970204160169),(51,16616688715103144019930474951534026758),(53,66498447057536491931697290),(62,163421989087055435124835434502),(63,76170222666431337268494383),(79,76170222666427488977797167),(80,9297843628470816153687),(81,9335151511563212128465),(82,76171182036747952753197103),(84,1085491217536639129),(89,4868231435061663671778987221909560),(92,117660227911766),(93,1058471271925891211),(99,65289816507438526236926088),(104,98416425255046),(106,12282306705),(107,14765605011),(111,386577386038278509654456906192164514570246),(112,123615100178952994481725446),(117,66498742214450520209424524),(118,125359158263965),(134,14351864145614343323654),(142,623991297757370980279977181240),(144,837770698042892423),(146,1067478468093370536),(147,963870386419859607),(149,12618009843415447429145),(155,139103993348301),(157,2973999),(165,708130115437997659825648148505),(168,1360188245690073102),(172,163425615864559321056148537350),(173,87421711753363),(174,87421711687819),(193,1012654900665982928595003260938),(195,121508115734677),(197,123709555024025),(198,68916778546300497022845068),(202,129206173704365),(205,139102583586902),(206,4722848419710780194863),(207,1819518574713471015),(213,716158662683549838),(228,80273610948643),(231,594281947880267333963476230187),(233,8412526042313250930856),(234,94018043199622),(235,8634085101539662078048),(236,124804368777350),(237,837748149664858128),(238,14905419600110310195234),(239,92918531571846),(240,95117554827398),(241,99515601338502),(245,1080963428250927248),(248,194620672491619),(257,10847144907794660253702),(258,10847144912193310744582),(261,21270183533374755555114285081439739929),(266,819750800968704134),(267,1035927981531660455),(268,711652309847171095),(269,1035927981128999046),(271,316941969976567255587170279449),(279,1000289707918863523600560095266),(282,128104850071694),(285,130307833077937),(286,13872496542762679066649),(296,10994736881380184383498),(302,1058448728715903115),(304,1053937981860438154),(305,1053944578930204810),(306,3187027),(307,1026942225639629000),(311,15680218877804174196748),(312,1414189110826254383),(314,1053944578862850186),(315,1013427577862815896),(318,5111697112865043408900341969436728),(319,101716369547318),(322,8620303888645783627377463232553007),(325,67133518578305132504567109716080394274),(330,100067437764751),(332,117659019747414),(338,5829873772406635765791),(340,37783396402912796736938009),(354,132506654679185),(362,16174424169),(366,11289668611578937106450),(368,102266796671155),(369,100067639189650),(370,963872585039945786),(374,15532680958410100195348),(376,1026944424058912921),(377,824258247879999632),(379,1139543212648267957),(381,8053899350),(388,111225640025575111036100625),(389,125359426314385),(397,1085490668049457248),(415,61149356153906950567452909233089814576),(429,1067478470241165512),(430,16175079581),(434,1540282755446235158),(435,181424519471114),(439,14794739153262386675778),(449,1468220762355195910),(450,9298244509318174744777),(453,1135039612953632910),(457,1035945575999684808),(462,61056140988402516739498065),(465,125357882818702),(475,788221204657979531),(477,72846488521905530851418282),(478,940910601039015854707158491238),(481,120960373219467),(484,8670987630426138722446),(488,9335110972568891982024),(490,11437508292489815449622),(494,1026940026280878283),(495,1026942225639669902),(504,139104395952333),(512,1035926882221416550),(515,38690238436166247341867100),(519,125358554357905),(526,1085491217670996137),(527,1026944424327389329),(528,5111697114376606565842442303570014),(536,1522263958689046546),(546,15101247693),(559,1135039063265165526),(561,1035945575596540038),(564,16980386000),(577,896316391606640786),(588,138549069258782),(589,5829873772406635765784),(592,9297870667660967288857),(594,1026940026482163865),(600,9335137998014879834326),(601,32342381569822541354450958),(603,1414189110826229786),(604,1008925627301560472),(626,959353042628714636),(631,8412728726288996737169),(635,1139536064882999453),(636,117570471175457090184601610),(637,132506453704913),(638,871582327928887973896339587089),(639,316941969902744220258676195350),(642,1135036314016211098),(643,1139533857469947955),(644,1010270902270517678032560750642),(648,10551929453568162258958),(653,10671538222),(661,1917155),(662,15705358563),(663,1859799),(664,10551929453568162258970),(668,307042983687456028022492430370),(673,16443400372),(675,8855148809891132743705),(683,1049465718582927530),(684,128106460790951),(693,13208413748962376736809),(695,2535600816102142132265419658395682),(696,13282160193960348811304),(697,1010267275345448851108805279782),(698,8670987639219748421766),(702,131957033582760),(703,128108541313192),(704,131957033337000),(712,130305752514731),(723,16980517089),(724,2535581007851665260734022372622370),(727,4103505916690493054526937070523963172245274690),(728,13429788193594314162220),(733,10671562887),(734,10671472779),(735,10671497355),(738,1080994218401956012),(739,1135037413930541228),(769,3416435),(770,2535600817311215543840439949131810),(772,117656402239574),(774,1859767),(779,316950433453469274220673040416),(780,7708226811946787259666526789640240),(792,8633918497494601515146),(796,28455207006),(803,8855401009271242760281),(804,113643491624267574021652505),(805,14499438098204019736582),(806,118210050646163),(807,127005405601927),(808,14315123789751604543522),(809,3187019),(810,14942159955973048975366),(811,15089733908562725388294),(812,15089887040847405711394),(813,14020102025498623565916),(814,10671538321),(815,132506252443793),(816,3514655),(817,3547451),(818,1860050424959918162),(819,9298244509318241714379),(820,9298167905236373741599),(822,12550733944),(823,7895891089862395871265),(824,102816283967647),(825,1026944424662982859),(826,3514649),(827,96218677321867),(829,3514653),(830,13577366650333239574576),(833,297135834677144667480610062360),(834,8892389116998885998797),(835,14499591230488700059682),(836,14647165183078376472610),(837,132505581207753),(838,28992077918),(839,229255959691314),(843,1026944424662933657),(844,131957033476273),(845,37783396483988588099002415),(848,4722789847075960176654),(849,977373487780929670),(850,3547439),(853,14647165200672710262850),(854,139104060407989),(856,810742502202245148),(857,132506722246832),(859,3547447),(863,3350841),(864,1139543212648317098),(865,3449191),(869,10671538311),(870,711649014735487006),(872,2028448957264014187361744988487686),(873,14942313105852063088706),(874,1035908187906162790),(875,1080944184179867760),(876,702641815480746012),(877,15052993570294320398402),(878,80273610948728),(880,1884387),(882,127008023068814),(885,1026944424931434696),(887,1053922586415644778),(889,3383639),(890,188574029463602),(891,3449175),(892,3514711),(894,4722762847470307696671),(897,2596388618048186536256528225402902),(898,13023964328121953026096),(899,13959258183),(900,6715331001493094449206),(903,1139511871398879262),(904,2974055),(905,129207717478605),(908,1058448728716075162),(910,68006689584340652635512926),(911,3481963),(912,1026942225639637192),(914,1085497268072218825),(917,4722848424660931526698),(918,8892366585804931596456),(920,1013431426220228632),(921,7896026205551489368087),(922,3481969),(923,623994626214575619725585899720),(924,316950433158366410535554383914),(926,1026944424931434711),(927,118211460284617),(928,14094540954),(931,1085489020795486384),(932,623994626214575619725585907912),(934,15772303514),(935,8892393619499203035336),(936,1026919683100868776),(938,100063947694134),(939,7379494858986439647366),(940,1085489020191482032),(941,14056963983500848717912),(943,25569525854),(944,4722929496601989464156),(949,1026944424662982860),(950,1855553423610380396),(951,28186771550),(952,2454431560583041301546289728946210),(953,819754099772031030),(954,2777395),(959,1053958323832209555),(960,123615100291544634567647238),(974,684627416971264024),(975,14497218655),(990,114362766442567),(991,1026944424931295389),(1005,4612194984015461744688),(1006,102816485294234),(1019,15101198493),(1020,132506990731433),(1022,8412728728487953268889),(1024,3947868970543292301326),(1026,125359426871496),(1031,125903880405126),(1032,316949224343168704206558650393),(1034,837770698042761351),(1036,76473450457222095885148360),(1038,10671472667),(1040,113643749973274491781316633),(1041,1666400589724794962),(1042,120960574505107),(1043,111063963394187),(1045,8486322025257252274310),(1046,896312544523829383),(1048,129207381991638),(1049,102815008792718),(1050,14564368538),(1051,114362498277535),(1052,15101296785),(1099,594245071879327059109264850984),(1115,196819561537603),(1116,196819561537571),(1117,125359158403281),(1118,13557637262),(1119,11142049619144025038865),(1120,3383655),(1121,3383583),(1122,1482928),(1123,13758939278),(1124,1035951069798907993),(1125,7707939643711617656605253402067041),(1126,3449209),(1127,3088753),(1128,3481903),(1129,8634085150470546735193),(1130,2596448045819348736855267885908000),(1131,13872496542763753201752),(1133,27717009502),(1134,11812544665),(1135,114359343890567),(1136,4722911482202540408888),(1137,886441239347352598665327599714),(1138,4722803383716452892704),(1139,36574286196931022469922886),(1140,173181470974044),(1143,8855148803293056737310),(1144,3481959),(1145,4722848424660931493926),(1147,15772385490),(1148,554661819743394718282082918417),(1149,1026940026280788110),(1150,15772287174),(1151,4722875446808451612720),(1152,116012033982615),(1153,8633913992245169840270),(1154,3547423),(1155,11142297321521979711530),(1156,28723642462),(1157,11342651537),(1159,8670739917045080899614),(1160,125359426797777),(1161,11142315338119512449038),(1162,123708346867854),(1163,2454451367624186462040841685164049),(1164,101717040799896),(1165,106389641527148872540094481),(1166,127008626122806),(1167,132506990739681),(1168,1026944424864276683),(1169,125359426863258),(1170,139103523578010),(1171,1139543212648317130),(1172,10537107514),(1173,37783212016547851070570576),(1174,123709018415257),(1175,37782916796577929243131933),(1176,16175079640),(1177,118208171557017),(1178,118208171548814),(1179,716157013415608374),(1180,11745353882),(1181,963850593868234838),(1182,1396148323836420118),(1183,86871955701790),(1184,3514721),(1185,16174735529),(1186,132506252411081),(1187,3449143),(1188,120960373448851),(1189,3416379),(1190,2580767),(1191,86322065752122),(1192,1134987379708313724),(1193,1008886590141939808),(1194,837749804301860922),(1195,1135009372759793820),(1196,1135009373028253852),(1197,1135039612953886896),(1198,111063963394207),(1199,139103523578072),(1200,127008023118026),(1201,7896044216647773003834),(1202,247607957310063223079140941863),(1203,1139536065151606984),(1204,16980222106),(1205,1507377),(1206,26599578080272879938953242),(1207,125359426863316),(1208,6789163014883785252999),(1209,13577348635934797389872),(1210,76171219020335037466517712),(1211,87421510361227),(1212,1135024764445753439),(1213,7822338331537795268742),(1214,15101264077),(1215,3383607),(1216,819708464468508697),(1217,2810167),(1218,1292563883072208918),(1219,16980418780),(1220,1139534415347220690),(1221,2810143),(1222,61147023406922231373257586619848196130),(1223,96768768655505),(1224,2547999),(1225,819735405792378934),(1226,9298244509318241714380),(1227,38689426680315922522431502),(1228,824246153252077704),(1229,1085497268004847784),(1230,139103523545288),(1231,1396148323769171990),(1232,1008923976489705526),(1233,2892119),(1234,3416445),(1235,96217939001494),(1236,963867632808181806),(1237,100066833702966),(1238,10671571083),(1239,12550660235),(1240,123709421101208),(1241,1135006074023149614),(1242,139103322210458),(1243,963869287847886934),(1244,14315123807345938333762),(1245,1135006073687965820),(1246,14765211787),(1247,120956950569102),(1248,96217939001483),(1249,127007552839815),(1250,102815008759955),(1251,5132043911673302753455253155807404),(1252,87421577486478),(1253,2580791),(1254,9335137998564904116400),(1255,2176963526167573512214),(1256,3800295021801906585622),(1257,1507501),(1258,172627285434394),(1259,14429708435),(1260,12282224787),(1261,139103322128538),(1262,1139536060721856651),(1263,109413622153383),(1264,16913268865),(1265,123155906568222),(1266,16107962497),(1267,123157517180982),(1268,1008905283852796000),(1269,963865988372881454),(1270,343044507361663612977387262559600820076576),(1271,125908443971679),(1272,1049465169229701263),(1273,1013410532143865992),(1274,14765670539),(1275,13208413754460270542886),(1276,117658348355679),(1277,15532703509397612847192),(1278,1139540463399436500),(1279,11745468558),(1280,1053929181136314398),(1281,96218677321870),(1282,13208332681418425950255),(1283,3984978645767281827866),(1284,139104597278829),(1285,126458870636646),(1286,26296202859679909463449614),(1287,8486340030308973068315),(1288,4722789838828884639758),(1289,1139528365952344150),(1290,819735406262214710),(1291,1040428282691272873),(1292,15101296841),(1293,55011991501157942717718582),(1294,1058472371437617291),(1295,1040456872476901575),(1296,3449203),(1297,8117477183332565794858),(1298,3383659),(1299,37783396483988588098945098),(1300,3416427),(1301,139104060383445),(1302,127007552815239),(1303,11142315338119445266446),(1304,139104060407925),(1305,1630414672786972770),(1306,13392912720395093475376),(1307,132506990543023),(1308,8633913992245169733770),(1309,10671595662),(1310,2941243),(1311,132502963200105),(1312,9335079440223668093070),(1313,15772434602),(1314,208915598876764),(1315,12349415561),(1316,7932847631706153353351),(1317,120960843423946),(1318,132506252288153),(1319,12550660238),(1321,32644945196729962531840047),(1322,119311374639250),(1323,68727597678684),(1324,111834936554358917139660850),(1326,4280113056093288677446),(1328,111225898279992692725645329),(1329,96218677297287),(1330,1053944579064004651),(1331,118211057139847),(1332,131952670908528),(1333,2176968032516785356826),(1334,1135009373095297180),(1335,4722911475605470642232),(1336,123709555384477),(1337,10671538315),(1338,1139544862318485724),(1339,13288718417),(1340,711654512695975969),(1342,3121529),(1343,6715398548333900587023),(1344,10551929440923711389721),(1345,120960373448863),(1346,123709823754385),(1347,563016480183746616),(1349,4722803383716721393696),(1350,139104597278893),(1351,2028404384168011861222355525255174),(1352,2170465435547780508135207559380998),(1353,1139536064144801946),(1355,1661898639633449068),(1356,132506990739625),(1357,13356005721448725102666),(1358,1666395640378646583),(1359,1666385743700254775),(1361,132504708784326),(1362,1026944424662892697),(1363,1139536064144818376),(1364,118211057508499),(1365,68916704763853643288092819),(1366,132502963167313),(1367,86441664356061815668711446),(1369,1630433364417462314),(1370,1139543212312354989),(1371,900821639964467334),(1372,16980386008),(1373,12349415569),(1376,27918336094),(1377,38690238350587407785787421),(1378,4722789853673566847002),(1379,2596448045819939095722619451408464),(1380,4722789852024635015190),(1382,38690090763120168722120729),(1383,13577744960948678787176),(1384,1441849),(1385,15637807273),(1386,16174940329),(1387,132506252296327),(1388,1950088878576943126),(1390,4464634545523806421080),(1391,1026935627563204762),(1392,130307229155533),(1393,13208413754460270772294),(1394,579425458483194356600140841094),(1396,11437373169657520209951),(1397,788210208669253766),(1398,576512433309761562),(1399,15200662114420969373776),(1400,1396148323836420134),(1401,15101239504),(1402,129207717503186),(1403,1418704259755442268),(1405,990879339733221515),(1406,123708816728209),(1407,833266548055834670),(1408,5756032695184325312527),(1409,12282224775),(1410,8670987639222433071242),(1411,14764630043),(1412,1058470169729679498),(1413,16175079644),(1414,4722789838828884672534),(1415,810742502202212376),(1416,466993),(1418,9298240006267967611082),(1419,1135039063265132748),(1420,14020088512500718198876),(1421,842269899086971035),(1422,10671595670),(1423,15772385434),(1425,87421241925767),(1426,82209907469565501607387150),(1427,15772205198),(1428,15771746375),(1429,15101296721),(1431,203423811911730),(1432,8412526041763293757582),(1433,2089335797133173826439968242941962),(1434,8855274904080005603375),(1436,9335151511563212128460),(1437,139104060408020),(1439,7627077366491404415415201427030088),(1440,30226318708690562383929350),(1441,139104060408025),(1442,125359158403214),(1444,4722789847626051567654),(1446,132506990485680),(1447,1135039063265132714),(1448,139101778206877),(1449,824246153117778006),(1450,13652112894997371207764),(1451,132506923581645),(1452,125355601141899),(1453,16174743697),(1454,117661301424274),(1456,12215279762),(1457,842273197286178962),(1458,15772360917),(1459,120960642089162),(1460,129207717511373),(1461,1026944424864219289),(1462,1085492869623152852),(1463,8634040113378721489070),(1464,1085492869623152855),(1467,4722803383716721328160),(1468,963870386017198219),(1472,576524530555273298),(1473,8412728728488557330644),(1474,1612416766616059942),(1475,1697927436652413036),(1476,86441664356074460052430873),(1477,8486511180284925698087),(1478,10671571089),(1479,1135039063265132758),(1480,67705712652168439335567456),(1481,1026944424931369117),(1482,1035947225669828810),(1483,127007553306825),(1484,127007552954503),(1486,14020102025498824941675),(1488,14765703373),(1489,1666395640982986802),(1490,9298240006267967209642),(1492,12617969311018801094687),(1493,8855274911783164182555),(1494,871548477895258300936769241117),(1495,1026919682966675591),(1496,837768498281513018),(1497,10671562899),(1498,842269349062525062),(1499,810742502202261534),(1500,815247750492995727),(1501,111062688153747),(1502,101716571013289),(1503,6862904952982655254586),(1504,702645111263797276),(1505,91819892392071),(1507,118208171581587),(1508,1134986279055695888),(1509,1035927977034801206),(1510,6789199049178161004692),(1511,1026923531257372819),(1512,1058470170803527855),(1513,1053969871657287846),(1514,1053941280395296874),(1515,8412557572458511982762),(1516,8633787863964255625246),(1518,623994626140594960057253593254),(1519,1026919682631098536),(1520,96768768532615),(1521,1711436585663078508),(1522,80274080784414),(1523,70729023428980979902275750),(1524,1053944579802652841),(1526,231453774987314),(1527,120960373448861),(1528,13355929156955920621615),(1529,15772287118),(1530,123708615549073),(1531,837753099548024890),(1533,131957033410728),(1535,1008923974476701785),(1536,123159664853081),(1537,716156463526002742),(1538,5829855740962542395422),(1540,12282355881),(1542,96768768655499),(1543,941344690761965702),(1545,92369581219870),(1546,7969961814928823361671),(1549,10335526995),(1550,1085467577835462710),(1551,819754100107386934),(1552,125359426347162),(1553,1026944424864325847),(1554,1026944424528707788),(1555,1711436585461702748),(1556,1302667),(1557,87421443252359),(1558,15033810990),(1559,1080994218401956011),(1560,837756402579759239),(1561,1612347497450889254),(1562,129207918346382),(1564,8744810635517526139046),(1565,120959836307539),(1566,8375655076012326510764),(1567,96768767614991),(1568,16175112368),(1571,1135033558256984169),(1572,1139505275000307742),(1573,208922041360505),(1574,100615985512601),(1575,8670793970693822570655),(1576,1026919682966675598),(1579,98967590600824),(1580,1135024761962668118),(1581,1058442681200779430),(1583,16913309813),(1584,1135006073687965813),(1585,124806650757288),(1586,1135039055613829232),(1587,12349464745),(1588,113643749955257346237980728),(1590,842274295992426526),(1592,61149599567608196705190767746540240912),(1593,8855148803289835233310),(1594,36574286196931022201479193),(1597,127005338452137),(1599,1008893186338439197),(1600,123157852962846),(1601,1058472918575866025),(1602,4192710258614144095408718211193115768867061794),(1604,15975362285431414972430),(1605,1139536065151566024),(1606,8892141388229699272872),(1607,963853886832238615),(1608,8633913996085943459883),(1609,4464548966684787605536),(1610,1008905284121591904),(1611,47153494062834282639663137),(1612,564555065922452715531917860897),(1613,702645114417979425),(1614,4464548966684519170080),(1615,70729023428980979902038154),(1617,963870386016215063),(1618,1008885483583037465),(1619,774711505421729808),(1620,1035926881885814886),(1621,1035927977906790439),(1622,123314123386407213708361757),(1623,233104854622302),(1624,87421510344839),(1626,1896047882407297046),(1627,8634112112688173015079),(1628,747786514375139103323181146126),(1629,109412398870107956040917039),(1630,8302030247994227081244),(1631,8560329705973257461895),(1633,7895918079570966880271),(1634,122408351372412926619615298),(1636,64683398121143515860746326),(1637,123315045737123898500644930),(1638,7896156809390994923666),(1639,123617129618052973334986786),(1640,129207381745821),(1641,1914089222441812010),(1642,15772385427),(1644,940899114287883687234563219542),(1645,8633913992245169700999),(1646,15772287111),(1647,13959831691),(1648,117570471193471488694116358),(1649,132506923573383),(1650,7896044218846057586715),(1651,4612194984015730294826),(1652,132506923409578),(1653,15101264017),(1654,1085492869623161041),(1655,96768767647783),(1656,28411933665912711857487886),(1657,7896039728446342111318),(1658,1026944424864317652),(1659,38689094481283963267817494),(1661,126458938441933),(1662,125359426732185),(1663,13872496542763753201720),(1664,16175136913),(1665,963866538062061654),(1666,1693423836756484184),(1667,16980353119),(1669,1026944424863801489),(1670,576512433309802522),(1672,6288294709540321106910483858055195),(1673,9335137971073623384233),(1674,117658281279574),(1675,995412625906122888),(1677,1080962878159519856),(1678,265743168031735834),(1679,6862891410292029530143),(1680,13208350699117684908079),(1683,931003453578122858288237723704),(1686,139099765014648),(1687,16979918968),(1688,94909310753731288864063535),(1689,9298167906338033598497),(1693,8671001163215454716076),(1695,8264843959342521901073),(1699,711654513232846881),(1700,1139543212648358057),(1701,810742502202146832),(1702,54408008319310178454085665),(1703,6862837345655286128655),(1704,1134990677303369817),(1705,1134992876058189917),(1711,711652313672720417),(1712,76168968238299674638483512),(1713,14020660520781691453526),(1715,76473450479738993033724076),(1716,9335137998015282233518),(1717,9335137998012329418926),(1718,990907380299702411),(1720,76171181617874152463204408),(1721,931007080355446590338448949276),(1722,9298212957725321977899),(1723,76171219020334484220641449),(1726,1135039612953878697),(1727,9298239938639143043128),(1729,117660294234140),(1730,7896048705403993432150),(1732,1053941280126771306),(1733,38690090848697360352739384),(1734,128654136025194),(1735,6346436645264831029279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bc33081b7155d 0xd4417989090f92 0xc6c3c48c9510aa 0x9e45ad89430fce) (w 0x2c2a07bc32706c6 0x26ec62b8a570996 0x12b45b64135868a 0x1bac5b642298a42)) (q (w 0x4640238147095a 0xd7c0f782f505e6 0x9e409a8a4d16b6 0x12407b894306c6) (w 0x1fc052809f064e 0x27c02480f706ba 0x2cca023c07f014a 0x2d2416d82d100e6))) (q (q (w 0x9240ce89130b42 0x25cc2cd8065110e 0x1e24442872f11a2 0x35430888db0c72) (w 0x22044448855192a 0x12414188671116 0x1752032c3630546 0x1ce2cd86331656)) (q (w 0x2e0c5a18b650475 0x19426f85230a42 0xd4c1b181e906ae 0x148203fc0470696) (w 0x1cbc03984df1686 0x19403f8d1b11b6 0xd8c1a583570546 0x2ca032c04706a6)))) (q (q (q (w 0x261c004800d001e 0x3254587849509be 0xc9c1ab8d2f0336 0x124032830f064a) (w 0x26d2032c04706a6 0x92401b814909be 0xd2c6b58bb117aa 0x1941ab8943192a)) (q (w 0x11c1a980490506 0x1261b28864808f 0x19643c84950f61 0x1ce4b988cf11ad) (w 0x1c1203fcb8711ad 0x22b43c984fd0812 0x222c43e88b51162 0x16742fd8072813f))) (q (q (w 0x22244438885014b 0x4746b840b3911a 0x214c247885481ab 0x21dc24a87ae81ef) (w 0x93e2fd87b6826b 0x217c42d84950149 0x21743d1885310c6 0x1edc0a78a80814b)) (q (w 0x2b742ce8c590fea 0x17ec457425f92e6 0x35cc1de8add04be 0x1674050887e84bf) (w 0x97c032813512e6 0x2eac54087f08143 0x1984050887b0f66 0x2424397874b0eba))))) (q (q (q (q (w 0x1eda050c0a511b6 0x12546b140a5948a 0x147c26580a5814a 0x1cbc3ae85d707fa) (w 0x4d6243856311b6 0x22243d4820b0f91 0x27b44338807111a 0x9645d2420b9802)) (q (w 0x235c654425f868e 0x12543158763119a 0x26ec68d8b0f0b3a 0xd1c5ea89b718c2) (w 0x17ec03f42c9868a 0x217c42d859d17ee 0x1fe42e885310c6 0x1aec18e814b0931))) (q (q (w 0x2f2417582af0d0e 0x34146b9822318b2 0x236c3a5811d15ba 0x158c45c89090cc2) (w 0x2b8a111c76f0d86 0x1e64557852908ca 0x21fa157c4950f2e 0x1941578c59173a)) (q (w 0x1b0c46d875d0446 0x19648486610ede 0x1ecc3f8814b0fa5 0x19841de806510f6) (w 0x1fc46d89090eba 0x2182032c2c90142 0x1fcc07d866d19ee 0x19443e87d50f6a)))) (q (q (q (w 0x19b203fc45f00cb 0x1b8415a825f0592 0xc3c1928d608143 0x2844628363068e) (w 0x123c4fd40a19802 0x315c63084010ec6 0x26a468d8c951196 0xd1c15a834504be)) (q (w 0x1b84050832706c6 0x18441a48331185a 0xc8413e40a1808e 0x88e15882b5061e) (w 0x30041058c9b0165 0x1ed40e1809e8167 0x2cc4458d530faa 0xae415186e1171e))) (q (q (w 0x21543308aae8167 0x27b448487e70f92 0x1e2469f87e68417 0x354c04f427d94f2) (w 0x2e3c13e820b1116 0xd7c17980ef022a 0xac430886e10166 0x196a04fc2a30572)) (q (w 0x222c45a88ad1aa6 0x236c6bf875d023a 0x9cc14086e10b2a 0x84414d40b39802) (w 0xc3c19382730166 0x27c462836306be 0x318456e8400813f 0x30041a88d1b18ae)))))) (q (q (q (q (q (w 0x184415882b5013e 0x10042478adc8167 0x29a464a8c5718c2 0x18440598d0306a2) (w 0x2ce04f82b50562 0xd5408ec3270841 0x27c05988c506c6 0x27e0238c2d0142)) (q (w 0x25ca050c0470001 0x97c5ea859d152e 0x346c15186e10802 0x184413c8345056a) (w 0x28415a866d18c2 0x11c13c83451366 0x184412f82c88143 0xc9457f8c3d18ae))) (q (q (w 0x23141b18347064e 0x20da050c0470142 0xff413b8525074a 0x1dc2059c56315de) (w 0x187426c84d70b4a 0x22ac6328a450c56 0x205c43588b30fa6 0x1d741de874b0166)) (q (w 0x148462588b28167 0x1ee209ac487026a 0x19424d81bb0382 0xef463881350166) (w 0x117c46d872f0eba 0xae4158835f05ce 0x430882f9056a 0x27c05082a3008e)))) (q (q (q (w 0x1b745dc85bc80cb 0x70403f89d90242 0x1943ea87b50f26 0xae415a82f906be) (w 0x430882230562 0x31d2032c0470142 0x2c3c68d8c5718c2 0x1941a882990802)) (q (w 0x430882b1056a 0x12bc1334065808e 0xff42918525172a 0x1fe2b188db15de) (w 0x2eac059c1b71619 0x1fc3e987910fe2 0x1494607814680ff 0x1fb450780b28243))) (q (q (w 0x121c03f87cf0f1a 0x3bc08c81150242 0xd7c0f782f505e6 0xc9c15882b9056a) (w 0x1004630871c80ff 0x1fc1a88a691366 0x184415882b5013e 0x19402380a10002)) (q (w 0x1fcc0db8cf680ff 0xbcc3ea80ef022a 0x218462b879306a2 0xae4158806500fe) (w 0x11c0508001056a 0x132c3af80a480cb 0x1fe06a84870a42 0x52a052c09913fd))))) (q (q (q (q (w 0x198405287f3036a 0x1ed443087d51212 0x4741aa807f10fa 0x11c0508001013e) (w 0xd8c193830f118a 0x3232032c61100ca 0x250c00082bb118a 0xa0413983ba80ff)) (q (w 0x1fc0f682bf0002 0x21fa032c04700ca 0x1eca04fc88d091e 0x138429040a18a8e) (w 0x153400e8b40814b 0x3560da87c88167 0x32a208ac4cb0a41 0x346c630861f0ac6))) (q (q (w 0x19630980648233 0xcda08ec6e30705 0xd2c0324121829e 0x43098046826b) (w 0x1ee40e0877a808f 0x20da0a5c2a50936 0x1b0c1fe8ae306fe 0x158c397876f0bae)) (q (w 0x346c62b852911b6 0x100415182b517aa 0x1941ab835306c6 0x313c2ca420b808e) (w 0x18e439a89730b36 0xa8c15a8d1b18ae 0x82c1a983630802 0x11c03283570dc2)))) (q (q (q (w 0x84611f83348417 0x315c65484951b15 0xd5c58789b71a36 0xc3c1908327064a) (w 0xa6a105c0650416 0xad4103822397ce 0x325410f8b0e854b 0x32b210fcbb7136e)) (q (w 0x88418e84050d7e 0x14542ff88b70a9a 0x235c2b18d8b11ca 0x32a464a85291a0a) (w 0x1ac45ea8d1b18ae 0x1b0c46689091282 0x123c64a42af8ede 0xe72164c9b718ae))) (q (q (w 0x132c1e28a1d01ae 0xb6e37088e51516 0x22c443d848f1111 0x3de07b886085e7) (w 0x325458781bd043d 0x29e4157421f976e 0x4bc1b183590572 0x32a46c5821f061e)) (q (w 0xbe41528c9518ae 0xd5c1a9820b026a 0xb6a09ac065008e 0xd8c1ac82b914f2) (w 0x82c09a8d8b061e 0x325468d8ca918ae 0xd4c02383571812 0xd5c1a982c900ca))))))) (q (q (q (q (q (q (w 0x4d60238c0900ca 0x236c57783fd08d1 0xa8c47f420b8ac6 0x2c3c1fe832706c6) (w 0x82c24384950a4a 0x315c6548563026a 0xd5c6048d1b136e 0x184c023806506a6)) (q (w 0x82e0f98a38826b 0x11c1418ab500fd 0x11e3088065026a 0x31c203fc1bf1235) (w 0x228a09ac56314c2 0x87e09a88a9067e 0x131a157c1d51749 0x1ef216dc3c702de))) (q (q (w 0x2c5406b431b87fa 0x25a41be431d878a 0x132c3814321870e 0xc9e26484c70852) (w 0x4f219fc4eb0989 0x1b721aec1410d46 0x57436e435f82e6 0xe7640c837c86cb)) (q (w 0xed66b382730d81 0xe761bb840d0739 0xfca1ddc6331399 0x16c23143bd89f6) (w 0x106c66f43cb80c6 0x100e01a80128803 0x10863f7850110f1 0x117e1e28adf11f9)))) (q (q (q (w 0x18dc65d859d1469 0x124e2ee88c48917 0x200224dc48b12f1 0x21ec2108077055a) (w 0x126a27ec7e5029e 0x28244b9449b98e6 0x131463983530a86 0x2894683872f1072)) (q (w 0xee4513858b0fea 0x27e44f780130746 0x18443f6852913d6 0x126a2a3cb030fe2) (w 0x30c427083591072 0x9243f885630a8e 0x1fb429489eb0fc2 0x18341e484210c22))) (q (q (w 0x33f42808799092a 0x27e4009844513de 0xec13b449b9606 0x33aa2a3c013082e) (w 0x1f1a2a4c839168a 0x13f42dec48b1a2a 0x158c2a48787055a 0x21dc429887b0a52)) (q (w 0x27bc67e85470936 0x10844f5861113f2 0x4c222860d0792 0x24fc61843c99606) (w 0x1fd41dc8d07098e 0x31cc2b1848b0966 0x122e3f082490fe2 0x1584324830f1029))))) (q (q (q (q (w 0x1c8c15188cd0bce 0x105c1dc858b0966 0x924294848b15ae 0x14043f087ed0f32) (w 0x1bc4f5861113f2 0x27bc67e83c9010a 0x122e5818013088a 0x13f42b182ad0b79)) (q (w 0x281a24dc42110f6 0x27ac42987e519ca 0x4c20b85e50b36 0xee425982a30fee) (w 0x92424d8ad7082e 0x21dc42987870a52 0x27e400984210916 0x21403789eb0c22))) (q (q (w 0x1458483c91606 0x2d9401a43c98c1a 0x25c51c8bf31222 0x1400983c9041e) (w 0x29721e4cb0313de 0x187422ec45d08c2 0x12642ce82850ea6 0x18dc500834b12f2)) (q (w 0x1fb42b189eb0842 0x14043f889f90c22 0x1ce22e807288c3 0x118658184610791) (w 0xb72245c34b0791 0x11040628b550eea 0x17c45d18b1905d2 0x1d4c3a187650c3e)))) (q (q (q (w 0x25e462c859d050a 0x21ec29485630916 0xbe431b846110ee 0x10841e4833113f2) (w 0xa1658189eb0c22 0x15ec1a283470011 0x105c1a587490cce 0xf244f7828515ae)) (q (w 0x4c581861119f6 0x150c1b98a92850b 0x18d459d8341069e 0x1ca16ec9ef1a0e) (w 0x12642ce85631402 0x184428087f10fda 0x14a42b1873880e7 0x25e4039887710f6))) (q (q (w 0x27e431b8c2f05ba 0x4c3088cfb0842 0xa7c1518a63047e 0xa1404b83c9041e) (w 0xd3c00440739606 0x105c01d82b70e92 0x298c14f825300e6 0x33ec142820f012e)) (q (w 0x2c0c4f780130c22 0xd042cc403b8792 0x104456f860d078a 0xf2401d83c50056) (w 0x184c0098b0313de 0x14f40f68d3a8057 0x1ce614880e8077 0x1b32107c09915d5)))))) (q (q (q (q (q (w 0x1fb2142c93b0a02 0x1fc21a7c8770a02 0x19921e4c87b0a02 0x235c473874b08ce) (w 0x28c430e446188ba 0x1c8c1ab88cd0b8a 0x1e6412484950b16 0x18dc2808a010fc2)) (q (w 0x14a424d44678ac6 0x20e423388530f0e 0x11144f7834b19fa 0x27e421083c90026) (w 0x35c1dc8d0713d6 0x119e01582851a0e 0x27ac233869b12f1 0xd3c1e489f90842))) (q (q (w 0x122e1ab85c488cf 0x182c1ab82a5001d 0xa9624586351676 0xb7c1a18c2f05b9) (w 0xa94009844502e6 0x4c22289ef1a0e 0xa96233802b050a 0x1404500849908c1)) (q (w 0x1d745f142dd8ac6 0x14a42ce8a9b144a 0xdfc4608ae288c3 0xcc58c83f30eba) (w 0x14a400980d70996 0x119c1dc846088cf 0xa944bc82dd18b2 0xd3c4f7842113f2)))) (q (q (q (w 0xa9601582850792 0xf145c78d0701ad 0x1b840158285054a 0xb7626d843a854b) (w 0x118600984c9098e 0xa9400583c70796 0x3032152c6130056 0x1cd456743cb83e6)) (q (w 0x235c1dc8753172a 0x167431b8487144e 0x1c1c47344678ac6 0x225462f8529144e) (w 0x317c2ce8ac68917 0x158c31b88951142 0x137c1408b428937 0x12cc41885c48967))) (q (q (w 0x4c22284df1686 0x137c4c384030967 0x5ac41244fd8026 0x13f630984fc8a87) (w 0x151e1bb83e116cd 0x1bbc36a85fb08cd 0x27644a886d70dba 0x1b8427e8b8f0056)) (q (w 0x4c29082a505b6 0x14a422e875a8a93 0x17ec2ce86290ac6 0x24ec36e86ef0daa) (w 0x117631b89510dae 0x11822bdc9d90549 0x15ec22e816f078e 0x13f45c782a50056))))) (q (q (q (q (w 0x184c2a484cb0dc2 0xac2d380128057 0x1cdc29f8666854b 0x265429f874888bb) (w 0x11741d8866688c3 0x105c2928b95078a 0xa94015801309fb 0x15042f0402b8c26)) (q (w 0x148c00942a58a7e 0x15ee21c89488a93 0x16f63b583e51685 0x10cc48845c98a42) (w 0x31cc28087868baf 0x1f822f0c3c9055a 0xf0a2f6c8530a02 0xaa1e1c97b0876))) (q (q (w 0x11d4389402b8c22 0x126c44c44758ed6 0x122c44e449b9122 0x19cc44888991142) (w 0x122e3078013090e 0xac3ef8501107d 0x2c5c307849a8bff 0x121c3b5853d113a)) (q (w 0x105c20585210026 0x126e009854907fa 0x152424d89870b91 0xaa43cc449b8026) (w 0xac05c85ed0a02 0x18dc54b42a98bfe 0x158465f89ea8a03 0x18dc33e85d10bc2)))) (q (q (q (w 0x25e22e4c3c90b3a 0x14042e445e18bf6 0xd3a280c3c90b3a 0x2524142850108ce) (w 0x27d426083eb0552 0x10641fe8aa50892 0x244420b83c90816 0x25e4009854913de)) (q (w 0x108429589f90bc2 0xa1600985210936 0x27bc4888b650a41 0xa1424d80130a92) (w 0x105c259895e850b 0xa142a4849b13de 0xf043b542858026 0x1d3c2da876a8553))) (q (q (w 0x11425382a912c2 0xd3e10c87328553 0xdf2233c2a50e79 0xfca24dc4a7113a) (w 0x1b8458b84790916 0x137426f84670c1e 0x4c29282850026 0x46453e8b1888f3)) (q (w 0x2264450889d112a 0x4660f781e903da 0x224444a85631255 0x2264450889d18be) (w 0x14bc3078b170066 0x137426f84cb082e 0x11e41fe82850026 0x188418b802488f3)))))))) (q (q (q (q (q (q (q (w 0x4c31b8487154a 0x18a43b188cd006a 0x10841c283c90b3a 0x18542f0838911fa) (w 0x132c015863713f2 0xcc26f89790bfe 0x136c26e89ef06fa 0xd623c8013050a)) (q (w 0x2c8a142c4bb07e9 0x261c1e843c98246 0x46437544218946 0x137c265863708c2) (w 0x1cb208cc01309ba 0x2c142cc8ad50526 0x5bc25e8119162a 0x11ec0d881ad02e2))) (q (q (w 0x126c18b852f0c1e 0x128c01a84df09ba 0x9600984a9004a 0x148a08cc1e1055d) (w 0xabe3cf80130dd6 0xabc42280250a45 0x9601580130f3e 0x1ca23cc8050a45)) (q (w 0xdec25a8bb30b76 0x9401a879f055e 0x94253879e804b 0x76408c40738026) (w 0x2d413d806c8233 0x8ac1b140b18162 0x18542af8295042a 0x23f441b80950a56)))) (q (q (q (w 0x1e7c1d883a511f6 0xdd41b980350056 0xfd2012c073004a 0x12dc41d4073897a) (w 0x12a429042159092 0xa56290801284f7 0xabe01283fd122d 0x29b223dc2571055)) (q (w 0x100a245c3631232 0x94009840b0ed6 0x5c40918ae48807 0x20bc04c81af0362) (w 0x183c4488529055e 0x211444a88990f16 0x105c20c8403113a 0x9401a802b0026))) (q (q (w 0x100e44c837c855f 0x29b424dc099149d 0xa8c1568363105e 0x309c3b287350cfa) (w 0x7b444a878b1142 0x106420884030066 0x137c26d84e1082e 0xd400984cb07c6)) (q (w 0x157a201c02507fa 0x6c434c8129005a 0x5841f683eb0916 0x112441a85430982) (w 0xac14a8615096a 0x105c20182af006a 0x14ac01280130822 0x16ec25683c28057))))) (q (q (q (q (w 0x100c15782951766 0xd401284110816 0x6ba015c02b0026 0xac0b884c707da) (w 0xae0128403006a 0x2ce448884530529 0x102c20b802b130e 0xae01280130806)) (q (w 0x6ce09180950365 0x254157c391164d 0x201416d80d70232 0xf1458b853d0dc2) (w 0x105c205802b006a 0xd601280130822 0x275216dc3e50b25 0xa521e1c93d1396))) (q (q (w 0x137c4c3891116ca 0x4c012802b006a 0x22ca012c8db0027 0x1ec2015c6410c76) (w 0x30e42f24035862e 0x18ec31e88b0852b 0x1ea465287e687cb 0x363c64a43eb9abe)) (q (w 0x12ce09180d08807 0x12de00981fd0d41 0x1d3a260c3e30eb1 0x1fc226dc3e307d2) (w 0xac45a450197b2 0x75e0eb88888057 0x14922a4c32d18cd 0x26140d045b58846)))) (q (q (q (w 0x16cc5a645c98026 0x22b432088aa8bc3 0x32543218c568bdb 0x1fcc32087f08bff) (w 0x299432188868c17 0x4c19880010492 0x229c32088a48c1b 0x18d625389668c53)) (q (w 0x1e0a015c3e50055 0x35da1f2c78d03fa 0x75c446463783ca 0x22940fe884a83af) (w 0x125e24b88968c93 0x235232dc8e9066d 0x4c0d046658026 0x69600981a48343))) (q (q (w 0x1462236c01308d9 0x4c28a45198026 0x68e00981a28a2b 0x145a0d3c013034d) (w 0x4c28945178026 0x11c600984708a27 0x11ba239c01308e5 0x4c508446f8026)) (q (w 0x1a1e0098a8a8cfb 0x2aba34cc013150d 0x4c564469b8026 0x1a8e0098acc8d43) (w 0x1a32353c01311c1 0x4c3b7468d8026 0x1aee0098ac08d53 0x18e235fc0131211)))))) (q (q (q (q (q (w 0x4c40846398026 0x1b3e0098ac48d83 0x24ba375c0131619 0x4c00047018026) (w 0x1c0e00988e48003 0x2e02382c01311e5 0x4c5bb47138026 0x1c760098adc8e2b)) (q (w 0x295a391c0130ec1 0x4c576472d8026 0x1cde0098b888e67 0x324a39cc0131939) (w 0x4c657473b8026 0x1d260098ce68e87 0x1f6a0cec0130339 0x4c67847538026))) (q (q (w 0x1cae009872a8eb3 0x265a3adc0131691 0x4c01b475f8026 0x1d860098d0c806f) (w 0x101a3b1c0131b15 0x4c5d644078026 0x1da60098a6e8ecb 0x1223b7c0131585)) (q (w 0x4c02340498026 0x1960098064808f 0xc9a30bc0130c2d 0x4c03f43278026) (w 0x1fe37c84708027 0xd3e651834f0fbd 0x6562db81950bc9 0x86a3bac98b08e5)))) (q (q (q (w 0x27c414e40298052 0x330c3c347778536 0x1e2e1df89608ef3 0x68a3cfc7470a49) (w 0x30c36847a5829e 0x250428940c38882 0x1106321848f0d7e 0x1b460d389050d19)) (q (w 0x4fa3a3c2c30e8d 0x9723dec521030e 0x924367425d82da 0xeac1d288fc8fb7) (w 0x1f8e15688be8757 0x22b2400c5291565 0x262c23748098a52 0x203e5158b6c901b))) (q (q (w 0x148a408c26b0671 0x16d4645441f883e 0x20964a28c8a9033 0x68a417c4df130d) (w 0x1d7c41d483180ee 0x150a41accb910b6 0x1cba2a1c37d133a 0x3ec2374837804a)) (q (w 0x1be42394853892a 0x1a3e34786ba88e7 0xd8a433c41b0bc9 0x21ae12c82bb17ae) (w 0x2012439c8751009 0x21ca211c8750846 0x18ec032487386e6 0x2e4509887f10fa))))) (q (q (q (q (w 0x197c3a385249123 0x1e9c0e18871084a 0xd244db87c7065a 0xb1c1a388c506c6) (w 0x18f402347479122 0x2e4509889190fe 0xd143a3c74710f6 0x14842438698912f)) (q (w 0x25dc03680b70846 0x21fc43e8237061e 0x6d43f289b10696 0xd243e381c310e2) (w 0xb041b1832d0f4e 0x1d1c1a38897136e 0x24ec04180ae8847 0x108c0b6816900da))) (q (q (w 0x6d443887e51362 0x8dc3e387a70386 0xb041b18349065a 0x1d1c1a38897136e) (w 0x1f940d58cc88107 0x1e1c0e287c7037e 0x5a604188710cde 0x31340d5c3490171)) (q (w 0x56c0b4893b00b6 0x7143e381bf0fca 0x20c438866f0f0e 0x2e40c2899882d3) (w 0x6b40d8815f003e 0x1f1c3f281690226 0x21c40e2866f037e 0x6aa0b4c0830f0e)))) (q (q (q (w 0x2db443d8641008e 0x21d42568cbd10fa 0x2940c2c17902d2 0x5c405c41ab82d2) (w 0x6c40d6801f13e6 0x1f1c0db87e50226 0x5a404187870356 0x57c65888328357)) (q (w 0xa64192881482bf 0x57c05c8b530362 0x7040dd87c70fca 0x1e1c00281ab0f4e) (w 0xd64448415f8106 0x27cc3d381c10f8e 0x21ec0b480830f0e 0xc941b182331286))) (q (q (w 0x1e9c0c2818a8357 0x1f940db81bb0f8e 0x5a404187870356 0x2a40158064830b) (w 0x6dc0e087e50f4e 0x61414c819b0f8e 0x1960b480830f0e 0x1e9c4e289af1275)) (q (w 0x1f1c0db81c10fca 0x1e1c03280b90692 0x632032c15f0106 0x15e42f34083814e) (w 0xd141a389b6814f 0x57e38f86388153 0x18f40b4c0250ed9 0xa414d41858b3a))))))) (q (q (q (q (q (q (w 0xd2c43f4029853a 0xd8c16080a88317 0x1bc52780b8831b 0x66c0c687788337) (w 0x2e20cdc8290172 0x18f40c541ab831a 0x1e1c156875f046f 0x20fc05c819b0356)) (q (w 0x18946b1419b9052 0x148c26580250eba 0x121c18986988357 0x21cc17d8521131a) (w 0x24443c3843d055a 0x21d443288030832 0x1cd441f81ab07fa 0x8dc414819b0c72))) (q (q (w 0x66e05c818b0172 0x360a0d5c34b0171 0x21fc0c6878711f2 0x19405c819b0356) (w 0xfe41df8a1e831b 0xb8a0cdc40f07ee 0x102428b423781b2 0xc9625785b48533)) (q (w 0x2ffa211c32b19e5 0x1a6426584870a42 0xd1c211887d0e5a 0x21fc0c6830f0172) (w 0x84c531418d8356 0x21f434c818a8847 0x21f2337c521090e 0x132c33747479632)))) (q (q (q (w 0x21e41a5887f0e8e 0x62c66c88708cdf 0x1d7443c80b90cde 0xcc44d4466f804a) (w 0xd8c3a3c0b90506 0x19be0c6866f061e 0x19be337864110f9 0x2a45d28c830dc1)) (q (w 0x19bc1a382590696 0x63605c85cb031a 0x2e2337c4cb1875 0x1d1c50b876d8152) (w 0x1e1e05c82590ef3 0x1d1c31b88c5136d 0x2e43c3877904a6 0x18540d5818d10f6))) (q (q (w 0x1d1e18b86a68c6f 0x21fa0b4c63b02d1 0x2e438a81ab1b0a 0x105c43883fd00ca) (w 0x33420d5c18d10f6 0xb0c05440ed81da 0x63443d85e70172 0x15e43b640a98356)) (q (w 0x6360c6887b0152 0x21e469086c30d51 0x153c1bf88fc8edb 0x15843b6863911e2) (w 0x21dc41f81fd0152 0x18dc41481ab031a 0x2a4304818a8153 0x41c07040a98172))))) (q (q (q (q (w 0x185a05cc1a3034a 0x213442089a109aa 0x62e4f087c1109e 0x18ec42784df13cd) (w 0x2c2c4f3418d909a 0x21340c686411096 0x6ae2248520831b 0xa3c14881cf1669)) (q (w 0xf3e1e78366839f 0x14b43a7858d0725 0x2a3a1c9c52f0a7a 0xce40268015048a) (w 0x1afc33086eb0346 0x1b6a026c6bb1296 0x1c52296c489091a 0x264a297c63f09aa))) (q (q (w 0x1fc35f460982d6 0x185e396884e80ff 0x99a31bc5fb0e45 0xfe42918525074a) (w 0x14a4452472387ee 0x108625384208edb 0x9720afc15f0b15 0x18cc2e3425d96c2)) (q (w 0x2b6434645c78502 0x1e1e16b86ce8ef3 0x285a090c94d0241 0x260c49e47a7856e) (w 0x15c03647c788e2 0x2ea02bc0b5016e 0xf1445e406d878a 0x5041d987208177)))) (q (q (q (w 0x12bc1e843b3827a 0x1dd428844ad895a 0xacc3a847218216 0x1bd637a846e9007) (w 0x1bdc3438c1b08dd 0x14042e948158d52 0x2222280c7f10fea 0x9642ca45d38c8e)) (q (w 0x288410f8a588c8f 0x87e31c86a90e6a 0x2152414c2bd06c5 0x1836532860d0c86) (w 0x1742419c2b906c5 0x24e241fc3970736 0xe4a432c0991392 0xf0420683bd0ab6))) (q (q (w 0xe4e1b8837716ae 0x1a6a0b6c16d1381 0x190462b41218242 0x2444234455b9a36) (w 0xac47b8b3890e3 0xddc22984510892 0xac4f2895f10e2 0x2792228c04703d2)) (q (w 0xd5c015487189be 0x21ce01586411a5a 0xd5c01583531a35 0x21d6015887390e6) (w 0x26ea228c451008e 0x224662b88778c76 0x184402384fd13c1 0x1e4a27ec4510c26)))))) (q (q (q (q (q (w 0x17fa44bc7890c86 0x22de1ab88a186a6 0x114427e80471286 0x11e22884fd0b4e) (w 0x11461a288770cd9 0x11b227ec4170549 0x123c28a446d8852 0xdcc2198a9290ef)) (q (w 0x114c2de8b82917f 0x22b2460c52108d2 0x150409248cb891e 0x30ac2df86ee824b) (w 0xddc34248cf9766 0x1d9631f87648d0b 0xa621f8c4e707e1 0xfa42a342998c8a))) (q (q (w 0x151e31d882087d3 0x22fa228c34b08a1 0xa944ba464586f6 0x1d3e152874e9043) (w 0x1992154c4170551 0xdc426d46658c86 0xe4e1bc839289b7 0x1dba203c63d080d)) (q (w 0xda406148bf8c7e 0x976005825c8187 0x87a09ac6430269 0x19043b1421f8c86) (w 0x136e1bc84da8ec7 0x16f231bc63b0c6d 0xcac004451d8a3a 0x123c33245bd865a)))) (q (q (q (w 0x22f41ad83f68ccb 0x162409d829086b7 0x23560b889228277 0x23663c986410f21) (w 0x236e430863b10c5 0x23863ea86410fa5 0x239642f864110c1 0x1ea2473c70310a9)) (q (w 0x1a8206acd4701aa 0x1ea4445831701f2 0xa2474c8410fce 0xadc401425584aa) (w 0x23ae1a8827c9007 0x4962c981250b31 0x31a476c37f0a9d 0x11c05440438086))) (q (q (w 0x23d6214846e91e7 0x23e6089801f0361 0x61247dc7eb0615 0x1fc43fa87ef0932) (w 0x23fc4878bbc91ff 0x2edc115823917ba 0xd141a382b91066 0x61247fc3310506)) (q (w 0xd2c47f49098bf6 0x342c192826691ff 0x13ba133cbf519d6 0x13be57e8c250ed6) (w 0x259a486c7eb1009 0x7a41968aa50086 0x13c427684f503ce 0xb0402080568087))))) (q (q (q (q (w 0x15e12480368083 0x1daa053c2c3014d 0x2cc2a544ed8d0a 0xc5c02387c08167) (w 0xf5423744f18f2e 0x15321eac6f312fe 0x216a342c2270442 0x21223cbc85d0a52)) (q (w 0x123c381490f9796 0x24661248906922f 0xeae5b283ab06f9 0x94248dcaf70671) (w 0x32c451d42518d2a 0x11741fb469582c2 0x15fc1d889309257 0x1dc3f8457d8afa))) (q (q (w 0x1be4237457f8f22 0x237e01388de925f 0x33e06980cf0e99 0x11ea49dc6431159) (w 0x1c8223dc0050122 0xa2a4a1c37f00de 0xba414549458da6 0x18ac2ce85ab0ade)) (q (w 0x1874113856d198a 0x1f143dd87cb0e3a 0x1d743a584cd0bf6 0x19043548a21004a) (w 0x11c66787c08517 0x1274665862b0b56 0x1f2c012875d0516 0x17ec32087c50f76)))) (q (q (q (w 0x253634c87d48517 0x28845aa818503e1 0x943a58c690d52 0x33144dc870b04ca) (w 0xa2c4a6848f093a 0x1f143e584cd09a2 0x1f243ea85fb0c82 0xa2e39687d4830b)) (q (w 0x2da43e84185830a 0x2a94254862b0b3a 0x1d7426587cd0a42 0x6142fd8641004a) (w 0xa2a3e5c7d50516 0x13c434c8487022a 0x4560c287d50f96 0xa2e29186970a41))) (q (q (w 0x48c02c81c70021 0x8fc19d4059823e 0xd441aa800e8677 0xd1c11c81d289e3) (w 0x8e66208363118a 0x1a5e5b88ced1849 0x157a3e5c8371319 0xe2439283f30b1a)) (q (w 0x1636674837d0aee 0x1dba392c48f0ec9 0x2014114476f8c76 0x1b45844229949a) (w 0x1e7e3cf8522906f 0x29d24a6c3170609 0xf7c292495f8776 0x1c8e20b872292d3))))))))) (q (q (q (q (q (q (q (q (w 0x156614f855907f1 0xf141c7809707f5 0x15662ac85e692e7 0x16524bac3891545) (w 0x1dda2a9c5e30aa6 0x10b42fb49778bb6 0x1ca408686ab05a6 0x173c2d885390e4e)) (q (w 0x13c00c826d044a 0x30cc148875b0736 0x18e4478868d0d4a 0x57c1e986bb0c06) (w 0x121c3a3426d8a52 0x10a462584c485a7 0x1be40d088530292 0x1afc0da875d120a))) (q (q (w 0xb4c3e080250d1a 0x5ec52242d3808e 0xf44127871c82f7 0x25843d787b50f5a) (w 0x1dac25384870782 0x27f2127c4a30f5a 0x2b8c4b3883f0b36 0x1cbc47887b70166)) (q (w 0x9431c85fb0bfa 0x1eac32085630e3a 0xf34253848708b6 0x1ed425187ad0ed6) (w 0x166c2fd8168885b 0x1eb41ce874f0f6e 0x10b43d941698f6a 0x129c3d7852902d2)))) (q (q (q (w 0x128c3d689110ed6 0x128c488878b0f62 0xaa20b4c7ad0ed6 0x93c3d942a989b6) (w 0x5a41e089610552 0x128c3d6876b1222 0x93e189877082d3 0x1482154c63d0e65)) (q (w 0x5a429281690e62 0xe76677833482d3 0xb5c35b866315e2 0x10b616b819c8783) (w 0x1a3a29cc6430f69 0x16c616b8787160e 0xb5c3b081910d41 0x17d40a48c1a8b9f))) (q (q (w 0x17ec16b87610e5a 0x1e8c3da86a91442 0x18fc02387a10692 0x17d63d483590f6e) (w 0x16fc1e489d70f39 0x1ea42fa8d471936 0x1fcc39c87e68beb 0x14e629c87a88bfb)) (q (w 0x1fcc3c981bf1115 0x18fe02386148c7b 0x222a355c6430a31 0x1bfc2b085150c46) (w 0x230c0f9855f119a 0x14c42e4837f0d02 0x353a2e4c0d512da 0x2c04375867d029e))))) (q (q (q (q (w 0x169c44346238cfa 0x299431d8d751276 0x22b2393c8ab0506 0x1c9c1a588af0c76) (w 0x1c9c2e585ec8e4f 0x1836141860c8bdb 0x17b412485a711c9 0x7a444847278696)) (q (w 0xb0c20e472983de 0xd1401583471122 0xb0c44847318e4e 0x1cc41b189d30056) (w 0x1c9c46d8727068a 0x27822f6c5ed0492 0x17b62f6860d0696 0x11c42586411099))) (q (q (w 0x1edc31d87b48c1b 0x1cc61dc83fa8e4f 0xfe23a7c93b110d 0x18ec426475b80de) (w 0x3e40b44771909e 0x153c38885888f17 0x1dc602387708e23 0x21823cec41d06c5)) (q (w 0x2bc23d5c8550c86 0x23444a389071622 0xb5c19a86c70d8a 0x236c2f6877103fa) (w 0xd8c20e8450907f 0x10764f0883f068e 0x18ee454863b114d 0x11461a384511afa)))) (q (q (q (w 0x20fe02382290915 0x20fc1a883551121 0x114431d8d7d1882 0x236a20ec9e1083a) (w 0x105c1fb445185ae 0x15f44108522907f 0x10744f082c3082e 0xe1420b84788afb)) (q (w 0x107415f87290afa 0x15f62d3841d93c2 0x17fa450c5c11141 0x236e2f286ad04f2) (w 0x236a450c0a71142 0x4ea400c2c31002 0x15842cd854f0e0e 0x1b0c40085e70bca))) (q (q (w 0xa4434e869f1452 0x17b44508a0b03fa 0x11c20e89e70e9e 0x1ab42ff413b8afa) (w 0x166c1ab8a990a9f 0x14a469085870ac2 0x1a7434f8a290d86 0x17b450581fd0522)) (q (w 0x1dc02389e70e9e 0x15f420e89e3112e 0x153e3fc854e8d3b 0x2832356c35904f9) (w 0x1eac16b86ad15a2 0x8ec30780a90696 0x11c4f383570a9e 0x225c03b813b0d3a)))))) (q (q (q (q (q (w 0x8ee2be841d13c6 0x17fa2a7c3530839 0x219c2e0854f15a6 0x107411d82c71a02) (w 0xdfc388423b8afa 0x1bc1fb83f90772 0x166c50581fd0276 0x179c2f280a70ac2)) (q (w 0x11c4f3874f0bda 0xcd209dc2c30afa 0x153e16b8c33147a 0x282c5c585c18f56) (w 0x279c2b085790696 0x294c3d54579808e 0x10744f3874f0696 0x282c2cd857d008e))) (q (q (w 0x279c46e8539062e 0x190c2bc85e3008e 0x15f42f6841d0e9e 0x8340ef45e58586) (w 0xdfc2a189dd17a6 0x300408087ab0f8e 0x179430780a90696 0x17b432183170af2)) (q (w 0x14e402389e70e9e 0x261c161823b11ba 0x4ec209840d083a 0xee4511413b8afa) (w 0x161c2c4846f0bd6 0x1b1c364871f0df2 0x4043d582d7066a 0x183c17d834b1802)))) (q (q (q (w 0x1d3c2a287f90b36 0x237429c804713ce 0x1c7c559420d8586 0xcd42b086c70bc6) (w 0xb0c29482d70a9e 0x8ee02389e70e9e 0x32ac11d834b0f55 0x11c09d820d1416)) (q (w 0x22dc20e857d0bda 0x22da09dc41d0afa 0x1702106c41d0afa 0x1584505834b03fa) (w 0x11c4f38a990ff2 0x4ec106874f0b8e 0x4ee2f6841d0afa 0x8364f281491249))) (q (q (w 0x148c4e3840b13c9 0x261c50c83570a42 0x137c09d89e50056 0x4ee09d802b13ca) (w 0x7bc0f481ed0ab5 0xbee16883368477 0x11c448832f13a5 0xc1c1a284508827)) (q (w 0x1a5a20ec9470ee2 0x183c0158b7109b6 0x1a7c20e81010152 0x1dc439381ef008e) (w 0xa3c0378722883b 0x7bc46282a3083a 0x19043d9441d8056 0x4ec26f82f688a3))))) (q (q (q (q (w 0x10761a9841c85ef 0x136e16384250f3d 0x14e62ec85db0f3d 0x177429283a504ed) (w 0x150e2af860f118a 0x4ec0f78af30b19 0x14e42a1858f0926 0x7f431d813b03e6)) (q (w 0x124e17b841d0ee2 0x183c46285df04ed 0x1dc40fe863b0aee 0x107417b8493123e) (w 0xd5c2ad42f790ea 0xd2c6b3441d85ee 0xd5c09d828318c6 0x224220ec2f7083a))) (q (q (w 0xbdc197841d13a6 0x105c3cf42f7808e 0xcbe01582f70586 0xf4220ec4510f69) (w 0x2864290859b1456 0x90403484cb04de 0x142444d865901be 0x1241818311062e)) (q (w 0x251c51081cb03f6 0x4044e7867b0df2 0xb5c36386c90d8a 0x83430789d50152) (w 0x11c15182c111b2 0x189410e81e90b06 0x10741a588e50a8a 0x35241ac88e10c1a)))) (q (q (q (w 0x12609d82f7065e 0xd8c106830f0785 0x183c05481010c1a 0xd2c47281e9008e) (w 0x3524024860d083a 0x12609d82f7065e 0x183402489d10c51 0x7a41a588e5041a)) (q (w 0x542034c32f05ee 0x29ac363830f11a2 0x6c403782d713aa 0x1a407780f90c16) (w 0x7a41a588e5041a 0x1834024862903fa 0x35a2034c2f7065e 0x1a420e40df8696))) (q (q (w 0xa0c197804901be 0x12b429040498276 0xac11d88750086 0x2092021c13b0092) (w 0x293401d8967101e 0x12414185b30696 0x10a034c13b0086 0x1ca2021c0490452)) (q (w 0xb0c46e404983da 0x1a4024804281bf 0x1a616388668087 0x4ec4f08d49116d) (w 0xed20a8c04313ca 0x279409d82830696 0x544370804313c2 0x4ee3c58c8e8087))))))) (q (q (q (q (q (q (w 0x17fa0a8c3bb10e1 0xd5c26f815103d2 0xd2c689415186a6 0xd5c0a8898703a6) (w 0x876021800106a6 0x198439b80990c15 0xa7c11f83390d92 0xd8c106822b177a)) (q (w 0x87447088e5083a 0xd6402388dd031a 0x5444c381d30696 0xd4c021800106ae) (w 0xaec15a887282a3 0x546021800102a2 0x27820c6c23912b5 0x54401582bb0f3a))) (q (q (w 0x104a106c0430002 0x54401582bb118a 0x8a410680430002 0x544015804913c2) (w 0x183c23d835e8057 0x126037882a8087 0x1ed444582670f25 0x22740da81b9036e)) (q (w 0x6943f941518faa 0xa6a106c06f0132 0x25c36e889d179e 0x129210eca030cee) (w 0x21f43da81430e82 0x36444e810b01f2 0x4f43da41438196 0x1ad4330820d0376)))) (q (q (q (w 0x3440658143060e 0x1fcc5de83430596 0x7cc04587930132 0x25c36e8173045a) (w 0x81c42686771406 0x964065c66d043a 0x81e46e87b48287 0xc34194832317bd)) (q (w 0x3ec42687b505be 0x836077889d0216 0x1b6c3ea81510171 0x22c406d856501c6) (w 0x17cc2f484290886 0x152c17f85610bee 0x1bc1bf83ef0aa2 0x1b7440d889b10da))) (q (q (w 0x1ed40778091012e 0xd2c45a40b981f2 0x10d4555421d8b3a 0x87445883bd081a) (w 0xa4c44e80b907e6 0x213407c87b50086 0x1aa451086c30c26 0x166c1dc86bf0cc2)) (q (w 0x18e438f858707a6 0x183c453852902be 0x25c36e820d10fa 0x2643f982530122) (w 0x8fc0a188ad052e 0xee45dd802b0196 0x183c453852902be 0x83443e86130086))))) (q (q (q (q (w 0x8fc04c87f3115a 0x1b74065829704a6 0xac0a18091012e 0x1fcc0dd82068087) (w 0x1fcc33e80b98f26 0xd340a841438056 0x10c0a18bdf0cfa 0x32c04582530526)) (q (w 0x1bc44e80990fe6 0x363c5db40438056 0x54601586be8287 0x1de2103c2b318b5) (w 0xac3c382d70512 0x87660287f2841b 0x1452116c02b0a31 0xac31042398056))) (q (q (w 0x99e015861c8477 0x1752137c02b0c3d 0xac2e842938056 0xb7e015862e852f) (w 0x145a17bc02b0c55 0xac289430d8056 0xc8e015862c8623 0x1a1a194c02b0cf9)) (q (w 0xac350432f8056 0xd7e01586a2869b 0x921dac02b0df9 0xac35340258056) (w 0xf0e0158b3e8777 0x1aa21f7c02b0d19 0xac35d440d8056 0x107601586388827)))) (q (q (q (w 0x1b3a21ac02b0d81 0xac37544518056 0x124e015870288f7 0x1c4a256c02b0e09) (w 0xac38a45098056 0x13fe01584fe8a27 0x67228ac02b0e65 0xac395419d8056)) (q (w 0x14660158d048a2f 0xda29cc02b0ebd 0xac69340378056 0x153e01587608a87) (w 0xc9a2adc02b0ed1 0xac25b43278056 0x15de0158834896f 0x1322bcc02b0f0d))) (q (q (w 0xac0af404d8056 0x15f6015887682bf 0x1b422c6c02b1029 0xac03f458f8056) (w 0x1406015850080ff 0x1a3a2d9c02b11cd 0xac3ed45c18056 0x174601587468b8f)) (q (w 0x15a2eac02b11d1 0xac48d40578056 0x176e01587ca8bb3 0x9b22efc02b122d) (w 0xac169426d8056 0x1796015861885a7 0x16c2216c02b0859 0xac2e745b18056)))))) (q (q (q (q (q (w 0x172601585c88b9f 0x1032015c02b0c45 0xaec0c645e9928e 0x17ae2f48306831b) (w 0x15e22f6ccb50819 0xb5c1a645ff8292 0x10742948cd28c17 0x2174256885a8c1b)) (q (w 0x18762b18c328c33 0x20ea30fc06f14ed 0x188642e885b1a42 0x188e3e881b90fdd) (w 0xcba2e3c2d70b8d 0x1f7c23488410372 0x137c42046298f82 0xf7e0d483de8c57))) (q (q (w 0x18b642283a51339 0x29cc03980950c11 0x18b442288bb07be 0x211445d84870c52) (w 0x132c426872d109e 0x1f7c49b87a080e7 0x210419781b90386 0x1cc396884f0c6a)) (q (w 0x121c2658845109a 0x22fa039c7c108b6 0xd2c30b43df8386 0xbda304c4cb109a) (w 0x18a615d85e30b36 0x1e0c1c68a1507f1 0x212a316c3fd0812 0x213c3aa871d16da)))) (q (q (q (w 0x121c42284a30696 0x183c423884d0c12 0x18be26a872c8c13 0x18ee42686398f82) (w 0x210431d834b109d 0xdc41e846098c12 0xc642b743d186ee 0x1a6417b826709ae)) (q (w 0x20f43fd87550e5a 0x1d2c42687c1090e 0x213a31dc0250eba 0x148c425863b0a3a) (w 0x12a40b484a316da 0x12e228ec84500e6 0x9341e744b986e2 0x211c487860d0b0a))) (q (q (w 0x26e4329841d0e3e 0x9362c1883d1086 0xe5424384930c1e 0xf3c47e8848879f) (w 0x121c24983fd074a 0x1614053890e874b 0x1dcc5b288491672 0x2a3455383530772)) (q (w 0xe941be84530866 0xff45a1859b0972 0x213c26584d3099e 0xf7c19784930e3e) (w 0x20ec2438845083a 0x21040e1812f0c12 0x212a053c7c10a3a 0x24d413f8a1b16b6))))) (q (q (q (q (w 0x7143ef878306ae 0xe9611c83110372 0xf3e287896b0525 0x124c31684050499) (w 0x212406b827f079e 0x166c2dc83e10b86 0x133c1f8884b1686 0x18bc4278073074a)) (q (w 0x213401286ff0e5e 0x29c3d084a5079a 0x182441d851d1082 0x1ce3e08487108a) (w 0x2ce422985c51675 0x172c5d083ab06ae 0x29e03984cb108a 0x415d85570bcd))) (q (q (w 0x16242c28c91121e 0x166c42483b90b22 0xe965258b66849b 0xd2c20e871f049a) (w 0x212c2588b4300e6 0x132c2818073014e 0x29e243822d07fa 0x29c126c0250dfd)) (q (w 0x2ecc2df8992814f 0x1e843c183cd9856 0x6e40e181c50fbe 0x29e3e080a7079f) (w 0x1f0424383cf065d 0x211449040a7814e 0x29c42084df074a 0x1b2c4c943df80e6)))) (q (q (q (w 0xfa4552834f02d6 0xf7c26280631686 0x210426f83a5108a 0x18e0778073014e) (w 0x169c4c48af51671 0x1be423784291182 0x21145a183e902a2 0x210426f80a9090e)) (q (w 0x18e0318073014e 0x8544c980930001 0x235402d814902d6 0x2da442281b1035a) (w 0x1e0c212884a814f 0x135c0338c850a46 0x6040bf82f70996 0xc6409881ad0292))) (q (q (w 0x1e8407a80ff0266 0x213441e87fb1086 0x132c053406781de 0x21140338aa5148a) (w 0x198c3ae86790f82 0x1d2c133822707de 0x1cc0548755004a 0x18c427884d0d32)) (q (w 0x212a033c0ef090e 0x8a442480a79212 0x3d6552884516d2 0x1cc4228067069e) (w 0x19e031884f109a 0x21340318639109d 0x1cc42280f481ff 0x213c42680ff1082)))))))) (q (q (q (q (q (q (w 0x54c061413180c6 0x19642b888110702 0x4c43d083190c76 0x1b6c369883b0e36) (w 0xbdc26584d91506 0x20f43fd8843148a 0xfbc331875d0f82 0x1fc1cd8699044e)) (q (w 0x943a5884d04ce 0x11bc21584290eaa 0x1be407f884100ce 0x121c031884f02a2) (w 0x1e8203fc0730152 0x19c426875505a6 0x18c42780ff1082 0x1fc3ef80730152))) (q (q (w 0x213407f884101ea 0x21140398063109e 0x12bc3df828a80cf 0x692039c84500ce) (w 0x29fc2e681bb164a 0x307c15a884b0f06 0x26ac17b8363183a 0x99c03987a106a2)) (q (w 0x19ac3a5875d0cc2 0x1a640128151061e 0x1f7c03384870bf6 0xd64427407f909a) (w 0x3aa03fc06700fe 0x1aa075c37d07ce 0x128c22a8b790106 0x6bc0d680eb06ee)))) (q (q (q (w 0x5842708a190a46 0x19c42280730107 0x1bdc206407380fe 0x3ae1a4806680ff) (w 0x3d61ac8a45109d 0x19a07fc72d1099 0x943ae884d01ea 0x4c660e836281eb)) (q (w 0x15b42d582d11289 0x212c2b7871d1212 0x210c1a882f70262 0xc3c113883d0ff6) (w 0x1a6426884cd04ce 0x3d41ac884f0eaa 0x1cc4208067090e 0x943ae874b109a))) (q (q (w 0x3ac41d840d1442 0x3d61aa827e81d7 0x259c3e081c31081 0x2a2098c84509ee) (w 0x5744c9417f8c1e 0x1f020c0c3c9178e 0xc660e182d386b2 0x7043c180630b69)) (q (w 0xc6442084f50f82 0x307a098c7a10262 0xd5c13f836306a6 0x1e0c0e2862a84ff) (w 0x4c6169813104fe 0x70c42080631031 0x9fc3d088450f82 0x18c290427f86b2))))) (q (q (q (q (w 0xd643e081c51082 0x18e098827f0f06 0x2102098c07312f9 0x4c63e08131079e) (w 0x11240318a830915 0x21044228521083e 0x1f041e687a10386 0x307c17385da84ff)) (q (w 0xff4426827f0546 0x197c291843d1096 0x1e840e18841083e 0x211441e87fb079a) (w 0x9fe3e08063109e 0x7143d08b6b1081 0x211413f87830382 0x1e0a098c1310f82))) (q (q (w 0x6dc3d088411a16 0x4c43ef81b50372 0x213a098c7c1108a 0x4c4265806301fe) (w 0x3fc1a88c1e81ff 0x39e0738c1e8263 0x3fa05ac1310169 0x2b41b141898312)) (q (w 0x2b409880ae815b 0x2ac1b140ad816a 0x3ac0a340ab815a 0x2ac0c480b6815b) (w 0x39c07f40ab815a 0x3fc07a80ad0156 0xfc4d580fe8157 0x300c09e40ab8156)))) (q (q (q (w 0x2b646e8afb0466 0x2104057c0730a41 0x26ac05687df037e 0x3d4055878301fe) (w 0x307446e40ad81fe 0x3fc1a883550ee6 0x28ec0478c02816b 0x6fc1d787df027e)) (q (w 0xf8c07f8841084e 0x1e0c42288bb016a 0x2ac07f88451726 0x13cc17840b5815a) (w 0x1c244d68992816f 0x1f7c0ad80e78b76 0x2d405b8841037e 0x2ac3c18845015a))) (q (q (w 0x21144b740ad81fe 0x2dc07f80ad01d2 0x2b407488451222 0x39c3ef40b581fe) (w 0x38c05a8841037e 0x3fc0558783015a 0x2134265872c8157 0x1cc031884f0a42)) (q (w 0x300434c884e815b 0xd8c187884d0302 0x1f7c0e38783183e 0x1e840568841037a) (w 0x2ae03180ff0156 0x2ae055835101fd 0x1482056c4e1015d 0xd3a057c4e11846)))))) (q (q (q (q (q (w 0xff422040b58c1e 0x39e0a7854e816f 0xa2074c0770a71 0x345a07fc1e504a6) (w 0x4c622b8141156e 0x3a09fc5ad05bd 0x6061d9832b065a 0x220c3f581b90f99)) (q (w 0x16f401c81468313 0xcac196800c84ff 0x254c0df80108633 0xe062a48bb68023) (w 0x3521d2c20d0b1d 0xebe275818f09be 0xd321e6cd470fcd 0x103c02043cf861e))) (q (q (w 0x70c3e683531a9a 0x13ac1ab837306e2 0x13ac0e187cd133a 0xb041e7836286e3) (w 0xdce1a98c948583 0x40442a82d70582 0x11c03180650696 0xb0626f837106ae)) (q (w 0xf242df89d712a5 0xf341b882c1079f 0xb061d784eb09be 0x353402080b70f69) (w 0x19427184e706a6 0xd5c16087a90bea 0x2de27584df0996 0x1e243d481c10f91)))) (q (q (q (w 0x13ac26f80b71936 0x6bc02f8b90816f 0x5245d98b5d035a 0xd2c2a788548583) (w 0x11c03180b70582 0xcb419589e88583 0x61c5e643718c4a 0xd8c1ab8353192a)) (q (w 0xb0408b81ad06e2 0x71435842c1816e 0x5bc64b43719a96 0x61e0c3813d021e) (w 0x6bc087808f192d 0x25c41198187035a 0xd8c1ab835306e2 0x43e13e82c1016e))) (q (q (w 0x61e3e181c50f09 0xcb4195835706e1 0x2dc13e82c1021e 0xaac147410f89be) (w 0x65c27c865103ea 0x6e407388548557 0xb061a5804700c6 0x7c60f8819f0be5)) (q (w 0x1c2c19a819d0482 0x5540fe81fb0caa 0xe941a6830702ae 0xfbc33186b705ae) (w 0x153a1b8c40d1442 0x1ac21b8c3710322 0x41ab854906a6 0x1eec3e287c306e2))))) (q (q (q (q (w 0xd2c02380630582 0xd5c2a48c488583 0x31c1ee8040875f 0xfc27184e70b2e) (w 0x2edc11f87ef065a 0x18cc1a98335033a 0x198c1a587e106ae 0xb5c1d7800107de)) (q (w 0x18c1a582c10fc2 0x2dc26f8189008e 0x20340d2403f821e 0x1d5438d83c28083) (w 0x213441e8843198a 0x2de17782e080c7 0x24f2063c5fb0869 0x62642088550202))) (q (q (w 0x1aaa0d2ca210819 0xf409e42c19346 0xb862398150807b 0xaec12c8bfb17a5) (w 0x108c1c88213056a 0x83a177c64f1732 0x5b60b682ef10ca 0x2177c04716c5)) (q (w 0x5ac5df416d82da 0xf0e4d28412875f 0x22521eec4fd1131 0x14f45c783df9212) (w 0x7a40f785cb1376 0x92444a43e183da 0x442c803b0b62 0x14f458b83de8077)))) (q (q (q (w 0x7bc2e589bb06f2 0xf7e44e81ed03d2 0x21f1c2bb0001 0xf7c1ee43e78936) (w 0x24e400043dd905e 0x8fc2ca8895033a 0x5240a783350fd6 0x14f41f7854f0cc6)) (q (w 0xb5c2a083590f9a 0xd2c42c8047108a 0x107e2ce860c87bf 0x1c744d2850b1489) (w 0xf7c4dd8c610826 0x22740f781ed03d2 0x220c1fe82a51132 0x7b40f48ca907ba))) (q (q (w 0x183c1f0442783de 0xff41528899084e 0x26da152c89d07be 0x7a40f7860f0bbe) (w 0x22741ee888303da 0x22541e2812487c3 0xdbc3768b550a52 0x13342688a21093a)) (q (w 0x1cec20685df0926 0x21a4299853d18c2 0x26ec1ee8883113a 0xa941f08ca907be) (w 0x4960f781e903da 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,67705232996282978609143839),(9,12987016787981636984849),(17,815243352043864208),(18,413),(20,8486322025807343861928),(21,56220806644775441016283158),(25,125359426871505),(26,8633760840166997958711),(27,3959767066),(29,8449599679943255425079),(30,6789163011584847675527),(31,1139532212364083233),(32,26599578134303431016497166),(33,102816082419832),(34,132506252443864),(35,183),(36,8486322025257252208655),(38,145657469730894100293893100078064612884498),(43,58827831894042),(44,64985629549024475609833505),(49,62477407509957774138363059908383408182),(50,14362001441),(51,119309226704950),(52,16175169681),(53,66498447057536491931697290),(54,129207918936203),(57,123709622239286),(62,163421989087055435124835434502),(63,343),(65,68917073730248217625600152),(79,9298167937122211668057),(80,8855148809893817745441),(81,9335151511563212128465),(82,15101264029),(83,8855256879240363991094),(84,14362787926),(85,12214255649),(86,123707273224246),(87,125359426822301),(88,62871669594184056575180936),(89,7261360160768999016161786257309768),(90,1040431580085157911),(91,12483739827),(92,6494015109153871036449),(93,15772229774),(97,2028471242300489109506482273075206),(99,4612231001816558919705),(101,102816082641016),(103,15771820179),(104,98416425255046),(106,8264852999535111446559),(107,14765605011),(111,16174620825),(112,123615100178952994481725446),(115,32439284260893),(116,3800277003555106447377),(117,14564114486),(118,1058471270180937885),(122,101715362914358),(123,1008923976758140986),(127,8486344547104082747565),(134,14351864145614343323654),(135,1139532212229767201),(138,85770296500252),(140,9298240006262598221958),(142,1837515931799576582),(144,2176940998273362272278),(146,1876000),(147,963870386419859607),(149,12618009843415447429145),(152,547234787217611050929297162374),(154,61149599567608196705159238151102537776),(155,139103993348301),(157,1013393482733314071),(159,1711436584052170797),(161,54408008319311277428842529),(165,711654513233231905),(168,428),(172,163425615864559321056148537350),(173,87421711753363),(174,87421711687819),(175,58830449360938),(180,123709487775768),(182,127006143668270),(189,14020088512495348850715),(191,15503638614),(192,564567458592713398948015014035),(193,1012654900665982928595003260938),(194,1008892086827491356),(195,6862891436133170233377),(196,767590531065842693005772259353),(197,76170591740937046170452000),(198,1135039612953518255),(202,1085496716772851885),(205,1040456872476418190),(206,58827831918639),(207,1819518574713471015),(208,1288047087694594070),(209,1288047087694594062),(210,371),(211,1288046537603203086),(213,123709823819987),(217,118208171556999),(228,80273610948643),(231,747788327911460538984306098190),(233,8412526042313250930856),(234,94018043199622),(235,9298240005718076661856),(236,124804368777350),(237,837748149664858128),(238,14905419600110310195234),(239,92918531571846),(240,95117554827398),(241,99515601338502),(245,1080963428250927248),(248,8195009662498192237714924686901287),(257,10847144907794660253702),(258,10847144912193310744582),(259,1085496714558021798),(261,8633913992243559088167),(262,2176963524517500731407),(263,788217355763269766),(264,172634801659954),(266,94909310753744476157894682),(267,1035927981531660455),(268,711652309847171095),(269,1035927981128999046),(270,711652310518538270),(271,5111761502069724527681245322559536),(273,8633913992795529773222),(276,132506453811353),(278,1585320401054597152),(279,1000289707918863523600560095266),(282,128104850071694),(283,116010692018355),(284,1585320401323098144),(285,1693419988130136120),(286,13872496542762679066649),(294,353),(295,20106703344296274342267208209044701218),(296,14905446625006609326090),(298,71032878224385271357874344),(302,1058448728984379531),(303,9298240006267967332527),(304,1053937981860438154),(305,1053944578930204810),(306,3187027),(307,1693419988130267224),(310,168798166894700920821188868643951332343842),(311,1693419988130267192),(312,1414189110826254383),(314,1053944578862850186),(315,1013427577862815896),(317,123709823836313),(318,1008893188419747873),(319,68916741486176963965100167),(322,995411530085875854),(325,125359426863257),(329,1657386792527724592),(330,72846414644858892733243558),(331,1657386792527921232),(332,12987016787981905428497),(340,563012079788113946),(341,27587103532848423576303947098332945965984338075658),(343,129208119574663),(352,12655011423451884421152),(354,132506654679185),(356,8265105214309727010905),(361,139100435169308),(362,16174424169),(365,1058470171273437386),(366,1013431426556256402),(367,208915598770268),(368,47834259308566),(369,100067639189650),(370,963872585039945786),(374,15532680958410100195348),(375,102815746965650),(376,1026944424058912921),(377,1080987070233444441),(379,208915598835820),(381,172627285418010),(388,111225640025575111036100625),(389,125359426314385),(390,1585320401323032608),(392,1585320401323098192),(396,1026922431410020491),(397,111060204527687),(398,1135039063265132691),(400,9335079440223802286234),(401,208915598835804),(402,123708548259985),(403,61056435924611024069853206),(404,17594266599438),(407,53332488683552),(413,1414224295198343194),(415,139102315061402),(422,30790016974870),(423,963870386419859479),(429,1067478470241108110),(430,55616786497414924738887814),(431,544983387359035417),(434,5866771760855215292536),(435,181424519471114),(439,14794739153262386675778),(440,19949452987165899420344351),(441,1139533862571147360),(448,6641616091038832861214),(449,1468220762355195910),(450,9298244509318174744777),(453,1135039612953632910),(457,16175161549),(462,11585348008035242885159),(465,125357882818702),(466,2176963524517836308502),(469,129207918862540),(471,837756952268292154),(473,68916926097749931902288020),(474,396364600662482975),(475,788221204657979531),(477,66528238829624),(478,1085492868750590150),(480,15975673097578116218935),(481,381),(484,118208171483271),(485,96768768434215),(486,8264852999535111446558),(487,1008924524702474336),(488,1139539913643663565),(490,124825907809688310046449686),(494,1876193),(495,2072805),(497,16174686254),(498,8486322008206566809616),(499,12550660142),(500,15906554061),(501,1008893188151312417),(503,432),(504,16980517069),(512,16174424203),(513,67706487500997273770532895),(515,563013732679901276),(518,420),(519,125358554357905),(521,416),(526,424),(527,563012083009773610),(528,9335110970919289037015),(529,127005338452103),(534,58827831959599),(536,1522263958689046546),(544,544988887400505424),(546,15101247693),(552,32438948806682),(558,76171219020333936612565192),(559,1058471270181027994),(560,76171219020333936612573384),(561,1035945575596540038),(563,8892344074954761494736),(564,16980386000),(566,1540347076943732806),(567,1540279456911474710),(568,1540279456911376406),(570,1058471271858905303),(572,125359426765000),(573,17594266632214),(577,896316391606640786),(581,9297996782747675492504),(585,53332220182560),(587,39879294322437406574149104038595362856),(588,138549069258782),(589,12550791327),(592,9297870667660967288857),(598,58830784872486),(601,968372336846889098),(603,463901001343385614),(608,132505983885488),(621,16175079569),(626,959353042628714636),(630,72846451646456524242100439),(631,1026944424528289937),(632,125355601141907),(636,117570471175457090184601610),(637,132506453704913),(639,29319845686869884500394006),(640,911200040096166688525549699102),(642,1135036314016211098),(643,1139533857469947955),(644,7785431122),(648,10551929453568162258958),(649,53332488618016),(650,3959832602),(651,58830784905258),(652,206716307021912),(653,10671538222),(661,1917155),(662,123314123386405015691821122),(663,563003285104230429),(664,10551929453568162258970),(668,463901001410535438),(673,113647882516860699668856888),(675,13872514559909296537625),(676,11745435801),(679,3959873562),(681,72846488553457116522037415),(684,8892267492317867663502),(685,66527433523256),(693,13208413748962376736809),(695,2535600816102142132265419658395682),(696,13282160193960348811304),(697,1010267275345448851108805279782),(698,8670987639219748421766),(699,747786514375157185341655736334),(700,32439284351002),(701,120960708993171),(702,12987052816778924843040),(703,8855148803294063091727),(704,131957033337000),(710,5682034072250747191318),(711,17044175241230),(723,16980517089),(724,2535581007851665260734022372622370),(727,4103505916690493054526937070523963172245274690),(728,990855693655793706),(729,8264979062936450842656),(730,123709555286161),(733,10671562887),(734,1026922431410020487),(735,10671497355),(736,7785300018),(739,481917599413035034),(740,172875367858926395559858736417373024142783184139141142),(743,265743168031694879),(744,544999332492271641),(745,8855446079355061403737),(746,8264961087025680482354),(747,1026944424528732369),(748,4612208486565657526298),(751,544988887064903712),(752,1139543212648112304),(754,940945655644524570919362306096),(756,311),(757,30239925518358),(758,32439284318230),(762,1008924524231794712),(766,8264852962146884255774),(767,85216111026218),(769,3416435),(770,2535600817311215543840439949131810),(773,32439351566358),(774,59380809392170),(779,1135007169776418870),(780,8634112156669644849190),(782,13208413754460539248678),(783,13288218639),(784,886435798775119776134115835951),(785,8633787881006215995425),(788,14020610991084549415028),(791,68727597703197),(792,8633918497494601515146),(794,9335079445721964552407),(795,68727597793372),(798,1008893187614244897),(799,1884374),(802,139102651064474),(803,1062978719843836079),(804,8855473083357954695207),(805,14499438098204019736582),(806,118210050646163),(808,14315123789751604543522),(810,14942159955973048975366),(811,15089733908562725388294),(813,4612231004563794444314),(814,10671538321),(816,3514655),(817,3547451),(818,36574286124867380379582496),(819,9298244509318241714379),(820,9298167905236373741599),(823,111061009932371),(824,102816283967647),(825,1026944424662982859),(826,3514649),(833,297135834677144667480610062360),(834,1612345298024603689),(836,14647165183078376472610),(837,132505581207753),(842,10671595655),(844,68727597629496),(845,10551803340134145040406),(850,3547439),(853,12987052816778656350240),(854,1139533861631426593),(856,810742502202245148),(857,132506722246832),(859,3547447),(865,3449191),(869,10671538311),(870,711649014735487006),(874,1035908187906162790),(875,1080944184179867760),(876,702641815480746012),(877,15052993570294320398402),(878,80273610948728),(880,1884387),(882,127008023068814),(887,1053922586415644778),(889,3383639),(890,4280040989702083723286),(891,3449175),(892,3514711),(896,4612172460518826835997),(903,1139511871398879262),(908,1058448728716075162),(912,26297162157928485549760526),(914,106390084357094681826557981),(918,8389599324),(920,13288718411),(922,3481969),(924,544988887132012576),(926,1026944424931434711),(927,118211460284617),(928,14094540954),(929,28455182449),(932,563012083009732650),(934,15772303514),(936,1026919683100868776),(937,563012083009585200),(938,100063947694134),(939,7379494858986439647366),(940,2176904968926251892750),(941,13960265743),(945,544997684231733304),(946,12987070831177165439005),(949,1026944424662982860),(950,1080990361923182691),(951,4612231007314519523357),(954,1292580927314640918),(955,8597218666330316988586),(959,1053958323832209555),(960,123615100291544634567647238),(971,1053968769124950074),(978,10551803340134145040398),(979,1085494515534741673),(990,68010047157495888950247560),(1006,102816485294234),(1009,11142342353119804121105),(1019,15101198493),(1022,8412728728487953268889),(1025,8892357563211104788655),(1026,125359426871496),(1028,128650914357347),(1036,1139536065151565969),(1038,10671472667),(1040,9298244509318241820880),(1041,1666400589724794962),(1043,111063963394187),(1044,12349448337),(1045,8486322025257252274310),(1046,896312544523829383),(1048,10551749296938616569873),(1049,12349464721),(1051,1058471271925760174),(1052,15101296785),(1055,132506252296334),(1065,12618117929806504124441),(1074,11745353875),(1075,132506990280849),(1077,1085496718114906287),(1116,196819561537571),(1118,13557637262),(1119,563003285641101341),(1120,1139545411201802460),(1121,3383583),(1122,1482928),(1123,13758939278),(1124,1035951069798907993),(1125,1053900593431257175),(1126,3449209),(1127,1053929734247948394),(1128,3481903),(1129,8634085150470546735193),(1131,13872496542763753201752),(1134,11812544665),(1135,13959880839),(1137,886441239347352598665327599714),(1141,1008905832937685025),(1142,1612398074985766950),(1143,8855148803293056737310),(1144,3481959),(1145,1753174),(1146,1540347076943732758),(1147,15772385490),(1148,87421443186823),(1149,1013396787845799966),(1150,15772287174),(1151,842269348190101534),(1152,116012033982615),(1153,8633913992245169840270),(1154,3547423),(1156,68727597834347),(1157,11342651537),(1158,1013431425616298014),(1159,1053968768856514614),(1160,125359426797777),(1161,11142315338119512449038),(1162,123708346867854),(1164,91277847448039477437923375),(1166,127008626122806),(1169,125359426863258),(1171,1139543212648317130),(1172,10537107514),(1173,76171219020333936612540558),(1174,123709018415257),(1175,1932092624492707862),(1176,16175079640),(1177,118208171557017),(1178,118208171548814),(1180,11745353882),(1182,1396148323836420118),(1183,86871955701790),(1184,3514721),(1185,60149335686491133622616095),(1187,3449143),(1188,120960373448851),(1189,3416379),(1190,11437526291493953937430),(1191,86322065752122),(1192,1134987379708313724),(1193,1008886590141939808),(1194,837749804301860922),(1195,1135009372759793820),(1196,1135009373028253852),(1197,1135039612953886896),(1198,111063963394207),(1199,9335151512113035116720),(1201,7896044216647773003834),(1202,247607957310063223079140941863),(1204,1026944424931360910),(1209,129207046103175),(1210,132506654949577),(1211,72846525437937515333279914),(1213,7822338331537795268742),(1216,819708464468508697),(1223,96768768655505),(1224,2547999),(1225,819735405792378934),(1229,1085497268004847784),(1230,139103523545288),(1231,1396148323769171990),(1232,1008923976489705526),(1234,3416445),(1235,96217939001494),(1240,123709421101208),(1244,14315123807345938333762),(1245,1135006073687965820),(1246,14765211787),(1247,120956950569102),(1249,127007552839815),(1257,1507501),(1258,172627285434394),(1259,14429708435),(1261,139103322128538),(1263,109413622153383),(1275,13208413754460270542886),(1279,11745468558),(1280,1053929181136314398),(1281,96218677321870),(1282,13208332681418425950255),(1287,8486340030308973068315),(1292,15101296841),(1293,55011991501157942717718582),(1296,3449203),(1300,3416427),(1302,127007552815239),(1303,11142315338119445266446),(1305,1630414672786972770),(1307,132506990543023),(1308,8633913992245169733770),(1309,10671595662),(1311,132502963200105),(1312,9335079440223668093070),(1313,15772434602),(1314,208915598876764),(1315,12349415561),(1316,7932847631706153353351),(1322,119311374639250),(1324,111834936554358917139660850),(1329,96218677297287),(1331,118211057139847),(1334,1135009373095297180),(1336,123709555384477),(1339,13288718417),(1340,711654512695975969),(1343,6715398548333900587023),(1346,123709823754385),(1352,2170465435547780508135207559380998),(1353,1139536064144801946),(1357,13356005721448725102666),(1358,1666395640378646583),(1359,1666385743700254775),(1362,1026944424662892697),(1363,1139536064144818376),(1364,118211057508499),(1366,132502963167313),(1372,16980386008),(1373,12349415569),(1384,1441849),(1391,1026935627563204762),(1392,130307229155533),(1393,13208413754460270772294),(1396,11437373169657520209951),(1400,1396148323836420134),(1402,129207717503186),(1412,1058470169729679498),(1415,810742502202212376),(1418,9298240006267967611082),(1419,1135039063265132748),(1420,14020088512500718198876),(1421,842269899086971035),(1422,10671595670),(1423,15772385434),(1427,15772205198),(1428,15771746375),(1431,203423811911730),(1432,8412526041763293757582),(1440,30226318708690562383929350),(1447,1135039063265132714),(1448,139101778206877),(1451,132506923581645),(1452,125355601141899),(1453,16174743697),(1454,117661301424274),(1457,842273197286178962),(1460,129207717511373),(1463,8634040113378721489070),(1464,1085492869623152855),(1474,1612416766616059942),(1477,8486511180284925698087),(1478,10671571089),(1479,1135039063265132758),(1483,127007553306825),(1484,127007552954503),(1488,14765703373),(1490,9298240006267967209642),(1492,12617969311018801094687),(1493,8855274911783164182555),(1495,1026919682966675591),(1496,837768498281513018),(1497,10671562899),(1498,842269349062525062),(1499,810742502202261534),(1504,702645111263797276),(1505,91819892392071),(1507,118208171581587),(1508,1134986279055695888),(1510,6789199049178161004692),(1512,1058470170803527855),(1514,1053941280395296874),(1519,1026919682631098536),(1520,96768768532615),(1522,80274080784414),(1524,1053944579802652841),(1526,231453774987314),(1527,120960373448861),(1528,13355929156955920621615),(1529,15772287118),(1536,123159664853081),(1545,92369581219870),(1546,7969961814928823361671),(1552,125359426347162),(1555,1711436585461702748),(1556,1302667),(1557,87421443252359),(1561,1612347497450889254),(1562,129207918346382),(1567,96768767614991),(1571,1135033558256984169),(1572,1139505275000307742),(1576,1026919682966675598),(1579,98967590600824),(1584,1135006073687965813),(1586,1135039055613829232),(1590,842274295992426526),(1597,127005338452137),(1599,1008893186338439197),(1600,123157852962846),(1604,15975362285431414972430),(1608,8633913996085943459883),(1610,1008905284121591904),(1612,564555065922452715531917860897),(1615,70729023428980979902038154),(1619,774711505421729808),(1620,1035926881885814886),(1622,123314123386407213708361757),(1627,8634112112688173015079),(1637,123315045737123898500644930),(1638,7896156809390994923666),(1642,15772385427),(1645,8633913992245169700999),(1646,15772287111),(1648,117570471193471488694116358),(1649,132506923573383),(1654,1085492869623161041),(1658,1026944424864317652),(1661,126458938441933),(1662,125359426732185),(1663,13872496542763753201720),(1664,16175136913),(1672,6288294709540321106910483858055195),(1678,265743168031735834),(1679,6862891410292029530143),(1680,13208350699117684908079),(1688,94909310753731288864063535),(1689,9298167906338033598497),(1699,711654513232846881),(1704,1134990677303369817),(1705,1134992876058189917),(1718,990907380299702411),(1726,1135039612953878697),(1732,1053941280126771306),(1734,128654136025194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521676 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2444c86290075 0x135426687cd0ade 0x99c52282f70996 0xeec46689a50626) (w 0x2114164840d0826 0x14fc308860f18c2 0xf7444188691016 0x7b40f483df1376)) (q (w 0x18fc01dc89d03de 0x99c135824e854b 0x134428685b10b9e 0xbdc42c84cb099a) (w 0x21a44058349148a 0x269401d8ca91376 0x211420688cd0826 0xf74441889d0c26))) (q (q (w 0x7b40f783df18c2 0xee09282a503d2 0x24cc34a805b12f5 0xec3f58bc7126a) (w 0x1eb41bd837906ea 0x211420688cd047a 0xf74441889d0c26 0x7b40f783df18c2)) (q (w 0x1f3201dc2a503d2 0x220c44e803b0c5e 0x7a41ef89bb07ba 0x3a201dc1ef03da) (w 0x132c58c40e9855a 0xec178814a824b 0x1fe03f846e83d3 0x1ff20f6c2850a3d)))) (q (q (q (w 0xec1fa84bb077e 0x7bc019828a83df 0x4b4013802f024e 0x7be01d804701a6) (w 0x11ba04fc09f1169 0x22b4443848f0582 0x1dc66d8000849f 0xa16002826b8652)) (q (w 0xa141a583491aa5 0x1fcc3c9888b061a 0xaec3a982f2850b 0x1dc0008be10546) (w 0x27e077809f0652 0x1e2404f834b04d5 0x14077848f0fce 0x934142807f005a))) (q (q (w 0x2a421480ef049e 0xff40f78b27005a 0x4b4013802f11be 0x1aa03fc04701a6) (w 0x49c03f827d199a 0x12fc46381ef000a 0x9c01783fb0976 0x1fe02380d3025a)) (q (w 0x3dc01d834704fd 0x26840a3830f127a 0xfbc37c86b708de 0x103c224844f02a2) (w 0x2a421480ef00fe 0x237c0f78021024e 0xec02380d3025a 0x27e035827c80ff))))) (q (q (q (q (w 0x49e1bb844b00d5 0x1e8a008c0110d99 0x1fa096c7e1037a 0x132c289407f8902) (w 0x1fb418487f2828f 0x1ec424f88ac83df 0x103416b8bec849b 0x1bbc36a89550a52)) (q (w 0x1e14216878e849f 0x10cc48881ec84d7 0x112c488427f8076 0xa1601d828b0a4a) (w 0x6aa152c03b0bad 0x6ae01d89110896 0x34c094892d08f1 0x11dc29242c18076))) (q (q (w 0x29540f643098356 0xc241608095005e 0x6ae0d5807f01a6 0x6aa0f6c03b1869) (w 0x12fc0d741ab808e 0x34c09480950583 0x93a094c07f008e 0x12cc10789930c62)) (q (w 0x10a41e384bf0c1e 0x1fc091804701a6 0x1632094c3c50252 0x254c25f80ef0592) (w 0x77c0f181e10356 0x2a40698113078e 0x11c03f8129022e 0x222415689188253)))) (q (q (q (w 0x221c3c4888510aa 0xfbc28986a51082 0xab60948900849f 0x1bba164c37f05c1) (w 0x34c4c983af0b8e 0x5bc4ae80010292 0x6a40948b2702e2 0x4a6023807f055a)) (q (w 0x54437c8c0108dd 0x4a409181130152 0x11c0d5842901de 0xb84054412980fe) (w 0x3bc094837f08fe 0x49a094c0470852 0x16464c843b089e 0x4a403f80890352))) (q (q (w 0x77c0f081ab12a6 0x16601d80d303c6 0x3bc33885ed12a9 0x2ac0fe81d501a2) (w 0x83c00080470252 0xfea093c07f01a6 0x1640d784bf0592 0x183c054842901de)) (q (w 0x34c03f81270daa 0xb041fd4059808e 0x1fc02c8095005e 0x164614807e80b3) (w 0x1fe204864880b3 0x1b5437781fd0959 0x59426441279326 0x2d62094c059078e)))))) (q (q (q (q (q (w 0xec27741a98076 0xec1aa81d28357 0x78601d837c83bf 0x14120f1c03b1245) (w 0xec4ce42ad8076 0xb2601d8a408583 0x1daa184c03b1221 0xec552430d8076)) (q (w 0x3e01d800e86eb 0x22006c03b0019 0xec5b840098076 0xdee01d8ade86f3) (w 0x1d421bec03b0745 0xec55343a38076 0xf7601d8a928777 0xca1efc03b175d))) (q (q (w 0xec27d40338076 0x74e01d81d287c3 0x33f2213c03b18a1 0xec5ef44358076) (w 0x112601d84748877 0x117a1dec03b0779 0xec190444b8076 0x113e01d86728643)) (q (w 0x2012229c03b0c69 0xec59844578076 0x11be01d881888bf 0x3082076c03b01d9) (w 0xec43544738076 0xece01d83b288eb 0x33b2207c03b081d 0xec03644778076)))) (q (q (q (w 0x11e601d88c080db 0x16f21adc03b06b5 0xec276447f8076 0x128e01d88028903) (w 0x25a20cdc03b0335 0xec67a44a58076 0x12e601d84f08963 0x8a2145c03b0515)) (q (w 0xec41b42298076 0x133e01d895e899b 0xc2a1d5c03b0755 0xec178430b8076) (w 0xf4601d83d085e3 0x2ba041c03b0105 0xec0c040af8076 0xc6601d83188303))) (q (q (w 0x171a01dc03b0e79 0x1a94146806f103a 0xaec000824907de 0x11c42088870546) (w 0x4044a644d390aa 0x13660a4805689af 0x221c276c42d0001 0xfba277c0471082)) (q (w 0x13bc02388410782 0xd8c2698855061e 0x62405443c189a6 0x254c5d989d70f52) (w 0x10344a3808d0126 0x626077893c811b 0x215402388410362 0x5c4046840d128e))))) (q (q (q (q (w 0xdca046c939008e 0x6c61ab8363056a 0x17921b9c08d061e 0x134e18783630546) (w 0x75c012872f0eba 0x222c1b9888d1112 0x6341e0408d811a 0x2102046c08d06e6)) (q (w 0x23221b9c0470a0e 0x1a640548cff0c1e 0xdcc44685470bf6 0x1ea420685d5119a) (w 0x11c444808d0656 0x22321b9c30f1116 0x32541ab83c19212 0x222c443888906e6))) (q (q (w 0xca41a480d486e7 0x13bc037829e89df 0x8c42ea82d710aa 0xcb43d480f90456) (w 0x210404687e706e6 0x6c41e04231808e 0x221c444888b0462 0x6361a5818c8463)) (q (w 0x77c3e4814f1a39 0x2343f380471082 0xa6c0f98855061e 0x6345f48c9504e6) (w 0x8c415d88c506c6 0x215407387c8811b 0xd541a883808463 0xda41b5882286e7)))) (q (q (q (w 0x77a1c0c40d1442 0x77e15d854906a2 0x6941b4836b153d 0x52419d436990a2) (w 0xcee1e2837b0b32 0x21b21b5c8f10839 0xda41a5886f0702 0xdee0d285f686d3)) (q (w 0xda61b480471079 0x60a022c4570089 0x3372078c36901e2 0x60e58b83c505b6) (w 0xf141fd847d0591 0x131c06b81768593 0x78421983ba82ef 0x2f1c1e4836485b7))) (q (q (w 0xe0624f832e86cb 0x2a212ac1e504a9 0xf061bf838d076a 0x1e5223eca850619) (w 0x6f40dd888d0356 0x99a250c7f50942 0xe662b4854b0732 0x542277c48f0d55)) (q (w 0x124411644f18cc2 0x13d611f845089e7 0x68215bc2b70bcd 0x212a0d0c3031322) (w 0x5242a74303808e 0x212c0b9885f09ef 0xc2c3c844fb808e 0x2840dc81b71112))))))) (q (q (q (q (q (q (w 0x2222050c7d30fe2 0x1fc405081bd09c2 0x2de02380b689fb 0xc1c0cf82010ca9) (w 0x8061b4810b15d2 0x22c21d9c3b30f65 0x42c19445058e5a 0x142e1a480a08a0f)) (q (w 0x2ea424384b105e5 0x21ec21484370976 0x10540d6809a8a3b 0x2c003838911fa) (w 0x198c108453389f6 0x17dc1f487450b2e 0x2c24299852703c2 0x34c214885f0016))) (q (q (w 0x13ec25d837d086e 0xb5c0ce88aa87d3 0xfa2299c00110be 0x14cc66a874d0c1e) (w 0xfa642f82d709f6 0x13f418784e90765 0x163c194834d1756 0x157c45243b38fe2)) (q (w 0x6fc145888889d3 0x121c25885d289fb 0x21ec3d981bb0082 0x12ee25d837c8963) (w 0x14a40f983ad09d1 0xdfc2fb830707f2 0x10341708603128e 0x21ec214810b0826)))) (q (q (q (w 0x34c4d387f10872 0x13ec0f6852b1156 0x2294294837a85c3 0x10a4170884b0c22) (w 0x78427d81ed1156 0x8b2170c437077e 0x1bfc444809f05e6 0xfe437983fd0612)) (q (w 0x22940cd83890a3a 0x217c1a1823f0a2e 0xb84023884b05ae 0x2c1dc83bf03c2) (w 0x36406684370872 0x12ec06989a70fe2 0x13ec03781ed1156 0x13ec03784bb098e))) (q (q (w 0x12ec17084c686f7 0x27c28842e189f6 0xfe437d8309120a 0x22940cd83890a3a) (w 0xee40f0823f0a2e 0x217c2638ba10686 0x33421b800b05ae 0x1fc421c887b01b2)) (q (w 0x12ec1bd80d3134e 0xb8427d81ed1156 0x13f4258409f8606 0x217c16b83b30652) (w 0xdec06684370852 0x42c04f808b0f22 0x269c3f880471096 0x10e443d80d309f6))))) (q (q (q (q (w 0xfcc18482f2813f 0x1a041bf86f70a3a 0x142c28887210082 0x11c425810b013e) (w 0x13ec4d387f106f6 0x21ec21b80d30852 0x7b43bf40418872 0x13ec00580070136)) (q (w 0x34c27d81ad0082 0x23f44a187f0813f 0x2dbc32e80a103da 0x10a402383491096) (w 0x34c27d840f10f6 0x27c0208439086e 0x2c241f486e0813f 0x34e04f80410016))) (q (q (w 0xb5c1f4876d0bed 0x104c30180471096 0x217c02084291156 0x34c1814041813e) (w 0x67442f40418082 0x4023884b05ae 0x13ec020874d1156 0x7cc2f5409f90be)) (q (w 0x269c04c80ef1472 0x13ec020874d0016 0x34e42f82d7013e 0x1ecc07c860b10bd) (w 0x10405b80db01c6 0xb8606987f109f6 0xb841bdc3171161 0x13ec06d80e30f66)))) (q (q (q (w 0x1eca05bc0b70082 0x152425c40db86f6 0xa2a06dc09f01b6 0x36c30542e189c2) (w 0x2de42f80b701de 0x198411f80490f49 0x482024c15108a2 0x124307887b0216)) (q (w 0x1f4c42f82d705f2 0x1fc405b80a11756 0xc0c04f800701a6 0x25242658504800f) (w 0x1c1a588b30082 0x10629488aa800f 0x2024c2110535 0x7f426b409f9066))) (q (q (w 0x34e1b48a90816f 0x1952001c3690005 0xda432b40db86d2 0xbe61b485ae8423) (w 0x26e2181c36906dd 0xda436d436f86d2 0x4361b4810c86f7 0x16a21d9c3690c95)) (q (w 0xda430243e986d2 0x12c61b4878088a3 0x332a070c36901c1 0xda427c44bb86d2) (w 0x13e61b48ce089d3 0x32b227dc36912c9 0xda40ac44fd86d2 0x1361b4804c82b3)))))) (q (q (q (q (q (w 0x1f2282c3690a59 0xda4136407d86d2 0xaae1b482aa84db 0x1b5a1b4c36906e1) (w 0x63c06a43718122 0x10821e6c3cd01ab 0x172c09a403b8076 0x1086023848a826b)) (q (w 0x122e1e3800b16b9 0x73e0378081039d 0x20aa0f2c1e50435 0xf1c372804700c2) (w 0xf1c1be8091000a 0xedc1be421b8122 0x86c23188270aba 0x2461e380050122))) (q (q (w 0x86e08587750a61 0x212c42082990f05 0x1fc40f7877a876f 0x142e1e3837c83df) (w 0x75e0eb82df1119 0xa8c1b183550631 0x13341f786a50aee 0x9f4177860f0dc2)) (q (w 0x244000800b07d6 0x23c02e808100de 0xc66023848b0a16 0x138401984dd03d1) (w 0x130c152852283d3 0xf1c245831903d2 0x23e285808f0102 0x132400582dd1379)))) (q (q (q (w 0x115c019873f078e 0x93a152c3c7137a 0xef41f983fd16c6 0x10cc02e80810016) (w 0x132c30786e100da 0x23c15283c7098e 0x11c04880010a16 0x75c03f826a85bb)) (q (w 0xedc177824f039e 0x142c02e80810016 0x5444a082a5011e 0x943ae83ef0d4a) (w 0x24400086e100da 0xa8c260407f808e 0x2d8c1f786a50aee 0xc841c381e100fe))) (q (q (w 0x183c370806d05ba 0x11c00584c70996 0x17403780910002 0x132421983c70a16) (w 0xf1c0058b5d078e 0x206370806c80ff 0x1f9c3dc852f0fe9 0xf94256878c811f)) (q (w 0x198404788310f1e 0xf8421983bb02a2 0xfdc231837f07fa 0xfec41f827d117a) (w 0x11c1e380050802 0x5bc02d81650292 0x244000808100fe 0x1e3c2e38784800b))))) (q (q (q (q (w 0x19840d1883114fe 0xd9a0e7c00102a2 0x2fc40af86e90b3e 0x212c648883b0422) (w 0x4143fd890f1092 0x75e2098a290216 0xfbc33181490429 0x204023807f02ea)) (q (w 0x12b210ac0910002 0x7f41088565023a 0x217c42d87ff0c42 0x153c42e411d8b8e) (w 0x75c10a8103023a 0x198436181a3002a 0x12c0a8840d08f6 0x1404880010292))) (q (q (w 0x11c03f81750102 0x8562e387e083af 0x2152127c7df0fde 0x6e43c287a30616) (w 0x163c3e18077036a 0x2ac054810b074a 0x40a4824f03ae 0x5940b780470122)) (q (w 0xa9603f81750102 0x7f408e82d9060d 0x163c42d885d00f6 0x1b0c1f786b7074a) (w 0xbec15542dd881a 0x204c449885d054e 0x41c0cb811d0aee 0xa9422d82dd0206)))) (q (q (q (w 0x103435286630d86 0x75c05580a107de 0x12c0408005049e 0x5240488001008e) (w 0x1fc0b7817502ca 0x6e420c8854800b 0x83403b87c30f0a 0x20fc13e40818b1e)) (q (w 0x16c0b283c70802 0x20208ec07f02de 0x5941fb81750292 0x2ac08580910002) (w 0xf1c00286e50152 0x206023807f00b6 0x1fd42938b2f0775 0x1fbc1548a2100da))) (q (q (w 0x1f842e382d7081a 0x2ac08e80a10102 0x5940a480910002 0xf1c45e816f02ea) (w 0x206023807f00b6 0x2bd43fa87010fcd 0x6942fb84290776 0x165c293859b06b6)) (q (w 0x171c16b87ef00da 0x1840a480910002 0x2041fb83fd117a 0x16c1e380470fbe) (w 0x5bc3f081650f72 0x20ea036c07f02ea 0x4760008c91006e 0x4740b7c10b08f5)))))))) (q (q (q (q (q (q (q (w 0x2040ba81490122 0x1437280a900da 0x11c03f805b078e 0x215416b8120823b) (w 0x2bd426584ff0f92 0x42c10d842911ee 0xdfc0ba81650292 0x2041fb83fd07f6)) (q (w 0x11c37280a900da 0x474030859706b6 0x1403f805b078e 0x29fc27881a280c3) (w 0x177c426411d8832 0x1b4030811d1082 0xfdc05483fd0102 0x52402d80050dca))) (q (q (w 0xf1c023809100fe 0x1466a8574800b 0x18606b800503b2 0x1f5a036c3d50dfd) (w 0x1f5a03fc1b7014a 0xc2c3ca81b714e2 0x1e52040c3750fea 0xc941ba87f500fe)) (q (w 0x2ea203fc08103c2 0xd7c20686f70bde 0x22d443f84950ba2 0x1edc2508047109e) (w 0x30ca03fc7f500fe 0xcc292408186d6 0x17bc49740918a42 0x4042e8834d02a2)))) (q (q (q (w 0x524239411d862e 0xcd402883368243 0x696086865082cb 0x75e66e83c500c1) (w 0x50a10dcbc3041d 0xfac1aa835101be 0xd5465341438a06 0x9b6136860c849f)) (q (w 0x79613181e51471 0xb5c18b80f90341 0xa9636489d48343 0x1fca153cd1f0fc1) (w 0x24fa154c7b5037a 0xc5c6a381bd0d32 0xaa410e80470156 0x127c2e841bd837a))) (q (q (w 0x174210ec7931792 0x254424f82a98bf6 0x8741e4815d06ca 0x11c0558bc706b2) (w 0x6b20aec1bd038e 0x24f410ec0ef09ee 0x1f5c35b834b0f86 0x1f5418b869907de)) (q (w 0x70c0de815d1782 0x182a0aec0470156 0x58c3a641bd862e 0x4cc18341638872) (w 0x1adc0fe82d715e2 0x11c1b480aa8267 0x140c0ae85f48557 0x5a60b487a882bb))))) (q (q (q (q (w 0x215430583171115 0x3bc0b480470156 0xd240ae8161035a 0x7041e7878885bb) (w 0x5740b482dd0f92 0x11bc229847c85bb 0x43429d865085f7 0xb5c12082470be6)) (q (w 0x4cc1f7410d839a 0x275c1d7860f0daa 0x5740b480470156 0xc5c36e41338792) (w 0x47c4aa82d7069a 0x2ac09981ad01de 0xf240ae8169008e 0x19c425981ac823f))) (q (q (w 0x1934099c1d502e2 0x47e2df811f0792 0xc663c281c10f85 0x105c498846706f1) (w 0x1e440e087d28643 0xcde08a87d6864b 0xb5c1e8819d0fa1 0xcda1adc30d066e)) (q (w 0x2ac1ad8521021e 0x47c18c82dd008e 0x1e4a19bc15d02d2 0x43c1adc7950e5a) (w 0x255a087c5210996 0x1e3a0f5c42103d6 0x7ac16b83d1033a 0xcdc0e0810f061a)))) (q (q (q (w 0xa0c02380ab0b96 0x5a408f831905ba 0xc84192410f82ba 0xb740ae8169021e) (w 0x11c041410f823e 0xb740878083814a 0x5c40d98132821f 0x47c02e82ee823f)) (q (w 0x43c3268171035e 0x1f540e0879280bb 0x1adc0c481ac821f 0xc5c2a783ef0292) (w 0x2ac0418319021e 0xb740ae8169008e 0x20e02e80010936 0xbec53682730539))) (q (q (w 0x20cc15c80870356 0x174000849b0106 0x4843ac405d85ba 0xa6c14f823f00de) (w 0xd8c11583490f0a 0x1752041c24f056a 0x57402e804705ae 0xd2442a80470156)) (q (w 0x16d2043c1ab02ba 0x11f4290410f894e 0x21c1e6810f08ae 0xecc36f408780ba) (w 0x52c05783ea821f 0x29202ec05d010e 0x4543e940878952 0x6dc1ad41158fae)))))) (q (q (q (q (q (w 0x1fcc39687f4823f 0x137c2658115023e 0x17404384a90a42 0x21c23b8524810f) (w 0xc2c02e84a90a42 0x13a42c7408780ba 0x486485805c823f 0x4ce1a883551375)) (q (w 0xd8c187869918ad 0xd540998c950a1a 0x484043835906a2 0x1adc568893c82bb) (w 0x291432d87670322 0x4cc5d882d718ae 0xd641a883551826 0x57409080470156))) (q (q (w 0xaac5d841338692 0x24007800d0392 0x41a483511826 0x48409982b9057a) (w 0x2edc0dc8c948267 0x18bc699415d8d62 0xcb40ae87f306ae 0x1ee404387e700ba)) (q (w 0x62641481698266 0x5a40c48abb176d 0x4cc090815c82d3 0x188c4434121810e) (w 0xa0415e88668313 0x6e408a41918242 0x4841ab81690266 0x4841a382310322)))) (q (q (q (w 0x4cc04380470156 0x135431b412182d2 0x4841958b5a82d3 0x6e43e9419180ba) (w 0x34ca0d5c8890fe2 0x6ac0908353030a 0x4cc0dc80870322 0x4cc02380ab0462)) (q (w 0x21c63f4185810e 0x6443878d328323 0x48419581850f72 0xd14043813300ba) (w 0x13e408f41218242 0x9040fa81fb0ca2 0x1a94146828f048e 0x484475411f87de))) (q (q (w 0xf40044133810e 0x4201ec11b08fe 0x9f402e81110252 0x304a088c0870242) (w 0x9f41aa832d0806 0xd74523813c8253 0xd5401e81110252 0x21c090827d00ba)) (q (w 0x50c64a403d8266 0x50e161827d057e 0x26004800d0021 0xf4071814311ba) (w 0x21c090827d00ba 0x48413e83550266 0x6fc3fa400d810e 0x4420a1c88d0f2a))))) (q (q (q (q (w 0x6a2088c05d0236 0x38c00883630466 0x21c090827d007a 0x4602e8111028a) (w 0x3054088c9d30011 0xf407181330022 0x21c090827d00ba 0x46e30382ec8023)) (q (w 0x47c2068313059a 0x201c44087e710aa 0xf40718110828b 0x21c090827d0266) (w 0x1dc0a2411180ba 0x1e120a2c7e70f12 0x6fc0cb8193041a 0x46a0c2c60f03de))) (q (q (w 0x1e1408f84fb0626 0x734147840d0ef6 0x46e1f786a5051a 0x46c0df860f0fd9) (w 0x14640a281850a72 0xa8c012872f0e96 0x41b184870c7a 0x11c05583490a92)) (q (w 0x48413e800d01ba 0xf402e8011010e 0x4cc094400d8222 0x17400680870242) (w 0x215464483ee801b 0x1ab40a14011910e 0x360438121001a 0xf61a5854f12a9)))) (q (q (q (w 0x3c46e832d1799 0x16ec01e40878192 0x24cc0a4893500b6 0xd5c4998117010e) (w 0x341a980470156 0x23e43ab403d80ba 0xbd40a0813d0956 0x3408b8935118a)) (q (w 0x21e02e832b03ce 0x254a064c9d70019 0x196c26584d504f6 0x1b640b883af05ae) (w 0x1b744a88b1d0292 0x32402380ab007a 0x45c499893500b6 0x150a02dc05d001a))) (q (q (w 0xd84140899b0a9e 0x183c012874b061e 0x2182064c1490bf6 0x25640a480c90a9e) (w 0x37625487bc8193 0x22340e28b1d0fad 0x3741e4803d0f2a 0x21c49a805b003e)) (q (w 0x1740068933022e 0xcb4064847e803f 0x24cc0b8816112b2 0xf4043805b003e) (w 0x11c055805d001a 0x7e0458000801b 0x114414b850f05bd 0x11043138296807b))))))) (q (q (q (q (q (q (w 0xc54133803d080a 0x156c4d2872f0e96 0xf62478413004a 0xd541a8890b17a9) (w 0x212408e88ac80b7 0x16c3d888d3008e 0x16e00680650a06 0x3bc02f88f51ad9)) (q (w 0x28ec34a8b1d0dde 0x22ac20483110996 0xd441aa8bd501be 0x5444a086f900ca) (w 0x71c3d8815b001a 0x16c3c781bf0fde 0x16e00680651196 0x1e3c0e188cf0f61))) (q (q (w 0x16c3e88623038a 0x2ecc00286ee80b7 0x232c43c405d8b76 0x3261968d88810f) (w 0x363448580df043d 0xd4406483630546 0x22b4457862f0fa2 0x3761a5885c8193)) (q (w 0x21241ac87d101ce 0x39e02e87ef008e 0x1f44088c34910b9 0x22bc064862f05ae) (w 0x11c424860f01ce 0x16c23d40c9915a 0x1fbc06488790216 0x39e023884900ba)))) (q (q (q (w 0x39c0a783590fa1 0x39e42e805d0fde 0x1a0c35e813f0605 0xbac1914117863e) (w 0x122437a4117822e 0xcba08dc42b0c02 0x32443c805b091a 0x45c11085ea823f)) (q (w 0x46c09783c3023e 0x217416b80e7115e 0x1fbc06488790216 0x224c023884900ba) (w 0x22bc1e18a451026 0x217416b834d01ce 0x1fbc02388490216 0x45e064887900ba))) (q (q (w 0x8b41cb80190185 0x21e06480868237 0x25045d4811b08e1 0x14c40ab81510df2) (w 0x42c02d808709e2 0x1743f780c910f2 0x212442e88931026 0x22bc08b84d1008e)) (q (w 0xe5c116408781ce 0x134425d850508e2 0x7446584708237 0x212406488790216) (w 0x7602e87ef008e 0x46c00e84b113a9 0x251c37b86ff060e 0x19fc34088c31296))))) (q (q (q (q (w 0x22bc08b80870a22 0x204c42e82d701ce 0x21e4085805b1126 0x1fbc02388490192) (w 0x123c197401d80ba 0x22b4064887900b6 0x13541a487d080bb 0x741a588af00ba)) (q (w 0xc1a02ec24d003b 0xca435b806f0416 0x1024249408787de 0xaec15c88ab0f1e) (w 0x2ab42ad40c980b6 0x3243b188ab0926 0x22b418b805b1146 0x11c424801d0f62))) (q (q (w 0x1fba064c60f00ba 0x5240b5885d0342 0x2172073c4c51292 0x22bc1a586b7127a) (w 0xc5c09580c70df6 0x212400e87b10202 0x24c3f740c7808e 0x52442e89030342)) (q (w 0x172426a87d08127 0x5c40b388af0fde 0x1bbc10980930696 0x10a426280e70292) (w 0x1402d8503018e 0x32443c8101062e 0x1ec402e88ad0a56 0x24e0238849003a)))) (q (q (q (w 0x132c11c806d0cc9 0xc5c02e805b0126 0x32443c8101115a 0x11c424801d0f62) (w 0x17602380c90c2a 0x22b402381bd1091 0x1f44088801d0f62 0x3e458e87ee80db)) (q (w 0x21243e8806d01de 0x1b600e87b1008e 0x21740a982470671 0x22bc4a582110696) (w 0x22fc209839f09fa 0x204c39c855b065e 0x174000805b1126 0x1b4456849f062e))) (q (q (w 0x11c42480f301fa 0x22b202ec01d0f62 0x16c00e87b10702 0x4e40be89d48127) (w 0x1ad435786751296 0x135445780dd127a 0x127c036805d0126 0x743d888ad062e)) (q (w 0x7602d80471092 0x17600b80190959 0x1b6028805302bd 0x952049c2530001) (w 0x2063c0470562 0x36c34940c997a2 0x42c4cf40dd8406 0x3ce15980fe81cf)))))) (q (q (q (q (q (w 0xa4207ec4050925 0x2207fc1cd0396 0x9cc0e94009801e 0x4462b1803c8203) (w 0x3da08bc4e90ca1 0x25c1b8411b8c1e 0x133c22683dc823f 0x4861f885e103c2)) (q (w 0x2e5a094c9750089 0xfca095c4570066 0x99a097c389082a 0x28e2031c063073e) (w 0x1632099c0970426 0xc1a09cc47b0292 0x42c09c413d8666 0x11e40518468827f))) (q (q (w 0x66a051c4df0b4e 0x242443141438116 0x516430885d10be 0xee40a9c68b05b5) (w 0x23cc179846c82b7 0x2c9c53383bb06fe 0x1c08f86d70176 0x7b20b0c3c5000a)) (q (w 0x198c19d417d8292 0x58405d8bf30df6 0x255208fc007023e 0x586002816312e6) (w 0x58e12285a50b0d 0xfe20c2c5fb05ed 0xff40eb419187c2 0x65e2be84ef0996)))) (q (q (q (w 0x105c1c5845d107d 0x6a603781ec8343 0x11ac1fc806f034d 0xf5c17c41a786fe) (w 0x2c5426341ab86da 0x204c3a4881e8367 0x3720dec1cd03a2 0x206ec2210396)) (q (w 0x77c3cd41c1811a 0x4e20e1c8170f76 0x37418341c5891e 0x37616b893d02aa) (w 0x71e085860f11e5 0x736194861f0925 0x1e8c14580330949 0xb5c0f9886109ae))) (q (q (w 0x7b404680871472 0x11ec4a3806f0292 0x23cc002840d0652 0x7361e081cc83a3) (w 0x7b404382d70236 0xca423d806f0292 0x11c0e88503000a 0x221a0e8c1c70c1e)) (q (w 0x5240f68855085a 0x7ae243809083cf 0x7ac1e0891504d5 0x1dc0a481ed03ce) (w 0x11c194847b00de 0x79e0e88001038e 0x734281842d01ed 0x1bc0a481ed003a))))) (q (q (q (q (w 0x183c023832908f6 0x79c0e88001038e 0x8ec1878140838f 0x10dc07284590bf2) (w 0x264c1df838903c2 0x1bc51683f707f2 0xff4002804701d6 0x38c07a814081cb)) (q (w 0x140238a2d1326 0x244c1028a2e81c7 0x1e0c009884a81eb 0x3d4000808b03be) (w 0x1f041d9869101c6 0x3940d187a502ae 0x15f41fe88490996 0x21044d085df032e))) (q (q (w 0x42408280b50122 0x1fec2a2818f01de 0x20ec012874b0dfe 0xfbc35281510cc2) (w 0x2134075860f11e6 0x4e2009c1c7008e 0x1f0405688411342 0x198441d80130d36)) (q (w 0x71c30788f302a2 0x12bc22b4013808e 0x38e09588f6816b 0x4201ac0351159) (w 0xa8c0c9891300b6 0x24f418783630a9e 0x1a9420689470216 0x2ac006806507de)))) (q (q (q (w 0x460a280470026 0xb5c1ac82710311 0x2ac1f78663031e 0x24a415340e5808e) (w 0x4431280e510aa 0xd2008c013031e 0x24f4222843504e2 0x10344a3810b05ae)) (q (w 0x3403283ef0cc6 0x4402380130156 0x174414587a281cb 0x2c642fd84870996) (w 0x217c42e88630122 0x4405180e510c2 0x4c05580250eba 0x17fa008c001008e))) (q (q (w 0x10bc175874d021a 0x17cc0fd81f50852 0x251c51080e70bee 0x42c16b840d069a) (w 0x112c042894e81cb 0x1e141e0812f164e 0x46c42a82a7037e 0x2161e280ab031e)) (q (w 0x345b483ab0121 0x194072808481eb 0x149c07a80ab001a 0x40098047099a) (w 0x23ac00440118022 0xd8c15a82b90562 0xd34082c30f01cb 0x2ac085818f05ae))))))))) (q (q (q (q (q (q (q (q (w 0x4c0068065008e 0x9d414e41098022 0x50c15c808b09ca 0x6fc0998785129e) (w 0x2154042812d054e 0x4c0c780470212 0x452008c0050022 0x53c23981e3007e)) (q (w 0x2ac0c7854f0292 0x134c34c403f808e 0x218c397875d0b3a 0x21740518487004a) (w 0x218442f80f50122 0x4c008803f010b 0xfe082893c8023 0x152400482b903a5))) (q (q (w 0x1292004c35506a2 0x22c082c8390832 0x1e8c17087c28213 0x4363c281bb036e) (w 0x7c208dc11d0f45 0x12c412080db0e1a 0x9c40b2833502aa 0x103451082d70a9e)) (q (w 0x7ec0e583ef0cc6 0x39c0728001025f 0x10341a68947061e 0x34032810b031e) (w 0x4c02380ab05ae 0x12e44aa41338a8a 0x1420d82c51386 0xa9c00881bf0f0a)))) (q (q (q (w 0x4c0c7813310aa 0x42c097834c8267 0x10344a380e705ae 0x11c055800d00ca) (w 0x415d8048825f 0x198c07381f3025e 0x19420683ef128e 0x11c05582d7001a)) (q (w 0x12600880130a8a 0x1e143e184250fed 0x8a43d181bb036a 0x4c02480110266) (w 0x4e02d88868023 0x10344a3839d060d 0x2ec2024c3ef0cc6 0x16e1aa83511216))) (q (q (w 0xd4404181bb161d 0x19402380ab0216 0x213a099c355001a 0x21244258c910e92) (w 0x744434141921e 0x5062168140803b 0x103c05883a907e9 0x138c16084e700de)) (q (w 0xd643e081770f4a 0x162c3f183b90f06 0x1984124890f1096 0x28a41f786a502a2) (w 0x11c00881410826 0x1f3a0a1c005031e 0x34440a781fd06b2 0x9240a182d70b8e))))) (q (q (q (q (w 0xfbc352840d128e 0x7402380110282 0x4bc0fe80e68283 0x11c00680650156) (w 0x10344a38141025f 0x19bc61341418002 0x2a6c19983b90bee 0x524423890f083e)) (q (w 0x943ae884b003a 0x104c514840d1442 0x50e023884f0022 0xee41fd882d1055) (w 0x243c20f8a9b047e 0x212c4238141003a 0x442098a29008e 0x213c0a181a300de))) (q (q (w 0x50e02381510cc2 0x596023814f05a5 0x159c04081f30541 0x145405e82d1009a) (w 0x444238037047e 0x1bc02387fb1086 0x11ec0a886610346 0x50400e814302ca)) (q (w 0x229a026c0471096 0x44454859d030a 0x10c2040c0250eba 0x50e2fb85f30886) (w 0x12c437880810a52 0x1034510810b020e 0x2060de82d702aa 0x67c2d082450c19)))) (q (q (q (w 0x36c06e85290be6 0xca449e8307002e 0x251c14181bd0102 0x5540ab840d1442) (w 0x288416b8a5905ae 0x50400e8011081a 0x206026854f009a 0x440c78359141d)) (q (w 0x173410080b281bb 0x1614289824507b2 0xe541dc84cb0b16 0xf7426484c50f76) (w 0x10a429d8443067e 0xb5c29485f70be6 0x103451086c3128e 0x5540ab84131452))) (q (q (w 0x2eaa059c149029e 0x63c06e80b306b2 0x7402680810a9e 0xfa026c141011a) (w 0x34032810b031e 0x251c0a080470156 0xd9a01fc04d081a 0xf140d9404d87a6)) (q (w 0xd64040c1490dc2 0x440c78a0f0167 0x4404040dd807e 0xd643ea4081807e) (w 0xffc0d585128283 0x1d8c223836f02cb 0x27dc29a82fd19fe 0x1b8c37883830286)))))) (q (q (q (q (q (w 0x158c45c84e90962 0x55c0a781070282 0x1d2c397862502aa 0x103451086c3004a) (w 0x6a4194414185ae 0x47c0a485830282 0x23cc32281e1072a 0x20409b814901ba)) (q (w 0xb5c01f80110dc2 0x1ae4173831e81bb 0x124414f84f9084e 0x7cc0e580170442) (w 0x2ba40e2813900de 0x374085851101ce 0x251c0a8866105ae 0x13ac58f4017881a))) (q (q (w 0x52402380170f82 0x5e01f8081029e 0x5c0a780b30f91 0xda00bc03f0022) (w 0x1b840638ba5047e 0xde01f80170022 0x1852040c2c911e5 0x1bc01b808108b6)) (q (w 0x11c0a886610346 0x5e00b803f0022 0xfa01bc54f1081 0x443708017099a) (w 0x20624e80fc802f 0xeda059c6e10999 0x93c13e40c78996 0x2ac02482b50572)))) (q (q (q (w 0x194085818f008e 0x2ac16b81bf001a 0x17a409740dd808e 0x37606e80e78002) (w 0x3f60fe813d096d 0x2e3a06ec0dd002d 0x24f4000830f0362 0x19408586e1025e)) (q (w 0x3420689470156 0x4401f80dd008e 0x4440324017802e 0x77c3d7403f801a) (w 0x1bc40a18529141e 0x41c07c81c30962 0x442e5818f0216 0x3760aa814f05ae))) (q (q (w 0x37404383cb060d 0xaec20689471442 0x37600b801d05ae 0x68c03784f50539) (w 0xb5c06e82a50cc2 0x57a06ec0170576 0x50c199860d009a 0x3ec07886e90de2)) (q (w 0x5540ab840d1442 0xc4398815e809b 0xa7414f81e5047e 0x14026832900de) (w 0x53c3e081df0f42 0x243c3fd88470576 0x2d02018c011008e 0x10f41e9839b08ca))))) (q (q (q (q (w 0x57c2568c330926 0x7cc1fe83e10c1a 0xa7414f8559047e 0x11ec0d1806f002a) (w 0x103433086c30062 0x211c421890f02a2 0x74008804701ba 0x183200ac0170576)) (q (w 0xb440ce4031947e 0x30cc16a8a7e809b 0x3760008047145e 0x55c25886e906cd) (w 0x211c30683d30ff6 0x3c600880470492 0x7fc0788069039d 0x166c36186a501ba))) (q (q (w 0x183420683ef02be 0x211c0008249121e 0x54023801109da 0xab200ac017003a) (w 0x42c47982bb0242 0x1a60a48015002e 0x251c1948c3f060d 0xb5c03480dd881a)) (q (w 0xab2034c0170576 0x3c65ab83c502a6 0x3c2034c0690a9d 0xf1419340f18292) (w 0x1b8407888f3069e 0x26040a48011031e 0x53c3e081df0f42 0x1a400b8015008e)))) (q (q (q (w 0x132c3aa85d881f7 0x249c030823f109e 0x11c1e289731486 0x3ec0348015002e) (w 0x4431f80110dc2 0x5600880150166 0x210400e808d09d9 0x3e406e4069808e)) (q (w 0x210415d81df0f52 0x53c3e484cd008e 0x210416b80110dc2 0x5c00a8069008e) (w 0x54023803680d3 0xaec024401580d2 0x2ac00680650216 0x2ac16b80e7008e))) (q (q (w 0x5600b8015008e 0x23145f481010051 0x63c02382bb01ca 0xe6c1c140178022) (w 0x217442d86191866 0xa417f81428053 0xc1d986ed0dbe 0x1ffc08581070206)) (q (w 0x103451086c31076 0xe42e879700da 0x30cc14c839b09f9 0x1f410881590c32) (w 0x21c51c82d903e6 0x1bfc3ff8857000a 0xa0c20686c3004a 0x174037879700da))))))) (q (q (q (q (q (q (w 0xc42d885d0652 0x4402388551076 0x2182001c01510be 0x217442d80298c3a) (w 0x183406d822e806f 0x109c11f804b05ce 0x7e414f82a11472 0x1ffc42b803703e6)) (q (w 0x1034361885d10b6 0x11ec081810710be 0xc0d1806f1076 0x11c00a81510cc2) (w 0x43c1c140038022 0xde08581070206 0x1ec16c82cf01a5 0x10344a38329060e))) (q (q (w 0x1b0c014885c8097 0x11c41d81fd081a 0xc000801110b6 0x218a001c01510be) (w 0xa9c430803f06b2 0x1ffc0c7885f0006 0x2154023883b10b6 0x73a001c011002a)) (q (w 0x1ffc680803700da 0x1584141879710ba 0x20ec0fe86190736 0x1034361862110b6) (w 0x540018011008e 0xd5c29788628053 0xfe14a822307fa 0x161427e80550421)))) (q (q (q (w 0xff42cd85130c1a 0xe6c2b085e70bc6 0xfc0f986191866 0x415d81df0f86) (w 0x3e408187a30052 0x216c3ff8857020e 0x1b0c42e88551076 0x11c2098a29081a)) (q (w 0x5400887970006 0x158468087848053 0x44023862100ee 0x8fc0188c32807f) (w 0xaec14f829d03e6 0xca4037803f0002 0x1b0c42e885b0052 0xc0088015081a))) (q (q (w 0xc656883048053 0x1e1400082c703fa 0x1940df80170216 0x251c0018029001a) (w 0x20ec008885b081a 0xe00a8855008e 0x14413480db04a1 0x41c0cc84b70a72)) (q (w 0xa0c26640178206 0xa600886e10006 0x1b0c040803713ed 0x5843e1403f881a) (w 0x218401f814d00a3 0x4442a885b0ffe 0x20ec08588f310be 0xa40008015008e))))) (q (q (q (q (w 0x2ca44fb403f8006 0x1b0c42f885b10c2 0x68c0378003081a 0x540a88661007e) (w 0x1cbc0b2403f8022 0x3840284055804a 0xae43c240518ffe 0x68c0378071053e)) (q (w 0xdbc1bd84e900a2 0x1d8c22385fb00aa 0x215c43085430102 0x160c42a885b0ffe) (w 0x1984012874b10be 0x23cc083801102a2 0xc01480010216 0x20ec01f82fd03e6))) (q (q (w 0xa014c047002a 0xca4037814903da 0x4b2014c02908f6 0xa9c0df878500b6) (w 0x540c788550052 0xfe07881a28053 0x144c26583c502ed 0xa742ac825b07fa)) (q (w 0xaec0ef803f00de 0xa43708855031e 0x440a886610006 0x3e43d1810b11e6) (w 0x133400a80471076 0xe00886e10006 0xaec14f81f30061 0x10344a380291076)))) (q (q (q (w 0x54001832900de 0x23b41fc403f808e 0x1e14680841b0ac2 0xfc00081fd00ee) (w 0x1b0c001832900de 0x20ec008885b081a 0xe0148047002a 0x7f420689470061)) (q (w 0x42c3c28001058e 0x6fc153812d0012 0xa4001800d00ca 0x20ec008885b031e) (w 0xe00a8855008e 0x242004c38f0261 0x42c09d88f30952 0x2b8458b40158006))) (q (q (w 0xa61e285931572 0x11c01484490c29 0xc600886e10006 0x104418480090909) (w 0x12a42928521050a 0x42c09d88f30212 0x1aca004c0ef0006 0x16d41d3809b0576)) (q (w 0x75c26e84570756 0x146718bf311fa 0xc018803f882e 0x1d8c3d74031831e) (w 0xad40dd8ad10f66 0x19408581330106 0x14602380ab001a 0x115423d814900d5)))))) (q (q (q (q (q (w 0x424004840b00ab 0x148c2908309000a 0x11c41d800309c2 0xfec2d08a3280b7) (w 0x1864342837f03ba 0x1e1403a80db0f2e 0xc1418782e91066 0x5340378a3903e6)) (q (w 0x21c23d83290182 0xfbc35b80050012 0x104c514840d0d86 0x4442d87ff10ae) (w 0xc442e80471076 0x16e42f805b0f86 0xc400482d7010d 0x11c0488073000a))) (q (q (w 0x2e2004c05b0006 0x52c0998051056a 0x24467d848706ea 0x24006818f0212) (w 0x12d2004c0110006 0x286441c89b100aa 0xb8405280af002a 0x11c00180ad09c2)) (q (w 0x1bc0824051800a 0xae00183290056 0x244015801500e5 0x402880470006) (w 0x4bc08640158012 0xae00183ef0d6e 0x283c07e80b70f45 0x1fdc0d3806f1a62)))) (q (q (q (w 0xdfc0158419122a 0x121c1ba83b51752 0x2ac0488cfb0216 0x63c00a800d00ca) (w 0x1adc0a886f90cc2 0xc400183ef0cc6 0x240008011008e 0x9dc1d888208013)) (q (w 0xc8404885a70a46 0xc4008c4170452 0x6ba001c0030012 0x2600187e103b6) (w 0x22c2fb85270999 0xb5c3a681ed0852 0x274004840d1442 0x27fc64f40158292))) (q (q (w 0x13b4015c08b0572 0x1fbc04e8009000a 0x540a48b8d0006 0x2c9c11589de8013) (w 0x22c15c898f013e 0x335200ac0470506 0x23f45f283fd028e 0x65c3f94031964e)) (q (w 0x1fb41c6805191e6 0x42668527140a 0x103436181511282 0xc400a837f0006) (w 0x46200ac0030fce 0x2c9c1dd841b005e 0x1640678bf30176 0xf1400a865d0112))))) (q (q (q (q (w 0xc10a4015800a 0xac000801d0012 0x2c2018c015000a 0xcbc1fe84cb1742) (w 0xf2401089630b66 0x1442a83af0226 0x400e85c70112 0x28ec32e80050056)) (q (w 0x240188b8d0112 0x60410c4009802a 0xb5c47983930092 0x26c21c80cd0576) (w 0x23bc66e81950d9a 0x164265851307fa 0x143a681ed098e 0x561e280030fc2))) (q (q (w 0x1664370860f00a1 0x5444a08579047e 0x540a483c50fc2 0x28dc47740158006) (w 0x1614289859b07fa 0x132426283b90996 0x103451085f70852 0x3122010c4131452)) (q (w 0x8450087ed18f6 0x14000835704c6 0x9c400187e105ae 0xb5c0a483ef0cc6) (w 0x1e62010c0030fc2 0x18bc11e87b906e6 0x43fa87f30932 0xc3f380250e96)))) (q (q (q (w 0xc616b82708057 0xac001842d0fc1 0x7400187e70042 0x2400187e7002a) (w 0x2600187e10a9e 0x25742418113041d 0x56000851b10ca 0x860b580cf0359)) (q (w 0x1b2c04a8483164d 0x133401081d90b76 0x11c1e280150506 0x86c4814015800a) (w 0xae49c809910ca 0x1e8c4798a7709e5 0x1b2c04a802f0246 0x23ca024c3af0b76))) (q (q (w 0x2ecc4eb89630b1a 0x6bc077809512aa 0x5444a08049035a 0x198c0188855000a) (w 0xac000801d07de 0x260048005002a 0x12616b821d060d 0x28bc03784d9035d)) (q (w 0x31a028c3ef0d4a 0x11c0b580d7171a 0x23cc1fe84f280ab 0xbc09187a107ea) (w 0x264c2dd86cb012a 0xc3ef884100aa 0x57a017c005008e 0x250401783b9121e)))))))) (q (q (q (q (q (q (w 0x4648801d02a2 0x1f7c00a80050056 0x264a017c0470006 0xff450d8b99137e) (w 0x247419784930996 0xc3ef8841005e 0xbe023884b000a 0xfc430a815b0b15)) (q (w 0xac0008c91121e 0x542098a29000a 0x15602380030fbe 0x1b9c1b3805300ad) (w 0x58c2c586890b46 0x210c487804d0c1a 0x211c2098a290ff6 0x7dc02a884f008e))) (q (q (w 0x40288c91108e 0x5441d80050056 0x13602380030fbe 0x5ac0d680ef0b19) (w 0x13bc1fe8b991326 0x213430788f31342 0x5440178941009a 0x21040028015003a)) (q (w 0x11c00480030fbe 0xd4406f8bb68013 0x8f43dc879906aa 0x1d2c3f984990c5e) (w 0x1482017c7f5004a 0x47201dc4df0076 0xec30a404d892a 0x12201dc009008e)))) (q (q (q (w 0x198c35b8031196e 0x158c310404987de 0x12442f885b10c2 0x12620686c3008e) (w 0xee004803b0145 0x126446b84870051 0x943a587f30dc2 0x5400187f10fda)) (q (w 0x1eca014c0090076 0x2a72028c0b70ac6 0x1f843f68a010932 0xac024800080a7) (w 0x1034510800300a6 0x14e05a828a8093 0x2024c0050091 0xa402440558572))) (q (q (w 0xfc00440298076 0x2400880150052 0x11141d540298052 0x1e6201dc0910c1e) (w 0x1fd424380530552 0x1fcc00180a30122 0x46c430403f8006 0x85a024c8f305ca)) (q (w 0x96400040578506 0x16e04b800080b3 0x2034c2130001 0xa7c000406b8536) (w 0x1ce141826080e3 0x203ac2a10001 0xad4000407d84ae 0x20e10480008103))))) (q (q (q (q (w 0x1dfa043ca030001 0x20ac00040898506 0x2361ef80008117 0x204ac2350001) (w 0x298c00040979636 0x26e14186308133 0x204ec7770001 0x1c64000409f88be)) (q (w 0x2be2a48000814b 0x2058c4750001 0x1e9c00040b38c8e 0x2de2118000816b) (w 0x205cc8ff0001 0x97c00040bb8946 0x31e4bb80008183 0x2065c0cb0001))) (q (q (w 0x81c00040438086 0x33e5da8000819b 0x206bc0f30001 0xadc00040dd831a) (w 0x38663d800081bf 0x2015c02b0001 0x42400040e581ca 0x19600680648003)) (q (w 0x24073c00d0c7d 0x3ce002802a81e3 0x8641ab80af1891 0x123c34c834d0fea) (w 0xc3c3f982d700ca 0xc3f087e701ca 0x3ee00a80e58012 0x39607d80f301c9)))) (q (q (q (w 0xd4c5db890b0d59 0x1941ab835f0f32 0x1fcc3f082d70012 0x10ac1f440f38006) (w 0x15b43ae831309a6 0x1a642e08735044e 0xb5c3a1803d004a 0x1fc201ec065091e)) (q (w 0x1fd424c803d005e 0x1f8400487f301e6 0xe00187e70fb2 0x30ac4aa4015802a) (w 0x1a5402f8954805f 0xba01ecb511476 0x2ecc01e81870b7e 0x2ec41a88186805f))) (q (q (w 0x9e40a28d7d16b6 0x218c34c830f06c6 0x21544308049005e 0xfbc331803101ee) (w 0x7400180f1001a 0xe00480e5002a 0x11c00180ab0011 0x28c004c03b0007)) (q (w 0xa00ac0290006 0xee004802f807e 0x14c01a86991159 0xd64578091090e) (w 0x244029860f0091 0xfbc33180350062 0x54004803b0056 0x560148003000a)))))) (w 0xbc004c00901ce 0x53 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15100682286),(1,1835194),(2,139),(3,16107331696),(4,15772106807),(6,1761313),(7,98967590600851),(8,16175153377),(9,128657893703713),(10,12482699296),(11,2150190451166623591223145204506647),(14,15705309290),(15,9731956782),(16,15771885715),(17,815243352043864208),(18,413),(20,12483543095),(21,1053944578057519150),(24,1414189110826295343),(25,15101305041),(26,1135035764058177591),(27,21763284438438465184653322),(32,1080992560946405475),(33,102813934747694),(34,132506252411080),(35,183),(37,17780452820771225753503271505069596694),(38,66526292402201),(40,6288141234294520544311937390272559),(41,15101272217),(42,11879456814),(43,1035927981128998959),(44,129205167022126),(45,9597673518),(46,58830784421895),(48,129207381868678),(49,4192787843658517486747411538945509951957246006),(50,704545),(51,119309226704950),(52,127004801294382),(53,96768433111086),(54,58830448975883),(56,96768164479022),(57,1053936882281431087),(58,93469629595694),(62,102815813951534),(63,9298172435226562625569),(64,11879653422),(65,127004935774254),(66,1080987618109767713),(67,93469830922286),(68,1053958323831988271),(69,8486322022506594091054),(70,98967925874734),(71,76170591488721168286089246),(72,1843416),(73,102815948431406),(74,128104447197230),(75,842269898751303726),(76,93469629538350),(77,8633918497493259206703),(78,8597218666330316947502),(79,810742502202130478),(80,1080950782457413665),(81,16980459745),(82,1058448728715903022),(83,8855256879240363991094),(84,14362787926),(85,12214255649),(86,123707273224246),(87,11342651438),(88,132506923261998),(89,1062978719843835950),(90,1085494515199189038),(91,127005002620974),(92,842260001468039198),(93,1085466478256726062),(96,9298240006267967332398),(97,2028471242300489109506482273075206),(99,72846525437937515333238830),(100,1058470170803527726),(101,102815746687022),(102,1085496714423746606),(103,842267148361449518),(104,98416425255046),(105,264949393471234821048244518918),(106,1008892088638775327),(107,8892366574258851520558),(109,1823976541990764550),(110,132506856153134),(111,1085495067505139758),(112,127005002899502),(113,1058472921126289610),(116,4169428061659701960721),(117,14564114486),(118,129206039568541),(122,15772426273),(127,166029410197518),(130,15100682382),(138,138554572505116),(139,2028377149487147582856308617043978),(140,9298240006262598221958),(146,14020520860264505942123),(147,579425458335458254081504100399),(148,1085494518890561738),(149,127008694313162),(154,7464550726651088202417856934846512),(157,1013393482733314071),(159,3579064714899308675103),(165,711654513233231905),(168,428),(174,67706487500997274711064609),(175,58830449360938),(180,563016481123344413),(182,127006143668270),(183,391843406298734618),(189,14020088512495348850715),(190,15771746331),(191,15503638614),(193,1135039063265132679),(197,76170591740937046170452000),(200,132505379848334),(203,12987566240330920157216),(205,127007821275278),(208,9298244509318107635854),(209,1288047087694594062),(210,247603725516224686323537100806),(224,128657893621806),(226,4464548962832469975062),(228,80273610948643),(230,571983307853702849936423641110),(234,94018043199622),(236,124804368777350),(238,14905419600110310195234),(244,1013431422797611041),(246,15771844750),(264,1841990940500246534),(283,116010692018355),(286,13872496542762679066649),(302,1058448728984379531),(306,3187027),(310,2515283741154743727621145616498722),(311,1693419988130267192),(318,1008893188419747873),(319,8302007728900471832718),(325,15101296793),(329,1657386792527724592),(342,138554237444250),(343,129208119574663),(369,100067639189650),(376,123709018439833),(377,1080987070233444441),(379,208915598835820),(390,123709622509772),(397,111060204527687),(398,1135039063265132691),(404,17594266599438),(407,53332488683552),(423,963870386419859479),(446,13557252238),(450,9298244509318174744777),(453,1135039612953632910),(460,113652235457531251960594505),(465,98968060395688),(469,15772360908),(496,16174973137),(497,16174686254),(499,12550660142),(503,432),(515,563013732679901276),(518,420),(521,416),(526,424),(527,563012083009773610),(536,1522263958689046546),(538,15101165721),(541,98967590625448),(546,15101247693),(551,123709622509771),(555,15101305032),(560,76171219020333936612573384),(573,17594266632214),(576,8892389116998886039767),(587,39879294322437406574149104038595362856),(588,138549069258782),(598,58830784872486),(603,463901001343385614),(605,15053106169082507141192),(621,16175079569),(640,911200040096166688525549699102),(643,391843406298734606),(644,7785431122),(648,10551929453568162258958),(661,1917155),(664,10551929453568162258970),(668,463901001410535438),(675,13872514559909296537625),(681,72846488553457116522037415),(693,13208413748962376736809),(696,13282160193960348811304),(697,1010267275345448851108805279782),(701,120960708993171),(702,12987052816778924843040),(703,8855148803294063091727),(704,131957033337000),(711,17044175241230),(736,7785300018),(746,8264961087025680482354),(751,544988887064903712),(766,8264852962146884255774),(774,59380809392170),(779,1135007169776418870),(782,13208413754460539248678),(816,3514655),(817,3547451),(819,9298244509318241714379),(820,9298167905236373741599),(844,68727597629496),(857,132506722246832),(859,3547447),(865,3449191),(870,711649014735487006),(874,1035908187906162790),(875,1080944184179867760),(880,1884387),(887,1053922586415644778),(892,3514711),(914,106390084357094681826557981),(918,8389599324),(928,14094540954),(938,100063947694134),(941,13960265743),(946,12987070831177165439005),(951,4612231007314519523357),(1006,102816485294234),(1028,128650914357347),(1048,10551749296938616569873),(1052,15101296785),(1065,12618117929806504124441),(1122,1482928),(1128,3481903),(1137,886441239347352598665327599714),(1144,3481959),(1147,15772385490),(1149,1013396787845799966),(1154,3547423),(1156,68727597834347),(1157,11342651537),(1158,1013431425616298014),(1159,1053968768856514614),(1173,76171219020333936612540558),(1184,3514721),(1187,3449143),(1188,120960373448851),(1192,1134987379708313724),(1197,1135039612953886896),(1210,132506654949577),(1225,819735405792378934),(1232,1008923976489705526),(1261,139103322128538),(1280,1053929181136314398),(1282,13208332681418425950255),(1296,3449203),(1300,3416427),(1313,15772434602),(1314,208915598876764),(1316,7932847631706153353351),(1324,111834936554358917139660850),(1340,711654512695975969),(1357,13356005721448725102666),(1364,118211057508499),(1372,16980386008),(1393,13208413754460270772294),(1418,9298240006267967611082),(1447,1135039063265132714),(1457,842273197286178962),(1460,129207717511373),(1474,1612416766616059942),(1477,8486511180284925698087),(1527,120960373448861),(1555,1711436585461702748),(1571,1135033558256984169),(1586,1135039055613829232),(1590,842274295992426526),(1600,123157852962846),(1664,16175136913),(1680,13208350699117684908079),(1704,1134990677303369817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521676 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xbe00180090145 0x5600a80850005 0x1401580310069 0xa400183ef0cc6) (w 0x4400a8009005e 0x2ae2004c0090006 0x185c02380ad00ce 0x2b403385210996)) (q (w 0x213400180470012 0x182001c009008e 0x261e28183162a 0xeac09440158dc2) (w 0xa63078b69078a 0x199a015c0411149 0x6441fb837f170a 0xcc4001402f87c2))) (q (q (w 0xc02c8a428063 0xd2c001403b8dc2 0xfe1a48002807b 0xfec554805b03a9) (w 0x57c57183b906fe 0x8fc20e88f10a52 0x5a2020c00300fa 0x10602088a90b3a)) (q (w 0x126453841f1169 0x123c427813f0fe9 0x12402080a90e4a 0x10611f80250dfe) (w 0x168c2d28399092d 0x31943b2856b059e 0x22cc0158a590c1a 0x10442588a51162)))) (q (q (q (w 0x740e0803f022a 0x23c4012874b0dfe 0x8fc2068a21083a 0x1060dc80b88057) (w 0xac024c00d0c29 0x1060208a788057 0x1ac00f82a30269 0x7e30e81f300ea)) (q (w 0x32c00f89091151 0x8c046401f8006 0x25c01687b300aa 0x31945b18099047a) (w 0x7c42580070dae 0x1d2c39780050196 0xc20e88f1004a 0x8e0208002803f))) (q (q (w 0xac00e801f0381 0xa00fc03b007a 0x164001402b868a 0xee0ba8002805b) (w 0xa020c1730005 0x5c4001405582ce 0x17e1a1800280b3 0xa030c0930005)) (q (w 0xd040014067867a 0x1f61a3800280d7 0xa042c0890005 0x2fbc00140899292) (w 0x24e6408002811b 0xa04bc0970005 0x26c001409998da 0x28e05280028137))))) (q (q (q (q (w 0xa052c0ed0005 0x2cc00140ad8162 0x2ce12e80028163 0xa05cc57b0005) (w 0x32400140e596c6 0x30606080028193 0xa065c0cb0005 0x10c00140e78fba)) (q (w 0x33e06780028087 0xa06bc0d70005 0x5b400140ed87ce 0x37606e800281e3) (w 0x5a001caa90005 0x21c04f40178062 0x2fc48785f68063 0x8a043c103017a))) (q (q (w 0x11c00f402382f2 0x27e01680dd003f 0x243c42787550be1 0x2fe40488a6817b) (w 0x132404e83ed01bd 0x36405d800f0062 0x35c07280e700be 0xc41f180968063)) (q (w 0x7e023809f003e 0xc6423841f109d 0x1fd200fc0ed003d 0x10c077872d0652) (w 0xe1c1fc848500de 0x113c265803308ae 0x10e400180b913b6 0xe0678615003e)))) (q (q (q (w 0x213c3fa813b0651 0xfb42658a4505e2 0x13143a089db0eba 0x1bc11b80250992) (w 0x32c073808b00be 0x1312001c01f0006 0xe3c1fc827f0066 0x16c30a837d089e)) (q (w 0x212a001c01f0006 0x1212018c8490062 0x2a4254838f04fe 0x11ec07785310276) (w 0xa019c1510cc2 0x104067409d80d6 0x1854240851e813f 0xf406080c70bba))) (q (q (w 0x16640588097097a 0x212a058c6e1003e 0x7cc42388490c3a 0x1bc04580750066) (w 0x23c40a886610346 0x158c2804075883a 0x1cbc03a87ed0fe2 0x25c15183e3004a)) (q (w 0x2c40a4801f0196 0xe01e8003013a 0x213442480a7109d 0xe0248002803f) (w 0x1d621d80af0295 0xe02380ed0005 0x1b52045c06f00e1 0x22a04bc0410076)))))) (q (q (q (q (q (w 0x10ec28880830102 0xf40158093003e 0x2a40a8866100c2 0x22e05180030c1e) (w 0x70401f80230229 0x8e051808b007a 0xca43f789090fe9 0x204038806f0086)) (q (w 0x10d421d834f0106 0x183c03084450056 0xc01e80070146 0xac03a40078046) (w 0x1c0008061007e 0x2542c040018046 0x16c1fc855f075a 0x33c003c0690722))) (q (q (w 0x28c001852b0002 0x3a000c06700be 0x38407380e500fa 0x374000c0010006) (w 0xfe2011c02d001f 0x16dc2a940438aaa 0x39c1d180bb019a 0xc00080b50146)) (q (w 0x27a000c00f0046 0x14ac0008003000e 0x1e01680dd005a 0x10401d81d90191) (w 0x3e00180b7078a 0x264c366816f0151 0x10401d80b70c1e 0x1c00081490006)))) (q (q (q (w 0x254448486ee8047 0x10401d80a1007a 0x3c00180b700aa 0x401180070196) (w 0x405680dc8003 0xc07880030c22 0xe01e80148003 0xb8c00180050135)) (q (w 0x1b8418e40038002 0x1c1398072800f 0xf400080030016 0xf43708b4e8007) (w 0x354419740078006 0x1d7400e85d5184e 0xc34048400b804a 0x132c006890b0016))) (q (q (w 0x21404487410c2a 0x42068a2114b2 0x394003803d0596 0xc02f807d0746) (w 0x229c07487928017 0x311c690400f8fe6 0x22200ac8a9115e 0x3c00a872d0996)) (q (w 0xb2c00f8a590016 0xf4072805f010a 0x288420e88f10006 0xe0008007081a) (w 0x68a003c289060d 0xab2005c329002e 0x2a007c615007a 0x23440a8866101fe))))) (q (q (q (q (w 0xc4c180400b883a 0x45c0254015859e 0x15ac136824b0486 0x227c4578529095a) (w 0x5420e88f1103e 0x5e206894703fa 0x36c2b5853703b9 0x92c12185291a42)) (q (w 0x12dc0058087020e 0x23c4468832901fe 0x7f400a8a21083a 0x26a005c40d128e) (w 0x14a42f980050596 0x103451081a1003a 0x17ec005806f0002 0x15ca005c001002e))) (q (q (w 0x41c112824b0422 0xca429c84b7010e 0x7f42a6840d1442 0x1e4a00bc41d11e2) (w 0x158400b80771a02 0x206c05f88ad0a9a 0x23c42e581fd0016 0x10c2005c001083a)) (q (w 0xe842b8871704ca 0x1a6413785c1087e 0x1d2c0fa82fd05fe 0x9ba00bc5fb004a) (w 0xa440698315044a 0x41c00b8015051e 0x19841948511010e 0x2344012874b02a2)))) (q (q (q (w 0x10345108947083a 0x5e2fd88a3111e 0x1e341c5841b1255 0x22a400b806f00ee) (w 0x172c000800b114e 0x169402781a48017 0x12dc306815f00ba 0x179c1fe85fc802f)) (q (w 0xc1415186b30c36 0x34c00c801b0a72 0x542b082d9002e 0x34842b58a050be6) (w 0x1fbc3fa8a0103fa 0x1fa43f684990fe6 0x1074478800b0fb2 0x42068a21128e))) (q (q (w 0xbdc1ed80c28017 0x6c25640158e5a 0x68c036801503fe 0x1d740a886610652) (w 0x1d2c20e88f10732 0x12ec3964015804a 0x1e40d082111082 0x31400a806f00f6)) (q (w 0x1d5442485f30732 0x2f4427890f109a 0x1fec42188470fbe 0x1d2c4788a210016) (w 0x3c012841d081a 0xe01e80030002 0xa005c30f0a8d 0x1ed2001c02b0092))))))) (q (q (q (q (q (q (w 0x1ac521400f8c3a 0x292200ac0030dc2 0x5e01c890b00ae 0x20c43c687af012e) (w 0x1bc23d80f901de 0x198429880a90346 0x660a4800102a2 0x1df43c98569006d)) (q (w 0x7420d8d21095a 0xe2c0fe81a108c2 0x1074478802f06ee 0x1eca00dc00103fa) (w 0x8e36b8791002e 0x34842568565006d 0xae0fe878f0efa 0x34841cd81c9006d))) (q (q (w 0x107447886ef024e 0x5c007801c805b 0x8c015802d0066 0x107447880410076) (w 0x11ec07c80ef1062 0x2a40d1807900de 0x5240a886610a62 0x11ec418801b03fa)) (q (w 0x19840d1807900de 0x5400c814902a2 0x256a007c0010006 0x34842b085390546) (w 0x23a00bc41d11e2 0x105c25e84bf011a 0x1bc3ad83fb07fa 0x1fbc256837f002e)))) (q (q (q (w 0x18743f9401783fa 0x23c43f787f103fa 0x3c3f68015083a 0x5400180170002) (w 0xf4000800f0fda 0xee418d8550801f 0x2a6c14482870526 0x1cbc42580310b3a)) (q (w 0x28a420686c3004a 0x2124423890f0826 0x238a00bc84f00de 0x1bc01e80170836) (w 0x211c41881a30f06 0x1b0c007890f0fbe 0x5241f7840d120a 0x3e0008003002a))) (q (q (w 0xfbc482853102fd 0x183c28380a8802b 0x2640058798802f 0x5f400a400b91f6) (w 0x223200cc01700de 0x66c0e28377086a 0x1e5445a804d0f6e 0x42c288806f00ee)) (q (w 0x544330860f0152 0x64007401b8002 0x1e3c082801c8033 0xb2c0038588803b) (w 0x141be809b0772 0xfbc35b806f0002 0x5242ce84131452 0x540cc8077003a))))) (q (q (q (q (w 0x6c00b801900de 0x1e000800f007a 0x41444482f30399 0x540cc80070afe) (w 0x400b806f0c1e 0x10c6804007801e 0x7143c440158836 0x1bc03b80150f26)) (q (w 0x2a408580110652 0x400780190c1e 0x38c3f34007800e 0x1fcc28481970852) (w 0xf1400485270932 0x183c3f281511282 0x46003800f007a 0x294247876f0f71))) (q (q (w 0x25d43f287e70fe6 0x1fd41e2860f0052 0x44003800f007a 0x56486828a8023) (w 0x24c026828b0f31 0x12643f984070996 0x183c3f287f10fea 0x1c00887ef001e)) (q (w 0xfc3dc4017807a 0xe1400a40198e4a 0x1343cc80190fce 0x1f9437f80170fe6) (w 0x1fd4008860f004a 0x1e01e800f000e 0x5444a081971099 0x1c007860f0152)))) (q (q (q (w 0x10a4429884c8023 0x4ac14588f70f42 0x1f7c0088841078a 0x183c05481510df2) (w 0xf400f8007001e 0x2940c54011800e 0xa430783c512ea 0x177c031857c802b)) (q (w 0x213405488411342 0xe1402240178eaa 0x9437f874b002e 0x183c00885cb002a) (w 0xf400380eb109e 0x1e023800f0a8a 0x140f680410231 0x231403e815c801f))) (q (q (w 0x9f406a82c71216 0xabc0074011807e 0x3c4848012801f 0x1d740bd858f00de) (w 0x19a40dc80251116 0x42c01e80a1022a 0x1c03280470156 0x4943da400f807e)) (q (w 0x1d740da883900fe 0xd405081150296 0x24401f8053004a 0xf400780f5088a) (w 0x1c02380ab001a 0x222c30e8884801b 0x4c08a81b91716 0x1034361803d008e)))))) (q (q (q (w 0x1ed40288d20801f 0x45402981b50f5e 0x1b0c0078091006a 0x2841f7840d0d6e) (w 0x1b84001800900aa 0x11c01e80ab001a 0xe00380650002 0x105c26d81e90a45)) (q (w 0xe00380030022 0x1e6400581e90515 0x194012804d0e96 0xf43fa80470156) (w 0xc3f980070126 0x2cc0ea80e48007 0x34404d40078006 0x1a000c001000a))) (q (w 0x6bc01380470042 0x9c0008003035a 0x16400181ad035e 0x6) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h55 h57 h59 h61 h80 h94 h95 h96 h97 h103 h109 h111 h119 h124 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3986,(R u1 Z8 1),(R u1 Z8 1)⟩,Z937,Z2026,(R u57 Z2971 57)⟩,⟨⟨(R u103 Z330 103),Z4133,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u94 (R u82 Z1120 82) 94),(R u123 Z2212 123),Z3463⟩,⟨Z522,(R (R Z1363 u31 31) u59 59),(R u63 Z2401 63),Z3759⟩,⟨(R Z694 u30 30),Z1766,(R Z2699 u124 124),Z3900⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4016,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z972 18),Z2054,(R Z3094 u59 59)⟩,⟨⟨Z375,Z4152,Z375,Z375⟩,(R (R Z1181 u95 95) u119 119),Z2243,Z3540⟩,⟨Z555,(R u96 Z1421 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3803⟩,⟨(R Z747 u31 31),(R u34 Z1813 34),Z2757,Z3923⟩⟩,⟨⟨⟨Z186,Z4041,Z186,Z186⟩,Z1025,(R u34 Z2122 34),(R u63 Z3269 63)⟩,⟨(R u1 Z423 1),(R u96 Z1225 96),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3589⟩,⟨(R Z614 u80 80),(R u94 Z1481 94),(R u98 (R u82 Z2586 82) 98),Z3837⟩,⟨Z788,(R u103 Z1881 103),Z2794,Z3944⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4063 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1072,Z2175,Z3337⟩,⟨Z471,(R Z1283 u121 121),(R u109 Z2359 109),Z3647⟩,⟨(R u109 Z648 109),(R u96 (R u94 Z1643 94) 96),Z2647,Z3875⟩,⟨(R u82 Z902 82),(R u98 Z1937 98),(R (R Z2906 u119 119) u128 128),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4000,(R u65 Z26 65),(R u65 Z26 65)⟩,Z950,Z2031,Z2991⟩,⟨⟨(R u103 Z335 103),Z4137,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1141,Z2224,Z3489⟩,⟨Z530,(R u123 Z1376 123),Z2439,Z3764⟩,⟨(R u94 Z714 94),(R u103 Z1778 103),(R (R Z2724 u55 55) u61 61),Z3909⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z997 82),Z2064,(R Z3198 u61 61)⟩,⟨⟨Z385,Z4157,Z385,Z385⟩,Z1188,Z2256,Z3560⟩,⟨Z562,Z1428,(R u57 Z2499 57),Z3813⟩,⟨Z761,(R u98 Z1829 98),Z2767,Z3931⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4045,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1038,(R u98 Z2145 98),Z3318⟩,⟨(R u65 Z437 65),Z1231,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3595⟩,⟨Z618,(R u96 (R u94 Z1529 94) 96),Z2598,Z3854⟩,⟨Z830,(R u103 Z1894 103),Z2805,Z3952⟩⟩,⟨⟨⟨Z261,Z4088,Z261,Z261⟩,(R u18 Z1077 18),Z2183,Z3385⟩,⟨Z498,(R u18 Z1290 18),(R u109 Z2364 109),Z3670⟩,⟨Z656,(R u34 (R u1 Z1668 1) 34),Z2655,Z3880⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),(R Z2911 u128 128),Z3973⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4006,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z961,(R u103 Z2042 103),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u103 Z342 103),Z4142,(R u103 Z342 103),(R u103 Z342 103)⟩,(R (R Z1155 u31 31) u55 55),Z2230,Z3500⟩,⟨Z542,Z1397,Z2453,Z3786⟩,⟨Z725,(R u103 Z1791 103),Z2736,Z3914⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4028,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1007 82),(R Z2086 u45 45),(R u94 Z3221 94)⟩,⟨⟨(R Z401 u80 80),(R Z4163 u124 124),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 Z1210 96),(R Z2270 u124 124),Z3575⟩,⟨Z568,Z1447,(R (R Z2539 u97 97) u121 121),Z3827⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1839 98),Z2779,Z3935⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4051,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1048,(R u98 Z2154 98),Z3323⟩,⟨(R u65 Z446 65),(R u57 Z1242 57),Z2343,Z3632⟩,⟨Z624,(R u96 (R u94 Z1538 94) 96),(R (R Z2620 u55 55) u59 59),Z3861⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),(R Z2880 u55 55),Z3956⟩⟩,⟨⟨⟨Z302,Z4115,Z302,Z302⟩,(R u82 Z1103 82),(R Z2195 u59 59),Z3427⟩,⟨Z513,(R u82 Z1322 82),Z2369,Z3706⟩,⟨(R u109 Z660 109),(R u98 Z1735 98),Z2670,Z3884⟩,⟨(R u82 (R Z916 u66 66) 82),(R u103 Z1997 103),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4010,(R u1 Z101 1),(R u1 Z101 1)⟩,Z966,(R u103 Z2046 103),Z3086⟩,⟨⟨(R u103 Z346 103),Z4146,(R u103 Z346 103),(R u103 Z346 103)⟩,(R Z1176 u95 95),Z2236,Z3531⟩,⟨Z546,Z1410,Z2460,Z3794⟩,⟨Z735,(R u34 Z1801 34),(R (R Z2752 u119 119) u125 125),Z3919⟩⟩,⟨⟨⟨Z172,Z4033,Z172,Z172⟩,(R u82 Z1011 82),(R u109 Z2103 109),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z406,(R u96 Z1216 96),(R Z2275 u124 124),Z3581⟩,⟨Z588,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3831⟩,⟨Z781,Z1852,Z2787,Z3940⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4058,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1064,Z2166,Z3328⟩,⟨(R u65 Z452 65),(R u57 Z1251 57),Z2349,Z3639⟩,⟨(R Z643 u45 45),(R u96 (R u94 Z1542 94) 96),Z2630,Z3866⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1917 34),Z2897,Z3961⟩⟩,⟨⟨⟨Z314,Z4119,Z314,Z314⟩,(R u94 (R u82 Z1113 82) 94),(R u123 Z2204 123),Z3451⟩,⟨Z518,Z1341,Z2375,Z3722⟩,⟨Z671,(R u98 Z1740 98),Z2680,Z3896⟩,⟨Z926,(R (R (R u103 Z2009 103) u111 111) u119 119),Z2965,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3995,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z940,Z2027,(R u57 Z2972 57)⟩,⟨⟨Z331,Z4134,Z331,Z331⟩,Z1129,(R u123 Z2216 123),Z3465⟩,⟨Z524,(R (R Z1364 u31 31) u59 59),Z2435,Z3760⟩,⟨(R Z695 u30 30),(R Z1768 u39 39),Z2700,Z3901⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4017,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z981 18),Z2055,(R Z3096 u59 59)⟩,⟨⟨Z376,Z4153,Z376,Z376⟩,Z1182,Z2250,Z3542⟩,⟨Z556,Z1423,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3805⟩,⟨(R Z748 u31 31),(R u98 Z1826 98),Z2761,Z3924⟩⟩,⟨⟨⟨Z187,Z4042,Z187,Z187⟩,Z1027,(R u34 Z2125 34),(R u63 Z3270 63)⟩,⟨(R u1 Z424 1),(R u96 Z1226 96),(R (R u109 Z2324 109) u111 111),Z3591⟩,⟨Z615,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3839⟩,⟨Z790,(R u109 Z1886 109),Z2799,Z3945⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4064,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1074,Z2177,Z3339⟩,⟨Z486,(R Z1285 u121 121),(R u109 Z2361 109),Z3651⟩,⟨(R u109 Z651 109),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2652,Z3876⟩,⟨(R u82 Z903 82),(R u98 Z1942 98),(R (R Z2907 u119 119) u128 128),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4002,(R u65 Z28 65),(R u65 Z28 65)⟩,Z951,(R u103 Z2039 103),Z3010⟩,⟨⟨(R u103 Z336 103),(R Z4139 u124 124),(R u103 Z336 103),(R u103 Z336 103)⟩,(R (R Z1151 u31 31) u55 55),Z2226,Z3491⟩,⟨Z531,(R u123 Z1377 123),Z2446,Z3773⟩,⟨(R u94 Z716 94),(R u103 Z1779 103),(R (R Z2726 u55 55) u61 61),Z3911⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4025,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z998 82),(R u57 Z2067 57),(R (R Z3199 u30 30) u61 61)⟩,⟨⟨Z389,Z4158,Z389,Z389⟩,Z1189,Z2258,Z3566⟩,⟨Z563,(R u96 Z1432 96),Z2511,Z3817⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1836 98),Z2768,Z3932⟩⟩,⟨⟨⟨Z194,Z4046,Z194,Z194⟩,Z1039,(R u98 Z2148 98),Z3319⟩,⟨(R u65 Z440 65),Z1235,Z2329,Z3596⟩,⟨Z619,(R u96 (R u94 Z1530 94) 96),(R (R Z2615 u55 55) u59 59),Z3858⟩,⟨(R u18 (R u1 Z833 1) 18),(R u109 Z1898 109),Z2859,Z3953⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4095,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1083 18),Z2185,Z3392⟩,⟨(R Z509 u66 66),(R u18 Z1303 18),(R u109 Z2365 109),Z3697⟩,⟨(R u109 Z657 109),(R u34 (R u1 Z1669 1) 34),Z2656,Z3881⟩,⟨(R u82 Z910 82),(R u103 Z1985 103),(R u57 Z2920 57),Z3974⟩⟩⟩,⟨⟨⟨⟨Z88,Z4007,Z88,Z88⟩,Z962,(R u103 Z2043 103),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z343,Z4143,Z343,Z343⟩,Z1158,Z2231,Z3505⟩,⟨Z543,Z1398,Z2456,Z3787⟩,⟨Z726,(R Z1796 u97 97),(R (R Z2747 u119 119) u125 125),(R Z3916 u124 124)⟩⟩,⟨⟨⟨Z139,Z4029,Z139,Z139⟩,(R u82 Z1008 82),(R u109 Z2091 109),(R u94 Z3223 94)⟩,⟨⟨(R Z403 u80 80),Z4164,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1212,(R Z2272 u124 124),Z3577⟩,⟨Z571,Z1464,Z2541,Z3828⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1840 98),Z2781,Z3936⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4054,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1051,(R u98 Z2157 98),Z3324⟩,⟨(R u65 Z447 65),(R u57 Z1245 57),Z2344,Z3633⟩,⟨Z626,(R u96 (R u94 Z1539 94) 96),Z2624,Z3862⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),(R Z2881 u55 55),Z3957⟩⟩,⟨⟨⟨Z303,Z4116,Z303,Z303⟩,(R u94 (R u82 Z1107 82) 94),(R Z2196 u59 59),Z3432⟩,⟨Z515,(R u94 (R u82 Z1325 82) 94),Z2370,Z3716⟩,⟨(R u109 Z663 109),(R u98 Z1736 98),Z2671,Z3885⟩,⟨Z917,(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z3979 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4013 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,Z967,(R u103 Z2047 103),Z3091⟩,⟨⟨Z347,(R Z4149 u124 124),Z347,Z347⟩,(R (R Z1177 u95 95) u119 119),Z2239,Z3536⟩,⟨Z547,Z1414,Z2461,Z3799⟩,⟨Z739,(R u34 Z1802 34),Z2753,Z3920⟩⟩,⟨⟨⟨Z173,Z4034,Z173,Z173⟩,(R u82 Z1012 82),(R (R Z2114 u97 97) u121 121),(R u63 Z3265 63)⟩,⟨(R u1 Z417 1),(R u96 Z1217 96),(R u109 Z2307 109),Z3582⟩,⟨Z590,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3832⟩,⟨Z782,Z1862,Z2788,Z3941⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4059,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1065,Z2170,Z3331⟩,⟨Z455,(R u57 Z1254 57),(R u109 Z2356 109),Z3641⟩,⟨Z645,(R u94 Z1545 94),(R u123 Z2634 123),Z3868⟩,⟨(R u18 Z890 18),(R u34 Z1922 34),Z2898,Z3962⟩⟩,⟨⟨⟨Z317,Z4120,Z317,Z317⟩,(R u82 Z1114 82),(R u123 Z2206 123),Z3456⟩,⟨Z519,Z1344,Z2381,Z3724⟩,⟨Z675,(R u98 Z1742 98),Z2692,Z3897⟩,⟨Z934,(R (R (R u103 Z2010 103) u111 111) u119 119),(R u57 Z2966 57),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3996,(R u65 Z24 65),(R u65 Z24 65)⟩,Z941,Z2028,Z2977⟩,⟨⟨(R u103 Z333 103),Z4135,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1130,(R Z2218 u111 111),Z3467⟩,⟨Z525,(R (R Z1366 u31 31) u59 59),Z2436,Z3762⟩,⟨(R u94 Z703 94),(R Z1769 u39 39),(R (R Z2721 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4018,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z983 18),Z2057,Z3177⟩,⟨⟨Z378,Z4154,Z378,Z378⟩,Z1185,Z2253,Z3543⟩,⟨Z557,(R u96 Z1425 96),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3806⟩,⟨(R Z749 u31 31),(R u98 Z1827 98),Z2762,Z3926⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4043,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1032,(R u34 Z2128 34),(R u63 Z3272 63)⟩,⟨(R u1 Z426 1),Z1227,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3593⟩,⟨(R Z616 u80 80),(R u96 (R u94 Z1527 94) 96),Z2594,Z3841⟩,⟨Z792,(R u109 (R u103 Z1892 103) 109),Z2802,Z3947⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4081,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1075,Z2179,Z3341⟩,⟨Z489,(R Z1286 u121 121),(R u109 Z2362 109),Z3661⟩,⟨(R u109 Z653 109),(R u34 (R u1 Z1663 1) 34),Z2653,Z3877⟩,⟨(R u82 Z906 82),(R u98 Z1943 98),(R (R Z2909 u119 119) u128 128),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4003,(R u65 Z29 65),(R u65 Z29 65)⟩,Z953,(R u103 Z2040 103),(R (R Z3015 u121 121) u124 124)⟩,⟨⟨Z340,Z4140,Z340,Z340⟩,(R (R Z1153 u31 31) u55 55),Z2228,Z3495⟩,⟨Z534,(R Z1388 u95 95),Z2448,Z3774⟩,⟨(R Z719 u80 80),(R u103 Z1789 103),Z2732,Z3912⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4026,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z999 82),(R u57 Z2074 57),(R (R Z3200 u30 30) u61 61)⟩,⟨⟨Z395,(R Z4160 u124 124),Z395,Z395⟩,Z1192,Z2262,Z3572⟩,⟨Z564,(R u96 Z1437 96),(R Z2537 u97 97),Z3823⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1837 98),Z2773,Z3933⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4048 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1043,(R u98 Z2151 98),Z3320⟩,⟨(R u65 Z441 65),Z1236,Z2341,Z3613⟩,⟨Z620,(R u94 Z1532 94),(R (R Z2616 u55 55) u59 59),Z3859⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,Z2871,Z3954⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4099 u124 124),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1089 18),(R Z2191 u59 59),Z3397⟩,⟨(R Z510 u66 66),(R Z1311 u30 30),Z2367,Z3703⟩,⟨Z658,(R u34 Z1719 34),Z2664,Z3882⟩,⟨(R u82 Z912 82),(R u103 Z1988 103),(R u57 Z2921 57),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4008,(R u1 Z99 1),(R u1 Z99 1)⟩,Z964,(R u103 Z2044 103),(R (R u123 (R Z3068 u121 121) 123) u124 124)⟩,⟨⟨(R u103 Z344 103),Z4144,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1161,Z2233,Z3524⟩,⟨Z544,Z1403,Z2458,Z3789⟩,⟨Z728,Z1799,(R (R Z2748 u119 119) u125 125),Z3917⟩⟩,⟨⟨⟨Z141,Z4030,Z141,Z141⟩,(R u82 Z1009 82),Z2094,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z404 u80 80),(R Z4167 u124 124),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1213 96),(R Z2273 u124 124),Z3578⟩,⟨Z573,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3829⟩,⟨Z778,(R u98 Z1841 98),Z2782,(R Z3938 u124 124)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4056,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1053,(R u98 Z2158 98),Z3325⟩,⟨(R u65 Z449 65),Z1247,Z2345,Z3635⟩,⟨Z630,(R u96 (R u94 Z1540 94) 96),(R u123 Z2628 123),Z3863⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1912 34),(R Z2883 u55 55),(R Z3959 u124 124)⟩⟩,⟨⟨⟨Z305,Z4117,Z305,Z305⟩,(R u82 Z1108 82),(R u123 Z2199 123),Z3437⟩,⟨Z516,(R u94 (R u82 Z1331 82) 94),Z2371,Z3718⟩,⟨(R u109 Z664 109),(R u98 Z1737 98),Z2673,Z3886⟩,⟨Z922,(R (R u103 Z2006 103) u111 111),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4014 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,Z2051,(R Z3092 u59 59)⟩,⟨⟨Z353,(R Z4150 u124 124),Z353,Z353⟩,(R (R Z1179 u95 95) u119 119),Z2240,Z3538⟩,⟨Z550,(R Z1415 u32 32),Z2472,Z3800⟩,⟨Z742,(R u34 Z1810 34),Z2755,Z3921⟩⟩,⟨⟨⟨Z175,Z4036,Z175,Z175⟩,Z1021,Z2117,(R u63 Z3266 63)⟩,⟨(R u1 Z420 1),(R u96 Z1222 96),(R u109 Z2311 109),Z3585⟩,⟨(R Z612 u80 80),(R u94 Z1478 94),(R u98 (R u82 Z2577 82) 98),Z3833⟩,⟨Z784,(R (R Z1874 u39 39) u45 45),Z2789,Z3942⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4060,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1069,Z2171,Z3333⟩,⟨Z459,Z1256,(R u109 Z2357 109),Z3642⟩,⟨Z646,(R u94 Z1546 94),(R u123 Z2640 123),Z3873⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),Z2901,Z3963⟩⟩,⟨⟨⟨(R Z323 u39 39),(R Z4122 u124 124),(R Z323 u39 39),(R Z323 u39 39)⟩,(R u82 Z1115 82),(R u123 Z2210 123),Z3460⟩,⟨Z520,Z1349,(R u63 Z2388 63),Z3756⟩,⟨Z678,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2695 u124 124),Z3898⟩,⟨Z935,Z2011,(R u57 Z2968 57),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3999,(R u65 Z25 65),(R u65 Z25 65)⟩,Z948,Z2029,Z2978⟩,⟨⟨Z334,Z4136,Z334,Z334⟩,Z1132,Z2223,Z3488⟩,⟨Z529,(R (R Z1367 u31 31) u59 59),Z2437,Z3763⟩,⟨Z704,(R u103 Z1777 103),(R (R Z2722 u55 55) u61 61),Z3907⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4020,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z985 18),Z2063,Z3194⟩,⟨⟨Z383,(R Z4156 u124 124),Z383,Z383⟩,Z1186,Z2254,Z3559⟩,⟨Z561,(R u96 Z1426 96),Z2488,Z3810⟩,⟨(R Z750 u31 31),(R u98 Z1828 98),Z2763,Z3929⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4044,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1037,(R u34 Z2131 34),Z3317⟩,⟨(R u65 Z434 65),(R u96 Z1228 96),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3594⟩,⟨(R Z617 u80 80),(R u96 (R u94 Z1528 94) 96),Z2597,Z3849⟩,⟨Z795,(R u109 (R u103 Z1893 103) 109),Z2804,Z3950⟩⟩,⟨⟨⟨Z249,Z4085,Z249,Z249⟩,Z1076,Z2181,Z3359⟩,⟨Z497,Z1288,(R u109 Z2363 109),Z3665⟩,⟨(R u109 Z654 109),(R u34 (R u1 Z1666 1) 34),Z2654,Z3879⟩,⟨(R u82 Z907 82),(R u98 Z1944 98),(R (R Z2910 u119 119) u128 128),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4004,(R u65 Z31 65),(R u65 Z31 65)⟩,Z960,(R u103 Z2041 103),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u103 Z341 103),Z4141,(R u103 Z341 103),(R u103 Z341 103)⟩,(R (R Z1154 u31 31) u55 55),Z2229,Z3496⟩,⟨Z539,Z1394,Z2450,Z3784⟩,⟨Z724,(R u103 Z1790 103),Z2733,Z3913⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4027,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1000 82),(R u57 Z2080 57),(R (R Z3201 u30 30) u61 61)⟩,⟨⟨(R Z400 u80 80),Z4161,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1198,Z2267,Z3574⟩,⟨Z565,(R Z1444 u124 124),(R (R Z2538 u97 97) u121 121),Z3826⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1838 98),Z2778,Z3934⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4049,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1046,(R u98 Z2152 98),Z3321⟩,⟨(R u65 Z443 65),(R u57 Z1239 57),Z2342,Z3620⟩,⟨Z621,(R u94 Z1533 94),(R (R Z2619 u55 55) u59 59),Z3860⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1906 34),Z2872,Z3955⟩⟩,⟨⟨⟨Z300,Z4101,Z300,Z300⟩,(R Z1100 u30 30),(R Z2193 u59 59),Z3399⟩,⟨Z512,(R u94 (R u82 Z1319 82) 94),Z2368,Z3704⟩,⟨(R u109 Z659 109),(R u34 (R Z1729 u2 2) 34),Z2665,Z3883⟩,⟨(R u82 Z914 82),(R u103 Z1991 103),(R u57 Z2922 57),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4009,(R u1 Z100 1),(R u1 Z100 1)⟩,Z965,(R u103 Z2045 103),Z3085⟩,⟨⟨(R u103 Z345 103),Z4145,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1167,Z2235,Z3525⟩,⟨Z545,Z1404,Z2459,Z3793⟩,⟨Z729,(R u34 Z1800 34),(R (R Z2750 u119 119) u125 125),Z3918⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4032 u124 124),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1010 82),(R u109 Z2097 109),(R u63 Z3235 63)⟩,⟨(R Z405 u80 80),Z1215,(R Z2274 u124 124),Z3579⟩,⟨Z574,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3830⟩,⟨Z779,Z1850,Z2783,Z3939⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4057,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1063,(R u98 Z2161 98),Z3327⟩,⟨(R u65 Z450 65),(R u57 Z1248 57),Z2348,Z3637⟩,⟨Z632,(R u96 (R u94 Z1541 94) 96),(R u123 Z2629 123),Z3864⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1916 34),(R Z2884 u55 55),Z3960⟩⟩,⟨⟨⟨Z308,Z4118,Z308,Z308⟩,(R u82 Z1109 82),Z2200,Z3445⟩,⟨Z517,(R u94 (R u82 Z1332 82) 94),Z2374,Z3719⟩,⟨Z665,(R u98 Z1739 98),Z2679,Z3895⟩,⟨Z924,(R (R (R u103 Z2008 103) u111 111) u119 119),(R (R (R u57 Z2938 57) u59 59) u61 61),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4015,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z971 18),Z2052,(R Z3093 u59 59)⟩,⟨⟨Z374,Z4151,Z374,Z374⟩,(R (R Z1180 u95 95) u119 119),Z2242,Z3539⟩,⟨Z551,(R Z1420 u32 32),(R (R Z2482 u111 111) u128 128),Z3801⟩,⟨(R Z745 u31 31),(R u34 Z1811 34),Z2756,Z3922⟩⟩,⟨⟨⟨Z184,Z4039,Z184,Z184⟩,Z1023,(R u34 Z2119 34),(R u63 Z3267 63)⟩,⟨(R u1 Z421 1),(R u96 Z1223 96),(R u109 Z2320 109),Z3587⟩,⟨(R Z613 u80 80),(R u94 Z1479 94),(R u98 (R u82 Z2583 82) 98),Z3835⟩,⟨Z786,(R u109 (R u103 Z1880 103) 109),Z2793,Z3943⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4061,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1070,Z2174,Z3335⟩,⟨Z460,Z1273,(R u109 Z2358 109),Z3644⟩,⟨Z647,(R u94 Z1551 94),(R Z2643 u119 119),Z3874⟩,⟨(R u82 Z901 82),(R u98 Z1936 98),Z2904,Z3964⟩⟩,⟨⟨⟨Z328,Z4123,Z328,Z328⟩,(R u94 (R u82 Z1119 82) 94),Z2211,Z3462⟩,⟨Z521,Z1355,(R u63 Z2392 63),Z3758⟩,⟨(R Z692 u30 30),Z1746,(R Z2697 u124 124),Z3899⟩,⟨Z936,Z2025,(R u57 Z2969 57),Z3985⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
