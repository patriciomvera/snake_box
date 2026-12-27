import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2568800 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3260771) (lf 155655) (lf 155655)) (lf 11342766217) (lf 14564270279) (lf 1630361895557480490)) (node (node (lf 918828892453707914) (lf 136349106503696) (lf 918828892453707914) (lf 918828892453707914)) (lf 1071952929991475342) (lf 132505178579089) (lf 1085497268139327664)) (node (node (lf 1237015) (lf 123159932829786) (lf 1237015) (lf 1237015)) (lf 12416622771) (lf 1558296054712647754) (lf 16980549869)) (node (lf 10537312397) (lf 172627285393434) (lf 123709890961569) (lf 3457327))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (lf 58827831861259) (lf 120410282221707) (lf 68727060930667)) (node (node (lf 96216999387271) (lf 105563585773596) (lf 96216999387271) (lf 96216999387271)) (lf 62125695639569) (lf 133604958691475) (lf 2007157)) (node (node (lf 48932092846103) (lf 136354877866086) (lf 48932092846103) (lf 48932092846103)) (lf 1396146674501828630) (lf 53332555817037) (lf 8657838145)) (node (lf 106113677861009) (lf 16980074653) (lf 16242262243) (lf 3359035))) (node (node (node (lf 110512261177481) (lf 3375481) (lf 110512261177481) (lf 110512261177481)) (lf 1053944578930204810) (lf 14832738507) (lf 139104396091565)) (node (node (lf 97317584773257) (lf 105565330604086) (lf 97317584773257) (lf 97317584773257)) (lf 132504104607913) (lf 16443416787) (lf 139104933028053)) (node (lf 1269787) (lf 35737953558553) (lf 139103322218715) (lf 3457297)) (node (lf 30239724216359) (lf 175926222979120) (lf 1044962122311188646) (lf 3227973))) (node (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (lf 1433647) (lf 1712209) (lf 13577380161132188991568)) (node (node (lf 10134659219) (lf 119859653066816) (lf 10134659219) (lf 10134659219)) (lf 102816619602099) (lf 66526426767385) (lf 136905641107641)) (node (lf 102814874558603) (lf 136902151184567) (lf 9298154428528259072156) (lf 3522847)) (node (lf 100617059360903) (lf 1630279) (lf 136904835915977) (lf 3211609)))) (node (node (node (node (lf 1204363) (lf 3424615) (lf 1204363) (lf 1204363)) (lf 15637815465) (lf 14027399305) (lf 130307900334283)) (node (node (lf 1140973575) (lf 102264782405656) (lf 1140973575) (lf 1140973575)) (lf 62125695688749) (lf 132506252353681) (lf 1666395641519816786)) (node (node (lf 3691175955) (lf 133055537627226) (lf 3691175955) (lf 3691175955)) (lf 1515701) (lf 122610379350227) (lf 3129472)) (node (lf 1812127759) (lf 12550824091) (lf 1013431976714764448) (lf 3162419))) (node (node (node (lf 13355835527) (lf 3408241) (lf 13355835527) (lf 13355835527)) (lf 102816082665643) (lf 128656552321162) (lf 68727060930637)) (node (node (lf 95667109314694) (lf 126454307012636) (lf 95667109314694) (lf 95667109314694)) (lf 97318524526737) (lf 133055135768722) (lf 68727329415253)) (node (node (lf 119307817394327) (lf 136355146301546) (lf 119307817394327) (lf 119307817394327)) (lf 101717107957911) (lf 51133398229021) (lf 3227907)) (node (lf 864779649611399312) (lf 16980123821) (lf 1612345848116297798) (lf 3506491))) (node (node (node (lf 900812294652502150) (lf 3539321) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288702989) (lf 15906611405) (lf 1135039063399170220)) (node (node (lf 7674638247921714299016) (lf 136351656640566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855234388183685070992) (lf 14564368533) (lf 1135041812513849524)) (node (lf 6107144219) (lf 35737953542169) (lf 139103053766861) (lf 3211543)) (node (lf 56628540203047) (lf 1441222253865271344) (lf 66528037642343) (lf 3162439))) (node (node (node (lf 13624270987) (lf 85771570872336) (lf 13624270987) (lf 13624270987)) (lf 1360113478899417102) (lf 5436416017) (lf 13577380161131920359472)) (node (node (lf 14161207443) (lf 131954281152576) (lf 14161207443) (lf 14161207443)) (lf 133602810945683) (lf 136904298930389) (lf 136905573990584)) (node (lf 837755303000948874) (lf 106115288703129) (lf 1843297) (lf 3260709)) (node (lf 819750800968704134) (lf 15436677319) (lf 132506789159081) (lf 3490139)))) (node (node (node (node (lf 1543626759) (lf 3309929) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034123400) (lf 8560262142083443769480) (lf 131407411962027)) (node (node (lf 3154239499) (lf 126454038577176) (lf 3154239499) (lf 3154239499)) (lf 35737416622097) (lf 1080987069898621072) (lf 134706483716307)) (node (node (lf 100615582834823) (lf 128657893703776) (lf 100615582834823) (lf 100615582834823)) (lf 2007221) (lf 122610245066907) (lf 8658067569)) (node (lf 19193315342) (lf 12953542837) (lf 1859683) (lf 3359031))) (node (node (node (lf 7305658333200028598407) (lf 3539313) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167038635) (lf 7315497035) (lf 13429788193594314162220)) (node (node (lf 10035244958226898321416) (lf 136349911810076) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 132503030849705) (lf 6241820755) (lf 13724918087124272185396)) (node (node (lf 119309428007061) (lf 138554572243056) (lf 119309428007061) (lf 119309428007061)) (lf 101167352135830) (lf 68725987057741) (lf 3350935)) (node (lf 368681) (lf 864793395117523100) (lf 131407277777123) (lf 3408193))) (node (node (node (lf 1812045835) (lf 3391869) (lf 1812045835) (lf 1812045835)) (lf 1417387) (lf 5436432455) (lf 16040943847)) (node (node (lf 1204243) (lf 123157785346106) (lf 1204243) (lf 1204243)) (lf 63225878454323) (lf 9003002018649834406036) (lf 66528305946681)) (node (lf 50031738724379) (lf 66524816023577) (lf 123709890928797) (lf 3391773)) (node (lf 10847144907794660253702) (lf 106115288670369) (lf 66527500754985) (lf 3359055))) (node (node (node (lf 7453250302387237781643) (lf 105562780467216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 131403519221927) (lf 62128917192781) (lf 132507057856689)) (node (node (lf 7748434236364146507923) (lf 1785946) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133603213598867) (lf 123709622395033) (lf 68727329366109)) (node (lf 1286173) (lf 136902151184553) (lf 1585337444088873040) (lf 3309863)) (node (lf 1035927981531652230) (lf 5436416071) (lf 1117020816129196200) (lf 3375457)))) (node (node (node (node (lf 4764917767) (lf 3457387) (lf 4764917767) (lf 4764917767)) (lf 58827831877675) (lf 6107521035) (lf 1071986469458493610)) (node (node (lf 122887) (lf 136349643374616) (lf 122887) (lf 122887)) (lf 62126769446957) (lf 1522266157712302098) (lf 134156727894226)) (node (node (lf 100065692762246) (lf 138553498501216) (lf 100065692762246) (lf 100065692762246)) (lf 31339772796951) (lf 990912328639266970) (lf 8658034785)) (node (lf 123705863938201) (lf 12550840477) (lf 194621209395299) (lf 3506487))) (node (node (node (lf 92918464454791) (lf 3178869) (lf 92918464454791) (lf 92918464454791)) (lf 129204361715851) (lf 5436448781) (lf 139104127639757)) (node (node (lf 114908697059465) (lf 123156980039726) (lf 114908697059465) (lf 114908697059465)) (lf 106114751766673) (lf 7852499029) (lf 136905641320661)) (node (lf 7969822190145161576596) (lf 35737953558581) (lf 68725718491165) (lf 3547567)) (node (lf 1482921) (lf 1135009372759752860) (lf 131407143526567) (lf 3522881))) (node (node (node (lf 2885902347) (lf 3359103) (lf 2885902347) (lf 2885902347)) (lf 11879686285) (lf 183623811153990) (lf 1974385)) (node (node (lf 5570224147) (lf 133053390143546) (lf 5570224147) (lf 5570224147)) (lf 63225878437907) (lf 66526426865689) (lf 13872528070710125068344)) (node (lf 6107127819) (lf 101717107974297) (lf 139103053717661) (lf 3408159)) (node (lf 127005338443943) (lf 1679561) (lf 13282196226605859799080) (lf 3539279))) (node (node (node (lf 95117487743115) (lf 126453501706256) (lf 95117487743115) (lf 95117487743115)) (lf 1071953480082866342) (lf 62127843385361) (lf 1085498367919587504)) (node (node (lf 117108525703317) (lf 1966192) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 1008925627771322520) (lf 1711438235534458972)) (node (lf 10805813403) (lf 9150449853405299277976) (lf 123710025179345) (lf 3326251)) (node (lf 3825606697) (lf 7047094345) (lf 58830516477995) (lf 3490145))))) (node (node (node (node (node (lf 141838208024582) (lf 3309923) (lf 141838208024582) (lf 141838208024582)) (lf 15637749927) (lf 15638012103) (lf 131407546245347)) (node (node (lf 1171471) (lf 138548129792016) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 132506252353737) (lf 1990771)) (node (node (lf 1677910035) (lf 126458467762266) (lf 1677910035) (lf 1677910035)) (lf 1482931) (lf 1558296054712647706) (lf 16980549853)) (node (lf 121506572181645) (lf 172627285327898) (lf 123709890896033) (lf 3506479))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (lf 10994520702001000833034) (lf 129206375243915) (lf 62129722712141)) (node (node (lf 79174434898054) (lf 1277980) (lf 79174434898054) (lf 79174434898054)) (lf 62126769446929) (lf 133605361344659) (lf 68727597867123)) (node (node (lf 10330573011789929414664) (lf 138553901154406) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1396146674501730326) (lf 68725987057755) (lf 3162371)) (node (lf 123705863905425) (lf 12953493661) (lf 1892455) (lf 3391803))) (node (node (node (lf 110512261243017) (lf 3408249) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 15906480331) (lf 132507057627309)) (node (node (lf 114909770817673) (lf 1490998) (lf 114909770817673) (lf 114909770817673)) (lf 132503030800529) (lf 14295916693) (lf 139104933028021)) (node (lf 1946378259) (lf 66524816023607) (lf 123709890977949) (lf 3490065)) (node (lf 56628003282983) (lf 1441222253865271344) (lf 1071984270166769830) (lf 3260741))) (node (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (lf 26941189349415) (lf 6510223437) (lf 13577380161132188991536)) (node (node (lf 12013707411) (lf 123158187999296) (lf 12013707411) (lf 12013707411)) (lf 100617462112403) (lf 12691900407449987481672) (lf 136904835801273)) (node (lf 120409073885339) (lf 101717107875993) (lf 9298167940976408625308) (lf 3178789)) (node (lf 127005875364007) (lf 6912811079) (lf 136904835915945) (lf 3277145)))) (node (node (node (node (lf 9799024774) (lf 3457383) (lf 9799024774) (lf 9799024774)) (lf 12416524425) (lf 15638143177) (lf 130307900334251)) (node (node (lf 3154255887) (lf 105563317338136) (lf 3154255887) (lf 3154255887)) (lf 35737416622121) (lf 1008921229187940496) (lf 1666395641519816754)) (node (node (lf 3691175943) (lf 136354072559706) (lf 3691175943) (lf 3691175943)) (lf 12416622741) (lf 122610379350219) (lf 1958111)) (node (lf 157231907782670) (lf 12550758555) (lf 1013431976714698912) (lf 3277107))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (lf 96218878664843) (lf 1679437) (lf 68727060930605)) (node (node (lf 1187857) (lf 128653330300956) (lf 1187857) (lf 1187857)) (lf 132503030849709) (lf 133055538421906) (lf 68727329415221)) (node (node (lf 119307280507017) (lf 138554169589866) (lf 119307280507017) (lf 119307280507017)) (lf 100617327796375) (lf 68725718605853) (lf 3260675)) (node (lf 1008894837687255184) (lf 16980123805) (lf 1612345848116297766) (lf 3522875))) (node (node (node (lf 900812294652559497) (lf 3187075) (lf 900812294652559497) (lf 900812294652559497)) (lf 7315267629) (lf 14832738445) (lf 16175194347)) (node (node (lf 7674638256168252850316) (lf 105565599039546) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8855301943827363070096) (lf 16443482325) (lf 1135043461982617780)) (node (lf 32437539397651) (lf 66524816023605) (lf 121510733389981) (lf 3424537)) (node (lf 56628003266567) (lf 12953526449) (lf 62129454243913) (lf 3162443))) (node (node (node (lf 11476885643) (lf 95667175669776) (lf 11476885643) (lf 11476885643)) (lf 1360113478899384334) (lf 7584096337) (lf 132507192107217)) (node (node (lf 12013756563) (lf 133053792796736) (lf 12013756563) (lf 12013756563)) (lf 102816619585683) (lf 123709622493337) (lf 136904768684216)) (node (lf 981886983818403986) (lf 136902151184565) (lf 53332555800657) (lf 3309861)) (node (lf 1035927981531660455) (lf 13423403142) (lf 136904835670185) (lf 3539291)))) (node (node (node (node (lf 2617368583) (lf 3342697) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 1663051) (lf 129207851638955)) (node (node (lf 122891) (lf 128653061865496) (lf 122891) (lf 122891)) (lf 62126769446959) (lf 1728595) (lf 134706483716275)) (node (node (lf 83573018345606) (lf 131956428636256) (lf 83573018345606) (lf 83573018345606)) (lf 16443154581) (lf 999920078253867210) (lf 8658067553)) (node (lf 157231907782670) (lf 12953542829) (lf 63229100089443) (lf 3408183))) (node (node (node (lf 40133852274697) (lf 3359091) (lf 40133852274697) (lf 40133852274697)) (lf 129204227498123) (lf 5167996941) (lf 139104396091627)) (node (node (lf 10035389090457605750796) (lf 138548935098396) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 106114751783057) (lf 7852433491) (lf 13724936101522781667380)) (node (node (lf 119307817394313) (lf 136355683172466) (lf 119307817394313) (lf 119307817394313)) (lf 101167352037526) (lf 53332555702301) (lf 3449251)) (node (lf 434221) (lf 1135012671697354924) (lf 128108608643239) (lf 3440961))) (node (node (node (lf 1812062219) (lf 3416479) (lf 1812062219) (lf 1812062219)) (lf 11611234445) (lf 5436432399) (lf 16040943791)) (node (node (lf 1543675923) (lf 126456320278586) (lf 1543675923) (lf 1543675923)) (lf 32439284424723) (lf 1777753) (lf 66527500640313)) (node (lf 3959644179) (lf 66524279021593) (lf 139103322218701) (lf 3490077)) (node (lf 10847144912192706764806) (lf 106115221553312) (lf 66528037642313) (lf 3408207))) (node (node (node (lf 15944059559947) (lf 1179664) (lf 15944059559947) (lf 15944059559947)) (lf 96218744414351) (lf 62127843418129) (lf 132507057660081)) (node (node (lf 15944596496403) (lf 1835104) (lf 15944596496403) (lf 15944596496403)) (lf 837769598330101906) (lf 136904298930329) (lf 14020102025498824900700)) (node (lf 51129237069837) (lf 136902151184537) (lf 123710025212121) (lf 3162411)) (node (lf 1384489) (lf 5973286983) (lf 1117024664621220008) (lf 3408225)))) (node (node (node (node (lf 4765048839) (lf 3539307) (lf 4765048839) (lf 4765048839)) (lf 32438747488267) (lf 7181262859) (lf 1062978719843958954)) (node (node (lf 3154239495) (lf 138548666662936) (lf 3154239495) (lf 3154239495)) (lf 62125695672337) (lf 1522279351851835410) (lf 134156727894194)) (node (node (lf 1253401) (lf 128658296356966) (lf 1253401) (lf 1253401)) (lf 31339772698647) (lf 999919527894007962) (lf 8658034753)) (node (lf 106113677893777) (lf 16980074677) (lf 133606435250403) (lf 3522871))) (node (node (node (lf 92919001325703) (lf 3309941) (lf 92919001325703) (lf 92919001325703)) (lf 129205167022219) (lf 7315628109) (lf 139104127639725)) (node (node (lf 114909770817679) (lf 131953073193006) (lf 114909770817679) (lf 114909770817679)) (lf 132504104607917) (lf 7852433429) (lf 136905641320629)) (node (lf 7969822186296669536392) (lf 31339772813337) (lf 105180088500219139439820828) (lf 3383707)) (node (lf 1482925) (lf 1135012671294636188) (lf 1071984270166999238) (lf 3547567))) (node (node (node (lf 5033385995) (lf 3383707) (lf 5033385995) (lf 5033385995)) (lf 15906250925) (lf 183623811153934) (lf 62129722695729)) (node (node (lf 3422773267) (lf 136351925076026) (lf 3422773267) (lf 3422773267)) (lf 11289668611578937106450) (lf 66526963769417) (lf 13872528070709319761976)) (node (lf 6107389979) (lf 136901614297269) (lf 139103053652125) (lf 3440927)) (node (lf 100616656707719) (lf 1745097) (lf 136905372803303) (lf 3162451))) (node (node (node (lf 112711552835723) (lf 128652524994576) (lf 112711552835723) (lf 112711552835723)) (lf 8781442908838841073806) (lf 62128917192721) (lf 8892402629997261095088)) (node (node (lf 117110136316053) (lf 1982578) (lf 117110136316053) (lf 117110136316053)) (lf 3825639475) (lf 1117012018828214424) (lf 1711436585663037532)) (node (lf 10537361557) (lf 1531963) (lf 123710025179297) (lf 3359023)) (node (lf 7046832169) (lf 7047159881) (lf 1630362445917470794) (lf 3514795))))) (node (node (node (node (node (lf 1138823) (lf 3342691) (lf 1138823) (lf 1138823)) (lf 12416589993) (lf 14564335817) (lf 131407546245323)) (node (node (lf 1140973579) (lf 85772107743256) (lf 1140973579) (lf 1140973579)) (lf 35737416622125) (lf 123709085524113) (lf 64329148555315)) (node (node (lf 1677910023) (lf 128657491050586) (lf 1677910023) (lf 1677910023)) (lf 12148170901) (lf 1558296054712582170) (lf 16980484317)) (node (lf 14832345237) (lf 1414162721943142426) (lf 123709622460577) (lf 3522863))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (lf 10994736874783114616842) (lf 129207314768011) (lf 68726792478797)) (node (node (lf 95667176464522) (lf 119857237147676) (lf 95667176464522) (lf 95667176464522)) (lf 91882494582086001678942224) (lf 133055538430163) (lf 66528306159701)) (node (node (lf 101715094462613) (lf 131957099724906) (lf 101715094462613) (lf 101715094462613)) (lf 1396146124410372118) (lf 53332555816989) (lf 3187075)) (node (lf 123708011454617) (lf 16980123829) (lf 57731273482279) (lf 3440955))) (node (node (node (lf 900803498022609030) (lf 3424633) (lf 900803498022609030) (lf 900803498022609030)) (lf 3288703019) (lf 14832771277) (lf 1080994218401956012)) (node (node (lf 6493974569610265067656) (lf 119858981978166) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607889) (lf 14832836821) (lf 136905641074869)) (node (lf 1946378251) (lf 66524279136297) (lf 139103053766869) (lf 3522833)) (node (lf 56628540153895) (lf 175930450911288) (lf 1071983720075411622) (lf 3293509))) (node (node (node (lf 10403045515) (lf 3539327) (lf 10403045515) (lf 10403045515)) (lf 26941189349391) (lf 7583965261) (lf 13577312604388730732592)) (node (node (lf 10403111059) (lf 126456722931776) (lf 10403111059) (lf 10403111059)) (lf 133602945179827) (lf 12691792317210304249880) (lf 136905574121688)) (node (lf 120409073868947) (lf 136901614297257) (lf 15101321435) (lf 3195173)) (node (lf 127005338427527) (lf 6912794631) (lf 136905372803273) (lf 3359067)))) (node (node (node (node (lf 1105927) (lf 3539303) (lf 1105927) (lf 1105927)) (lf 15637881001) (lf 14564270217) (lf 130307900137643)) (node (node (lf 139279) (lf 1245208) (lf 139279) (lf 139279)) (lf 26941189333009) (lf 1080978823225868432) (lf 1666395641519685682)) (node (node (lf 10256632912558071889926) (lf 138553095848026) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 16443187381) (lf 121510733439179) (lf 1949918)) (node (lf 19193348118) (lf 102816351084699) (lf 1013431976446263456) (lf 3309875))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (lf 129204361732267) (lf 5436448843) (lf 13429734148749316948012)) (node (node (lf 44531361898509) (lf 131951865233436) (lf 44531361898509) (lf 44531361898509)) (lf 106114751783081) (lf 1744981) (lf 68727597867093)) (node (node (lf 119307817394325) (lf 133057014022256) (lf 119307817394325) (lf 119307817394325)) (lf 828762948696850582) (lf 68725987057749) (lf 3293443)) (node (lf 1008911880453062808) (lf 16980025501) (lf 1612345848116068390) (lf 3350935))) (node (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (lf 7315234829) (lf 15906480269) (lf 16175194343)) (node (node (lf 7674638256168252850312) (lf 1523770) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1466419) (lf 14832803989) (lf 2039929)) (node (lf 50029725442067) (lf 66524279119897) (lf 139103053766813) (lf 3244315)) (node (lf 56628540137479) (lf 12953526433) (lf 62129454243881) (lf 3244363))) (node (node (node (lf 13624369291) (lf 100065222246416) (lf 13624369291) (lf 13624369291)) (lf 1360112928808026126) (lf 6510223377) (lf 132507192074449)) (node (node (lf 14161240211) (lf 136352327729216) (lf 14161240211) (lf 14161240211)) (lf 133603213631667) (lf 136903762026649) (lf 1121530463204868280)) (node (lf 981886983818403978) (lf 136901614280857) (lf 1585337444088905816) (lf 3326245)) (node (lf 1035923583082487942) (lf 15436669062) (lf 1117024664621465800) (lf 3342685)))) (node (node (node (node (lf 4764852231) (lf 3359083) (lf 4764852231) (lf 4764852231)) (lf 32438747504683) (lf 6107537483) (lf 1071986469458690250)) (node (node (lf 3154239499) (lf 131951596797976) (lf 3154239499) (lf 3154239499)) (lf 62125695688721) (lf 63228026200147) (lf 134706483585203)) (node (node (lf 100065759912082) (lf 133055940280416) (lf 100065759912082) (lf 100065759912082)) (lf 1499191) (lf 999920078253867162) (lf 8658067521)) (node (lf 88521223381137) (lf 12953542813) (lf 194620672491619) (lf 3424567))) (node (node (node (lf 9740205152083657170950) (lf 3391859) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 102816082649227) (lf 6241787981) (lf 132507057873101)) (node (node (lf 10035389090457605750792) (lf 105564793733166) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132504104607919) (lf 6241853525) (lf 13724936103172250435636)) (node (node (lf 6789122479188201341064) (lf 138554706460786) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 100617260679318) (lf 68725987057693) (lf 3482023)) (node (lf 160532187676712) (lf 1135012671697354908) (lf 131407277777063) (lf 3473729))) (node (node (node (lf 2885804043) (lf 3506557) (lf 2885804043) (lf 2885804043)) (lf 15906218155) (lf 5436399631) (lf 16040911023)) (node (node (lf 1812127763) (lf 128655343566906) (lf 1812127763) (lf 1812127763)) (lf 63225878470707) (lf 66526963769429) (lf 13872528070710125199448)) (node (lf 6107127827) (lf 94300641405253634983526424) (lf 123709890863261) (lf 3522845)) (node (lf 100617059377319) (lf 696397) (lf 66528037642281) (lf 3457359))) (node (node (node (lf 24740957921293) (lf 119856431841296) (lf 24740957921293) (lf 24740957921293)) (lf 131403384971431) (lf 62128917192777) (lf 132506789224625)) (node (node (lf 46731190542357) (lf 1884262) (lf 46731190542357) (lf 46731190542357)) (lf 1089971177462849682) (lf 136903761928345) (lf 1711438235534524524)) (node (lf 1279072873654468628) (lf 136901614182553) (lf 123710025212113) (lf 3244331)) (node (lf 3288670247) (lf 7047028807) (lf 1925227) (lf 3440993)))) (node (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (lf 58827831894059) (lf 12175328519691929477130) (lf 1071985919098699946)) (node (node (lf 385039) (lf 100066027552796) (lf 385039) (lf 385039)) (lf 35737416572945) (lf 133605361361107) (lf 134156727763122)) (node (node (lf 31337759301641) (lf 131956831289446) (lf 31337759301641) (lf 31337759301641)) (lf 30239992635415) (lf 1810525) (lf 8657969249)) (node (lf 123705863938193) (lf 12550774941) (lf 15705358563) (lf 3211577))) (node (node (node (lf 92919001391241) (lf 3342709) (lf 92919001391241) (lf 92919001391241)) (lf 837765199746654346) (lf 7315496973) (lf 130307900154029)) (node (node (lf 114908697043081) (lf 136351119769646) (lf 114908697043081) (lf 114908697043081)) (lf 132503030833297) (lf 14564368595) (lf 139104664576213)) (node (lf 7969822190145161576584) (lf 66524279136309) (lf 123709890978005) (lf 3326217)) (node (lf 12081004712) (lf 1581121) (lf 1071984270166999206) (lf 3178821))) (node (node (node (lf 5033517067) (lf 3408255) (lf 5033517067) (lf 5033517067)) (lf 1417357) (lf 183623811121166) (lf 62129722499121)) (node (node (lf 5570256915) (lf 138550948364346) (lf 5570256915) (lf 5570256915)) (lf 11289920813158069854226) (lf 53332287234073) (lf 136905641238745)) (node (lf 85232590957988797898440714) (lf 106115288719529) (lf 9298167940976811344028) (lf 3473695)) (node (lf 127005875314855) (lf 1745101) (lf 132506789404873) (lf 3277139))) (node (node (node (lf 95118293082253) (lf 131951059927056) (lf 95118293082253) (lf 95118293082253)) (lf 1071953480082866318) (lf 132506252353741) (lf 1085498367919390896)) (node (node (lf 810733705035423890) (lf 2031736) (lf 810733705035423890) (lf 810733705035423890)) (lf 7852171315) (lf 1794139) (lf 14020102025498824900700)) (node (lf 10537361549) (lf 32439015923739) (lf 123710025113761) (lf 3408175)) (node (lf 11879653543) (lf 5973286921) (lf 1630362445917470762) (lf 3539297))))) (node (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (lf 11879653513) (lf 15638077641) (lf 131407546245291)) (node (node (lf 1140973575) (lf 100065759117336) (lf 1140973575) (lf 1140973575)) (lf 26941189365777) (lf 132505178546321) (lf 64329148424243)) (node (node (lf 3691192343) (lf 131956025983066) (lf 3691192343) (lf 3691192343)) (lf 16443154611) (lf 1558295504352788506) (lf 139104597410012)) (node (lf 8117288054694580748428) (lf 12550824107) (lf 1013431976714764496) (lf 3244337))) (node (node (node (lf 11208351879) (lf 3375473) (lf 11208351879) (lf 11208351879)) (lf 10994736881380184383498) (lf 119860459298954) (lf 68726792478765)) (node (node (lf 95667176464518) (lf 123155772080156) (lf 95667176464518) (lf 95667176464518)) (lf 106114751783085) (lf 119860996235410) (lf 66528306159669)) (node (node (lf 88520954929289) (lf 133056611369066) (lf 88520954929289) (lf 88520954929289)) (lf 101717107957927) (lf 51133398294557) (lf 3195139)) (node (lf 123708011454609) (lf 12953428125) (lf 57731273252903) (lf 3473723))) (node (node (node (lf 900812294115631238) (lf 3449251) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315234859) (lf 15906513101) (lf 1135037413930401964)) (node (node (lf 7674566190327676371080) (lf 123157516910646) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7084346957107568115856) (lf 16443449557) (lf 1117027414004367540)) (node (lf 3959660571) (lf 66524279136281) (lf 121510733455517) (lf 3162391)) (node (lf 30239724199943) (lf 175930450911280) (lf 1908841) (lf 3342661))) (node (node (node (lf 11476787339) (lf 83572547584016) (lf 11476787339) (lf 11476787339)) (lf 1360113478899417126) (lf 6510223433) (lf 13577380161132188794928)) (node (node (lf 12013723795) (lf 128655746220096) (lf 12013723795) (lf 12013723795)) (lf 133603213615283) (lf 12691900403601361141784) (lf 136905574121656)) (node (lf 120409073868939) (lf 136901614297241) (lf 15034212570) (lf 3227941)) (node (lf 127005875298439) (lf 1468229558448218118) (lf 136905372803241) (lf 3391835)))) (node (node (node (node (lf 4764803079) (lf 3178857) (lf 4764803079) (lf 4764803079)) (lf 15637749897) (lf 15638012041) (lf 131407411962059)) (node (node (lf 3154255887) (lf 119856968712216) (lf 3154255887) (lf 3154255887)) (lf 62125695688745) (lf 1080987069898653840) (lf 1666395090623021106)) (node (node (lf 100615582834835) (lf 126458870415456) (lf 100615582834835) (lf 100615582834835)) (lf 1482901) (lf 122610245066955) (lf 8658067577)) (node (lf 19193348110) (lf 102816283967642) (lf 1013430876934635680) (lf 3326259))) (node (node (node (lf 13356032135) (lf 3506545) (lf 13356032135) (lf 13356032135)) (lf 102815948431499) (lf 6241755211) (lf 13429788191944845393964)) (node (node (lf 44533509398543) (lf 133051376877596) (lf 44533509398543) (lf 44533509398543)) (lf 97318524493969) (lf 5973385299) (lf 68727597867061)) (node (node (lf 119307280490633) (lf 136355548954736) (lf 119307280490633) (lf 119307280490633)) (lf 101167352135846) (lf 53332555767837) (lf 3326211)) (node (lf 1008911880453062800) (lf 16979959965) (lf 1612345298024710182) (lf 3375425))) (node (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (lf 11879686315) (lf 8707854109071898132620) (lf 16175194287)) (node (node (lf 7674638256168252833928) (lf 119859250413626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32439284441139) (lf 16443416725) (lf 66528306077785)) (node (lf 32437539397643) (lf 66524816023593) (lf 139103322218709) (lf 3375389)) (node (lf 10846928735012546469894) (lf 12953460897) (lf 66527500755017) (lf 3342667))) (node (node (node (lf 13624500363) (lf 102264245534736) (lf 13624500363) (lf 13624500363)) (lf 97318524510375) (lf 7583965201) (lf 132507057856721)) (node (node (lf 14161436819) (lf 138551351017536) (lf 14161436819) (lf 14161436819)) (lf 133602945163411) (lf 136904298930377) (lf 2072701)) (node (lf 981886983751221386) (lf 106115288604825) (lf 1585337444088905808) (lf 3162407)) (node (lf 1035927981128999046) (lf 1646665) (lf 1080992019110232232) (lf 3318163)))) (node (node (node (node (lf 2617434119) (lf 3391851) (lf 2617434119) (lf 2617434119)) (lf 58827026571307) (lf 7181393995) (lf 1071986469458690218)) (node (node (lf 3154239495) (lf 133051108442136) (lf 3154239495) (lf 3154239495)) (lf 35737416605713) (lf 63228026183699) (lf 133605898215603)) (node (node (lf 100065759912070) (lf 136354475212896) (lf 100065759912070) (lf 100065759912070)) (lf 31339772796967) (lf 999920078253801626) (lf 8658034801)) (node (lf 106113677893785) (lf 16980123835) (lf 194621209362531) (lf 3473719))) (node (node (node (lf 84122371432583) (lf 3424627) (lf 84122371432583) (lf 84122371432583)) (lf 129205167055019) (lf 7315529805) (lf 132507057873069)) (node (node (lf 114908697059469) (lf 1425454) (lf 114908697059469) (lf 114908697059469)) (lf 132503030849681) (lf 5973385237) (lf 139104933028083)) (node (node (lf 7969714099905612644488) (lf 138555109113976) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1515577) (lf 68725718556701) (lf 3514795)) (node (lf 1417385) (lf 1135012671697289372) (lf 128108608413863) (lf 3506497))) (node (node (node (lf 5033287691) (lf 3539325) (lf 5033287691) (lf 5033287691)) (lf 1450157) (lf 5033746447) (lf 1080995317913796782)) (node (node (lf 3422740499) (lf 131953878499386) (lf 3422740499) (lf 3422740499)) (lf 63225610002451) (lf 53332287332377) (lf 13872528070710125199416)) (node (lf 3959644171) (lf 106115288719541) (lf 139103322218653) (lf 3359007)) (node (lf 96218610196615) (lf 178126521466952) (lf 13282160193960348811304) (lf 3490127))) (node (node (node (lf 86321394720907) (lf 123154966773776) (lf 86321394720907) (lf 86321394720907)) (lf 792729753094504590) (lf 53331750363153) (lf 1085498367919587536)) (node (node (lf 86321931657363) (lf 1917034) (lf 86321931657363) (lf 86321931657363)) (lf 1089973376486105234) (lf 1117015867454554312) (lf 1711438235534524508)) (node (lf 1279072873654468620) (lf 7084382990303170461848) (lf 123710025212065) (lf 3309867)) (node (lf 3825541159) (lf 5973352521) (lf 59930565173291) (lf 3473761)))) (node (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (lf 58827026554891) (lf 129207314784459) (lf 1941613)) (node (node (lf 96216999387275) (lf 102265050841116) (lf 96216999387275) (lf 96216999387275)) (lf 62126769446953) (lf 120410819158163) (lf 133605831098546)) (node (node (lf 48929945346057) (lf 133056342933606) (lf 48929945346057) (lf 48929945346057)) (lf 1396146674501828646) (lf 53332555817045) (lf 8657969217)) (node (lf 123708011454621) (lf 16980074669) (lf 16242229475) (lf 3326265))) (node (node (node (lf 110511187435657) (lf 3252619) (lf 110511187435657) (lf 110511187435657)) (lf 1053937981860438154) (lf 14027432139) (lf 139104396091597)) (node (node (lf 114909770817677) (lf 102266795671606) (lf 114909770817677) (lf 114909770817677)) (lf 106114751733905) (lf 14832804051) (lf 139104664576181)) (node (lf 7969822190145161560200) (lf 35737953558569) (lf 123709890977997) (lf 3375377)) (node (lf 1368103) (lf 70922862534705) (lf 8781695141208057757862) (lf 3195205))) (node (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (lf 1941677) (lf 183623408467982) (lf 62129454063665)) (node (node (lf 5570453523) (lf 1572928) (lf 5570453523) (lf 5570453523)) (lf 11289920815357093109778) (lf 66526963769369) (lf 136905641238713)) (node (lf 102814874558611) (lf 106115288719513) (lf 9298167940976811278492) (lf 3490079)) (node (lf 127004935774343) (lf 14228750536) (lf 132506789404841) (lf 3293523))) (node (node (node (lf 112710479126669) (lf 133050571571216) (lf 112710479126669) (lf 112710479126669)) (lf 1071953480082833550) (lf 123709085556881) (lf 1085498367650955440)) (node (node (lf 954862087519248530) (lf 2064508) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852204085) (lf 51133398278171) (lf 139104664527069)) (node (lf 14832378013) (lf 172627285393450) (lf 123709890961617) (lf 3440943)) (node (lf 12416524455) (lf 14027399367) (lf 1630362445917274154) (lf 3162467))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24e643b82951171 0x22d614a82a31169 0x22d4435829310e1 0x24ee20283de916b) (w 0x1d5a403c85b100d 0x24f63d7875790b6 0x24fe48785c9122d 0x25062e484df1121)) (q (w 0x22524a1c85b0f5d 0x2516497891309be 0x1ee24a3c15b0319 0x1cdc3db47b98e72) (w 0x21124a4c75f0792 0x25363d9894b908e 0x1d8436c87391091 0x25462cd85ba929f))) (q (q (w 0x21024a9c85b0ef5 0x1fd24aac1910eae 0x1b642b88845108e 0x21162e486d48feb) (w 0x6444abc7570fe1 0x1cec42c870892b3 0x257642d885892b7 0x15c44afc7090fe2)) (q (w 0x1e8642d87a092c3 0x258e48e847b10f1 0x16bc4b2c7351015 0xcd40ff833092cf) (w 0x25764ae884092d3 0x250c3bd496b8e12 0x25be10185f292db 0x209a4b8c43f1275)))) (q (q (q (w 0x1c24334885910b6 0x25d639c876092e7 0x18bc3e0883f103d 0x1fec3a1497787ae) (w 0x25e611b82808e87 0x25ee08881e10665 0xf224bec953104d 0x218c384497f8526)) (q (w 0x260e3af87371303 0x2616384873910c9 0x261e3c0882d0eb9 0xcd24c4c1010661) (w 0x56c0c7498b837e 0x263e10e8268931b 0xf242b886d30cd1 0x1b4e3d787f1104e))) (q (q (w 0x1e224c8c2f10015 0xb743b187899096 0xd0c18f4993836a 0x265e18686ca932b) (w 0x1c3c4ccc6af0de9 0xa3c2ea86629337 0x9f40348618933b 0x8b41558637133f)) (q (w 0x268e4c3818e9343 0x1cec4d2c7af0789 0x41c0c8477b8ef6 0x26a618082f2934f) (w 0xdfc4d5c7a10f5d 0x26be38989ad878a 0x2384471854111dd 0x26ce31986769363))))) (q (q (q (q (w 0x16242c584bd12e1 0x26d62b285170a2a 0x1a724dbc4f30dd5 0x24f40c849b98d6e) (w 0xe5446e49bb878e 0xda40de49bd91de 0xeac1d088ca86d3 0x214c3f949bd937a)) (q (w 0x179437249bf90a2 0x1cee39d884e9383 0x1fe24e1c3630269 0x271e3db89c58ff6) (w 0x20b43ea49c98ade 0x273616083d29397 0x1f5a4e7c4830b19 0x27463c187d78ff6))) (q (q (w 0x15ba399c7330f29 0x214c3d8479592ae 0x216c3f249d390a2 0x275639b87a88fcb) (w 0x1d644ebc8530f45 0x27564ea87e893b3 0x23824edc7151231 0x2a4eec9010e42)) (q (w 0x213a4efc15f02c2 0x27241e349e18fca 0xf4c12b83b89393 0xf5c39887c693c7) (w 0x217c38449e58eda 0x26164c2879a90bf 0x279e2a9854f07bd 0x9e21b4c36f06d1)))) (q (q (q (w 0x1cd43c049e983c6 0x27b63da826b13d7 0x5ae0b6800902d5 0x1b620b6c85b0f21) (w 0x5b43d74791929a 0xe024f8c32313df 0x1cdc3cc49f3859a 0x27de3af832313eb)) (q (w 0x15042c589710a25 0x1ccc3ad49f98aca 0x19a439c883093f7 0x1d7c4fa83249063) (w 0x1e04416886093eb 0x27fe13589fd8e12 0x9f2500c7390f09 0xd0c47e4a038456))) (q (q (w 0xcd2502c8df1186 0x15241ef4a0783c6 0x282e42988509413 0x6f2506c7370ebd) (w 0xd0c48b4a0f8406 0x1d92508c8c711c6 0x1d960da879d109a 0x22dc1c882ad0379)) (q (w 0xda23cec257119a 0xa9c0de4a138726 0x9ac39b8782942b 0x1ef41eb47378ebe) (w 0x6d4398876c942f 0x1db635b86e88e63 0xab450a4a1989e6 0x1bac35d8a0e942b)))))) (q (q (q (q (q (w 0x271c1e34a0f8dd2 0x286e11b8278938f 0x1e4a50ec2370c31 0x1adc34d479393ae) (w 0x28862cd8616943f 0x1fc43e8c85b0fa1 0x289642987e69447 0x279c1ef847d0b0d)) (q (w 0x1ba437586c10bca 0x248c2ed8930944f 0x28ae38d88fc9453 0x23b2516c6b70dc9) (w 0x1d72517c7170e3e 0x176c47a4a319396 0x1c3c48b4a3391f2 0x1c7448b4a358e26))) (q (q (w 0x18fc33e4a378e2e 0x238c38c88ec9473 0x1c8438d89169477 0x177c2e14a3b9476) (w 0xea40de4a3d83b2 0x290610481bc947f 0x95c37486eb0622 0xd7c0d283d309e6)) (q (w 0x13340c280fe9487 0x1d740c84185861e 0x1e063c08735099b 0x9c4522c303065d) (w 0x3840c24a47942a 0x78c5228a149493 0x78c32a85c2948b 0x29360f182809497)))) (q (q (q (w 0x1c241e3894310b1 0x293e11a82809287 0xd524a4c9490321 0x164c48847658eca) (w 0xc1618280fe94a3 0x294e45381491201 0x19da52ac78104d5 0x80c33f4a578c86)) (q (w 0x19e420385f094b3 0xab413f4a5b8cfa 0x51c4544a5d83aa 0x1fec43148d391a6) (w 0x260c0c8475f8ebe 0x244c38c892e90c7 0xbac1984a37946e 0x102c33f4a5f821e))) (q (q (w 0x1cd44154a61880a 0x2464295890094c7 0x97c30c4a65914e 0x111c3244a6784a2) (w 0x205642d881494d3 0xf22535c21d0705 0x211c41b4a6d8522 0x18403380c4906f)) (q (w 0x29c642d883294df 0x19fc33c84470c8d 0xb1a53ac20d14e7 0x7fc0f54a77840a) (w 0x274e4e983c494f3 0xee239dc73b1065 0x282c42148338612 0x26ae4d583809087))))) (q (q (q (q (w 0x1d8c53dc84b0e45 0x87c53ec1b50006 0x171c36b4217842e 0x20d64298834843f) (w 0xf1a53fc40d008d 0xa44540c26912da 0x1c9439180029507 0x1c9650588288e47)) (q (w 0x1a32542c6a10de9 0x1e4c1924a878d46 0x93c1204a8986fe 0x1e8c429877c9517) (w 0xd041a18898951b 0x6dc0dc83b8951f 0x236c10e88bc9523 0x2a4e0e4826c917b))) (q (q (w 0x213a39cc7390f55 0x1b430e47ab8f42 0x187c30b4a9580d6 0x187254bc6f50426) (w 0xf2254cc06700d2 0x18cc30b4a9b8686 0x2a7e350868a953b 0x1c1a39ac7350f69)) (q (w 0x1cd44154aa18d42 0x2a8e3c9831e8e6b 0x2822552c6330e0d 0x2a9e2898a098a8a) (w 0x1d8a4f7c9ef0641 0x2aa60da87db1096 0x1a24550c61f1541 0x2ab60b285149557)))) (q (q (q (w 0x20623c9c79306fd 0xc443834819905a 0x94412b827c955f 0x2ace0fe827c9563) (w 0x17fa55ac2d50701 0x214c40b4ab7843a 0x2ae626084a8902f 0x19da55dc73906fd)) (q (w 0x25f41344abd8bba 0x2afe0df85be92fb 0x1f6a560c1c9063d 0x2b0e3de87db9096) (w 0x33a3e5c84b0f95 0xa4443e4ac5881a 0x98414988bb9176 0x22ee45a88ba958f))) (q (q (w 0xe3a564c6210df1 0xd1c4764acb8426 0x2b3e3108666959b 0xf7a404c8471011) (w 0x10341ef4ad18a7e 0x13bc1ef4ad3898e 0xde60db837895ab 0x1b2256bc61911cd)) (q (w 0x2b6637286eb061a 0x2b4256dc3030761 0x164c4734add8a7a 0x214c3e94adf91ca) (w 0x8141bb4ae18f46 0x2aae55585fa95c7 0xdda572c5c70dd5 0x8342f74ae78602))))))) (q (q (q (q (q (q (w 0x1baa574c6e50dd2 0x20c43c24aeb8412 0x20c60ff81ec8f0b 0x2bbe19a8aed8662) (w 0x1ef2578c30907a5 0x1ef61eb800314f6 0x29ee32a86530b39 0x2bce16782d314f9)) (q (w 0x2bd638183110d95 0xf7a57bc48307bd 0x164434d4af9880e 0x2bf6176833495f7) (w 0x6d257fc2ed071d 0x95c1e949e593ca 0x162c20285889603 0x2c1626387069607))) (q (q (w 0x19ae23e866b07be 0x2c1e47881511145 0x23ba020c04107bd 0xfaa584c7130e42) (w 0x271c2b64b0b8802 0x15741ee855e961b 0x157e23d85708abb 0x145a587c7fb105d)) (q (w 0x1a62588c549083e 0x127428a8b138996 0x1b9410686e8962b 0x28863288a20962f) (w 0x12ec21e824d13c9 0x1bdc37c834b069e 0x213c1e2817502ee 0x1452126c7af0e9e)))) (q (q (q (w 0x1a7a21ec51b0882 0x214c3ac474f85da 0x2c6e4ec818e9633 0x11fc2c54b1d8702) (w 0x257436c4b1f834e 0x2c86351895d8e12 0x2172591c95f0ad9 0x14063848501144a)) (q (w 0x106620a84190f79 0x93638d81490499 0x2c9620383ff0b85 0x10a2593c9d90705) (w 0x2ca628a851300da 0x2cae19089fb0321 0xf12596c25f0379 0x1a543634b2f8e2a))) (q (q (w 0x1e441e24b31860e 0x67424647918e36 0xf741ed85870b12 0x2cd622486469667) (w 0x2cde2e386a10da9 0x17ea59cc2c10cf1 0x176c33f4b3b8c42 0x1f9a59fc70b167b)) (q (w 0x14144a387e79632 0x21843844b1982b6 0x202c5a0c82d10c3 0x13c427583de9017) (w 0x2b562748ad49687 0x141257bc47d15ed 0xf7a5a2c4170292 0x298433c8b478c86))))) (q (q (q (q (w 0x2d2e4ab85709693 0x51c0c64b4d831e 0x32c00e8048969f 0x2acc1404b51819e) (w 0x1c243af818e9567 0x18525a9c09d0ebf 0x2c3c3fc4b558c72 0x2c3e176869a8ff3)) (q (w 0x2d5e2e584750cc1 0xc825acc46b0add 0x2d043ea4b5b930a 0x6325afc45f16bb) (w 0x2d8e0a48b619306 0xc825b2c08d10c5 0x6f24fdc18d13f6 0x2d2c0c64b6786e2))) (q (q (w 0x2da623586609697 0x16f25b5c23b15fd 0x15c25b6c1dd0bbe 0xafc1e94b6f88ce) (w 0x2dce27e856696e3 0x1c225bac51d1645 0x2de64298b7790ba 0x2df637a8b7b90a2)) (q (w 0x8f25bfc5351645 0x3945774b8184aa 0x2e161b183329707 0x214c42e4b8783b6) (w 0x2dec379485190a2 0x1f1e3e383d690bb 0x1be25c4c66f0dc9 0x1632428c70910a2)))) (q (q (q (w 0x2411e4b8b8346 0xe1439c8864971b 0x1ee45974b8f8e12 0x1eec3cd4b918ffa) (w 0x2e4e19b83d28f37 0x1baa5cac20d07a5 0x63a5cbc5c709a6 0xb4199495792ae)) (q (w 0xd943754b99805e 0x20ae5a0882a9737 0x25ac4224b418cc2 0xcc401581ec973b) (w 0x25ac36d4b9f865e 0x2e8e325870c9743 0xcca5d2c5c90b51 0xd741974ba7840a))) (q (q (w 0x2eae07483309753 0x1baa5d6c4130c39 0x2ebe2f185bd03fe 0x2ec635d82e50d35) (w 0xf5a5d9c6510e19 0xbc1f547c18f82 0x2ede2dd8bb58b7a 0x25be2dd896f0b89)) (q (w 0xe0c3d1cb790f45 0x2ee61c382f296f3 0x1b925ddc5db0dc9 0x1adc3834bbd8982) (w 0x84c2098618977f 0x2f0e0ad83849783 0x216442d87f10add 0x216e23588598e12)))))) (q (q (q (q (q (w 0x144a5e2c6a10ded 0x17ba5e3c41f0a7e 0x2f2e3758bc98406 0x2f3635d82e50d39) (w 0xf5a5e7c15b0a09 0xc1c36547c58f8a 0xf125e8c6990d3e 0x92c4bb4bd386a2)) (q (w 0x2f562f381bc92ef 0x1eec08087610321 0x2f5e3898b228ec3 0x1d740c74bd98a46) (w 0x11743eac7d5105a 0x2b0c1eb4bdb811a 0x1fa63fd87e89587 0x1c1a5eec1670a35))) (q (q (w 0x2e442b64bdf8a8a 0x185403784269723 0x1e8c1c04be18c2e 0x2f962a7870697c7) (w 0x13142c64be78d7a 0x171c33c4be98b16 0x2fb64f3870697d7 0xe1c5f7c2510479)) (q (w 0x2fce2b2870c97e3 0x63a5fac5db0ced 0xd041e44bf7811a 0xcc4015832e97f3) (w 0x262e080898a97f7 0xc125fec3610dd1 0xef445d430581c6 0x2bd62658af49177)))) (q (q (q (w 0x15c2422c7171089 0x4445c34bff8e42 0x268632789a0970f 0x157a4cec7171339) (w 0xf2c522455f8e3a 0x2cce2a88b32948b 0x2c32335c57f0cd5 0x1c544a14b0d8e42)) (q (w 0x1b4e38d86d29803 0xa396c72d0005 0x1c9c001472f8e5e 0x1ca639480028e4f) (w 0x6d2001c72b0005 0x1d9c0da472b8ec6 0x1d9e3b481b48ec7 0xf5a0dac76b0369))) (q (q (w 0x1f0c1eb47698f7e 0x1c26432870887af 0x1d2a3a8c8530ea1 0x20b43a0474b908e) (w 0x1d4e3fd87528e83 0x1d523a2c7bb0e89 0x212c3ff47558f76 0x1eee42587c88ed7)) (q (w 0x1dba3a3c84b0e8d 0x212c3b9476f9096 0x1c9e42687268ee7 0x1ca23b4c84d0ed1) (w 0x20fc3b14729907e 0x1efe41f87c08ec7 0xa3e0c8251001 0x20943b34003904a))))) (q (q (q (q (w 0xf5e41283d68ecf 0x1cb23e1c7ef0fbd 0x1fbc3e2472d8fde 0x1cf63d6873c8f8b) (w 0x1e3a3bcc7ad0ef1 0x1eb43cf478f8f5a 0x1cbe3d6872e8f3f 0x291a3d6c4c11661)) (q (w 0x120c33547c98796 0x1f7e07784a68cd7 0x1f4a3f7c2510379 0x275c1c047d3944a) (w 0x1ffe0a883808ff7 0x7b2400ca0b0de9 0x1f7c34d48258042 0x20b65128b768fbf))) (q (q (w 0x19f2280c4170a01 0x2dec37b483f8892 0x1c0748aee908f 0x2136128823e9097) (w 0x214e00480ed071e 0xf1a432c95b0f5d 0x20ac3334a478f72 0x300e39a86669663)) (q (w 0x1e32602c7e7031d 0xb040de4c078e5a 0x302e04681909813 0xb34606c7fb0eb1) (w 0x2c4e25f8b12981f 0x304634d84c10d3d 0x2d12609c7d508bd 0x1c3260ac9810fd2)))) (q (q (q (w 0x96c3234c178c9a 0x191260cc6770cfe 0x20b42824c1b84be 0x1be44f08504905b) (w 0x2eea4f0c52b02a2 0x14ac5a24c1d8d72 0x30860ad8380983f 0xcca60ac52b1829)) (q (w 0x2d7422d4c2383ce 0x309e0ce858a984b 0xf1a614c55508fe 0x1c9437a4c039806) (w 0x30ae43283c88e4b 0x1a72616cb1b0705 0x1ebc1e34c2f8926 0x30ce45d89429863))) (q (q (w 0x116a61ac5e30379 0x30de04687d58faa 0x30e6046846f0fa9 0x2bea520c2571481) (w 0x18844284afb859a 0x30ee2d9832e90a3 0xcba598c6211661 0x18846014c3d83fa)) (q (w 0x30fe24985149807 0x3072426c84d15fd 0x12745944c1d89d2 0x2241f2845c9883) (w 0x106624b84188113 0x2cba621c7b90789 0xdac5b34c4590ca 0x312643283c4988f)))))))) (q (q (q (q (q (q (q (w 0x1bdc3ff86870a05 0x24f649e83c48d0f 0x211a625c6370cf9 0xb544fd48478d46) (w 0x187412a864893f7 0x313e5128506989b 0x2a628c61f0cc1 0xb344c44c53804e)) (q (w 0x313e6278b7698ab 0x208262bc1490ebd 0x2fda410c62d0f8a 0x11842c54c599306) (w 0x31763258bf298b7 0x279262fc14717ed 0xb224f2c62b0c52 0xf12630c3d304ae))) (q (q (w 0x31963748c63866e 0x2ef2633c6210cc1 0x6f25decb290cda 0xcdc5974c698612) (w 0x306e60d870698d7 0x1b043834c6d8d82 0x31c62ed8bb698df 0x1a1a639c6370cf1)) (q (w 0x19a2343c52b02a2 0x140a39ac3c90e6a 0x212a63ac1490a56 0xc44363484b81de) (w 0x31de31086f48d8f 0x15c2363c6c70e0d 0x2b0c24d4c79938a 0x2b0e00a83e68937)))) (q (q (q (w 0x31ee20b85930bf5 0x15662ac855b07bd 0x13da2adc1dd1709 0x13145824b8587ba) (w 0x31f615e81bc960b 0x217263fcb050d8d 0x207c3164c818d46 0x321604c872e9907)) (q (w 0x1a2a643c4930a05 0x101c33c4c898b2a 0x2b0c22c4c8b8cfa 0x19444a84ac388b6) (w 0x3236162867e92a3 0x18525e8c59b17a1 0x32463288c8f8b36 0x1aca649c2831285))) (q (q (w 0x325636a86db05fe 0x10a264bc6bf0d35 0xc6416d4c998886 0x327623589609937) (w 0x1a2c34480df0931 0x18d420f8614993f 0x328e16283d29943 0x15c20e4ca58336)) (q (w 0x15c2653c45d08b2 0x192c4d94ca988d6 0x19a421d89769367 0x1ff24bbc5c90cc2) (w 0x109428b4cab9886 0xf41084cad82ce 0x32c6209845a995f 0x32ce2e284030b79))))) (q (q (q (q (w 0x32d61c7839f047d 0x166c647844117c1 0xe3c18182f4996f 0x32e63ca818c85eb) (w 0x32ee202840b1365 0x32f628b80ed0951 0x162a65fc0eb0661 0x5044f94cc195ee)) (q (w 0x1bda4f9c5150d3a 0x14ac1264cc38da2 0x214e0778852849b 0xa640da4cc58952) (w 0x18541188648998f 0x292409f4cc98c3a 0x18a43304a49827a 0x3062232c4650c53))) (q (q (w 0x30661ec864d0bba 0x332e28a84930d19 0x31d2666c4130a2d 0x144a63ac759144a) (w 0x333e2218cbd997a 0x145a363c63f0d8d 0x240768cd18852 0x167a669cb290952)) (q (w 0x192c4d98be10bba 0xbb41974cd58c66 0x4fc07080fe99af 0x28c422d40e1827a) (w 0x3366398883c9463 0x151e2a5854707bd 0x1be22a5c6a10dcd 0x336e29a856f137e)))) (q (q (q (w 0x1c1a66ec02f03d1 0x104c5554cdf8c7e 0x2aae28a85170926 0x33762de8cdd0b75) (w 0xcd4199830105ed 0x338e26986e899c3 0x33961e28b23066e 0x2eda673c5e507bd)) (q (w 0xf7a674c5bb0802 0xf4a27ac4f509da 0x111449d4ceb86e6 0x179456c493b898a) (w 0x18d433b4ced87b6 0x33c636486e899df 0x95c679c2050379 0x33de1b986ea99eb))) (q (q (w 0x33e62ed8ced176d 0x47e05a811f0321 0x33ee361835b0dcd 0x2d5267ec4b10f8d) (w 0xe2c30d4b55883e 0x1c2c20f8b110c72 0x19442cf4b1196aa 0xf6c2038ad896ab)) (q (w 0x34064ba8bf699ff 0x1a22681c65d0df1 0xcd2682c85f106e 0xd6c3744d0785d6) (w 0x342e18886c89a13 0x1baa686c5e31735 0x179c33c8d0f840a 0x1b22688c6330c96)))))) (q (q (q (q (q (w 0x26ca689c5ef0372 0xebc0de4d1595ee 0x125420c4d17875a 0x34660168b0a8833) (w 0x217a677caf719dd 0x1aec6844d1b906e 0x347e4e986f69a3b 0x1a7a690cc630661)) (q (w 0x28245df4d238946 0x30662028c189a4b 0x308a693c1070319 0x31e44174c238222) (w 0x34ae22283de9a53 0x19f2633c46b18cd 0x18fc5df4d2d888a 0x12745048d2f87be))) (q (q (w 0x1f7e3ef86989a63 0x17ba699c2ed173d 0x18d41ef4d358412 0x34e636286e89a6f) (w 0x34ee1ed86c115d1 0x34f62f385db03d9 0x34fe31b82bd0cf9 0xf7a636cc6d07bd)) (q (w 0x35065048c6f98de 0xea46a1c3a50379 0xa6414f87309a8b 0x17440e285aa9a8f) (w 0x352e0a0818e9a93 0x1ac26a6c2fb1325 0x1ac26a7c7c51076 0x2c141ef4cd999b2)))) (q (q (q (w 0x19fa65dc6331976 0xf645c24d51840a 0x19ee30f867a970b 0x2ce26a9c25f0cf9) (w 0xbc41c74d558bbe 0x355e3e2883a85e3 0x1b1a694cd290cc1 0x19040de46c787ba)) (q (w 0x178c1ba86ea9ab3 0x35761a587309ab7 0x15c436d865f0791 0x256c4e2894b0f5e) (w 0x19a232fc98110be 0x11ec2af87f98ff2 0x27564ea83829abf 0x1ba26b0c2cd065d))) (q (q (w 0xb046a24d638d86 0x359e36186ec9acb 0x1b926b4c7010dcd 0x35126b5c7071276) (w 0x52461c4d6d86e2 0x162c27789e69adf 0x41c5954d718b1a 0x35d66028c1e9ae7)) (q (w 0x30160a48c051689 0x1baa6bbc7030dc9 0xdc43754d7987a2 0x1b045c48d409af7) (w 0x19e26bec47d0906 0x132c6854d7f84be 0x131c3644d818dd2 0x1b9a6c2c6e71b07))))) (q (q (q (q (w 0x106c3964d878622 0x362e23586689b13 0x27926c6c2130bf9 0x140a6c7c6af0d5a) (w 0x166c4b74d9182a2 0xac074800a9b27 0x1cac3b982269b2b 0x2e4629a8b909b2f)) (q (w 0x23226ccc5351619 0x1ff42b748c986a2 0x367611b838e9b37 0x18726cfc5231391) (w 0x84c13e4da18b36 0x369620b85049b47 0x27926d3c46d0add 0x264a6d4c5d30baa))) (q (q (w 0x55c3974dab81b6 0xd2c1e24dad82a6 0xf1417f86f69b5f 0xa14145872a9b63) (w 0x15542a883de9b67 0x36de21b86309b6b 0x28e21a4c3490789 0xa2c0da4a398902)) (q (w 0xc0c1c74db9850a 0x131c25e86989b77 0x36fe15b827c9b7b 0x36f26cfc2911b3d) (w 0xaac13e4dc18b36 0x371625e84a69b87 0x2b426e3c0df1325 0x3b42894ad1898a)))) (q (q (q (w 0x33bc56a4dc98a2e 0x26fc37a4cef89d2 0x105c30049bf8ae2 0x185c22184269b97) (w 0x288c22d4dcd8c3a 0x32566ab8c949447 0x355e15f836f07a5 0x6f26e7c7211301)) (q (w 0x374e1d38dd18746 0x31326eac20303dd 0xf7a626cc8f0b36 0x37046748c8f8816) (w 0x1a6a6e0c59b0ca2 0x9e26ebc2e70d76 0xe440de4dd983b2 0x19f26eec3931bb7))) (q (q (w 0xa541344ddf84ae 0x378e0a4818e9bc3 0x1eae53587ab1591 0x9aa6f2ca090a29) (w 0xb543454de7837e 0x2b646898ae89bd3 0x37ae5008de69a27 0x37b60db82ab14b5)) (q (w 0x25f23c2c78504d5 0x122a4becacf043a 0x131428a4def887e 0x39c0054df187be) (w 0x145c25f8d2a9be7 0xc1c1794d2b8a36 0x37c26fac69f0d32 0xa8c6014df1887a))))))) (q (q (q (q (q (q (w 0x37de327827c9807 0x7a26fcc1e30665 0x37ee2dd85c50406 0xdfa551caa30701) (w 0x2e0430a4a8d951a 0xbdc1984b818c3a 0x33840f681b903fe 0x72c0e18a7c99c3)) (q (w 0x37f614a886e8387 0x171c35087250cc5 0x1b92392c6eb0dd2 0x38063508dff89a6) (w 0x99a701c5c70b55 0xb5418f4e059402 0x2fe61498bf89c0f 0x18024b6c96d04cd))) (q (q (w 0x5b418f4e098826 0x23c1354e0b8f5e 0xc241e683769c1b 0x342a1bbc6e9162e) (w 0x112430d4d0b8e06 0x1922707c41f0a2e 0x2a341364e1184be 0x9c01485c4951b)) (q (w 0x38562e386629c27 0x145a70bc291078d 0x2f765ee84a9097e 0xdfc6b0c1bf1ac1) (w 0x3866500873904ce 0x12a2421c8430de9 0x176c2de4e1b897e 0x387e167837e9c3b)))) (q (q (q (w 0x1f7a69bca611a6d 0x29f25f2c6b717ca 0x5d2039c07300ea 0x1a2a03ac14d01e6) (w 0x1adc587414d8b26 0x388e2f286769c43 0x323e4d48c8f0dcd 0x11041818bb90c35)) (q (w 0x186a712c6390e0e 0x389e383850d070e 0x38a630e870b0a2d 0x38ae302850f0e19) (w 0xe1c38283891c51 0x1b9c4d48e271c56 0x38941ef840b0fbe 0x1adc34d869901de))) (q (q (w 0xe7c0de4e259b7a 0x2c5c4d483011c4f 0x1a640778e250dd2 0x1872712c6b70d36) (w 0x9b2714c6170886 0x2c246c547818f02 0x4541f480309b17 0x11bc3344e2b89e6)) (q (w 0x27f64fe826c9c5b 0x102c2f781b91771 0x2ee634d869901de 0x34a638e846b1a51) (w 0xeea717c09d10c5 0x27fa718c18707a6 0x11bc43b4e338392 0x11ac51185709c6b))))) (q (q (q (q (w 0x383c3ef4a238e3a 0x102c1ef8e290e16 0x1c7c5fc4e0f9b7a 0x1d5c3d788df111a) (w 0x20c47c88c3031e 0xe247074bf99c56 0x1a6c07781b905e6 0x1a642058bb90bde)) (q (w 0x107c29f85169773 0x82c5fc4e0f8aca 0x186c31e81bd06e2 0x32b40a0838d0016) (w 0x2b54568841f1c1e 0x1c343298a79116e 0xc04277856509e6 0x3bc5dc86e71352))) (q (q (w 0x186a105c6990d36 0xdd40de863d0462 0xc041ec841f09f2 0x272c04e845a871b) (w 0x724235831f0f2e 0x230c45b88f911e6 0x1c3432988f5066e 0x1e5e16684130a1e)) (q (w 0x1e62560cac1116d 0x2b04388846b18f2 0x230c47f88f911e6 0x1e5c664865311ea) (w 0xb34712820b071a 0x26a419b8dbd09a6 0x1a640778bb90dce 0xe4c5b3420b8d36)))) (q (q (q (w 0x82c3ef438d8602 0x51c456420b9b7a 0x14d42b6479791ae 0x178c18181bc9583) (w 0x32446268ce90c7a 0x2ecc32887df0a1e 0x36f434d86991c4a 0x814373420b8416)) (q (w 0xf7c2f58a610c7b 0x18746eb8231037a 0x1f7c650850f191e 0x36f41058ba30c96) (w 0x82e34d869901de 0x143e32586370c2d 0x23a447188b51b15 0x1c5438f893096cf))) (q (q (w 0x298c5b388bb1292 0x2d9e04e81910eba 0x8c45dcc25f0c2d 0xc040de89a917f3) (w 0x3bc1058b170dd2 0x2d9a647c69b0d32 0x2d9e08080250192 0x1ee4656c3c511bd)) (q (w 0x383e235845a9b17 0x2c2447c8d8b0fb2 0x2d9c018808311e6 0x161c0058257116e) (w 0x104c2868425071a 0xc040de85c7066e 0xe3653c80ef1352 0x2da2286c975031d)))))) (q (q (q (q (q (w 0x97c30d4a798e3a 0x1f7c12e838d16cf 0xf6c201840f080e 0x1c2c329865115d2) (w 0x6f4118850f191e 0x2c5c37289a90602 0x3bc712820b0dd2 0x185a105c69b0d32)) (q (w 0x1c221c6ce291c22 0x290c46d49a99576 0x222445f88cb11a2 0x88c3968776917f) (w 0x323e128824096d3 0x19540f74d8b84f2 0x116a708c27d04ee 0x19462947d38fa6))) (q (q (w 0x1b5a629c27d04f2 0x44419a48439086 0x193c6f64e2b83c2 0x1a6c60889969bdb) (w 0x38de3278278932f 0xfaa71cc251071d 0x166c2e24e3b9966 0x8140ff82789c7b)) (q (w 0x146c21e84289c7f 0x390e12f87069c83 0x37b26d3c9c51b4d 0x18ec30b4e458c82) (w 0x32c2723c653045a 0x194c3864e498fa2 0x148c29288b29c97 0x393e53d869a9c9b)))) (q (q (q (w 0x122a728c51d0b0d 0x2bdc33f4e5387ba 0x395e3e8845a9cab 0x165a72cc6330cf1) (w 0x116272dc731100a 0x105c22d4e5d882e 0x39863298dcc9cbf 0x2432731c6510b85)) (q (w 0x393672688a50a6a 0x249a732c46d1101 0x1a8c43f4e678d46 0x1a8c4844e699106) (w 0x192c326859c9cd7 0x398611b8e609cdb 0x30ba4bcc65312f1 0x38fc0de4c2f8d42))) (q (q (w 0x39c61c983911cdf 0x39ce1ec83db0ac1 0x2c0a532ce4d14c9 0xdc41e94e759ce6) (w 0x39e6739858e9cef 0x147473dc4d30b11 0x39fe2b284a69cfb 0x75c740c0a104ed)) (q (w 0x382c1e14e83855e 0x11fc24283de9c17 0x94015827e9d0b 0xcbc6f9870b1d0f) (w 0x8b42874e898666 0xb8c0de859f1d17 0x102c5e44e8d85de 0x3a4637386e91d1f))))) (q (q (q (q (w 0x1b2426383db1795 0x1c4437a4bcb9d22 0x394e1ed8e529d27 0x123e24783d90921) (w 0x124613f80670481 0x8140ff81b71c7e 0x3a5e2e486629d2b 0x326a74cc6930b3d)) (q (w 0xd264dc2fb01ae 0x15c422e83fd001e 0x2a92007c46d016a 0x193455e40358622) (w 0x176c3268678816b 0x2af620b8c2487fb 0x5a2594c5651651 0x19342f84e9b80da))) (q (q (w 0x6a274ec67d0d02 0x1bb41ba81a98742 0x3a8657b85869d3f 0x3a8e750870b1ca9) (w 0xf7a752c3710dcd 0x58c28a4ea7890e 0x1c443108b409d53 0x3aae10e85fc9683)) (q (w 0x129a756c5e30b79 0x9aa757c3eb000e 0xccc17949d193a2 0x18d42ee83de9d63) (w 0x3ad64138e2c9d67 0xed61da81bb076d 0x28d448c8719126d 0x2c244ed88e2876f)))) (q (q (q (w 0x28d61b0832e93b7 0x2c2639083411855 0x259e2c9896710c1 0x223275bc3610dd5) (w 0xf4a75cc8f309be 0x3af61568ebb86ba 0xc1c34a80ef05ed 0x17bc33a8df69d7f)) (q (w 0xf742464df7880e 0x3ae447e4ec187b6 0x3b1620b892a9d87 0xcc2763c307065d) (w 0x19545264ec99d7e 0x1cee39d86f4949b 0xbda033c06704f1 0x3b2e199832f01ce))) (q (q (w 0x11a766c4610b0d 0x8e44cf4ecf8812 0x19e033827e933f 0x3b461ec8b43139d) (w 0x34da6cfc7131b3d 0x1bac53986e7098e 0x824101827e9a6f 0x3b562f38a729da7)) (q (w 0x3b0a76bc36b0379 0x6f276cc4d30dd6 0x3b762ce8edb83b2 0x299276fc6550e19) (w 0x6f2770c51d0a2a 0x3b9615c8ee3857e 0x642773c5431369 0x2740c74ee9813a))))))))) (q (q (q (q (q (q (q (q (w 0x1f1c048872e9dd7 0x2742358b4c9ddb 0x3bbe207813e969b 0x3282685c4cb1a15) (w 0x194c50e4ca18c96 0x2fd63268bf4943b 0x3552778c1a11aad 0x1af45ef4d558c9a)) (q (w 0x3bce38a83c697bf 0x2b3a51ec64d1479 0x1c445644acf8e22 0x376632a8dd89deb) (w 0x36ba72cc64b1cb1 0x1c745ac4daf8e1e 0x267e329899e96b3 0x319a77bc7210789))) (q (q (w 0x192c6774c678e3a 0x1eae38887aa99df 0x3b52601c71f1805 0x1c5c5ce4ed5836e) (w 0x2c863878b20973b 0x36c268fc7151a3d 0x1c3c5be4db18e2a 0x1c9638887249df3)) (q (w 0x2960528005014d 0x29e08a8007022d 0x2d5a08ac565178d 0x1c4423241178e3a) (w 0x2d5e3288c4c88cb 0x336a5e3c651196d 0xf6466a4c4d8e26 0x33563288d92996f)))) (q (q (q (w 0x25f266dc7151351 0x1c5c4bb497d8e22 0x3044365869a92ef 0x1400381689b27) (w 0x323e647827682d3 0x2ed64a8859b1769 0x375277dc5930b55 0x73a2dbc02f0b6e)) (q (w 0x95412041cf8036 0x6f277ec27900ce 0x3c061ae8eff86ae 0xcc2781cad517f9) (w 0xf643234f058226 0x3c2640285989e0f 0xcc2785c43f084d 0x313447f4f0d8606))) (q (q (w 0x7b2787c8a311e6 0x37b2788c2f7000e 0x193c12f825113d2 0x78c0ea8a5a93d3) (w 0x941994ded8c9e 0x3c1e78385f09e27 0x1a7a78ac1e31d21 0x36f427c4f1781da)) (q (w 0x3c6e78a83329e33 0x17ca78ec06b18a5 0x383a2f9c5bd1966 0x147462d4f1f8826) (w 0x248c2e4893698b7 0x1854037823c9e43 0x8f2792c6171e47 0x2884648806f049e))))) (q (q (q (q (w 0x3c9e2d085ba9923 0x1b9a794c1fd1d95 0xc1c1984f2b8bb6 0x3c541974f2d8dce) (w 0x1922797c2e50d76 0x24ca798c6171c52 0x1712799c91f0b92 0x105c56b4e3b9c76)) (q (w 0x363c37c4ad78826 0x1a8c47f4f358dee 0x15f43864f3791f6 0x62c20b8a309e73) (w 0x3cf620780489e77 0xcb279fc5650a2d 0xbb44cb4f4183aa 0x3d0e2c28680932f))) (q (q (w 0x3d166c981dd0b39 0x38b27a3c2ed19ae 0x11e44f24f498b92 0x34cc0fe8cd69e97) (w 0x3d3e17081bc9e9b 0x24b27a8c4c10d91 0x242a7a9c9310d46 0x37727aac8b10a56)) (q (w 0x10fc2144f5783aa 0x3d6e2658d129eb3 0x3d760a281430e5d 0x36fa7afc1050e5d) (w 0xe747a74dbf8c9e 0x186a7b1c38f1ec3 0xcc230dc61916aa 0x2d561768cd70056)))) (q (q (q (w 0xac0ed8f4f0661 0x3d9e6a387c69ecb 0x1baa789c0271e25 0x44a7b4c407080a) (w 0xb843644f6b89e6 0x1945584f6d85da 0x7841404f6f871e 0x3dce12b80669ee3)) (q (w 0x3dd61c780e50661 0x2a627bbc6530c39 0x29ca7bcc9790ca6 0x78c1974f079e0e) (w 0xccc0ee8f4e9ef7 0x209c5674f7d8662 0x3e060ee8e3a9eff 0x1bda423c70f108d))) (q (q (w 0x213c617c503185e 0x3e0e4c0895b0fd2 0x179c7c2cd851d6d 0x3e261568dd89f0f) (w 0x314a7c5ca990145 0x360c3754c5382ca 0xdc42f18f8d8dce 0x16241038a489f1f)) (q (w 0x3e227c8c1a507a6 0x6941e94f89846e 0xb541904f9386de 0x1cee39d868a9f2b) (w 0x3b5a737c3091cdd 0x6f2752c6e71d4a 0x3e5e1ad8ed786ca 0x1cee38a82d50e75)))))) (q (q (q (q (q (w 0x1a324f6c9ed0785 0x754199468d9a36 0x260c4c64f9986c6 0x7fc0de4f9b811a) (w 0x6f27cfc3091f3b 0x75c13c4fa186ba 0xcba7d1c2c10c9e 0x4440d54fa585c6)) (q (w 0x51c4524fa78666 0x152a7d4c18f131a 0x20dc3ad4fab8b8e 0x23d42c98fa90d16) (w 0x3eb647b88cd11f6 0xe0410e81471155 0x3ea43ac89d706fe 0x3c41668fac9f5f))) (q (q (w 0x4b40b5809d094a 0xf7c24081ab0252 0x193c7b48dc9116e 0x1a0457b89710e16) (w 0x1adc3608b391aaa 0x1bac35087030e02 0x39641d583970dce 0x351416085e71cee)) (q (w 0x4b635b86e681e3 0x9b40b5c21d11ed 0x23347d4875d13d6 0x193c45b809d1cb2) (w 0x4cc10881bf072e 0x1b9c3808b390dd6 0xb0473b83ab0356 0x2a9a099cd450bce)))) (q (q (q (w 0x37bc0998ab90e16 0x1c0459c86811ed2 0x179c09680f10dce 0x2402078cd450582) (w 0x12041ef4133882e 0x1c0436086811ed2 0x1b9c6a285e70582 0x3c66a285e701e2)) (q (w 0x1b9c37587011e85 0xb042f38e7701e2 0x15fc38340f19a8a 0x1b0457b44a58dca) (w 0x2fb2252c681094a 0x193466e4aa78bca 0x3d0e3258a9c9b93 0x37227d6cc4701e1))) (q (q (w 0x84c13c4dc98bb6 0x41c4464fb1837e 0x3eb61d48fac820f 0x25827d9c71910b1) (w 0x90413e4fb58e32 0x227a7dbc005004e 0x41c4614fb98292 0x3ef60e48a549f77)) (q (w 0x2e7a7dfc09d131d 0x38143844fc1859a 0x3f0e32685bc9c0b 0x3f165ac809d12b1) (w 0x21824a7c94f1a4d 0x385c43b4fc78e22 0x3f2604e845e9c2f 0xf0a7e5c1471a4d))))) (q (q (q (q (w 0x1a8457d496d92da 0x202436b89950b56 0x9e257dc94b0e66 0xa4c1e34fcd84ae) (w 0x3f4604e826a9f9f 0xc927e9c3410789 0x8927eac0d505a6 0x3f5e1bf838100b2)) (q (w 0x6d27ecc44d0c91 0x35ea0fbc1f705fe 0x27452a4fdb8bc6 0x336a7efc2831fbb) (w 0x2443964fe185aa 0xa4404589489fc7 0x1ac43c7883c9293 0x338a17ec2fd05ba))) (q (q (w 0x1bdc2b68ce38d42 0x256c29a89c5109e 0x2f8a7f2c8f31302 0x2e40234fe7828e) (w 0x22d44744fe98812 0x188475548b5958e 0x3fb600482f29fd7 0x1a727f7c3431855)) (q (w 0x184411f4ff185da 0x6ec1bc4ff394f6 0x1c442378b3086f3 0x27564ea85049feb) (w 0x27ee4618fbb13f5 0x56c7fbc08b031d 0x3fee20b88f09ff3 0x1f127fec96b0dad)))) (q (q (q (w 0xd4477b4fff8a5a 0x25364a683c2a003 0x15ba801cf130015 0x136c3e3847112ee) (w 0x11c43e3497789aa 0x18a62388628a00b 0x401e26a84db0f89 0x401a804cd471079)) (q (w 0x298c3308fb50c46 0x6d4235900790c2 0x403642584a6a017 0x256c4278d0310b1) (w 0xaa415781bc9a07 0x40462358acea01f 0x14c429682ff1a9d 0x188477a86f5078a))) (q (q (w 0x14c429687c6a027 0x213c08b9012a02b 0x18844ad87af104e 0xbfc80486b0a02f) (w 0x282c2b786f50a5a 0x19844178829138a 0x4026212861c9053 0x3ffa5b7c4db16dd)) (q (w 0xb940de4fff8a62 0x1a8c3578e5aa033 0x407650283c4a037 0x2eda1fcc3f90da9) (w 0x12a22ddc5bb07fe 0x298c808501f81f2 0x6c40e850118f6a 0xb5470380171fae))))))) (q (q (q (q (q (q (w 0x6c63d0816d1f2a 0x1cc20e8c46b0da5 0x2a369c345067a 0x7540de5021884a) (w 0x40960418f1ea047 0x409e2e2802d1c75 0xf1a7b7c2351edd 0x12741ef5011a022)) (q (w 0x40ae2698bfea053 0x37a647d8f371bd1 0x3822816c5c911e9 0x202c2d54e098426) (w 0x2e940e785aa9017 0x56c47841cf8b92 0x40c66c78660a05f 0xfaa819c23904f9))) (q (q (w 0x40d665985c51c26 0x40de1778bab0d3d 0x228a81cc8190bf9 0x3bc34c503b832e) (w 0x2aa65548498a07b 0x3bd481fc5351145 0x330c5915041872a 0x4054661c95b109e)) (q (w 0x36bc1e28b6f0e62 0x2692821c95b0fe2 0x410a822c95b1986 0x332821c95b0f5e) (w 0x382428b5047832a 0x128c34e4e09871e 0x23c40ad8b78a093 0x84c46f87152092)))) (q (q (q (w 0x19e418b8e02a093 0x1ebc4b28283078a 0x256c4308c0119b6 0x1644305859b11ea) (w 0x23e410987150d36 0x237c47b8e4f1186 0x380e0ab87228c17 0xa7c16983830e56)) (q (w 0x300466d87390532 0x237c46187150e12 0x182e00682130c16 0x2a825c2831801) (w 0x23dc11c90490c16 0x41265028c488c17 0x1884694504d91be 0x1ba42e38a3309a6))) (q (q (w 0x16742d1904d0dce 0x237c2fa87150d36 0x6647dd8b60a09f 0x1544478818702b6) (w 0x1a743868e7f0aca 0x1ac82788f31c9e 0x17d4120800900c2 0x237c38a88cd0c16)) (q (w 0xc3c18482f9076a 0x94437783b30622 0x230c7f088fa876b 0x13cc374460b91be) (w 0x23341da860a9fc3 0x1c5462443b58426 0x413e64e88f88c17 0x166c756c1d91d59))))) (q (q (q (q (w 0x26453e50518ca6 0xe0c0c8824b02ae 0x1ce416983190dea 0x336c6008a0d109e) (w 0x1c546e7895b0e12 0x1d8c64150538672 0x415608088629907 0x6f2759ceb30cf9)) (q (w 0x51c4515051a0a2 0x237c38a9048a0af 0x188481c8fc6a0b3 0xf1419f9052a0b7) (w 0x414e38a895b0f5e 0xac482ec2ab0379 0x186420f88f0a0bf 0x13d4479863517b2))) (q (q (w 0x19f2830c4d309e6 0x18dc1558619087e 0x179c2f281bd07be 0x1ba437586bb0d72) (w 0xcdc1a0888d20c2 0x23ca830c6530c16 0x1c5426984f3193a 0x41961f985a8a0c7)) (q (w 0x1dd42d583171fad 0x18ac30b87630b22 0x1ce44b286f50c3e 0x256c3848861109e) (w 0x171c19c833f0e2a 0x418c37486eb0d42 0x182c19b8341111a 0x98447a906111f2)))) (q (q (q (w 0x2df2830c8f70ca6 0x187c10590638d42 0x41648308a210b36 0x23dc46f87151186) (w 0x419e3cd8e06a0c3 0x1cb43b887770361 0xe0400b810900b2 0x1e8418f8f9506fe)) (q (w 0x18620d8c2d502da 0x215a3b8c635083e 0x1bd439d85a520ce 0x23f45028f371086) (w 0x23ec46f87150dde 0x1c544ad45a59186 0x13d483186e88e77 0x182c19b8341111a))) (q (q (w 0x38a430b861f0b4a 0x1c5446188f50b3e 0x6c44d245a591be 0x230c47d88df0e2a) (w 0x1d8c3ba8fd68363 0x1ce460082450eeb 0x1dde38a870919b6 0x168c0d8833f0672)) (q (w 0xb5447b88df0b4a 0x194c83088c311f6 0x3a120d8c26111ee 0x2d0c2c685890aa2) (w 0x41944b045519852 0x19e415284770b8e 0x23e43c390150c9e 0x1d8c398861f0bee)))))) (q (q (q (q (q (w 0x1bd437b8283202e 0x213c4b28c010432 0x23cc4ad886120a6 0x11de47a871504c2) (w 0x2bdc2f3905d0cf9 0x187c31088f90c9e 0x1bac4ad884f0dea 0x1a8435d847709e6)) (q (w 0xd04446869b1822 0x28141a1833f0672 0x230c2ce860b066e 0x1a0c2fa88df0e2a) (w 0x11b48158bba88ef 0xadc37a88730d42 0x1c545fa867f0c3e 0xff22d2c5db0caa))) (q (q (w 0x1aec37a861f20be 0x2ffc2698bbb0d42 0x169638a85a508c2 0x1bd42e38e0117fd) (w 0x23e43108c6708d6 0x209c42787150b4a 0x1c546e7895b138a 0x15947fd45a591e6)) (q (w 0x68c2cb858d1676 0x21cc40288151d0a 0x1bd41518d47109e 0x1ae451986210e4a) (w 0x13cc37486eb0d42 0xce41a0888d0b4a 0x168c3058337140a 0x1c54461868308ee)))) (q (q (q (w 0x2f8a23bc1b111be 0x1f7424c4725a05e 0x1a2c34787670d52 0x20d410c815302b6) (w 0x1c545bb8cdb17c6 0x182e30588de8ecf 0x42c192801310c5 0x88410c815314fa)) (q (w 0x1c2466d8be30f36 0xce4110c2d50e2a 0x11dc47d860b067e 0x237c46183b50362) (w 0xc645b041b1919a 0xa8c71643b597c6 0x20563508c7688ef 0x31de34f8c11094d))) (q (q (w 0x216242dc85b11f1 0x3806451853508da 0x3004109828304f9 0x105c6274ffb99b6) (w 0x1a7c47b87110926 0x193c53d865311f2 0x3e0a627c15b0e1a 0x40ae0ad87130a46)) (q (w 0x2cfc817cc1d15ed 0x282c5128c2e967f 0x414e1d381bc985f 0x2bc45588f930379) (w 0x20c43981a50566 0x251c4c68bf71f76 0x260c830c70b02b6 0x418e627902b11e6))))) (q (q (q (q (w 0xc8c0f78f931f75 0x9e459f81bf004e 0x23f447c82b504fa 0x84c831870f0e22) (w 0x1d6c4eb87330706 0x40ac47990610eb2 0x313c385815b1186 0x205447b4b3f91e2)) (q (w 0x193c3298e4f11f2 0xe0c0418da2902b 0xdbc0de4da3831e 0xe8c1e983a720c3) (w 0x20c13f5065832e 0x150c0cf89b4a0cf 0x41a60a081471146 0x2ddc50588150e19))) (q (q (w 0x41ae327870c902b 0x205640a871111f2 0x3742836cfbb10c5 0x3e72837c2ad054e) (w 0x66c1e98af1074e 0x20c046827f10e6 0x41bc8328fbb10c6 0x6c446681471146)) (q (w 0x2d627cec7130e16 0x14d4838c7570fe2 0x23e443988a317ee 0x41ce15a82b320de) (w 0x353a83ac7a31b45 0x1bdc21b83f70976 0x15b437c856f02ea 0x260c83a50778a6a)))) (q (q (q (w 0x1c4c7ce907320eb 0x2054385856511e6 0x2cfe46681b1167e 0x1ccc1c18fb10645) (w 0x3ec63ac875b13ae 0x45c2e68fff0369 0x2cb2839c62118ce 0xddc33e85e70622)) (q (w 0x6942bd857d0dd6 0x23f447c82b507a6 0x40ac387871111e6 0x23c4627870b20c6) (w 0x1c4c7ce83b486ef 0x230c40a856511e6 0x6c44668377119a 0x368a1bbcb3f066e))) (q (q (w 0x414a40ac9750e72 0x2cb60cf8af11cee 0x3eec59fc1a519d5 0x23e450682b5128e) (w 0x1c443d488f311fa 0x1c941c087130e1e 0x4192627c8f102b6 0xb546274f9da0de)) (q (w 0x1de41124c4f9186 0x14c41fd862b0f8e 0x19a4333837f096a 0x1ce44b08859159e) (w 0x1c2423d815714c6 0x1c444798be31f8e 0x8948348be2844b 0xacc47c88730e22)))))))) (q (q (q (q (q (q (q (w 0xb541308283056a 0x233447d88c3189e 0x20c0df8276844b 0x3eec4d383250c57) (w 0xdfc7ce8213111a 0x25d43cd87391146 0x1c4c5f18709028e 0x230c47d82d511e6)) (q (w 0x3eec59f88fc959f 0x28345f1818d0e1e 0x2b3c83483810f52 0x230c62782d5044a) (w 0x2a22112c8cd11f6 0x9f413f8213037e 0x6c41bb82249513 0x8964ec81928363))) (q (q (w 0x41a447843778706 0x14d442c4acf82b6 0x313e479847b167f 0x40ae47e8ec31f69) (w 0x393c386506391e6 0x1aec1b586e8a0d3 0x313e3888c4ea0f3 0x3f4a83dc52b11e1)) (q (w 0x22347dd834113de 0xa5c53e507d9186 0xf1c084833f0672 0x28343d7818d078a) (w 0x1ea43d08087010a 0x21638a8381163a 0x5040ad8ee711e1 0x3b9e2a88873010a)))) (q (q (q (w 0x218c83fc10b0e45 0xa5c19c80830e56 0x30046248ffb053a 0x2140ab81530e2a) (w 0x3fee46182cd10e6 0x23e42368c0311ed 0x218a601c64f0ca6 0x1cac391810b010e)) (q (w 0x312414e82970672 0x3fea840c7151802 0x65447988731806 0x300e46681b10332) (w 0x21ca7fdc71520f9 0x41dc47981a3010a 0x213c1e283430672 0x1e843a989c50f5e))) (q (q (w 0x228c0a383810f52 0xb344618ffb1806 0x1a0c46f87150362 0x405c1524085919a) (w 0x42042d2878711ea 0x54c0ab87770ec6 0x28141a1833f0672 0x336c6248be3048a)) (q (w 0x1c5413088c31802 0xb342b4868311be 0x3b9a2d2c8cd0362 0x14745e24c038aca) (w 0x281427985890dd2 0x1ebc42783c5066e 0x228c0a383810f42 0x16944798c030aca))))) (q (q (q (q (w 0x6c416688c30e4a 0x21446688df0e2a 0x237c0d882cd1ff6 0xce41108776810b) (w 0x21447d860b067e 0x6c416682611186 0x1ef2042c8cd11be 0x12ec069801107ee)) (q (w 0x15bc37b8439009e 0x5d40c7818d0ada 0x28344e2884f02ee 0xe043d487a10ea6) (w 0x34e38981470a6a 0x84c0df906f04ed 0x1e6c041837f064a 0x2ddc384886313ae))) (q (q (w 0x228c7ce8fbb1186 0xb34042871301a6 0x632110c8cd0362 0x3e747dd8acf181a) (w 0x2140d882cd119a 0x3842110c22111e6 0x6dc1538251000e 0x20c18183b905e6)) (q (w 0x283404286ef031e 0x228c0a383810f52 0x6c416688cd0442 0x1d5c3d08da2810b) (w 0x4b42f388f88363 0xf1c19b8a050546 0x3962110c8df078a 0x3fbc47e44398bbe)))) (q (q (q (w 0x345c1048205025a 0x12ee141872111fe 0x8822d2c6a1043d 0x21447f8d1710ca) (w 0x3122305c8df0e42 0x182c4394777866e 0x182e0cc819511e6 0x19fa601cc870d39)) (q (w 0x462643c40f0812 0x195407b85c3005a 0x134c47a813d027e 0x3b9e36b87910b92) (w 0x1c1c5ff855711e5 0x199c334861f0d9e 0x271477386a108de 0x1ed43db894b14c6))) (q (q (w 0x23f450282210f66 0x23e40968873145e 0x81415781fd040e 0x237c68b82b10412) (w 0x88604288ff0506 0x120409e8e870145 0x19c57b83df09ee 0x80c769820f0d7a)) (q (w 0x322c3838bbf041a 0x28be327867d0cf2 0x18cc77e8edd0d35 0x21447f8a2f0e02) (w 0x1c146454a2f8c9e 0xeb43278a2f0ab2 0x21447f8d17075e 0x19c2cd8240945f)))))) (q (q (q (q (q (w 0x19546ec81d90b7a 0x1b5c2e385c911ea 0x28141e287b31296 0x1c1c5df86a111fa) (w 0x237c38f808511fe 0x237c38f90489dcf 0x80c31c8efc9ff7 0xdd458b812d09ea)) (q (w 0x1c047279049202f 0x23fc68b83af1dce 0x28bc47c871f010a 0x3b9e46f860b0442) (w 0x15bc257842d0935 0x1ff42818bcf0ada 0x1c9440a82d30fd6 0xfbc72788f302b6))) (q (q (w 0x1564381855711e2 0x1c7c773851d0a9a 0x230c4668a2f11f2 0x884341808511fe) (w 0x1f1a110c60b11be 0x2894601460b89aa 0x9f4041898d0eb2 0x393c0ad81bd04a2)) (q (w 0x300e38d8fee945f 0x1c1c338812d11fa 0x1c32773c6bf0506 0xadc0d78ee70aee) (w 0x11ac5ff507791be 0x2d3c080813b09a6 0x1ebc3db8757138a 0x68c06083c711e6)))) (q (q (q (w 0x41dc47c82cb0e3e 0x1afc184830f1c9e 0x237c12b83b10372 0x230c14188cd1146) (w 0x306110808511fe 0x4e409a802114fd 0x272253fc309061e 0x1ec43a88177015a)) (q (w 0x1454540ad878e 0x10340238281006a 0x4e409a8a7f0a3a 0x63c0808083015a) (w 0xf1c3d78757169e 0x23340a388f30e42 0x6e418783090506 0x19da056c2b710e6))) (q (q (w 0x279c24184f11dde 0xc240568ee70e0a 0x1c7c4a140ad861e 0x2b4773c8f91517) (w 0x95c1d886bf1c9e 0x88445180c10506 0x230c04288ff11be 0x3063908942815b)) (q (w 0x228c35fc14720e9 0x1c843278eef919a 0x1c2283bc8df11e6 0x205450788fd0e36) (w 0x3bf41d88b430612 0x1c1c552825f0c7e 0x51c46f808511fe 0x41f632788cd1146))))) (q (q (q (q (w 0x1af43808af70cf9 0x23fc327907d2103 0x160c33e507d810a 0x193c83b907d0e0a) (w 0x3bf283bc08511fe 0x102c2f7859b0b66 0xdb409690170dd2 0x97c7fd83b1143e)) (q (w 0x21447f8e4f0e0e 0x1adc824501791f2 0x237c38f808511fe 0x1c7c23589c8a107) (w 0x63c02781769393 0x42c4ba87550e46 0x15bc65c87fd0212 0xa7c14c872b08d6))) (q (q (w 0xbe438f81471392 0x41c40c747559186 0x1d541d88ab10106 0x420c72790170a3a) (w 0x237c451814711e6 0x2b483b88f9119a 0x1d5c5fb49c98442 0x21cc15183c70f5e)) (q (w 0x23e438f89c90346 0x228c0a380ad20ee 0x272646688df0442 0x3752838c63b0379) (w 0x34b45524dd5804e 0x1ba42ce84f50c66 0x4b435b8a1f0bb6 0x1eba696c337140a)))) (q (q (q (w 0x193c69683c50362 0x228c0a3808511fe 0x237c4798721119a 0x3b7c284869c8363) (w 0x9e401388f103de 0x6dc1288ab1145e 0x405c28e87550762 0x6c447c90831c9e)) (q (w 0x233445188df11e6 0x1c1464589e68363 0x2b40d8864f20fa 0x142604288ff0442) (w 0x23f45028e7b0f21 0x393c50f86a115ea 0x1c7c777870b14f6 0x23fc0d8850911f2))) (q (q (w 0x2b411088df010a 0x12ec47940ad9392 0x1b5c55086628363 0x159476f88f50b92) (w 0x1c7c47e894711e2 0x4b43ab894b14c6 0x1ebc3d987b511f2 0xf041588209040a)) (q (w 0xa0c46183411a2e 0x230c47f81b10aae 0x1ebc3ab8d268363 0x228c0a383c10443) (w 0x230c1a082830362 0x12ee3908c488363 0x1d5646f850991e6 0x1d523c8cec312b9))))))) (q (q (q (q (q (q (w 0x230c46f888d0682 0x22341a08c488eab 0x3b7477e495d9186 0x287c5df864f154a) (w 0x1c7c47e88f90d6e 0xeb41d7895d0e36 0x23344468fbb0362 0x1d5404288ff0aae)) (q (w 0x38da3aac8df015a 0xc8c47c8213037e 0x1ebc7e9871f0706 0x1d6c3ab89d70e66) (w 0x51c69383410eb2 0x3eec0d887551146 0x230c46680ad111a 0x23c2056c8df010a))) (q (q (w 0x6c60a0815b0a2e 0x2b523aac6390b39 0x3d424d49c98c7e 0x5d403a8d910866) (w 0x1d63a88a2502ee 0x237c07ac0c111e5 0x237a517c2830867 0xac468b4aa19286)) (q (w 0x237c550871f11f2 0x12cc35a4d2d8506 0x21cc269855e8d6b 0x82415788f90dd6) (w 0x23fa6c8c8f30562 0x1b0c0de4d2d9a5a 0x1c042f386789cf7 0x42c1924eef9a2e)))) (q (q (q (w 0x1cac47a8723039a 0xdfc10982451bb2 0x1e6c19c815302ae 0x250c6248be313ae) (w 0x23ec16a8b770e12 0x179c37641cd83e6 0x23f447c84f306ea 0x1c8438d871f11e6)) (q (w 0x345a80bcd17039a 0x73646188df039a 0x23f447c864f1ddd 0x405c0e6871b0e3e) (w 0x21447f88df1a5a 0x332a0e6c8cd1186 0x2ddc5f188350282 0x195447a4ccb8e4a))) (q (q (w 0x1baa696c5930e1a 0xdd431f85e709ea 0x405e05681cc9ddf 0x3f9a83bceef1ab1) (w 0x41f646188fb05aa 0x21cc0d184890b1d 0x23e4279908397ee 0x1c6c38f88f311fa)) (q (w 0x1ea4506907d0e42 0x405c45181470702 0x2b447d82d511be 0x1d5280bc8cd1186) (w 0x4b427a86990bc6 0xbcc1ba8b1701de 0x1adc5df83ad1a2e 0x405c47f81cd209a))))) (q (q (q (q (w 0x97c56d4755810a 0x1d547f388a295b7 0x1d564669017059a 0x1adc5df8b890b1d) (w 0x21447f81cd0332 0x23cc279871f11f2 0x1d5438d88fd0e42 0x283484141cd91be)) (q (w 0x228c0a383810f52 0x23f447c84f3039a 0x1c8438d871f11e6 0xb3446f88cd0eaa) (w 0x2b447d41cda02e 0x230c46682cd05aa 0xa0c4f783c0815b 0x230c44683411f76))) (q (q (w 0x20c3278a888eab 0x257438f8b2b11f2 0x230c7dd83410eaa 0x159428a4755911a) (w 0x23340e6875493df 0x1ef20e6c0ad11be 0x15c3aac4af085a 0x15b42b781090216)) (q (w 0x251c4c68bcf0a06 0x1ea450687e9138a 0x23cc0ad87210702 0x15642ab88f107de) (w 0x26aa544c51d0a9a 0x359c0de49ab828e 0x13cc15582b10bca 0x281447988f913ce)))) (q (q (q (w 0xf04390871f066e 0x359e46f8283078e 0x424085804f0e45 0x1cac0a38b4f031e) (w 0x1d4c50681770492 0xcfc19c83810f52 0x237c46183c7078a 0x3952027c1470a3a)) (q (w 0x153c32781778bca 0x23cc47e88f913ce 0x13c390871b0e3e 0x2a2445189ab1ace) (w 0x1d52027c8df1186 0x15bc084810b00aa 0xe145e785030ada 0x1f944e2818d031e))) (q (q (w 0x1ebc3db87570f42 0x23cc3908fd302b6 0x15642ab88f107de 0x3f2a02ac51d0a9a) (w 0x1544518147181a 0x2b40e6804f111a 0x21447f88c3119a 0x2864502404f91be)) (q (w 0x3a142c74055866e 0x41a2056c4f30d82 0x13ac74241cd8d6e 0x2efa124c5890b16) (w 0x30aa1c2c1cd15b6 0xdd40de454d8506 0xa9c1568d428ea7 0x13c04288ff0eab)))))) (q (q (q (q (q (w 0x193c72c8e949357 0xeac47f4a19841a 0x2332544c04f010a 0x233235fc64f0d7e) (w 0x1c643278adba0ea 0x23340a388f311fa 0x51c38c9074979f 0x1b5a606c8fd11e6)) (q (w 0x210416a82cf0d66 0x256c5f1883b0a5e 0x11ac8038fb3076a 0x194c47a88f70b92) (w 0x2f3c47c8c0d0caa 0x51c47e87191186 0x26ac4798a891146 0x3562359c8cd010a))) (q (q (w 0x1184831483b9432 0x2a9477e82030cfe 0x21447f864f0e0e 0x420455282409433) (w 0x2f3e3278e3700ce 0x161c383846118a1 0x1b6c36b84d30d42 0x2f3c47c87170b92)) (q (w 0x298c47a8323037e 0x1d7476f894b0e66 0x27ec69388fb0eb6 0x228c7dd88cd028e) (w 0x3e4c44683470756 0x23fc1d283a9037a 0x13c35989ab010a 0x216a5e7c8c311fa)))) (q (q (q (w 0x23fc1d588a30d7e 0x2f3c28e89ab010a 0x13c47988fd0e32 0x2c644fd80748d7f) (w 0x230c6938fbb0eb2 0x22341a3888d0a3a 0xe941d481bd1f26 0x26ac47e804f1186)) (q (w 0x23c44f383ef1146 0x155c4668541160e 0x2f3c04288ff0d7e 0x68462c887280eb) (w 0x51c38c836f07a6 0xea41d281bd119a 0x166c77e46bf91fe 0xb340df88f50d36))) (q (q (w 0xc8419188f90b92 0x1ccc50c87070db6 0x1d6c47d86a11296 0xd1c7e589fb129e) (w 0x1afc4468ec31f76 0xe941d48147037a 0x1c2c4618a891146 0x23fc02780750eaa)) (q (w 0x23cc38c88cd010a 0x3ec47e546bf91fa 0x3e4c4468fbb068e 0xea41d581bd1146) (w 0x2b3c42dc8c3074a 0x23fc46687550d7e 0x1c2c47e804f010a 0x11ec7d946bf80ea))))) (q (q (q (q (w 0x23e428e88fd11e6 0x253e1598873056a 0x15942ab8b0718b1 0x23e44398717129e) (w 0x253e47e82b50566 0x26ae2b78d010ff9 0x15942ab8b0710b5 0x1c2c35f894f0d66)) (q (w 0x23fc46688fd00ea 0x316203ac04f010a 0x68443988f30e3a 0x6f473b8fad11f2) (w 0x228c0a383a50752 0x3c62359c8cd0756 0x4b4386840b14f6 0x275c55a88fb0eda))) (q (q (w 0x1acc4468fcb0eb2 0x6f41b887551186 0x51c03a83a50752 0x21447f83ab1146) (w 0x41d2359c8cd009e 0x23340a388f30e3a 0xeac45186b30e16 0x1d43aa8fad11f2)) (q (w 0x1ace027808511fe 0x1c341798a7b2079 0x2ad447d86b7039a 0xe9403a88c3119a) (w 0x736027808511fe 0x7343d48a0d1f95 0x2cb445181471186 0x6f43598f93111a)))) (q (q (q (w 0x1d43aa83a50752 0x13c466808511fe 0x23ec4eb8ab4839b 0x15ec7e5876d0eb2) (w 0x39dc1b8888d039a 0xe941d481bd1f26 0x2cb445181471186 0x23fc03a87550d66)) (q (w 0x13e466804f010a 0x1c8c04b810b0321 0x36cc506815302ae 0x31244a18dcf076a) (w 0x21682588fe80eb 0x31220e6c7150eed 0x2d2203ac0750672 0x193469b86eb098e))) (q (q (w 0x23e451983fd1e56 0x27454046b391ea 0x1d561498c008d7f 0x22dc461807511e5) (w 0x216e47f88df0e2a 0x23c24a7ca011fa1 0x2a260ad8a198aca 0x12240d183b50b1a)) (q (w 0x13cc47c8873078a 0x257414982910f72 0x1c544618c010e12 0x30743268e54876b) (w 0x257647a88f91466 0x82c58cc61f1509 0xed446f4b2d9442 0x216c45b88ff20b2)))))))))) (q (q (q (q (q (w 0x33921dac04f119a 0x176242dc7090f72 0x2d262d585af07ea 0x1e6c1698fd517c5) (w 0x16646a44bcf8e12 0x1c8c396872b1006 0x298422483de981b 0x166c5964c518cfa)) (q (w 0x1654355868a965b 0x1cbc3968805036a 0x3e540e381c101aa 0xc7a672c2d51c0e) (w 0x252c10f47938f26 0x340618d8190843f 0x364a6acc34514f9 0x166c34d8d678622))) (q (q (w 0x9b416681c911ea 0x42c6064dcf86fe 0x3036167837d0326 0xc7c085833d1ab1) (w 0x7245e78c0d064a 0x1c243cd8981141a 0x85410d885f1012 0x63c0068dac981b)) (q (w 0xfc41f090151bf6 0x187c22d845f0df2 0x166c6d08a210826 0x84c60688f50ca2) (w 0x22dc461809d1b9e 0x26043eb8a0d11fa 0x213c38487391402 0x23fc479871312b6)))) (q (q (q (w 0x4192606c5f50d06 0x70418f4d598506 0x13c6064dcf868a 0x66c5c94c0d919a) (w 0x22c0c488730646 0x724133826d0506 0x92c7554b9391ea 0x1c8c402872b0b2e)) (q (w 0x9b40e381c11b5a 0x2e4c2d1809d131e 0x54c0a381571146 0x87470f86830706) (w 0xb4c5c74b9391ee 0x30345c94e9582a6 0xed402788b71186 0x1c2439c879b1402))) (q (q (w 0x23cc3898b77102e 0x185a5c9c8cd11fe 0x147430f8ccb0e16 0x256c42788470dea) (w 0xb544d482130b22 0x37a416a89a902d6 0x20dc5c988fb1e6e 0x22dc46188fd10be)) (q (w 0x23cc38988cd009e 0xa243594b9391fe 0x7041b987230e56 0x223414181c9038e) (w 0x2744d3826904da 0xc740c94c0d82ae 0x30345c7809d04da 0x3a541da804f116e))))) (q (q (q (w 0x387c5008981141a 0x230c38987090e72 0x21ca606c8cd11fe 0x54c7014ccb8336) (w 0x380e31086629bd3 0x2d2270fc37d031d 0x166437a85ab0cb6 0x203c395880305fe)) (q (w 0x42c0fc87230e5a 0x9ac70f8325063e 0x85410d821d0d9a 0x1e6c5008981141a) (w 0x20244ad884f0e12 0x1c4c0e48bcf10be 0x2cb447a809d11e6 0x23dc10986831186))) (w 0x1c4c4ad884f043a 0x23cc60688ff11e6 0x303602788b7119a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(7,479173073410974460017327329520702634205198),(26,1139543212648267957),(32,954875282531164297),(39,12483739823),(42,76473524221660599631945785),(51,1071953480082833547),(57,15717511525130361974661126),(58,4722803367771587928111),(66,16912883777),(68,1504258905759424519),(82,11678122127),(83,12215058583),(86,626472924550591456755938697361),(90,1085497268072218825),(96,6510092336),(105,563003283695091741),(112,534854176828936409132123234440),(120,1139547611097211064),(122,15032918064),(131,10200997911),(138,1058469622188753101),(139,13577312604388663763017),(143,708183912710852071506625830926),(150,1139547611231748280),(153,1008926170479853643),(166,13651113095330943262770),(180,102265051635847),(181,128646820257835),(182,3383607),(187,75264524673634614730367152),(194,14832279698),(212,9334917295240631222416),(216,999920077111779355),(218,222104838832168),(225,31131758528153741401669642),(230,12416163905),(231,7261830583424573286802588852142120),(232,15200662114420499423280),(251,1819518574713471015),(261,9187577560622870315190),(267,32340684347767820887670790),(271,15533207919153485086776),(272,176475307458585),(274,173174826385422),(292,8302034753243592204433),(294,124523971651310819905904669),(376,1094477525197996179),(378,8929066404872709161106),(382,36272091640008663909163026),(386,116560246309013),(420,1441222253865246745),(436,106115288629401),(443,265735469504053262),(444,1116998273120706712),(450,5132066197313871623490487365001372),(454,9298240007917839073450),(474,138551351525558),(475,138555109933185),(491,220457719136328),(508,113643749955257344560078921),(510,1121528814205984944),(524,4243161010154053894150),(537,15033958448),(540,9335137998015349260457),(542,999919527894032538),(562,1657393389933232205),(571,13577380161131920236561),(583,131956429430928),(584,589330187723269991831885406374),(589,4206235996809310306322),(594,76473745654671270796337328),(605,6510092344),(614,28454338574),(634,136903761952921),(640,576519582350270546),(644,15032918072),(646,29058351118),(647,1085496717980573866),(675,121510733349021),(677,136904768422005),(678,97315369525304),(680,8302034720258042044561),(684,139103053611165),(685,1040432130579177622),(686,1135030266232520860),(687,1585329197751664657),(722,13873055053439984148536),(731,128106460790951),(733,1071984270166999249),(761,74962256325246109491724454),(773,15053088153034193207368),(781,1090000867967975594),(788,111225898334040836526579789),(789,792729753093464079),(798,1121530463204548777),(815,38690090848694061415014456),(821,9335138000213970198737),(829,8892402627796626964589),(835,7708172398800220013494626989596701),(838,576524531696025650),(857,9298280510623711101030),(858,13724936103172250427444),(863,576496489652936746),(867,9335169527061703000269),(873,1842038771873669164),(900,3539072),(913,213856219643910),(914,119855357845554),(915,216055242899462),(916,218254266155014),(917,213308745809960),(918,222652312666118),(919,224851335921670),(920,224853617901608),(921,3449143),(922,38689795660247138023440432),(923,1292559484488826894),(924,3547451),(925,27716984897),(926,3350793),(928,3481873),(929,3514641),(930,3547409),(931,3186967),(933,3449113),(935,1094498968359362743),(936,3416349),(937,1121498024121827481),(938,68727060570159),(939,3383583),(943,8590147598),(944,29059375118),(945,218256548134952),(946,36269877760486248263516184),(947,2535585959007875969752825567002664),(948,216059672625224),(949,3187043),(950,1139547611231617208),(951,3186983),(952,8892402629446632841386),(953,3186987),(954,777458383382388615679008145448),(955,12416188481),(956,3350827),(957,166584602075192),(960,211692274780913678),(962,316946806048744545341571121166),(964,3186995),(967,3350835),(968,74961665642069550936522808),(969,2176968032516785389606),(970,1292603468309823568),(971,1080966175620202523),(973,3547447),(974,106114750824494),(975,3350841),(976,3383611),(977,2580608),(981,37783101309053561691562010),(982,136355885244595),(988,3547457),(989,3187015),(990,3099395317538511470598),(991,218258695880776),(992,3285347),(993,3318099),(994,222656742391880),(995,224306009833544),(996,1076466426096001199),(997,3187019),(1000,3383631),(1001,190770636734478),(1002,43985431379982),(1003,3514703),(1005,3187027),(1007,1099011914909565140),(1010,3383643),(1011,2842911),(1012,3514715),(1015,12080996520),(1018,38690090862204860297248824),(1020,13023977838920633810992),(1021,229252134223898),(1023,1414180314733232157),(1024,1878071421747232876),(1027,3383655),(1028,3449191),(1029,576517933821083686),(1034,15975952321312553656346),(1035,3416427),(1036,3481963),(1040,33853944816845430664527916),(1042,1035923583082487945),(1044,1427417853830152761565665753723844506528718897),(1045,3022976),(1046,576511335945814042),(1048,1035929630799093894),(1049,1135009373095297180),(1050,3416435),(1051,3449203),(1053,626470506403628662692657889455),(1055,8892402621749313249456),(1057,38690238458685894813351992),(1058,13872496542763753201752),(1059,68727597850716),(1061,1035943925054292115),(1062,73450877460088965743984778),(1064,576529479364337756),(1065,1053958323832209555),(1068,70375254491216),(1069,9187577497391689596993),(1070,576529479565672540),(1071,3440768),(1072,3473536),(1073,8590114830),(1074,2629760),(1114,8855301942176215605295),(1117,1080959577744744497),(1118,9150422825756194070571),(1119,56219478263038699408637976),(1124,9150404751430072582169),(1129,1035930179346415643),(1180,8264925050529462878257),(1181,14832836817),(1182,157788509052984),(1183,9150621011627119288416),(1184,69518842983037269615321177),(1185,8590467120),(1186,9150666047626010296409),(1187,157236270161942),(1188,4722659247634904170513),(1189,3449209),(1190,1697927432625389616),(1191,238047489024038),(1192,1094503917638443206),(1193,3383599),(1194,25300221966),(1195,23689641998),(1196,23689609230),(1197,3383424),(1198,9187573047123677937766),(1199,2891904),(1200,70375254458448),(1201,8855473062466563088465),(1202,3481959),(1203,4722884455657577693222),(1204,100617260703894),(1205,3088512),(1206,38688024556625686398582822),(1207,74962256325246109491986630),(1208,119311240405195),(1209,576522881690370096),(1210,3547423),(1211,555401974442502809118991010117606294954073),(1212,1058448728514674830),(1213,828762948495417479),(1214,309519165923712734181814820878),(1215,11806492730053185962031),(1216,3506304),(1217,2351232),(1218,2547840),(1219,2482463),(1220,101167352135703),(1221,100617259638807),(1222,157236270161934),(1223,11142315338119512449038),(1224,1094477525801844870),(1225,34456378341592113233592338),(1226,11437526296992653131814),(1227,76171477315281164759933111),(1228,14020102025499160444981),(1229,1711436585998581813),(1230,13577348635934796931113),(1231,1062978716488294539),(1232,1085496714558021771),(1233,20334198798),(1234,226507985788984),(1235,157233853964302),(1236,70372704010282),(1237,4722803382616403951633),(1238,4722659249284775821354),(1239,37782510824073876493189162),(1240,8154325639884241059904),(1241,1139543212648366288),(1242,1013430877135569050),(1243,1121523865665077401),(1244,1139547611231568050),(1245,576496489652731918),(1246,86319984803898),(1247,38690238436163497891659856),(1248,1121530463808848073),(1249,55314591967526261657600136),(1250,3514721),(1251,194072392769584),(1252,9335174030111306162393),(1253,3481935),(1254,1085473625417785504),(1255,8892344075504450085024),(1256,1508732266602610702),(1257,209465555558456),(1258,3394610777814538207258),(1259,3416379),(1260,2580767),(1261,138553499058305),(1262,1008926176184377434),(1263,102814874558598),(1264,38690238400125353480118301),(1265,76169447916704787734986908),(1266,37783101318056363772248104),(1267,139103322218696),(1268,9150670528687260426413),(1269,3481903),(1270,38688024556625686398550030),(1271,1013430877135978650),(1272,1445686270402805782),(1273,777500098112332844917403041851),(1274,1292563332980850710),(1275,1292563883072208918),(1276,76472860111866094232944800),(1277,6715299453199515582490),(1278,576486593645559822),(1279,576487143736918030),(1280,3547439),(1281,8781442908839042203787),(1282,136352328237113),(1283,1040432131183337622),(1284,139103053766856),(1285,3416445),(1286,3514655),(1287,9187573042176412975271),(1288,9150593972441799458873),(1289,106115422953625),(1290,106114953126063),(1291,213310893555784),(1292,15101321306),(1293,8781708627814328426662),(1294,1062978718233223343),(1295,1139547611231699122),(1296,1094504467595583658),(1297,508960090112999438),(1298,3416411),(1299,76473745654665222811222200),(1300,9298280537558256320614),(1301,16644055105),(1302,1139547611231748312),(1303,15033958577),(1304,157785287901198),(1305,136904834941030),(1306,1121502422369714342),(1307,136355549806721),(1308,9335137999662871871633),(1309,136354475802753),(1310,1085494517078286505),(1311,139101174399144),(1312,15637840049),(1313,1121520015226888345),(1314,1040437629077037231),(1315,238052857880624),(1316,8154433759264942268552),(1317,1044962120432017583),(1318,1040432130981970062),(1319,8781492448434473517195),(1320,8634085096041432768608),(1321,1008926173768187931),(1322,216198623187353614),(1323,8892402627796627202221),(1324,8892402614600339890343),(1325,74962293218737005958398120),(1326,8781519474430888452238),(1327,842274297670213779),(1328,1085498366644265136),(1329,3481969),(1330,1135030266030686301),(1331,130857655943341),(1332,1135039063399211180),(1333,1414189110826229786),(1334,11806492703664302841873),(1335,6494024117452704669832),(1336,3383667),(1337,76171219038350535755694252),(1338,623994626362167563072124059817),(1339,7084382987553988771984),(1340,1657386792527921249),(1341,16040878255),(1342,1918659564040838266886),(1343,54710092195759845534777488),(1344,4722659243236857823246),(1345,4722659242686766260238),(1346,1711502557166149740),(1347,13651153631026661179442),(1348,123710023884827),(1349,7583834160),(1350,2176941006520437751822),(1351,1116976274834137143),(1352,138550948733084),(1353,11142297321521912561678),(1354,1071985919098314891),(1355,940906369614143677895638155307),(1356,1071985919098216587),(1357,11806492734451232464944),(1358,9335137999664885547178),(1359,1666466560019808306),(1360,12885950512),(1361,2176968032516785356826),(1362,1139544862318485724),(1363,76473745668184818726019297),(1364,27203930368160898962751506),(1365,61484137663793644405439341881795108962),(1366,8191345281055680061587),(1367,139104060407989),(1368,130853629173902),(1369,1071952929991499918),(1370,1414193508872806426),(1371,13355929156954310008879),(1372,134706416476306),(1373,238048227246122),(1374,576519582283071502),(1375,8781695141208057757735),(1376,12987084357369814777885),(1377,12323893270796965593160),(1378,65591900464948588764602508),(1379,1080943079768596527),(1380,14020102025498623565916),(1381,102816283836459),(1382,9150449786876590481433),(1383,123708010618907),(1384,1013431426891849928),(1385,134704738697353),(1386,136904298930380),(1387,71939793995057819854397504),(1388,9298280542513307254996),(1389,8781487945385205825562),(1390,123709890977992),(1391,8634112159971199967296),(1392,2744635),(1393,7084382990303170535576),(1394,136903694680169),(1395,7084382990303103352984),(1396,9187577558973267247304),(1397,1121515066820534441),(1398,69519986937908557633470598),(1399,8486326530506415587462),(1400,106115020226720),(1401,17833685210871661313736710),(1402,16645005533),(1403,132506252378321),(1404,128107333427404),(1405,69955552220664109067963232467118645286),(1406,1094477526070509718),(1407,1094477526070542490),(1408,106115221528736),(1409,1013431976714641568),(1410,139104060383445),(1411,119857236893723),(1412,436884901674221593),(1413,14564253830),(1414,436899747295928368),(1415,1099011914909311159),(1416,9335110971468977643707),(1417,133605831188693),(1418,8966135555399117086874),(1419,136905573990569),(1420,1711502564481040509),(1421,21139505166),(1422,32438948675598),(1423,8302034753246612430993),(1424,563016481593032760),(1425,70375254491224),(1426,1071983718934585510),(1427,157783878352922),(1428,8634089657373206134988),(1429,252231819058135054),(1430,7707932216978113432211801995477117),(1431,175930249584696),(1432,4722929494952654798896),(1433,8855450587357031080093),(1434,1135037413930541228),(1435,13873055053439984148568),(1436,8892402629997260972201),(1437,13356005721448725102666),(1438,9187564047074940551344),(1439,576529478290374685),(1440,563012083009781840),(1441,123709622419609),(1442,1558304301117038621),(1443,1085497816552898733),(1444,891425031574052344718489354278),(1445,4722803380417380696086),(1446,4722875442959757991962),(1447,157234122432534),(1448,515043509127709532471063355532),(1449,8590319642),(1450,1094477526137757831),(1451,76171292834334579537576138),(1452,193521630584924),(1453,576491542320398358),(1454,2744448),(1455,70373710807054),(1456,8590147606),(1457,70374851321878),(1458,8590114833),(1459,1058470170803413162),(1460,17531121683048928624328710),(1461,8966176068551893532811),(1462,8892402627248079167657),(1463,1585337445699559497),(1464,869295894494970001),(1465,15034212443),(1466,121504625598552),(1467,3408000),(1468,70372703944730),(1469,3121280),(1470,70377133736044),(1471,576529478290440221),(1472,71939757254709658328088714),(1473,69519986937908556828139654),(1474,136354476007629),(1475,100616656593031),(1476,9187577559523492823249),(1477,8302034751047790174353),(1478,837765199746654355),(1479,576493191252230170),(1480,38690238350584107707596829),(1481,1135043460573118646),(1482,1049444827861950624),(1483,136901546549337),(1484,109413756493959),(1485,1121523865061089449),(1486,544999334170386520),(1487,8486331036855090659496),(1488,576527279736946744),(1489,16175161566),(1490,13208413754460270772294),(1491,824256049930616982),(1492,869295345343209638),(1493,950360688727310483),(1494,1071985919098437707),(1495,9187550532427432263849),(1496,1121529913046130869),(1497,15772475614),(1498,8966189605742343676104),(1499,1071984270166999240),(1500,1071985919098462378),(1501,1121530463808970968),(1502,338961285294703048514827667893209276227788),(1503,1139547611231781084),(1504,1071986469457453099),(1505,1414180314733232170),(1506,1711502557166149724),(1507,8966180598543021744346),(1508,1080992019110232231),(1509,623997044361407791257462669479),(1510,1121529911972389045),(1511,576493191587741715),(1512,76171477315286115515269330),(1513,1441222257623441433),(1514,1121528814004240556),(1515,68725987049560),(1516,68725987041368),(1517,43985162944529),(1518,599230082477696399194557923467),(1519,1139544312226996437),(1520,8781713157805590659276),(1521,70372704010266),(1522,76473745663678469648425178),(1523,1139544312227045589),(1524,1013431976244936864),(1525,1085498367919128681),(1526,1139544861982859464),(1527,102266259726474),(1528,98417969029258),(1529,15973753051),(1530,1121528814205984976),(1531,19193348113),(1532,1071985919098577069),(1533,101167352135815),(1534,1121530462130938039),(1535,1585320401054597185),(1536,8389140528),(1537,66524816007216),(1538,481935743770664974),(1539,168776242905094),(1540,1085473625149415596),(1541,19193315345),(1542,9298280543062525952182),(1543,157791931555866),(1544,133605831123122),(1545,40686628061198),(1546,576529478961553437),(1547,16175128798),(1548,9298244509318174679241),(1549,9335151511563212128460),(1550,9187573055923462873301),(1551,1558314197728321565),(1552,172629432950834),(1553,1040432681274515591),(1554,70374113493006),(1555,8302034753246813462673),(1556,1013431975707648145),(1557,70373106712624),(1558,32438411804686),(1559,1032515441575166157706788298778),(1560,226507985788976),(1561,1080959577745260609),(1562,1121524415823511724),(1563,43985431379985),(1564,62127373238289),(1565,8597223194669492920498),(1566,828762948696940713),(1567,999920078253408339),(1568,73450877617735296687448268),(1569,238052857880632),(1570,70377133318200),(1571,136902151184556),(1572,8590467128),(1573,8892402629445894406317),(1574,563009333559427101),(1575,1008875043591266321),(1576,72846562277375322411892912),(1577,71939166783244619765596315),(1578,101167351095319),(1579,70374851321870),(1580,8590147601),(1581,1013431972687224913),(1582,132506923573467),(1583,157234122432529),(1584,72542670448848202592682128),(1585,175934276632641),(1586,11807037737636243439681),(1587,13577366650333239771233),(1588,12416549032),(1589,175934276608065),(1590,76473745650166570851860680),(1591,9335174027361386070216),(1592,9187564047074940698824),(1593,8892402629447505019053),(1594,1292601818639646749),(1595,1094498968896159890),(1596,1932114615396401232),(1597,13355960682703672369243),(1598,1085466478122434705),(1599,9335169527061367455961),(1600,4722929499351238410332),(1601,33853944816841031007174696),(1602,224851335962634),(1603,1085498365570318473),(1604,111838699131638170830815282),(1605,1085498367919333552),(1606,8892402627796627103889),(1607,70729023428980979499384970),(1608,73450951463264431780536494),(1609,11879317569),(1610,62476312257366017395436919340032163912),(1611,1139544311555596466),(1612,130307833028746),(1613,1378133375638200343),(1614,70376328274008),(1615,111838108835827811588194388),(1616,1085496717980950733),(1617,1085473625417711761),(1618,1085473625417687185),(1619,100957481266341228285886534),(1620,1585337445162688600),(1621,194072392769592),(1622,175934746394680),(1623,70124486732194071539032209),(1624,183632065593358),(1625,1071983720075436198),(1626,76473192009122789901680778),(1627,76473487400253688167137481),(1628,4722803382616403951638),(1629,1139543212648243404),(1630,8929224051753676865738),(1631,828762947153215635),(1632,8892344075504718610592),(1633,4722929499350030319673),(1634,8929278090550621724846),(1635,14905478154052828536872),(1636,623994324130717185556325417147),(1637,106113677893648),(1638,999920078253408331),(1639,73148756843296081651073229),(1640,70730351792736861997449354),(1641,73148646162831639393763532),(1642,74962367014719950362837190),(1643,1094477526137757862),(1644,36272091640008663774887976),(1645,562985691509047338),(1646,71939646596776408078729384),(1647,1139544862318362829),(1648,599232499111764944048062873734),(1649,136901546647641),(1650,33800682148943195493143765279070006158297338699786),(1651,1121528814004502732),(1652,1071984270166999257),(1653,1121502421899804825),(1654,9298280542513911234761),(1655,9187564045425740357849),(1656,76171514204260216671240372),(1657,101716906614956),(1658,12416614577),(1659,1121523865061171353),(1660,623997044361412299258291044568),(1661,1139547610493149365),(1662,1837519780828512328),(1663,9298280542512233455817),(1664,1288060833200660494),(1665,4722929494951983808561),(1666,576524531696156754),(1667,842273746773524627),(1668,1121530462130856117),(1669,16443654365),(1670,1121523315305275561),(1671,1121523865061040297),(1672,9335174030111171870889),(1673,623997044361407791259610415304),(1674,9335137998015416770772),(1675,16979919005),(1676,14564253847),(1677,3039360),(1678,1121529912375042229),(1679,563013731270271032),(1680,11806740463772524085313),(1681,1094498968963268755),(1682,9335174031210750632136),(1683,157233853972505),(1684,508966138500882520),(1685,8191340771957957787802),(1686,999895332262076515),(1687,76473745663681218024734920),(1688,76473745663681217957617864),(1689,73450729886136926427529384),(1690,1080992019110232241),(1691,5111783787106347415652767995658412),(1692,1121515068766748853),(1693,9335174029561080512725),(1694,9187564044322335940742),(1695,8892402629445894381713),(1696,9335174027361318961352),(1697,139101174333608),(1698,16980123816),(1699,1842034374364004401),(1700,13208413748962376736809),(1701,19194404878),(1702,34456489031063754745643026),(1703,36272091640008665385730100),(1704,8892402627796627038377),(1705,1085498366040080557),(1706,1085497268072095913),(1707,869287647553724561),(1708,106113409425457),(1709,1121523315305160857),(1710,15089981623587278520360),(1711,38689795660256485415714833),(1712,101167351095335),(1713,1139547609419415733),(1714,139104395731121),(1715,9298276040563685605554),(1716,1139547610829095096),(1717,9335174031760506552529),(1718,139104932602041),(1719,508956790638223377),(1720,9335174021314206367904),(1721,252231819058159630),(1722,4612167953617241980942),(1723,1139547610493460696),(1724,9187523502581115920545),(1725,1121523865061171369),(1726,626472924403017503620265058513),(1727,1085498367650693293),(1728,9298280542512569057464),(1729,1135041812513890484),(1730,76171514204269013099806900),(1731,136904768422069),(1732,1824016677990449158),(1733,71939720181063231424741514),(1734,1630397080600928354),(1735,37783396502006285545832488),(1736,106394659613543558211297449),(1737,9298276039463032750258),(1738,116009685147786),(1739,32038674276311596202786826),(1740,4612122915974116933661),(1741,1945625414278545488),(1742,1058448728716075162),(1743,37782510941179012280868881),(1744,8966189605742276329642),(1745,94911229449312032159916058),(1746,1558304301117038618),(1747,1932114615396433937),(1748,37783396483989687744757812),(1749,34456378341592113233592347),(1750,224854087524358),(1751,1441220608355999797),(1752,14020966716625669070901),(1753,1747432393037717551),(1754,123709890822301),(1755,13429788193594314203180),(1756,1819489987075645487),(1757,102816485294234),(1758,133605831155925),(1759,1085463728873414798),(1760,1094503917571219660),(1761,8892402596458196713614),(1762,119861331779730),(1763,34457448261756137867935784),(1764,75264524642109965081100456),(1765,1630361895557619754),(1766,8781708649257623699594),(1767,11437526291494759424041),(1768,106114416181405),(1769,12953387165),(1770,1049465169229701263),(1771,1121529913046163637),(1772,1040428282691272873),(1773,106115422847144),(1774,12953542824),(1775,1085498367919390893),(1776,11142342353119804006414),(1777,157236269916174),(1778,9335052420824927109274),(1779,1360178899908419598),(1780,213858971246598),(1781,1950150451093954574),(1782,74962293209700666021634215),(1783,1008921229120831632),(1784,8191340776356541169818),(1785,98416425255046),(1786,8966135548799832473746),(1787,70428415436174596618125454),(1788,1040432681274695830),(1789,71939609680754869359984774),(1790,6862837375892594237487),(1791,136905574121561),(1792,702631919003377681),(1793,111225898334040836727963696),(1794,576487143736950822),(1795,11437499272096421175334),(1796,7342781988398347997290846757937250),(1797,38688024556629534890655782),(1798,1360113478899384337),(1799,1504264404458881038),(1800,55012618834602977764950150),(1801,1071983720074961031),(1802,13577853047339735679024),(1803,96722330359104077384130607),(1804,130873009199293903900368938),(1805,133055739748498),(1806,9187564047074940698790),(1808,9335174031210079281335),(1809,9187564047075276095689),(1810,9335174031210683580598),(1811,139100771745960),(1812,1071985919098724522),(1813,824256600088977543),(1814,13577380161131920097297),(1815,8590319638),(1816,41875144452953995976894411322789363852),(1817,4722830383871055749134),(1818,1008885488952279121),(1819,1085464278964977830),(1820,102816283992218),(1821,1071983720075149446),(1822,8966189605742276296870),(1823,1071958427885191337),(1824,8634076146023963771018),(1825,139104597278893),(1826,9335169526511208620205),(1827,1139539913509036205),(1828,227062774890510),(1829,15772401839),(1830,1135026963334570077),(1831,1099011915781652655),(1832,1013431976446263389),(1833,123159598211216),(1834,8892402627797768110256),(1835,227054520451086),(1836,1139543212648366256),(1837,4206317070397085155368),(1838,1504261105521393734),(1839,1504261105521393678),(1840,8670987648018593210506),(1841,1058473471284658342),(1842,1116971880478941265),(1843,8929278042715825545322),(1844,9298248963432396005392),(1845,8929205985121787617370),(1846,16175194339),(1847,1071958427885207722),(1848,8781519476630582845610),(1849,1135028616763613340),(1850,76170628670473784838586524),(1851,1121502421899878560),(1852,623989789920938289459811844252),(1853,1139547611365474472),(1854,1013431972687224921),(1855,1013432525933666450),(1856,6494042137350181625991),(1857,788223404620783751),(1858,123709286916241),(1859,1071953480082710663),(1860,67404403669590202182320266),(1861,1085496717980590253),(1862,596758131813782183021630521491),(1863,1080992019110371495),(1864,9187577558973266985127),(1865,1711436585663078508),(1867,111225898316026438285582384),(1868,134705611301043),(1869,914332989407846546),(1870,74962293209714411527602344),(1871,42041886290874138585179917576503042192),(1872,8892344075504718643412),(1873,72846340934462485942665392),(1874,1121530463204679852),(1875,1085484072456257681),(1876,8191345281055680061597),(1877,13355929156955920621615),(1878,9187550532427431927977),(1879,981901281160921287),(1880,56221839824645732097507474),(1881,596759038692839543301761269936),(1882,15200693639618360639505),(1883,1121523865061171383),(1884,123155503849561),(1885,869295345208991904),(1886,869295345141883040),(1887,134704335896755),(1888,131955691233424),(1889,136354475475033),(1890,1135035757280059467),(1891,1103483076057931942),(1892,9039854957905986379926),(1893,8929061902373466046630),(1894,1013431976714764369),(1895,941344690761965702),(1896,8892344075503443116185),(1897,1071984816164249742),(1898,76171514199768713148104873),(1899,1121498024323219628),(1900,1044958271201542233),(1901,1040430481714544807),(1902,8634098642579275219111),(1903,15503966383),(1904,76170591776981236353024093),(1905,869293696008683665),(1906,106114953126033),(1907,16106659888),(1908,19193520150),(1909,19193520154),(1910,25390246441291429422686214),(1911,9335174030111305703577),(1912,106114214731921),(1913,175930249584688),(1914,1711436585461702748),(1915,175928370536504),(1916,68727597858924),(1917,13208386729564038815782),(1918,71939831077705953421156518),(1919,869296445190406312),(1920,106115288719532),(1921,9187577550725185020087),(1922,6789226075723660411014),(1923,41875712501565594377366083961204605096),(1924,224308023345251),(1925,119860794843274),(1926,101167352160406),(1927,1135030261869543504),(1928,599232499111751435999570624679),(1929,101167351849095),(1930,75264635363083714307678375),(1931,1094498966211616915),(1933,75264635363083714307678358),(1934,8781442908837834277003),(1935,1504313883556061198),(1936,9298276032309361516649),(1937,589330793994185904398825521323),(1938,71939794188743396533059756),(1939,8929296117045168758982),(1940,73146875104243433854083241),(1941,1121530463808970936),(1942,9187523484988258820246),(1943,75264598469595566888624303),(1944,76171182144862937689718954),(1945,9150675058121249792105),(1946,940873120095347693167806316584),(1947,138554706436213),(1948,130856984912033),(1949,3948013103322144882702),(1950,1049431082355728518),(1951,1013430877135913114),(1952,6789226075725204103318),(1953,1139543212648317098),(1954,5111781311830583937523975525310631),(1955,5111781311830583955540573393682601),(1956,111225898316026437949587473),(1957,309519165997517736970058792977),(1958,73450729886136926427553966),(1959,842273747646120104),(1960,1135041812513841332),(1961,9298249016208954138736),(1962,9150566931049000927325),(1963,869297544702058663),(1964,128656887865482),(1965,5111783788315420822729688700616904),(1966,224852074258438),(1967,1841985993033531402),(1968,842273747646087325),(1969,6899906535768945041562),(1970,6899911046515666509959),(1971,34155253799430815851380785),(1972,136903225057464),(1973,9187491977930661314694),(1974,9298262511619103187123),(1975,8781492450084345192587),(1976,8781474434036232470663),(1977,1071952930192801931),(1978,6899911046516069187731),(1979,1058470170803429546),(1980,8670987630975357599883),(1981,1040432681274720431),(1982,8523238036351483216022),(1983,15200680128819680116784),(1984,8781690634856765399174),(1985,73448811159008440918695962),(1986,623997044361371742119478616244),(1987,5111783787408689352836095596200105),(1988,8671010152272834715817),(1989,8781708649252657422470),(1990,9298280542513306992820),(1991,76171514204268461733347497),(1992,68010268680575252851663001),(1993,1013416030842986649),(1995,136901614297260),(1996,824254950418882710),(1997,70374851567633),(1998,106114617417881),(1999,12416549031),(2000,869296445190471852),(2001,8892199934474763706503),(2002,828762948898177171),(2003,554652754939808653133839728775),(2004,1288149350664855566),(2005,136901546647657),(2006,139104932995265),(2007,70730203930465924903460878),(2009,66526963794000),(2010,66526963761232),(2011,589330187723269991831885373575),(2012,837755298705260571),(2013,12215058455),(2014,3800277003555106373646),(2015,1360145915297792047),(2016,8486331036854822174771),(2017,1085495069049110694),(2018,508960090381213718),(2019,28455182449),(2020,183623408468015),(2022,1071952930192834726),(2023,1441222257086570543),(2024,166029477404710),(2025,1441222253865263129),(2027,94911671576630320557309996),(2028,1135039063398908045),(2029,1121523315305357481),(2030,26391433494550),(2031,97309933486102),(2032,1121530462734844057),(2033,1823983688816386054),(2034,9187487456187548409885),(2035,70372704010269),(2036,941344690694856838),(2037,109412398870107956040917039),(2038,837769598330101899),(2039,576527277119430704),(2040,1099011913835569335),(2041,1076485117055426698),(2042,563012083009323025),(2043,157233317101585),(2044,1288079525166833681),(2045,136352328237169),(2046,576527280542384184),(2047,1824026575072108616),(2048,1441218407722131481),(2049,828762946549178506),(2050,15053052124236838740040),(2051,1002770121912006722228337778768),(2052,8781708649257690808459),(2053,2596448044913023352064512832667688),(2054,8486484175187554525358),(2055,98967926202513),(2056,38690238422652149253546032),(2057,517282369436115811648461669965941134917697),(2058,1837537373954220104),(2060,1094475326778867880),(2061,37783396502000237560561704),(2062,11807033205447032045633),(2063,8929174477518729814162),(2064,1058466322579603590),(2065,824257699600760999),(2066,1504313885569458273),(2067,1071983720075149463),(2068,1094495120135913672),(2069,1117015863091535952),(2070,126451958292585),(2071,9187573055923462873297),(2072,61147084264056981711824878464278265896),(2073,8781708621766947094667),(2074,1071983720075149455),(2075,1094498966614499475),(2076,1914089222441812010),(2077,106113677860892),(2079,85770296369245),(2080,114855074148844080863207521),(2081,38690238458675446566715432),(2082,4722929499350030319681),(2083,62870636581023926715531400),(2084,1116998272919011393),(2085,11879292993),(2087,131949986062424),(2088,75264598447103407073648812),(2089,106114953052317),(2090,10134487054),(2091,10469466139),(2093,563012083009732650),(2094,1085466478122492072),(2095,132503232192687),(2096,869296444989079705),(2099,1071953480082833423),(2101,16175055023),(2102,100065759723534),(2103,106114751783069),(2104,1139541013624684712),(2105,7464236253309738532350455458463788),(2106,8781442908836021624858),(2107,9335174030111305793689),(2108,1121529912375124149),(2109,119855156797469),(2111,1751930493160538122)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568800,get4 s2568800 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568800 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x228c5008d5904d5 0x1c2439c8ab5028e 0x20140fb8c889ab3 0x71c6728dad0e5a) (w 0x269c4468d590392 0x283455a8153013a 0x1c2439c879b1302 0x85410d885f106e)) (q (w 0x1c4c16a89a9043a 0x23cc5c98c0d11f6 0x23fc02788b71186 0x1d7a0fbc3b5119a) (w 0x269e567809d0e1e 0x23f25c9c10920fd 0x7dc47f88b7134e 0x269e466804f076a))) (q (q (w 0x9b414181c912b9 0x2ddc388809d04d2 0xe0c3d389d713d6 0x9b2606cacf1186) (w 0x14fc56a4c8993d6 0x200c2cc85aa99cb 0x33dc39685c71ab3 0x42c18e88f509e6)) (q (w 0x20240c98b2d1f76 0x256c42f8a0d109e 0x23dc34188c31302 0x204c2cc8b48965b) (w 0xa344ae8731100a 0x1b34341826b0506 0x71c0e08af292bb 0x64a70fc2150436)))) (q (q (q (w 0x203439589751726 0x2036135895d051a 0x18dc4aecaf10379 0x1224646867d0bce) (w 0xa0c4068873034e 0x23e43258e1f04d6 0xb3c1698b2d0e22 0x86c1098acf1186)) (q (w 0x203610e88f7042a 0x6f457b82bb1895 0x33dc35d86b90bce 0x3eec27983731fc2) (w 0x23e4506864b0326 0x2f8c1c087110f52 0x35645194c4b959e 0x13cc67b872d0b8e))) (q (q (w 0x28340c98fbb0216 0x1dfc3c187111012 0xb4c70f880d165a 0x2b3c34188c31896) (w 0x87447b821b0426 0xed40fb89a7181a 0x13c45b88cd11fe 0x203602788b7013a)) (q (w 0x2f8a4d3c53f1685 0x2b3c58e4b2d959e 0x230c04e88fb05aa 0x7dc40688b7181b) (w 0x7de1da804f119a 0x35221dac21d1351 0xb4c579872f1e12 0x16342aa8ad4901b))))) (q (q (q (q (w 0x1c8403a45558b16 0x1d646188df11e6 0x287c47b82cd0769 0x16ac2c889a99c4a) (w 0x72435b86e70b8e 0x312e461885f1012 0x23326a4ce5911f1 0x1d602788b700ea)) (q (w 0xa0c14983fd11f1 0x8742fe82670c3e 0x26a42c8859b11ee 0x2ddc38488171402) (w 0x35666748bba9353 0x1a3a4d4c9a911e9 0x389235ac68b0d6a 0x2445794e958b36))) (q (q (w 0x1a6c2d285bc8123 0x415a2d2c6510b36 0x3e561c18f198756 0xa0c2e385c91a91) (w 0x4400c826b0b5a 0x9ac1418e589a93 0x171c2e4801511f2 0x20142cc85ab0b5e)) (q (w 0x20346a483230da6 0x23dc7ca821b042a 0x8747ca45af8392 0xcf46a48a7c8da7) (w 0xc7c192821b042a 0x20160e4837f1b9e 0x23dc40282d50b5d 0x28043cd88090da6)))) (q (q (q (w 0x1c2442f8bcf13ae 0x40822d7c1c916ee 0x32cc47881df0946 0x104c1ef81bd0a0e) (w 0x28846d08e290c76 0x124c7ca821306fa 0xb3464b869f1822 0x166c32889810fd2)) (q (w 0x2ddc4eb86d311ee 0x77e38c85af11ea 0x1c640ef8f1917c5 0x1b4e70f8f9483bf) (w 0x187c2e3866311f1 0x166c51085bd153a 0x1654353868a900b 0x2ad22cac803036a))) (q (q (w 0x275c0ef88fb1e32 0x22dc46188cd16ee 0x1c6403a81f7009e 0x2bca0efc8f311fa) (w 0x35b462548038022 0x1c2c38285169897 0x1c9478f861b0c3a 0x5040c488f70426)) (q (w 0x2ad41da837f064a 0x312c47d859f05aa 0x1c243eb89d70f36 0x168c0e4898116ee) (w 0x3eb447c871d1186 0x35142f18ea49897 0x3e5635b8f198752 0xf6c1ee8b1318d9)))))) (q (q (q (q (q (w 0x312c7ca88f498db 0x22dc0fb88f300ea 0x3e560ef88cd009e 0x1a3c17f84b31551) (w 0x3c7c30e85910d16 0x9ac147872509fa 0x381c5e783250312 0x20d44c087d717c6)) (q (w 0x23dc384879b1402 0xdfc10a8213076a 0xb5438e8b7713ae 0x1a2c3508f189553) (w 0x187c70a4bcf8b22 0x98c5e786170b7a 0x19441098aa9037e 0x20d441388f706fe))) (q (q (w 0x2ddc4ad83b513ae 0x23d47ca88fb05aa 0x22dc46188cd1896 0x3eb447c871d009e) (w 0x23cc03a81f703be 0x77e04b8fe280eb 0x19f2554c0ef05e5 0x12245e7c6330c96)) (q (w 0xa4c14888f910e6 0x35241914c4b8506 0x254c0b68807101a 0x25b43d7821b042a) (w 0x1c6c47b8c4b0786 0x1dec54948078392 0x8744b68db903be 0x1c6c16782d3100e)))) (q (q (q (w 0x312c0b542d38392 0xb4a3bdce0b0f26 0x72438d877b05aa 0x15c145880285a7) (w 0x17fc133826d0646 0x1c2440b8a010f36 0x1754401405796ee 0x2a7436b832311f2)) (q (w 0x854350816d1296 0x1ebc3d982130436 0xf0c4f6896d0d36 0x1c6c62586510b36) (w 0x200e16a88fb059a 0x122433e861f00ad 0xa1447c88730c9a 0x25b414182930522))) (q (q (w 0x1c6c40188f7043a 0x237c50282d311ea 0x22dc0fb807511fa 0x15e46688c3009e) (w 0x1c6c625894d0b49 0x1ce40a783829007 0x3aac68b881b1146 0x19f433f861f0bbe)) (q (w 0x1dac32684890b2e 0x36cc47c887315e6 0xa0c1498291050a 0x387c40188f71856) (w 0x15c0df81c70382 0xb3416a82cf11f6 0x281416988f50e36 0x7dc03a88fd11be))))) (q (q (q (q (w 0x2334461804f116e 0x165440288fa80af 0x84c10d82150e5a 0xc841c0837f01aa) (w 0x5b43d08a7114c6 0x19441e187af0f6a 0xb4c47a88f71896 0x1dec0e081c7037e)) (q (w 0x1c6c02b83b50e36 0x1d447e88df140a 0x230c02788b703ee 0x346c3454057919a) (w 0xb3e5c9872a829f 0xe0a169c489184d 0x165e3be89d7159e 0x1e6c1c181890645))) (q (q (w 0x6265bb870913ae 0x18cc5e78be715ed 0xa3c04d80908ed7 0xa0c3b588f90512) (w 0x23ec2cb826d04ce 0x25ac2d2409185aa 0x23ec0df81c911ea 0x1dee0d28fba8b4b)) (q (w 0x166c51087010d35 0x230c47d85af11ea 0x1dae6b2876a8b5f 0x169404882130b5d) (w 0x230c16a82cd11ee 0x165c0c4826c8123 0x275c3694189843a 0x230c048818916ee)))) (q (q (q (w 0x62604e826c8123 0x31422cbc21d0b2e 0x2741bb45a5898a 0x165c18e85af959e) (w 0x23e43b588f7043a 0xb5447d80910e2e 0x28040c440919186 0x24604888fc863b)) (q (w 0x26c2cbc9830325 0x86c10a837d15e6 0x16be18c83450b5e 0x1c5c47c89cd1a89) (w 0x69419b85af0da7 0x23340488347111a 0x7dc02788b71186 0x24602b88fd00ea))) (q (q (w 0x170c011804307d5 0xb041b785df0422 0x23e47dd864d1a8a 0x23d41908b770e2e) (w 0x275c0df81c90e66 0x230c1bf87930f4a 0x23e438b8b2c8047 0x8c10e88f70ed6)) (q (w 0x16be1da88f68047 0x22340d286d31659 0x230c0118337068e 0x7dc02788b7119a) (w 0x24402b88fd00ea 0x1cb40e485948047 0x86c10a8dcf063e 0x1e6c0858109043a))))))) (q (q (q (q (q (q (w 0x1c245ad8b8f106a 0x3e4c6a2459596ee 0x85417c82ce8da7 0xaec13481bd0436) (w 0x27436982830582 0x27ac39983211f76 0x2a8c3d387a50382 0x165438b88f9156a)) (q (w 0x23f446188fb159e 0x1dae2c88a9e8b2b 0x22da369cd650da5 0x85416745958b2a) (w 0x2745c785970436 0x1c5c36988f88437 0xd1419e8acf0436 0x165447e8347111a))) (q (q (w 0x233402b80910046 0x7dc02788b71186 0x110c56a402380ea 0x345c5df81b1162e) (w 0x228c47885570aca 0x15e35b814702b6 0x1b942e3880b1351 0x3f4a048c6b709e6)) (q (w 0x2444468fbb13e2 0x387c5bc40919186 0x164402b88c30122 0x2a9a048c2cd143e) (w 0x3f841b686e520ee 0xc8a167c6b709e6 0xddc5068e1f0f32 0x2741678fbb031a)))) (q (q (q (w 0x230c048871f11f2 0x154446409180ae 0x15646f88c30682 0xa4c44682cf11f1) (w 0x3eea1a2c3c31fa6 0x1c7c19088f9059e 0x1e8439987af068a 0x15404883810f4a)) (q (w 0x15646f88c300ae 0x23c42ab81991369 0x5040a3815b1146 0x3f0c3b58bba80af) (w 0x72441b88f51466 0x2ad455187a5037e 0x23e416a84f300ae 0x6742ab89b48123))) (q (q (w 0x56c43988a311e2 0x27ec0458141028e 0x230c16a8fbb1656 0x230c624871f0122) (w 0x23ec16a821a8123 0x6d210dc0571186 0x42413381df042a 0x28340c6818f0636)) (q (w 0x2ad43d387a913d6 0x223402b821b077e 0x24419f83390682 0x230c466805511f6) (w 0x1d40fb804f116e 0x3f8202ac8df0046 0x128c179405786e6 0x167450f87df0d32))))) (q (q (q (q (w 0x18e41d28d450bc6 0x2b5427784e917da 0x1adc6b6876d025a 0x154011807503ee) (w 0x398c2d085c08047 0x1540118c0c8123 0x1d402788b7119a 0x64404c8dac8047)) (q (w 0x105c4ea404f831a 0x23dc14c907280ab 0x23d4327865311f2 0x330c4138edf0e1a) (w 0x23cc390895b1802 0x38ea0fbc8fd0696 0x1e3c16e42158b36 0x368c66d901502a6))) (q (q (w 0x1ce4141824516de 0x300482187f112ea 0x1c84822895b0e12 0x233418a81f70e16) (w 0x1a0c47e834b069e 0x410a0fbc8f30046 0x1c84600821b850a 0x23fc47981f7116e)) (q (w 0x7de47e8509069e 0x405426d83f912c1 0x213c37a824b0e62 0x211c4ad8c011082) (w 0x23ec47e88f30e42 0xd3c1a581f71e6e 0x7de47f88fd0a12 0x15c435085c71bfd)))) (q (q (q (w 0x298c4e286f514f2 0x1ec43da87b71416 0x31e442a42cf88d6 0x172c375901309a6) (w 0x3bcc19b88290b8e 0x11ac31082cf078a 0x194c47a88f911ee 0x1c843868edf0c9e)) (q (w 0x1a0c0fb86cd11fe 0x409430c42d591e6 0x283c74442dd84fa 0x267c16e822d1f2e) (w 0x4146d643458e16 0xdde26e9015009e 0xf7c0de849d1799 0x18dc31a85e70bca))) (q (q (w 0x18621dfc67d0cfe 0xf7c0de841f045a 0x1bac35c85e70cde 0xfe67b48d1d0dd2) (w 0x36c412589930ee9 0x329a20fcef30df2 0x20741f185958f96 0x1706125862d1042)) (q (w 0x1ac41f185951071 0x170437a82ff1a9e 0x54c20f85310a5a 0x1ce440a87d11416) (w 0x15c43fe87f10fe6 0xefc23083f909a6 0x1a0c36683150bea 0x13f4385802304c2)))))) (q (q (q (q (q (w 0xcdc32c86b303f2 0x219477982830a12 0x23cc47f872105aa 0x2d1a1fcc1f7119a) (w 0x107e3748a0f0d72 0xf7c34d86432031 0x179420f8dbd0dba 0x8c33e867f1dfa)) (q (w 0x36b417d8b1c883f 0x11741f190150e62 0x14622cac08d0112 0x6440a081011d92) (w 0x16543ec8975102a 0x10fc2408873011a 0x6f435c824307be 0x14742698d1d0dd2))) (q (q (w 0x11840fc856f0ae2 0x168c2ce841f1ed2 0xfe476a86590d66 0x1c844328ef30506) (w 0x1c2c46688f311fe 0x142419b802305aa 0x22415245c183ee 0x6d43b1872d0f0e)) (q (w 0x22637c8db10c4e 0xa9635c8dbd0dd1 0x1654439848107be 0x2245d881bd0486) (w 0x1f44505815702a6 0x1ff43f887f3102a 0x107c2308f690b82 0xfe447b8ed50b3a)))) (q (q (q (w 0x98432c86b30b46 0xa0c19b870b0046 0xb544328ef303f2 0x23cc47f872103ee) (w 0x139a044c509119a 0xddc1fcc7690fc2 0x2f244ba881507de 0xd1474487d903c6)) (q (w 0x171c414861f133e 0x14c429684d30dd6 0x1a0c366856f0ae2 0x142419b870b0046) (w 0xb544328ef30506 0x233447f872103ee 0x23cc04488f908d6 0x3a241169022868b))) (q (q (w 0xb76385899f05ba 0x187c53c8fab0de9 0x1f445318a0b05ba 0xd143f887f70fe6) (w 0xb544328ef30506 0x23e447988ff0e42 0xcdc0fb80891e5e 0x26fa16ec0230a12)) (q (w 0x1bac37384d30d42 0x23dc31088290b8e 0x22447c846b05ba 0x142419b88651de6) (w 0x23fc39082d50ace 0x23cc34181f70d9a 0x70c14582668113 0xbec0ab81531326))))) (q (q (q (q (w 0x254c3d0837f0706 0x96c30c42d5843a 0xa4c80842dd849e 0x37c17e43458e42) (w 0xe0428186f70966 0x1d644eb8a251416 0xbf6291815b131a 0x19f433f864319cd)) (q (w 0x139e2408ea6883f 0x6f41528509883e 0x1acc2d1859d1762 0x6444c5826c854b) (w 0x1ebc166875712a6 0x165639083c5135e 0x17063738b190d01 0x13e47898037208d))) (q (q (w 0x3afc21086e90016 0x151c177843d0a2e 0x179c2f28b9f07be 0x228c27380230b82) (w 0x23340a08147162a 0xcdc16a884f185a 0x193473688f50b2a 0xa0c14288730e1a)) (q (w 0x23dc10e8a811506 0x27417e88f11746 0x1b343418089116e 0x23cc39088ff03ee) (w 0xb564668023062a 0x3c7c5ac851d0361 0x1d5c3e889c5031e 0xa4c1e387af0f6e)))) (q (q (q (w 0x22dc04e82d511f2 0x233447987210112 0x84c72486188363 0xf142ca86370f5e) (w 0x23fc39083371f2e 0x23cc01181f7119a 0x379c19942d5813a 0x26ec3d7810112a6)) (q (w 0x414396462d878e 0x6440da815702a6 0x1ee44ba8349031e 0x13b42b8888d0ffa) (w 0xf7c35c86e909a6 0xa2c14288730902 0xb547b4862d0522 0xbf447883bf08c2))) (q (q (w 0x1a0c04488b7013a 0x1c8447f81f70d9a 0x2334011831511e6 0x54e04281b10e16) (w 0x165443983370549 0x23dc76a821d1506 0x22dc04e865902a6 0x1c8447f81f70112)) (q (w 0x1c2c466802311e6 0x1862042c0850362 0x23dc3e8861f1e3e 0x25f43d782cf0426) (w 0xa4c23583c71502 0x6c4385808511f2 0x1c8404488b7013a 0x7dc46688ff11e6)))))))) (q (q (q (q (q (q (q (w 0x22610e837e810b 0x31f20a9c2e5173d 0x23c43981b18586 0x3532152c2831502) (w 0xb3e1c1837f01b6 0x324a16ac755116d 0xefe47982fd8e42 0x1656479872110c9)) (q (w 0x1ac63908bc510b5 0x10741f1846708b1 0x3f5a22cc7cf0f8e 0xcc41aa82cd0366) (w 0x13c6d68101020a 0x14b422c87790f3e 0x55c0ad86b10a62 0x213c4ba87390fae))) (q (q (w 0x256c384898120ea 0x3bcc19b81f90d66 0x17d41df8595078a 0x23fc4798721062a) (w 0x22dc0fb86cd119a 0x2042027c6590046 0x16ac5a483f51ffe 0x400a0d9c59312ce)) (q (w 0x9fc76580671f4a 0x202435881b3037e 0x1acc4ad885f109e 0xf14779833703f2) (w 0x13c47b83bf0b2a 0x1b3447f88f30e42 0x22dc04288fb03ee 0x1dda027c6590046)))) (q (q (q (w 0xefe47983558e42 0x1de46a382d11fad 0x56c298852d08b2 0x340c4e5873902ae) (w 0x1c847e3870920ea 0x17d445b88fb11e6 0x2a2cac2990506 0x3b2c0338fa51d0e)) (q (w 0x165447a81e31bf2 0x23fc1df80f50506 0x8c45b8085119a 0x37ca2cac04f11f2) (w 0x37e419780671d0e 0x1aac3b346d383c6 0x41d4427837d0dea 0x23d42c9895b20b6))) (q (q (w 0x23cc39081cd0da6 0x8c45b88fb119a 0x165447b8621010a 0x3d414f828311fe) (w 0x416a027c04f11f2 0x1aac54b41cd8b26 0x1164166873106fe 0x63c08081570662)) (q (w 0x17d4011809d0322 0x14b4466895b109e 0x1f5c35885230a62 0x7e44ba8739050a) (w 0x1c246008981109e 0x168c2cf895b1892 0x1c8451783bf0d66 0x23ec0fb88ff11e6))))) (q (q (q (q (w 0x55e46f804f010a 0x2d640c783770ae1 0xd9c446809d08d6 0x27143ab81f70046) (w 0xa4c1e387af0f6e 0x13c39088cd11fe 0x274316437791e6 0x8c479837d8e42)) (q (w 0x13c0ab829306ee 0x3f041da415791be 0xa0c76a86b30b46 0x1c8447c83bf1802) (w 0x8c0fb88ff11e6 0x13c46688f704c2 0x23cc0ab88f7068a 0x13e46f804f11fe))) (q (q (w 0x55e4ad884f0d61 0x1aac37a43458e42 0x209c427829920e6 0x18844ad83451802) (w 0x194c47c88f511ee 0x23cc390864f0caa 0x16c0e1437791f6 0x20241c186010366)) (q (w 0x1ce41458285102e 0x2ddc42f82d905a2 0x8741da87091802 0x23d447b8593068a) (w 0x1c8447c864d0c96 0x22dc47d86cd11e6 0xddc45b875506ee 0x7dc47f88cd009e)))) (q (q (q (w 0x2f2a027c8df010a 0xe02042ce91060e 0x267c74441b398aa 0x369c3db41f79bda) (w 0xd164798721078e 0xaac1168ded1c6d 0xd428e834486ef 0xac415b81bd10e6)) (q (w 0x18cc0fb83770506 0x16720fbc0231746 0xade1728c971ef6 0x7541a2c0671d11) (w 0x417c3698e45037a 0x37a215bc70d056e 0x1cac0c8818f0032 0x16ac13e85d10106))) (q (q (w 0x6fc109821912ce 0x296c30f8efd0bfa 0x1c244ba81b905f2 0x217c4048b77102e) (w 0x408c76543778b26 0x1b4c47a8e4506ee 0x23dc15b88fb1926 0x1c8446683bf03ee)) (q (w 0x23e447e802311e6 0x390a0fbc04f11be 0x1edc4e2856f0a3a 0x19f436f8461078a) (w 0x3e5c82f883b0cf2 0x8c390833706b6 0x14742698b0c856f 0x417c36180350dd2)))))) (q (q (q (q (q (w 0x32846a043778506 0x14943b688f10b3e 0x4045a58cb909a6 0x228c74681470662) (w 0x3a240f08d170016 0x267c64584610bce 0xddc3698bcf1cb2 0x1c844668ba30c66)) (q (w 0x3bf21bbc2b70046 0x202438385ab037e 0x164c591885f0a3a 0x171c37488fb09a6) (w 0x167467d86c31762 0x23dc01186d311ea 0x298469884a6877f 0x1db434c8dbd05de))) (q (q (w 0x2faa2cac6b70d36 0x20240de85ab0c82 0x164c42f81bf03aa 0xefc2ca88fb1d96) (w 0x8c36988f50b3a 0x1c841bb82fd11ee 0x23cc0fb88f9056e 0x6f20fbc04f11be)) (q (w 0x327215bc35906c6 0x43c00543779d86 0x17460338d8a877f 0x1ac6479835511bd) (w 0xd2c6a389771939 0x209c3f885f50976 0x23d447e872112b6 0x256c0e846b38182)))) (q (q (q (w 0x1b4c14188f30e42 0x8c45b88f30d66 0x402a359c6ef11fa 0xd2c1a785c90532) (w 0x12ec06088f30e42 0x1d8e47e88f311ea 0x8c3908c930da5 0x1ac435988f70ec6)) (q (w 0x7dc02788f311be 0x267c21346b1916e 0x2efc12b850b0882 0x142e31d822d0c32) (w 0x142c2cf81e31f99 0x3e5c31d822d0c2e 0x34d2359c0230e1a 0x1d8e3b6812d0816))) (q (q (w 0x754748822d1cf5 0x185a3b3c27f04fa 0x3a4413986c320e2 0x1c3454c8e8903aa) (w 0x3a441a242738ece 0x9cc2cf86b70ecf 0x8c386865905fa 0x142c82842738d66)) (q (w 0x3b2a17ec70d1e5e 0x78c7bd82fd0606 0x196447986b304e6 0x102c37442738046) (w 0xbf667d86c30bde 0x6fc2af8b970b55 0xbf48078ecb10e6 0x217c3f888091b22))))) (q (q (q (q (w 0x1d8c47d859312b6 0x23d4011865911e6 0x1adc3b3870c8a17 0x2c8c2388cfc8d67) (w 0xb44269873112c2 0x90c3458d050dd6 0x1a842e385cb0b9a 0x75474885ab037a)) (q (w 0x8c32c8ecb037e 0x20245bb883511f6 0x172e46688f510be 0x164c2e581b905f9) (w 0x23d428586b311f6 0x142e32c88f30046 0x134c2e38d5f10e5 0x3cbc3b6812d201e))) (q (q (w 0xfaa2e6c2830cb2 0x168481346b3805a 0x78c6fc86d30b9a 0x9cc47b83550a16) (w 0x8c45b81f70d62 0x13c46f88f30e42 0x9ce12b81bc83ef 0x2a921aac30919e9)) (q (w 0x1b5c2b786a10a3a 0x1ecc3db894b138a 0x396423085c7078a 0x23f43908355179e) (w 0x21944bf4355866e 0xcdc1aa88f90a17 0x8a1aac8f30e42 0x2a722e6c1b902a6)))) (q (q (q (w 0x6ec2e6859f1e46 0x18cc46f835504c2 0x10ca2e6c1f7009e 0xf7c24088730522) (w 0xec42ac8aa50d7a 0x2f3c52d8c8b036e 0x13c31988df145e 0x2fba219c5cd03ee)) (q (w 0x2a742e6c61500de 0x7dc13084330b3e 0x325a219c04f0c66 0x2f0428246b185ca) (w 0x1ebc3d087e50706 0x15644788b07078e 0x2d22acc51d1412 0xa0c1638559090e))) (q (q (w 0x3eca2acc63311be 0x14742ac8bcf08c2 0x23340dc81bb006a 0x98446f88f30e42) (w 0x1fba2acc04f03ee 0x18cc6488a210872 0x8c1aa8f288ecf 0x1da613982610ece)) (q (w 0x94454e85b31d95 0x1da472c8439037a 0x8c21985590ece 0x7dc1aa88fd04c2) (w 0x3d21aac8df009e 0xd54219c8f90526 0x28821aac1f711be 0x1ebc7e7455984a2))))))) (q (q (q (q (q (q (w 0xb3c1e2476792b6 0x7cc0608285059f 0x8740118315037a 0x1c2439c895b0f5e) (w 0x1da634188cd0e42 0x263c3b5c08f10e5 0x190452d8283057a 0x23343848a01036e)) (q (w 0x8c35887688eeb 0x12b41f187be8ed3 0x12041ef881f0b52 0x322c43986310b8e) (w 0xa4414286790cfa 0x187c21889430506 0x23ec2c98eab0c02 0x1bbc32c87750ed2))) (q (q (w 0x2ddc40b88f5043a 0x1c84466885f1012 0x3f3c47c476991e6 0x16744ad87af0ed2) (w 0x1da647b88f30e42 0x3aac30084310c61 0xe0c0a589928eeb 0x20643ba414b86fe)) (q (w 0x228c411814b0f4e 0x1ac41d687310b22 0x1bbc011831505f2 0x52e34188cd043a) (w 0x206c10887b918c5 0xfac2c88eab0072 0x16f42e1861f164a 0x177c0ee86790cfe)))) (q (q (q (w 0x1774243867e8073 0xe40a581bc8bbb 0x52e32c8023119a 0x23c4583851d00a9) (w 0xf7c35e8bdf0e0e 0x190433e8481075e 0x1774466821d0296 0x52e82b88cc80ab)) (q (w 0x2db44668d170706 0x1542d087090e72 0xa44145828510e6 0x1c8401180f50506) (w 0x233447b821d11e6 0xa4c06040558ed2 0xd5402a88f901eb 0x7dc02788f311be))) (q (q (w 0x15bc19b8caa80ab 0x1b0445185250dd2 0x35041ef8d1711e2 0x118424085e71976) (w 0x2f3c72c8c8b10e6 0x18cc06082830522 0xcdc4d640c18e42 0x233450f8595059a)) (q (w 0x208c31843558046 0x180439883af8862 0xed440b82d11d56 0xd5447d859316ee) (w 0x233410e86590dde 0x250c142828b0506 0x23d406088f70b3a 0x25c430c40c18e42))))) (q (q (q (q (w 0xa947cb82130dd6 0x39646b586c104ae 0x33ec39086331366 0xa9601180c10bb6) (w 0x21cc32080390379 0x250c141829107fa 0x8c2ed8cfb119a 0x1c8406082a511ee)) (q (w 0x237c02a843311e6 0x25ca01cc04f03ee 0x205c30040558b92 0x164c0fbcb770183) (w 0xd563b388f8854b 0x1c84329864b116e 0xd2c8038cc68867 0x11ac2e48943069e))) (q (q (w 0x195447c88f50976 0x23f439088b70c9e 0x1cc41d78eaa8b2b 0xb3c1688593054a) (w 0xa143d789d7102e 0x250c4ad8b770516 0xc5447a80f5076a 0x233410e87210046)) (q (w 0x3d4326835481eb 0x37a207ac7210b2a 0x9b40c78863002e 0x27ac4c08a0d013a) (w 0x3d21aacdb310c2 0x23cc21988f70dde 0x34a430f8d2481eb 0x1f7c26985c70816)))) (q (q (q (w 0x1adc636876d025a 0xeb41b281d51d96 0xebe47c80231a2e 0x1ba469686c30b95) (w 0xf141c2833711f6 0x25843d7851d09a6 0x1c2c390895b10b2 0x23e4235865511ee)) (q (w 0x3d43278a7b075e 0x13c01c88df0866 0x114c644438591e6 0xa9443081bf12c2) (w 0x2e6c47d8ecb09a6 0xeb41b285e7025a 0x233410e80231a2e 0xcdc269876c875b))) (q (q (w 0x1ebc28e83c50ada 0x1ea43d08bbf138a 0xb341d8837f0c82 0xebe3908a1f0d62) (w 0x70c39888131691 0x106c16c82d11012 0x164c15283b510be 0x23e41d683af11f6)) (q (w 0x250c149828b050a 0x1c8401188f50b3a 0x22dc10e80f50d9a 0x10cc47b88cd070a) (w 0x237c479804f0072 0x188c25a87bc809f 0x2d642b880db07f6 0xdfc1c186690cce)))))) (q (q (q (q (q (w 0x26c3d08a63138a 0x1ebc3da87b7012a 0xa4c23583c71502 0x1c84027864d11f2) (w 0x23341c288b7043a 0x23cc01c843311ee 0x56c6d1403991be 0xcba027c56511e2)) (q (w 0x1c3207ac3030612 0xa0c50689d7009e 0xe4600898116ee 0x237c46688ff0e2a) (w 0xb460ad8b52809f 0x263216cca8916a5 0xb643864385813a 0x233447f87150072))) (q (q (w 0x13e02788b711be 0xe0410c82fb1b8d 0xa0c83a42198706 0xeb62f483de85f7) (w 0xe1217dc2fb078d 0x56c1c187a9141a 0x3e5c51343af843a 0x106e31f864115aa)) (q (w 0x2fb42ce84830169 0x22da05ac6b717ca 0xf1c1418adb05b2 0x23f438d895b0f5e) (w 0xe44668a8911be 0x105c55b44338e1a 0x2d42f28d1488a7 0x2d635b8bed17ce)))) (q (q (q (w 0x237c4ad87af05f5 0x233401c870d1512 0x1bac3608ce685f7 0x190456a8f970dd2) (w 0x31b43ef45958c7e 0x75476545cb8d6e 0x279c2b989c08bbb 0x417c33e46238e0e)) (q (w 0x188c36086c315ee 0xbec38f88f90b2a 0x13c01c88df0046 0xe217dc4330e1a) (w 0x3b2a16cc8cd05b2 0xa0c36f826b037e 0x1b0c57b867d0cee 0x23e405a86230d82))) (q (q (w 0x237c01182d90e3e 0x27ac02784330aca 0x22dc04e818f0eba 0xe43868a8905f6) (w 0x2b5457242d9919a 0x25fc31c8663066e 0x23e447b871f0526 0xb6430f859508a6)) (q (w 0x1d5c40b8a630f5e 0x2740c787590eba 0x23c421982fb116e 0x233438685651512) (w 0x13c01c88df0046 0xb340808d20809f 0x1c9416ccb610f5e 0x56c38a802312b6))))) (q (q (q (q (w 0x22da17dc8cd11e2 0x10ce38a86550ece 0x333217dc2fb11bd 0x211c0a082a50a3a) (w 0x1ebc39c82cf0706 0x1c2410e828b050a 0x23d447b8c0112b6 0x193c326864b116e)) (q (w 0x1c543858023062a 0x316a167c8fd119a 0x223477a8b410346 0xf14329835111ee) (w 0x1ebc42788b710e6 0x30044ad87550546 0x23e421988f50b92 0x13c3858039059e))) (q (q (w 0xbec47e88df0e2a 0xebc47b42cf91fe 0xbee327864b116e 0x155456a8b331d09) (w 0xa8c439819d1852 0x18844f088a31802 0x1c2c32988f7082e 0xb5417d88f90e2a)) (q (w 0xe447882fb11f2 0x237c46688ff009e 0x1c5435f42fb859e 0x10ce0808332875f) (w 0x114e1368191037e 0x1e9c3d489eb141a 0x179c5cf82cd06fe 0x213c1e283370b82)))) (q (q (q (w 0x274244873b0f5e 0xebc141829110e6 0x192c45b88f7043a 0xe4011864f0c9a) (w 0x13c47f82cf0e2a 0x16321d7c8cd11be 0x16222aac58b19ca 0x11fc7428ad50a7a)) (q (w 0x194c16a45558aaa 0x23fc60088de85ab 0x2d3c232853a8b2b 0x351c08085c70fda) (w 0x1a8417f8f1b0dce 0x25d477a86f50972 0x256c3848827109e 0xf1419b86210e2a))) (q (q (w 0x1c542b4802310ca 0x233416a88f709fa 0xbec14988b711fe 0x237c2ca804f059e) (w 0xb3e01c83af11f2 0x237c47e871b1285 0xbee3278ee685ab 0x180440d8a011f7d)) (q (w 0x105c10e88fb0b26 0x106c47a88f7016a 0xe4011864d0c96 0x23c4167804f0e16) (w 0x1c7c16843af919a 0xbec45b83af11f2 0x13c46f88cd05aa 0x86428342fb91e2))))))))) (q (q (q (q (q (q (q (q (w 0x15440e78b070b26 0x223439581a30ede 0xc541e283510696 0xa7c38580390046) (w 0xbec15188730532 0x26043f487090e72 0x23c4027885f1012 0x1ebc46f871b119a)) (q (w 0x23d44ad88f7082e 0x193c32a865311f2 0x1c6c478804f04c2 0x22da0e7c8df11fa) (w 0x23f438d81cf05a2 0x73e46688f111be 0x196c22d862b0b55 0x202410985fb0cba))) (q (q (w 0x217c15287d7102e 0x105c696898116ee 0x23d447b871f11f6 0x195432988f90b96) (w 0x23c4385864f14f6 0x164c06042198506 0x105c1c288fb0eb2 0x106c10e88f5016a)) (q (w 0x312c47c88f70c9a 0x73c10c88b70526 0x8c46688f105f6 0x13c385803911be) (w 0x68c12440b5859e 0x3045e9888c8183 0xa8c4ad88730f5e 0x1504385864f11f2)))) (q (q (q (w 0xd520e7c8fd0e36 0x3043d7888d0692 0x23dc439821d12b6 0x73c45b8c4b0522) (w 0x233447e871b05aa 0x1504027870b11be 0x73e1678039016a 0x104c70c881b0c01)) (q (w 0x164c7508cbd0dc2 0x1c1c10e88fb0d82 0x22dc47a88f7177e 0x193c326864b0836) (w 0x15043858023119a 0x23e454588de8433 0xb3c05a81cf0432 0x161a10cc039009e))) (q (q (w 0x1294383866d0dba 0x3f9a124c70b0836 0x51c011895b05b2 0x15540ce88a3119a) (w 0x23e438f82a310e6 0x73c10c82830492 0x237c01180b50a82 0xb3c027870b0072)) (q (w 0x13e08085968073 0xc0c0dc8a7f0659 0x73e69b8678816b 0xe410cc35d1ba5) (w 0xafc6e942498046 0xe412482cf87a6 0x176c15a8b9e8493 0x1a8c45942d186c2))))) (q (q (q (q (w 0xd0c44e42d5915e 0xbee60382de85b3 0x2a6a1aac46d12c1 0x25642b843af8522) (w 0x11960f083448837 0x250a252c0831375 0x4154199453b8522 0x165604e81fd0aab)) (q (w 0x6ba2e0c39d0379 0x9441dd45cb873a 0x20c4314601871e 0x1ca43a6815c8c47) (w 0x1f1421b86f882bb 0x1e02315c3391b72 0x6fc080865b8426 0x19761978331071e))) (q (q (w 0x284462246bf813a 0x36c17d472591c6 0x1ca62f3867e85f7 0xf2239dce2f116d) (w 0x2d823a6c33f053a 0x80c7b047558202 0x1ba437381290666 0x2744dd476986ce)) (q (w 0x40413c88b71176 0x80c10485e70666 0x1bac1ce83871e9e 0xbb417087691b06) (w 0x73a3b4c367032a 0x1de616187758bce 0x55a3becab1116d 0x1a5c10541578a6a)))) (q (q (q (w 0x13d437447878d2a 0x97c12b83fc8f1f 0x1e660148b0a8f27 0x21f23cfc2c10ee9) (w 0x3d3a3d2c46d08d6 0x6f23d3c3930bce 0x178c2e147cb8622 0x1f8604e88b68f9f)) (q (w 0x1ba23f2c4cb1ed9 0x1ebc53647ed9a16 0x1c4448947ef92b6 0x201620584f89007) (w 0x201e37486e7098a 0x20362f382c30cfd 0x8a440ac2a904f9 0x207e03f83de9037))) (q (q (w 0x221a410ca231249 0x222a414ca8f1192 0x143a41cca8f159a 0x75413f483b8462) (w 0x2e9c13f485b855e 0xdb4374488783aa 0x3d743e3489d8d86 0x1adc58b81bc9193)) (q (w 0x25661cd81bc929b 0x25c776496b873e 0x378c24b84af085a 0xfdc4ba85030a0a) (w 0x21643848b23144a 0x12be0a4852516ee 0xcc24b6c291148d 0xe840d74977856e)))))) (q (q (q (q (q (w 0x179c16186789317 0x23c540498f8e16 0x3bbc4c749938522 0x22041a1886c931f) (w 0x21b61e383c50522 0x1a624d4c3431891 0x17a42ef859d2052 0x1bc3068c98935b)) (q (w 0x26fe2128618935f 0x27143348b970ae1 0xf1c3da87b714c6 0x26fa4eac29308d6) (w 0x40471749bf8e16 0x1d7a4f6c33113c3 0x27c60a0809d13b6 0x1fe623587f916b1))) (q (q (w 0x1fe24f8c9f1116d 0x133c18247f98526 0x4ec3b087fc93f7 0x30e23080c30ade) (w 0x23e43b0c1b10cf9 0x171c4fd87f90186 0x65438586eb0dd2 0x142447c40c3813a)) (q (w 0x13b46cc82830526 0x228c29a80c309a6 0x97c47988df11fe 0x27c42e581950c02) (w 0x6ec4ed88b70e16 0x13b64ab856e8187 0x118447c825f0ec1 0x1edc4e2856f16b2)))) (q (q (q (w 0x23fc4518535165e 0x1d860dd870b11be 0x1fe64568149120d 0x65447989db0ec1) (w 0x30e06183370b96 0x9aa2e5c7231039 0x28044ba8a6d1a02 0xfe240ec2910f72)) (q (w 0x10bc29689f187e6 0x116c22e856f0ae2 0x11b440e87d90ffa 0x237c46188ff10e6) (w 0x27436689db0236 0x20743844a11916e 0x238c4638877145f 0x276c45b809d1422))) (q (q (w 0x28467f288fe918f 0x28443a9c36d0ea5 0x654508c9db1146 0x36e2061c0c3118e) (w 0x27451748c78f8a 0x276c46f88c310e6 0x42c23187bc945f 0x6442b78143028a)) (q (w 0x136c3ab89c5031e 0x2e443d787b709aa 0x228c04e8b2f0a6a 0x230c47f88fd140a) (w 0x2462536c9db11be 0x28bc0ca8a6d0e4a 0x30e45b89db0186 0x20746cd47259316))))) (q (q (q (q (w 0x268c1344a2f88da 0xe6c4c78e269347 0x171c2e188f494db 0x19a40df81c907c2) (w 0x1f44531826b08ba 0xf1c3d787b512a6 0x29b447c846b0526 0x1c2c46f88c3013a)) (q (w 0x241c257892c94ff 0x1c8446f4a83915a 0x2a2e4798a7f1513 0x3d74305c4630c15) (w 0x63c5b7856f0ada 0x1ebc3db8757138a 0x14cc29787c6951f 0x15bc305856c9527))) (q (q (w 0x2dbc0858f5d1526 0x1d5c4e28191031e 0x2741e287af0f6e 0x230c47e8a051146) (w 0x28ec45b88f311be 0x2a5e0a48b528c17 0x1c940ca8a8b0c15 0x1afa061c8b70186)) (q (w 0x1c2c2b381630ed2 0x30c46f81af06ce 0x23ca392c98b116e 0x262c4ed47699512) (w 0x55c47f47258e4a 0x65445188df02af 0x27564ea88f893b7 0x237c3b489db14da)))) (q (q (q (w 0x30c1b388b711e6 0x1d0400747258e4a 0xf1c0de87b503e6 0x405439e8399073a) (w 0x1f643fe8b6f0ade 0x23cc236811b12da 0x237c0d78291011e 0x37ac19949db90e6)) (q (w 0x276c4c588fe94db 0x22dc39288fd1476 0x23fc29a90449317 0x5c13549db91fa) (w 0x26ec3d78a8f12a6 0x231a544c09d078e 0x135426d84630696 0x22dc5918fb31892))) (q (q (w 0x2a3e4f083329517 0x2a6e385867f0406 0x6544518a8b1511 0x1cbc5494a8b916e) (w 0x2dbc06a8145002e 0x254c4e2818f04d6 0x26ec3d787b70eae 0x309254ec09d078e)) (q (w 0x2ec0388a9f8826 0xe1c54d8461017e 0x297c00581670cba 0xe6c0de8363170e) (w 0xa0c14988f9073e 0x2744ed8a8b153a 0x262c0ca88a30ace 0x30c47988df11fa))))))) (q (q (q (q (q (q (w 0x2fe3928a3b116e 0xd8c1618a590665 0x3d3c4bb40c38e16 0x2fe05f80388cbb) (w 0x218c384810114d9 0x25de3db83c68e4b 0x26261668989169d 0x1c924c5c2cd17c5)) (q (w 0x51c3af4a3b813a 0x774765475f914e 0x2a2e10e8b7894db 0x2de450682651319) (w 0x2a8e0ad89811802 0x1ebc5498d5d0789 0x25844ad8b2308ce 0x4a469e86ea954f))) (q (q (w 0xd9c198832f17f6 0x2f3c6458dee956b 0x2ade38586330c32 0xf240df83370665) (w 0x118422d4acd84d6 0x2b6e2ed86ea959f 0x22c14887210c59 0x2bce0ee8cd68c5b)) (q (w 0x2164512842d0a09 0x2e7a585c52116ee 0x12bc47d4b159e9e 0x2fe2257c8f11146) (w 0x13241824b198e16 0x312264c13d026a 0x6f47b1807d049e 0xe6401b8b871e26)))) (q (q (q (w 0x11744f88bfe963b 0x63c02c815c93e3 0x1702595c7af0eae 0x1dd447c4b2d8732) (w 0x6dc38582830526 0x4240858b2a8eeb 0x1dd454089bb078e 0xdec39088c3165a)) (q (w 0x5c427e88b7013a 0xc241ba85c08eeb 0x41223bac3a10eea 0x1dd62b387750e42) (w 0xd9c45b862d10e5 0x38c480f85188c5b 0x33c0348f690a8e 0xa0c0058077018a))) (q (q (w 0x297c1d0839906fa 0x58c58e86bf05da 0x3d8401e81b706ce 0x22dc1b386bf0c5a) (w 0x86c392437d82c6 0x1c841ce81bd03e6 0x17022a3c399013a 0x23f447f854706c6)) (q (w 0x1dd41cc837d0742 0xdf62b388b7017e 0x1ff4299852f13e1 0x11b440e8a2f0fb2) (w 0x46c43988c31146 0xdf445b809d0e42 0x119c31545478d9a 0xf1c2b6856f096e))))) (q (q (q (q (w 0x282c3d787f102ea 0x63c3ac87570ea2 0x5d629a809d0e42 0xb340c881c713e9) (w 0x5143008b930e5a 0x1cac0ba81410286 0x1d8419f8339036a 0x284447f81bb0486)) (q (w 0x151c46188a314fe 0xdf445b809d0e42 0x5d618381bc8287 0x50e1be81430c15) (w 0x2fec19980210991 0x37bc33e40218222 0x1c840ab433f9916 0x2cc0b9818e82af))) (q (q (w 0x1ff43a18a0d0ade 0xa44236896d12ee 0x27520b9c09d0e42 0x6f40b98873131e) (w 0x1afc1708157073e 0x297c010800b02ce 0x86451872106ce 0x4445c3839f0cb9)) (q (w 0x55e0b381650016 0x5ce3908a9d1511 0xcac55384d30279 0x7cc390866f0422) (w 0x31fc4fd813e896f 0x121c50484b70e0e 0xe7c0de8a9b007a 0x1c8435f82ed05c2)))) (q (q (q (w 0x23e4142828302ae 0x5cc14888730526 0x55e451802111fa 0x276c0ab839f056d) (w 0xdf40a188a30042 0x1c8445b80bf0ace 0x2fe2f386ea8043 0x61a0a1c047027d)) (q (w 0x80c765415781f2 0xcca0b9c6eb0eda 0x22f449442b78402 0x86010803886fb) (w 0x12de32e83631ef9 0x28e2264c7490219 0xa4c7f745478e16 0x1c2c69f46018e36))) (q (q (w 0x18ae6d486688c17 0x1bd2316c7151545 0x1c7c3b3472185fe 0xf0614183c08e93) (w 0x844794751866e 0xed46b0826c8043 0x1d863848a01043a 0x1d9e385859b1f01)) (q (w 0x109430e86970a31 0x1c2c199832f1be6 0x20767b686e88eeb 0x37324b6c70b2069) (w 0x6fc70249778e16 0x141420c8502931f 0x2fe1ba80be8833 0xdb44eac6bb0dd1)))))) (q (q (q (q (q (w 0x27c649d818693b7 0x22c24fac3110dd1 0x1c2c3bc42d985b2 0x209610088248ef3) (w 0x284633c825f14e5 0x28be1d9825d030d 0x1e3e38086390f1d 0x173638585cd0c2d)) (q (w 0x28e634c8aa90d35 0x4b253fc6bb1e55 0xadc09e4a818bce 0x6f2544c363056f) (w 0x26f44504a9b8f26 0x8601088de953b 0x1462551c6bb0dcd 0xf6466a4aa78926))) (q (q (w 0x2c7610e8bc29553 0x2c3a595c1010e75 0x93c0de4b339ace 0x2d262698960968f) (w 0x1d25a5c1c91df5 0x23da5adc021072e 0x217c40481c91df6 0x2de61c981bc96db)) (q (w 0x63a5c7c71311fd 0x65c1674b97828e 0x2f061cb8020859f 0x23fa5e1ca1307a5) (w 0x6845e2c8731c02 0x24947d6892897a7 0x105c6b74bdf9256 0x14943ca8de297c7)))) (q (q (q (w 0x8240fe85bc8f2b 0x2f96385836f07a6 0x22f45f5c1471859 0x22dc04e88db1162) (w 0x2fbe0158136917b 0xc0c5fcc3110d35 0x30360a38a6a980f 0x24c2612c8db1162)) (q (w 0x2492613c71d0e26 0x2372614c8d7043a 0xb046ee4c4b931a 0x302483083d298a3) (w 0x302601083930722 0x316e3858ed516f1 0x316c631c3b71789 0xf3c0d0819718b7))) (q (q (w 0x2d6c0108c090722 0x14d477a4c0980ea 0x6f415f8bc498db 0x2f0c1c88c27072a) (w 0x845ad80751812 0x31e63d2856e9787 0x1d401083931785 0x2f0c0cb8bd29787)) (q (w 0x845ad8c09184e 0x2f0e04e8bea96b7 0x21dc71a808f12f9 0x2d6e5ad88f297a7) (w 0x1d8645b87611199 0x23dc3b087191179 0xeac45b809d1f5a 0x22f65ad802106be))))) (q (q (q (q (w 0x23dc010835f0ec1 0x1d865ad88b7013a 0x2aee3fe821d1575 0x235c61487971859) (w 0x22f404e87610e3a 0x22f645b80210756 0x30260dc81bb0591 0xdfa616c1a11945)) (q (w 0x8740a382cd1636 0x2f7c46e88b3156a 0x1d8438c8713076e 0x22dc1e98197013a) (w 0x2d6c1af8659117a 0x4047ee47618042 0x3d405a81bf17bf 0x6f414188b7079e))) (q (q (w 0x1d8416082bb185a 0x1d860108b5b06be 0x3c3263ec35f059d 0xee407a81bf17be) (w 0xf4c12b828318fa 0x2d6c1af88b70342 0x2a325efc8bd0042 0x37f446b4a8d843a)) (q (w 0xccc16681bf151a 0x31f604e90550662 0x254c46e8f7f11ad 0xb340df826b151a) (w 0x31f482a83310666 0x23dc04e87a5184e 0x2f7c0108b5b06be 0x1d8645b88bd0ec2)))) (q (q (q (w 0x30b41ca839118b5 0x2d6c1cb8c5106be 0x1d8245ec7610042 0x355c6ee4b5b9782) (w 0x14d47e24bc18342 0x40447c88ff1146 0x316e6138bc497bf 0xcca63ec3951782)) (q (w 0x2d6c63e4c8997be 0x1d860108761117a 0x22f60cb8c5f114d 0x3ea23b0c76111e5) (w 0x11ac3ca4b5b9306 0x1ac34885188f2b 0x122c11e8aa50d8e 0x322c30982511412))) (q (q (w 0x3eb43858ab7179e 0x299a035c6330b9a 0x8f63858637067e 0x1e7a19fc2951c59) (w 0x2f0463146138e16 0xe541c881bd0c26 0x284c47983970726 0x82348c02100ea)) (q (w 0x2d6255bc0751bba 0x228c47f8bc18a6a 0xe5462d4c5f91f2 0x1a4447983971de2) (w 0x1d60108ab700ea 0x228c47f8c4f10e5 0x9cc11e81bc8d23 0xedc431423d8606)))))))) (q (q (q (q (q (w 0x22dc04e83d3156a 0x8f419881011a8a 0x1d8403a835f185a 0x4040df8fdf0042) (w 0x30b411e8331065e 0x1d8403a88b706be 0x3f7445b423d8042 0x64a55ac1010506)) (q (w 0xcc20c9c26b130e 0x3d418181bf156a 0x8403a835f037a 0x2f7c198498784ae) (w 0x22dc0cb835f0606 0xcc45fd83be956b 0xccc7d38df2956f 0x21bc0a3886898c7))) (q (q (w 0x1f5263ec797052a 0x274422d47d5813a 0x318c0df87d518fa 0x299c4df8413156e) (w 0x2ad40de825f04a2 0x65c11e870b0f4a 0x261c1e981a1013a 0xd7c2b38d45116e)) (q (w 0x1f56010876100ea 0x246449c87110e49 0x8f46a287d51226 0x261c1e981a1013a) (w 0x22dc010807506be 0x1c960a5818e847b 0x377411e47d5941a 0x5ec3ba423d8042)))) (q (q (q (w 0x84c28e84d3027e 0x1fc4134856f0ae2 0x6443ae875713d6 0x4044798c270f4a) (w 0x81c0fe83331d96 0xeac1e982830582 0x2e1c0dc835f032e 0x1a723bacef1013a)) (q (w 0x167c38086392052 0x196c385861d0c32 0x7741f684112042 0x4a409381bf0406) (w 0xcc41978101021e 0x1efc3e6465b970e 0x107622d842f083a 0x10723dfc7a5013a))) (q (q (w 0x1fc42b78571096a 0x6443ae87571396 0x17b41f78df3009a 0x1d9c0b98211146e) (w 0x3b2c0808129024e 0x2e1c0dc85f50666 0x1efa093c7a5013a 0x1e9404e845d07e6)) (q (w 0x28dc2b78571096a 0x104c02e86190f1e 0x27ac136821308b6 0x14344ab875d0fb2) (w 0x17d43858c7d031e 0x1e0a20ec7a5013a 0x6fc20e826b0faa 0x13f404e865b024e))))) (q (q (q (w 0x123c0dc81b70772 0x51c607865a824f 0x234443b88a7117a 0xf4c035848f024e) (w 0xee4778809d06be 0x1d445b85670eea 0x6e40db80210ec2 0x199c47c406b847a)) (q (w 0x9a410986190c3e 0x6443ae8a6313d6 0x23cc04e870b0f4a 0x43c0969021146e) (w 0x7f41998ecb0202 0x1ac14182c10412 0x1d842b387750772 0x2e1c0db81b906be))) (q (w 0x1d445b823d1de2 0x211c47d406b8042 0x59c47e8b6b024f 0x23cc00586130a6a) (w 0x2e1c0db88a311fe 0x159c1af839514be 0x41d872e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(7,479173073410974460017327329520702634205198),(16,1008928924963815577),(17,1523894),(26,1139543212648267957),(28,1573050),(32,954875282531164297),(39,83021718044686),(42,4722911480553876881456),(43,1121530462734917785),(51,1071953480082833547),(53,1008928924561162393),(57,15717511525130361974661126),(58,1008928924292726937),(66,623997044361407791257462661287),(68,1414189110826254383),(72,1089998668676251814),(82,11678122127),(83,12215058583),(86,626472924550591456755938697361),(90,55617340025843423485542544),(95,1121528812863299737),(96,1013431976714248337),(97,596754504224666594391851450513),(105,563003283695091741),(112,534854176828936409132123234440),(120,1139547611097211064),(122,12282405030),(131,10200997911),(138,1058469622188753101),(139,13577312604388663763017),(143,708183912710852071506625830926),(147,133049296560220),(150,1139547611231748280),(153,1008926170479853643),(161,4381495706021261492624337325392006),(165,12483526683),(166,13651113095330943262770),(167,576524531696156722),(169,73450729872625577655386280),(171,66498779112442267255906444),(174,27202970889757340920266758),(180,102265051635847),(181,128646820257835),(182,3383607),(185,626472923480504640305651679401),(186,134702188298408),(187,75264524673634614730367152),(194,14832279698),(196,166029410254886),(201,1771099121151069306894),(212,9334917295240631222416),(216,132503232192657),(217,11585384041230308163607),(218,222104838832168),(225,31131758528153741401669642),(230,4612203994514123972650),(231,623997044324505297010300420268),(232,15200662114420499423280),(239,222654258888719),(251,576519582752784426),(261,9187577560622870315190),(266,8966189605742276034694),(267,32340684347767820887670790),(268,106115288719517),(269,316950433453469258274868420648),(271,15533207919153485086776),(272,176475307458585),(274,173174826385422),(286,1008928923755806873),(292,102265320087697),(294,124523971651310819905904669),(313,12081045672),(338,4722884455657577725994),(347,65288783485260751829147798),(359,869295893689606289),(360,616566985941803192001534238888),(361,8892344075504718160017),(362,9298248970029465772060),(364,9150404801458388541468),(366,1071985917487882413),(376,1094477525197996179),(378,8929066404872709161106),(381,34456525915544701768908806),(382,626472924366146514227314466984),(386,116560246309013),(398,238047421874214),(415,13577380161131920089105),(418,71939314343690258917744806),(420,1441222253865246745),(426,70375254458385),(436,106115288629401),(443,9150593950447943164001),(444,1116998273120706712),(446,9150639005139001606187),(450,157236270161967),(454,9298240007917839073450),(470,1085495617529675945),(471,96718788480624496352813073),(474,576519580135342127),(475,138555109933185),(479,824242854582894726),(480,175933739245624),(491,220457719136328),(508,4427619444241717592088),(510,1121528814205984944),(524,104576326562183575138156550),(525,4722803380417380663310),(526,4888642614006590716474143093891225),(527,75264524673627467636146349),(537,101167352037399),(540,9335137998015349260457),(542,999919527894032538),(553,91284451747277604458414094),(556,8276050094276458852959615952977930),(562,71939314343690258917744775),(571,13577380161131920236561),(583,131956429430928),(584,589330187723269991831885406374),(589,4206235996809310306322),(594,644085119820627990),(599,8929206002164687446063),(603,8523238035800989048982),(605,6510092344),(612,14462490561363849658374),(614,28454338574),(627,132505379938449),(630,4722803382616403951630),(634,136903761952921),(640,576519582350270546),(644,75264524673627465488638097),(645,576522879072927791),(647,1085496717980573866),(669,70373106638865),(675,9335137991416534663313),(677,136904768422005),(678,97315369525304),(680,8302034720258042044561),(682,828762947891232782),(684,1094504467595583661),(685,1040432130579177622),(686,1135030266232520860),(687,1585329197751664657),(714,6789226075175045300271),(715,70370489188366),(722,8892402621749917253808),(727,1053912685508706351),(731,128106460790951),(733,1071984270166999249),(736,102816418168989),(741,200662080110598),(742,8707921672963121168558),(744,8781704123664945242278),(750,73146875104243433854066857),(761,74962256325246109491724454),(768,544997681681326127),(773,8892389112049942503569),(781,1090000867967975594),(785,9597616150),(788,111225898334040836526579789),(789,61147084264056981564232900480975929392),(790,562999985562935343),(798,1121530463204548777),(814,6899906536868456636566),(815,38690090848694061415014456),(821,9335138000213970198737),(829,8892402627796626964589),(835,7708172398800220013494626989596701),(838,576524531696025650),(840,1135030261869838449),(856,1139544311555612853),(857,13423403159),(858,921139219441970303187357696050),(863,6899911046516069056559),(867,9335169527061703000269),(873,8781690611767021273263),(900,3539072),(912,14020102025498287611957),(913,213856219643910),(914,157242646298638),(915,216055242899462),(916,9187564047073396785321),(917,213308745809960),(918,222652312666118),(919,224851335921670),(920,224853617901608),(921,3449143),(922,38689795660247138023440432),(923,1292559484488826894),(924,3547451),(925,11677990934),(926,3350793),(928,3481873),(929,3514641),(930,3547409),(931,3186967),(932,7583834159),(933,3449113),(934,11806492703664235683857),(935,1094498968359362743),(936,175934277034049),(937,136901614207129),(938,10134487066),(939,3383583),(943,8264843976938936033294),(944,1053965473073709209),(945,76473745663680668939780273),(946,36269877760486248263516184),(948,15033958529),(949,9664061455),(950,1139547611231617208),(951,3186983),(952,8892402629446632841386),(953,3186987),(955,12416188481),(956,623997044324437716626805432465),(957,1013416031245574167),(958,130853494702126),(960,211692274780913678),(962,316946806048744545341571121166),(963,9187573052623585460403),(964,3186995),(968,74961665642069550936522808),(969,136905372786861),(970,4722875442959959171086),(971,1080966175620202523),(972,14564253839),(973,3547447),(974,106114750824494),(975,623997044324505275569823645865),(976,3383611),(977,2580608),(978,131951059804241),(979,75264524651099022729601203),(981,37783101309053561691562010),(982,136355885244595),(988,3547457),(989,3187015),(990,3099395317538511470598),(992,3285347),(993,3318099),(994,222656742391880),(995,224306009833544),(996,1076466426096001199),(997,16443080872),(999,9187550532425552830630),(1000,3383631),(1001,190770636734478),(1002,235857727684622),(1003,3514703),(1005,3187027),(1007,1099011914909565140),(1008,1425423),(1010,9298262516566905512115),(1011,2842911),(1012,3514715),(1014,1121529362955043000),(1015,576496490189807633),(1018,38690090862204860297248824),(1020,1080983767806246939),(1021,229252134223898),(1023,1414180314733232157),(1024,1878071421747232876),(1025,1080987064529297504),(1026,1049461873043996824),(1027,9187577550176569983128),(1028,3449191),(1029,576517933821083686),(1030,9187564047073396727953),(1034,8781438404139701903502),(1035,3416427),(1036,3481963),(1037,8781492448434943303822),(1038,623997043402050974995499638963),(1039,954873082702602381),(1040,72544182730539139273932814),(1042,126455515504777),(1044,1116992773347090489),(1045,3022976),(1046,576511335945814042),(1048,1035929630799093894),(1049,1135009373095297180),(1050,3416435),(1051,3449203),(1052,1116998270905163831),(1053,1085496717980688557),(1055,8892402621749313249456),(1057,38690238458685894813351992),(1058,13872496542763753201752),(1059,68727597850716),(1061,1035943925054292115),(1062,73450877460088965743984778),(1064,576529479364337756),(1065,1053958323832209555),(1068,70375254491216),(1069,8781474434036165386382),(1070,576529479565672540),(1071,3440768),(1072,3473536),(1073,8590114830),(1074,2629760),(1078,96723215973965199523192879),(1091,8781474434036165427342),(1102,1139547609419391129),(1114,8855301942176215605295),(1117,1080959577744744497),(1119,56219478263038699408637976),(1123,25390246441301327309316143),(1124,3099395317539249807366),(1129,1035930179346415643),(1180,8264925050529462878257),(1181,14832836817),(1182,157788509052984),(1183,9150621011627119288416),(1184,69518842983037269615321177),(1185,8590467120),(1186,9150666047626010296409),(1187,157236270161942),(1188,4722659247634904170513),(1189,3449209),(1190,9335174031209408135340),(1191,238047489024038),(1192,1094503917638443206),(1193,3383599),(1194,25300221966),(1195,23689641998),(1196,139100771680424),(1197,3383424),(1198,869291496649851040),(1199,2891904),(1200,70375254458448),(1201,8855473062466563088465),(1202,3481959),(1203,4722884455657577693222),(1204,100617260703894),(1205,16980074664),(1206,1040455773703159951),(1207,74962256325246109491986630),(1208,119311240405195),(1209,576522881690370096),(1210,3547423),(1211,8670987650769452613770),(1212,1058448728514674830),(1213,828762948495417479),(1214,309519165923712734181814820878),(1215,11806492730053185962031),(1216,3506304),(1217,2351232),(1218,2547840),(1220,10552366373102573477917),(1221,98414881103898),(1222,157236270161934),(1223,752171509736661034),(1224,1094477525801844870),(1225,576496489585786897),(1226,11437526296992653131814),(1227,76171477315281164759933111),(1228,14020102025499160444981),(1229,1711436585998581813),(1230,13577348635934796931113),(1231,1062978716488294539),(1232,1085496714558021771),(1233,216198623455821838),(1234,226507985788984),(1235,1013431426891849881),(1236,70376864882743),(1237,4722803382616403951633),(1238,604188190307191776821747744937),(1239,15906463915),(1240,8154325639884241059904),(1241,1139543212648366288),(1242,1013430877135569050),(1243,1121523865665077401),(1244,1139547611231568050),(1245,576496489652731918),(1246,86319984803898),(1247,8707921671313585160331),(1248,1121530463808848073),(1249,55314591967526261657600136),(1250,3514721),(1251,194072392769584),(1252,9335174030111306162393),(1253,3481935),(1254,1085473625417785504),(1255,8892344075504450085024),(1257,209465555558456),(1258,1121529912375050421),(1259,3416379),(1260,2580767),(1261,1121529912375025817),(1262,1008926176184377434),(1263,102814874558598),(1264,10134487087),(1265,76169447916704787734986908),(1266,37783101318056363772248104),(1267,139103322218696),(1268,9150670528687260426413),(1269,3481903),(1270,828762948696539183),(1271,1013430877135978650),(1272,65591937173778705698422924),(1273,777500098112332844917403041851),(1274,136903694680245),(1275,1292563883072208918),(1276,76472860111866094232944800),(1277,134702188167317),(1278,576486593645559822),(1279,576487143736918030),(1280,3547439),(1281,8781442908839042203787),(1282,136352328237113),(1283,1040432131183337622),(1284,139103053766856),(1285,3416445),(1286,3514655),(1287,9187573042176412975271),(1288,9298244511517399384240),(1289,106115422953625),(1290,106114953126063),(1291,213310893555784),(1292,15101321306),(1293,8781708627814328426662),(1294,1062978718233223343),(1295,1139547611231699122),(1296,1094504467595583658),(1297,508960090112999438),(1298,3416411),(1299,76473745654665222811222200),(1300,9298280537558256320614),(1301,16644055105),(1302,1139547611231748312),(1303,5111711971772808855189187672096916),(1304,157785287901198),(1305,136904834941030),(1306,1121502422369714342),(1307,136355549806721),(1308,9003105606937009897652),(1309,828762945340440623),(1310,1085494517078286505),(1311,139101174399144),(1312,15637840049),(1313,1121520015226888345),(1314,1040437629077037231),(1315,238052857880624),(1316,8154433759264942268552),(1317,1044962120432017583),(1318,1040432130981970062),(1319,8781492448434473517195),(1320,8634085096041432768608),(1321,1008926173768187931),(1322,216198623187353614),(1323,8892402627796627202221),(1324,8892402614600339890343),(1325,74962293218737005958398120),(1326,8781519474430888452238),(1327,842274297670213779),(1328,1085498366644265136),(1329,3481969),(1330,1135030266030686301),(1331,130857655943341),(1332,1135039063399211180),(1333,1414189110826229786),(1334,73148535320217816925634729),(1335,6494024117452704669832),(1336,3383667),(1337,76171219038350535755694252),(1338,623994626362167563072124059817),(1339,7084382987553988771984),(1340,1657386792527921249),(1341,16040878255),(1342,1918659564040838266886),(1343,9187573055923462537397),(1344,9335174031211085889705),(1345,599235522606783978857153962031),(1346,1711502557166149740),(1347,13651153631026661179442),(1348,7969817691493806317718),(1349,576519580135317530),(1350,3947868971642804027406),(1351,828762947891232815),(1352,138550948733084),(1353,1837521980522823709),(1354,1071985919098314891),(1355,70374851469341),(1356,1071985919098216587),(1357,1121528813870022824),(1358,864759302471499804),(1359,111609020809230),(1360,12885950512),(1361,1121529913448792245),(1362,1139544862318485724),(1363,990912328102002771),(1364,74962367014719950362878150),(1365,61484137663793644405439341881795108962),(1366,8191345281055680061587),(1367,139104060407989),(1368,130853629173902),(1369,1071952929991499918),(1371,828762948696744074),(1372,134706416476306),(1373,1589829496293703727),(1374,576519582283071502),(1375,8781695141208057757735),(1376,12987084357369814777885),(1377,12323893270796965593160),(1378,65591900464948588764602508),(1379,1080943079768596527),(1380,14020102025498623565916),(1381,102816283836459),(1382,6491118844266153752437046743785486),(1383,183632468197390),(1384,1013431426891849928),(1385,134704738697353),(1386,136904298930380),(1387,71939793995057819854397504),(1388,9298280542513307254996),(1389,1121528813870317752),(1390,123709890977992),(1391,8634112159971199967296),(1392,2744635),(1393,7084382990303170535576),(1394,136903694680169),(1395,7084382990303103352984),(1396,9187577558973267247304),(1397,1121515066820534441),(1398,69519986937908557633470598),(1399,8486326530506415587462),(1400,106115020226720),(1401,8966158054153451397289),(1402,16645005533),(1403,132506252378321),(1404,128107333427404),(1405,69955552220664109067963232467118645286),(1406,1094477526070509718),(1407,1094477526070542490),(1408,106115221528736),(1409,1013431976714641568),(1410,139104060383445),(1411,119857236893723),(1412,436884901674221593),(1413,576514084724908058),(1414,436899747295928368),(1415,1099011914909311159),(1416,9335110971468977643707),(1417,133605831188693),(1418,69520134538887693346373800),(1419,136905573990569),(1420,1058470172212813997),(1421,21139505166),(1422,11585037213481465954351),(1423,8302034753246612430993),(1424,563016481593032760),(1425,70375254491224),(1426,1071983718934585510),(1427,157783878352922),(1428,8634089657373206134988),(1429,11678179456),(1430,12550733981),(1431,175930249584696),(1432,4722929494952654798896),(1433,76171477315281164759916722),(1434,1135037413930541228),(1435,13873055053439984148568),(1436,8892402629997260972201),(1437,13356005721448725102666),(1438,9187564047074940551344),(1439,576529478290374685),(1440,563012083009781840),(1441,123709622419609),(1442,1558304301117038621),(1443,98967926169768),(1444,119305602342992),(1445,108203104088588605979025455),(1446,4722875442959757991962),(1447,157234122432534),(1448,515043509127709532471063355532),(1449,8590319642),(1450,1094477526137757831),(1451,76171292834334579537576138),(1452,193521630584924),(1453,981870489264152590),(1454,2744448),(1455,70373710807054),(1456,8590147606),(1457,70374851321878),(1458,8590114833),(1459,1058470170803413162),(1460,17531121683048928624328710),(1461,8966176068551893532811),(1462,70726883331909815030439983),(1463,1585337445699559497),(1464,869295894494970001),(1465,15034212443),(1466,121504625598552),(1467,3408000),(1468,106115422912680),(1469,3121280),(1470,70377133736044),(1471,576529478290440221),(1472,71939757254709658328088714),(1473,69519986937908556828139654),(1474,136354476007629),(1475,100616656593031),(1476,9187577559523492823249),(1477,8302034751047790174353),(1478,837765199746654355),(1479,16912490593),(1480,38690238350584107707596829),(1481,213858702778378),(1482,1049444827861950624),(1483,157234122432526),(1484,109413756493959),(1485,1121523865061089449),(1486,544999334170386520),(1487,8486331036855090659496),(1488,576527279736946744),(1489,16175161566),(1490,13208413754460270772294),(1491,824256049930616982),(1492,869295345343209638),(1493,950360688727310483),(1494,1071985919098437707),(1495,9187550532427432263849),(1496,1121529913046130869),(1497,15772475614),(1498,8966189605742343676104),(1499,1071984270166999240),(1500,1071985919098462378),(1501,1121530463808970968),(1502,338961285294703048514827667893209276227788),(1503,1139547611231781084),(1504,1585335795895246877),(1505,32438747480093),(1506,1134992877669056609),(1507,8966180598543021744346),(1508,1080992019110232231),(1509,623997044361407791257462669479),(1510,1121529911972389045),(1511,1139543212648169648),(1512,76171477315286115515269330),(1513,4543616315732389673539115950669871),(1514,1121528814004240556),(1515,68725987049560),(1516,68725987041368),(1517,43985162944529),(1518,599230082477696399194557923467),(1519,9298239962832224133167),(1520,8781713157805590659276),(1521,508965587872096273),(1522,69823805015474982675021977),(1523,1139544312227045589),(1524,1013431976244936864),(1525,32438411829262),(1526,1139544861982859464),(1527,65288156192370657376403591),(1528,98417969029258),(1529,15973753051),(1530,1121528814205984976),(1531,19193348113),(1532,133605830860978),(1533,101167352135815),(1534,1121530462130938039),(1535,1585320401054597185),(1536,8389140528),(1537,66524816007216),(1538,481935743770664974),(1539,16309305525),(1540,1080963428250927248),(1541,19193315345),(1542,1414189110826229789),(1544,133605831123122),(1545,40686628061198),(1546,576529478961553437),(1547,16175128798),(1548,9298244509318174679241),(1549,9335151511563212128460),(1550,9187573055923462873301),(1551,1558314197728321565),(1552,172629432950834),(1553,1040432681274515591),(1554,94909827262564250803855407),(1555,138554572284001),(1556,8855491099955487432747),(1557,70373106712624),(1558,1085473625417654417),(1559,1032515441575166157706788298778),(1560,226507985788976),(1561,1080959577745260609),(1562,1121524415823511724),(1563,43985431379985),(1564,62127373238289),(1565,8597223194669492920498),(1566,828762948696940713),(1567,999920078253408339),(1568,73450877617735296687448268),(1569,238052857880632),(1570,70377133318200),(1571,136902151184556),(1572,8590467128),(1573,10552672619530864517134),(1574,563009333559427101),(1575,1008875043591266321),(1576,132504104689841),(1577,71939166783244619765596315),(1578,101167351095319),(1579,70374851321870),(1580,8590147601),(1581,1135039057962860641),(1582,132506923573467),(1583,1585405623406919777),(1584,72542670448848202592682128),(1586,11807037737636243439681),(1587,13577366650333239771233),(1588,12416549032),(1589,175934276608065),(1590,14020088508102268952605),(1591,9335174027361386070216),(1592,9187564047074940698824),(1593,8892402629447505019053),(1594,1292601818639646749),(1595,1094498968896159890),(1596,12987588770975521185884),(1597,13355960682703672369243),(1598,72542412068313880431288347),(1599,9335169527061367455961),(1600,4722929499351238410332),(1601,33853944816841031007174696),(1602,224851335962634),(1603,1085498365570318473),(1604,623994322138234605426499657775),(1605,1085498367919333552),(1606,8892402627796627103889),(1607,70729023428980979499384970),(1609,11879317569),(1610,62476312257366017395436919340032163912),(1613,1378133375638200343),(1614,70376328274008),(1615,111838108835827811588194388),(1617,1085473625417711761),(1618,1085473625417687185),(1620,1585337445162688600),(1622,175934746394680),(1623,70124486732194071539032209),(1624,183632065593358),(1625,1071983720075436198),(1626,76473192009122789901680778),(1627,76473487400253688167137481),(1629,1139543212648243404),(1630,8929224051753676865738),(1631,828762947153215635),(1632,8892344075504718610592),(1634,8929278090550621724846),(1636,623994324130717185556325417147),(1637,106113677893648),(1638,999920078253408331),(1639,73148756843296081651073229),(1640,70730351792736861997449354),(1641,73148646162831639393763532),(1642,74962367014719950362837190),(1643,1094477526137757862),(1644,36272091640008663774887976),(1646,71939646596776408078729384),(1647,1139544862318362829),(1648,599232499111764944048062873734),(1649,136901546647641),(1650,1121520017106231513),(1652,1071984270166999257),(1653,1121502421899804825),(1654,9298280542513911234761),(1655,9187564045425740357849),(1656,76171514204260216671240372),(1657,101716906614956),(1659,1121523865061171353),(1660,623997044361412299258291044568),(1663,9298280542512233455817),(1666,576524531696156754),(1667,842273746773524627),(1668,1121530462130856117),(1669,16443654365),(1670,1121523315305275561),(1671,1121523865061040297),(1672,9335174030111171870889),(1673,623997044361407791259610415304),(1674,9335137998015416770772),(1676,14564253847),(1678,1121529912375042229),(1679,563013731270271032),(1681,1094498968963268755),(1683,157233853972505),(1685,8191340771957957787802),(1687,76473745663681218024734920),(1689,73450729886136926427529384),(1692,1121515068766748853),(1693,9335174029561080512725),(1694,9187564044322335940742),(1697,139101174333608),(1698,16980123816),(1699,1842034374364004401),(1701,19194404878),(1704,8892402627796627038377),(1705,1085498366040080557),(1706,1085497268072095913),(1708,75264635367617004037791970),(1709,1121523315305160857),(1713,1139547609419415733),(1715,9298276040563685605554),(1716,1139547610829095096),(1720,9335174021314206367904),(1721,252231819058159630),(1722,4612167953617241980942),(1723,1139547610493460696),(1724,9187523502581115920545),(1725,1121523865061171369),(1726,626472924403017503620265058513),(1727,1085498367650693293),(1728,9298280542512569057464),(1729,1135041812513890484),(1730,76171514204269013099806900),(1731,136904768422069),(1732,1824016677990449158),(1734,1630397080600928354),(1735,37783396502006285545832488),(1737,9298276039463032750258),(1738,116009685147786),(1739,32038674276311596202786826),(1742,1058448728716075162),(1743,37782510941179012280868881),(1744,8966189605742276329642),(1746,1558304301117038618),(1748,37783396483989687744757812),(1749,34456378341592113233592347),(1751,1441220608355999797),(1752,14020966716625669070901),(1753,1747432393037717551),(1754,123709890822301),(1755,13429788193594314203180),(1756,1819489987075645487),(1757,102816485294234),(1758,133605831155925),(1759,1085463728873414798),(1760,1094503917571219660),(1761,8892402596458196713614),(1762,119861331779730),(1764,75264524642109965081100456),(1765,1630361895557619754),(1768,106114416181405),(1769,12953387165),(1770,1049465169229701263),(1771,1121529913046163637),(1772,1040428282691272873),(1773,106115422847144),(1774,12953542824),(1775,1085498367919390893),(1776,11142342353119804006414),(1777,157236269916174),(1778,9335052420824927109274),(1779,1360178899908419598),(1783,1008921229120831632),(1784,8191340776356541169818),(1785,98416425255046),(1786,8966135548799832473746),(1787,70428415436174596618125454),(1788,1040432681274695830),(1789,71939609680754869359984774),(1793,111225898334040836727963696),(1796,7342781988398347997290846757937250),(1798,1360113478899384337),(1799,1504264404458881038),(1800,55012618834602977764950150),(1801,1071983720074961031),(1803,96722330359104077384130607),(1804,130873009199293903900368938),(1805,133055739748498),(1806,9187564047074940698790),(1808,9335174031210079281335),(1809,9187564047075276095689),(1810,9335174031210683580598),(1811,139100771745960),(1812,1071985919098724522),(1813,824256600088977543),(1814,13577380161131920097297),(1815,8590319638),(1817,4722830383871055749134),(1818,1008885488952279121),(1819,1085464278964977830),(1820,102816283992218),(1821,1071983720075149446),(1822,8966189605742276296870),(1823,1071958427885191337),(1824,8634076146023963771018),(1826,9335169526511208620205),(1827,1139539913509036205),(1829,15772401839),(1830,1135026963334570077),(1831,1099011915781652655),(1832,1013431976446263389),(1833,123159598211216),(1834,8892402627797768110256),(1835,227054520451086),(1837,4206317070397085155368),(1838,1504261105521393734),(1839,1504261105521393678),(1840,8670987648018593210506),(1841,1058473471284658342),(1842,1116971880478941265),(1843,8929278042715825545322),(1844,9298248963432396005392),(1845,8929205985121787617370),(1846,16175194339),(1847,1071958427885207722),(1848,8781519476630582845610),(1849,1135028616763613340),(1850,76170628670473784838586524),(1851,1121502421899878560),(1852,623989789920938289459811844252),(1854,1013431972687224921),(1855,1013432525933666450),(1856,6494042137350181625991),(1857,788223404620783751),(1858,123709286916241),(1861,1085496717980590253),(1863,1080992019110371495),(1864,9187577558973266985127),(1865,1711436585663078508),(1866,9335174031210683621558),(1867,111225898316026438285582384),(1868,134705611301043),(1869,914332989407846546),(1870,74962293209714411527602344),(1871,42041886290874138585179917576503042192),(1872,8892344075504718643412),(1873,72846340934462485942665392),(1874,1121530463204679852),(1876,8191345281055680061597),(1878,9187550532427431927977),(1879,981901281160921287),(1880,56221839824645732097507474),(1881,596759038692839543301761269936),(1882,15200693639618360639505),(1883,1121523865061171383),(1884,123155503849561),(1885,869295345208991904),(1886,869295345141883040),(1887,134704335896755),(1888,131955691233424),(1889,136354475475033),(1890,1135035757280059467),(1891,1103483076057931942),(1893,8929061902373466046630),(1894,1013431976714764369),(1895,941344690761965702),(1896,8892344075503443116185),(1897,1071984816164249742),(1898,76171514199768713148104873),(1899,1121498024323219628),(1900,1044958271201542233),(1901,1040430481714544807),(1902,8634098642579275219111),(1903,15503966383),(1904,76170591776981236353024093),(1905,869293696008683665),(1906,106114953126033),(1908,19193520150),(1909,19193520154),(1912,106114214731921),(1914,1711436585461702748),(1915,175928370536504),(1916,68727597858924),(1917,13208386729564038815782),(1919,869296445190406312),(1920,106115288719532),(1921,9187577550725185020087),(1922,6789226075723660411014),(1923,41875712501565594377366083961204605096),(1924,224308023345251),(1925,119860794843274),(1926,101167352160406),(1927,1135030261869543504),(1928,599232499111751435999570624679),(1929,101167351849095),(1930,75264635363083714307678375),(1931,1094498966211616915),(1934,8781442908837834277003),(1936,9298276032309361516649),(1938,71939794188743396533059756),(1939,8929296117045168758982),(1940,73146875104243433854083241),(1941,1121530463808970936),(1942,9187523484988258820246),(1944,76171182144862937689718954),(1945,9150675058121249792105),(1946,940873120095347693167806316584),(1947,138554706436213),(1948,130856984912033),(1949,3948013103322144882702),(1950,1049431082355728518),(1951,1013430877135913114),(1952,6789226075725204103318),(1953,1139543212648317098),(1954,5111781311830583937523975525310631),(1955,5111781311830583955540573393682601),(1956,111225898316026437949587473),(1957,309519165997517736970058792977),(1958,73450729886136926427553966),(1959,842273747646120104),(1960,1135041812513841332),(1961,9298249016208954138736),(1962,9150566931049000927325),(1963,869297544702058663),(1964,128656887865482),(1965,5111783788315420822729688700616904),(1966,224852074258438),(1967,1841985993033531402),(1969,6899906535768945041562),(1970,6899911046515666509959),(1971,34155253799430815851380785),(1972,136903225057464),(1973,9187491977930661314694),(1974,9298262511619103187123),(1975,8781492450084345192587),(1976,8781474434036232470663),(1977,1071952930192801931),(1978,6899911046516069187731),(1979,1058470170803429546),(1980,8670987630975357599883),(1981,1040432681274720431),(1982,8523238036351483216022),(1985,73448811159008440918695962),(1986,623997044361371742119478616244),(1987,5111783787408689352836095596200105),(1988,8671010152272834715817),(1989,8781708649252657422470),(1990,9298280542513306992820),(1991,76171514204268461733347497),(1992,68010268680575252851663001),(1993,1013416030842986649),(1995,136901614297260),(1996,824254950418882710),(1997,70374851567633),(1998,106114617417881),(1999,12416549031),(2000,869296445190471852),(2001,8892199934474763706503),(2002,828762948898177171),(2004,1288149350664855566),(2006,139104932995265),(2007,70730203930465924903460878),(2009,66526963794000),(2010,66526963761232),(2011,589330187723269991831885373575),(2012,837755298705260571),(2013,12215058455),(2014,3800277003555106373646),(2016,8486331036854822174771),(2018,508960090381213718),(2019,28455182449),(2020,183623408468015),(2023,1441222257086570543),(2024,166029477404710),(2025,1441222253865263129),(2028,1135039063398908045),(2029,1121523315305357481),(2030,26391433494550),(2032,1121530462734844057),(2036,941344690694856838),(2037,109412398870107956040917039),(2038,837769598330101899),(2040,1099011913835569335),(2041,1076485117055426698),(2042,563012083009323025),(2043,157233317101585),(2044,1288079525166833681),(2045,136352328237169),(2046,576527280542384184),(2047,1824026575072108616),(2048,1441218407722131481),(2050,15053052124236838740040),(2052,8781708649257690808459),(2054,8486484175187554525358),(2055,98967926202513),(2058,1837537373954220104),(2060,1094475326778867880),(2061,37783396502000237560561704),(2062,11807033205447032045633),(2064,1058466322579603590),(2065,824257699600760999),(2069,1117015863091535952),(2070,126451958292585),(2071,9187573055923462873297),(2072,61147084264056981711824878464278265896),(2073,8781708621766947094667),(2075,1094498966614499475),(2076,1914089222441812010),(2077,106113677860892),(2079,85770296369245),(2080,114855074148844080863207521),(2084,1116998272919011393),(2085,11879292993),(2087,131949986062424),(2089,106114953052317),(2090,10134487054),(2093,563012083009732650),(2094,1085466478122492072),(2095,132503232192687),(2099,1071953480082833423),(2101,16175055023),(2102,100065759723534),(2103,106114751783069),(2108,1121529912375124149),(2109,119855156797469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568800 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ec4df8fd900e1 0xe5c20e800b02ce 0x297c2b39021036e 0x2940358b8706be) (w 0x1d8403a823d1de2 0x11ec4b040218042 0x178c0968eca80d7 0x1e5c5b0407583ba)) (q (w 0x23e40a58b4c847b 0x9840108ec3083b 0x26b4765450d8ad2 0x19fc5e787010406) (w 0xe941cb870b0cfa 0x52c77545ed8582 0x196e3fe89750c27 0x151c2f684610ae2))) (q (q (w 0x143416083d30356 0x9840108ec30ace 0x14366a283970ad2 0x35140b984d30839) (w 0x14340788397074a 0x5ce1ae8d4481e3 0x2743ca40f181e2 0x3c61d580f0883b)) (q (w 0x47e4ba8745023d 0x15c2078c0f111bd 0x137c49b450d8f4a 0x15a476145479136) (w 0x1d1681f88fe8bdb 0x1d863a2865b0ad9 0x6423b3c5351161 0x11b443947758116)))) (q (q (q (w 0x24c429a88ac8f1f 0x1d9e3b389368f2b 0x10a23dfcff710e5 0x39432485191e4a) (w 0x201c1ee84bd0012 0x178427c85670226 0x2ff437385b31e56 0x3d41988b9f17f6)) (q (w 0x1c2c0dd83030622 0x22145e088948f9b 0x11843a2856e917b 0x196c3858c5f0cfa) (w 0x6f412f8257074e 0x15a413080210f9a 0x842f687608cb7 0xe8c3b0c56904c2))) (q (q (w 0x6f41d387608f9b 0x377432d87cd0ec3 0xd845bc87608cb7 0x1ca232dc65b06ae) (w 0x1d8638587298582 0x1f3615f819b1ced 0x15c428684610e51 0x2a3441047298e16)) (q (w 0x13e4209902114c2 0x1c2c2b48519119a 0x3afc177817f0ace 0x1b9c7c28e77098e) (w 0x76c0fe82cd1d6e 0xccc19881bf0406 0x3bac0c881410202 0x6e42b482610042))))) (q (q (q (q (w 0x25d404e839506ba 0x196c3e687290ffa 0x208665885188e53 0x208443a833f120d) (w 0x13343d28a631396 0x5fc0bc81011d7e 0x179c73b8333065e 0x3adc2e382090406)) (q (w 0xd7439484d317fa 0x196c3e6809d072a 0x1e3a19fc56916e6 0xd7416083d30336) (w 0xcfc2f685710cb6 0x13362b482610042 0xafc394c19b07a5 0x1e3c266850c8f1f))) (q (q (w 0xcfc2f6865b06ba 0x257c2b482610042 0x82466b8f84867f 0x13361ae81b903fa) (w 0x11ac23087610f29 0xcca286c56d0ae2 0x4047c78761810a 0x27435f819105da)) (q (w 0x25d477581410f3e 0xd74385850d0ffa 0x6dc0dc833f0772 0x179c644450d8cb6) (w 0x842868ed90406 0x196c19f835d04c2 0x17b4591450d8ad2 0x8419f87450a1a)))) (q (q (q (w 0x273219fc56904c2 0x3d4765450d86ba 0x23f479b86f68cb7 0xcfc46f46bf91fe) (w 0xe7445040f181e2 0xcc40f38112867f 0x227a3c7cb9f065e 0x192c1d388ab076a)) (q (w 0x1e9420d48218e1a 0x17ac27c441b813a 0x4b43b68dbd12bf 0x16e45d881bc930f) (w 0xd8466b8d330726 0x184442649ad8e1a 0x212c07282f10e9e 0xcc40ee81130012))) (q (q (w 0xbb466b8b550e1a 0x213625c8c948c23 0x146a4dfc02515f9 0x44c42589cd81ca) (w 0xd745d4833103b6 0x76c251811293a3 0xd745d483310d3e 0x34c1d388a2956b)) (q (w 0x2d360de88ff119a 0x2dce5cf82cd05ca 0x47c3ec4bc1982e 0x11ac6e98f0e981f) (w 0x23fc47b88f90c42 0xa5408f4c5f8ad2 0x228c4b0819b10e6 0x2742358b010e12)))))) (q (q (q (q (q (w 0x233447c81bd01a6 0x2e7c16682e511fe 0x3c45e08c5f1766 0x23325e0c261077a) (w 0x364c2d7c2cd0b5e 0x3c460b8ba30b3a 0x317e1b08357077a 0xdde2b4837711f1)) (q (w 0x46c5e0836118be 0xdfc570845a9783 0x21cc10e82cd08da 0x104c46688f7156a) (w 0x5e40bf809d0a2e 0xf4c2ce83b9194a 0x6e41608c171746 0x2742570c35d036e))) (q (q (w 0x1b9a4e8cab50c1e 0x127475f8bfd12be 0x1474276495f86ba 0x13b628d85130282) (w 0x104c5118c0f1c1d 0x21cc14a895f09da 0xef407885690f9a 0xddc235809d0236)) (q (w 0x274416680d31146 0x233447f82611766 0x46c5e08ae111f2 0xdde1de80f10e1a) (w 0xa0c14a8ccb07a5 0x23dc310897d1e1e 0x23e404e846b06ee 0xd742b488ff119a)))) (q (q (q (w 0x3c408d8bc115c2 0xa544be4377877a 0x922276c08b08f6 0x2e8c47c42498336) (w 0x1fc46d28b5911ee 0xe143ac8757144a 0x23fc466815b0a46 0x8cc5b3495f91e2)) (q (w 0x27462918fc48467 0x2432511c25d0191 0x179c1084ab59896 0xafc3948a9096cf) (w 0xef4078895e8e53 0x56c486437786ee 0x3d145d4495f91ba 0x18446994bc18372))) (q (q (w 0xe4c7808bb3181f 0x265c2dc859c9897 0xbb41988afd06c2 0x37741ae861098bf) (w 0xef4078826106ee 0x51c3d543778236 0x22c43147ab8a6a 0x24a2644c87318c7)) (q (w 0x11ac3ca4c25984a 0x3cb47c247958ae2 0xc0c17b4c9186c2 0x32561308d3d000e) (w 0x325404285b50e19 0xd8419883331922 0x2e8a64ac3bd01e2 0x2d3264bc3bd01e2))))) (q (q (q (q (w 0x278419882cd1e1a 0x3b0c59088fa969b 0x305a64cc8ff11fa 0x3262650c3bd01e2) (w 0x32542b48b4d066e 0x2d3608d837713c2 0x236c49b80d31161 0xef40788bb2992b)) (q (w 0x329e79b8b9c9933 0x23f476188f911ea 0x24c4590892c9957 0x1e563ca856c9973) (w 0x22a2661c3571e19 0x24aa422c2d5108a 0x285a663c8dd043a 0x24c4296872308ce))) (q (q (w 0x29b2665c46b086a 0xd544394a6d8372 0x336e5a6835d0e52 0x6e476582031db1) (w 0x15a45a68cdb06ba 0x2c525a6c3770236 0x336e1b08b158726 0x2de2673c3931e9d)) (q (w 0x16d47c24cf586ae 0x16d61b0870d0722 0x278467a8ce70661 0x32e44974cf5969a) (w 0xd843b08b9e9973 0x2c561308b148ec3 0x17bc1ed840b19e1 0xd845cf82e11f0a)))) (q (q (q (w 0xd740dc8f8699e3 0x1a04210864699f7 0x76c10182eb0016 0x50419983310a2e) (w 0x38bc0c781011746 0x14745328a0d013a 0x2584591898108c2 0x6dc1de80f10ad2)) (q (w 0x33f61ae82c1072a 0x2c8c08181051995 0x2c0268e2f12c2 0xccc19881db05d6) (w 0x33d467e835d13c2 0x11b472b4ccb969a 0x46c2f64cfd8fe2 0x23c44e888f89a03))) (q (q (w 0x33ec68049d191fe 0x340e67a8ccb06ee 0x134c2b48fdb1d85 0x40428a89d09a2f) (w 0x28d468583890982 0x1ba45e586c90666 0x6e426983bd01e2 0x340c68b8d0106ba)) (q (w 0xddc5a68ccb19ea 0x27454643778236 0x27842d783308983 0x3c45d18d4506ba) (w 0x16be1bb8397077a 0x15c44ab83ab0295 0x255e47c809d08d6 0x24bc485841d1161))))))) (q (q (q (q (q (q (w 0xddc2d78956883b 0x274635b8e9092af 0x3b0a5a6c5c91741 0x1db47614ccb86c2) (w 0x15a466584d30ad2 0x255e1bb811b12ae 0xddc0b98a6d1a89 0x1c17b4ccb92ae)) (q (w 0x3b2c10181ed173e 0xd8475b86e90d86 0x98482784d30bda 0x255c2d783770236) (w 0xdde1bb83971996 0x21322d7c5df14e5 0x2e74420847108ea 0x17244ad8fb51646))) (q (q (w 0x213667d8cda8bdb 0x1eac4abcdd31109 0x222444d8893112a 0x263e10e898e9997) (w 0x24c446b80d31159 0x34060a587be99eb 0x227c681c149119d 0x3cac1888f849a2f)) (q (w 0x1d9c5914d1b8bb6 0x18ae31586669a43 0x3fe2692c5db1d6d 0x2c9e0ad821d164e) (w 0x3092229c08b08a5 0x275c53547a38f46 0x13b44664d298eb2 0x13b44334d2d91fe)))) (q (q (q (w 0x222444d88951126 0x21cc69688f889db 0x1ca46654d2d91ee 0xddc6508c991a5a) (w 0x23fc3d588cc9997 0xb3c47b88f91146 0x32646508d2d1996 0xa544158e2c8f57)) (q (w 0x134c75b85c71933 0x219c5d1889500d6 0x1ae1bb83bd01e2 0x7f419981010835) (w 0x65c6e98ceb1943 0x6fc63e8fd09997 0x28044ba8333031e 0x15c420d87fd0202))) (q (q (w 0x106e3d2809d1996 0x65c6e9820919d5 0x1fc4770856e9997 0x3ba4119875700da) (w 0x4ec08081111be6 0x3afc74c89fb081e 0x15a45cf81bd0bde 0x332c68e86e90f4a)) (q (w 0x2e8c20d84d31d6e 0x1ac13083bd01e2 0x6dc1dc42338f56 0x3adc68e8ccb0466) (w 0x1ac5d1841b09a6 0x3b2a119c3bd01e2 0x4a45fe440f9796 0x6e4188876118c2))))) (q (q (q (q (w 0x1ac5d18233081e 0x1eac1de80f104c2 0xb34069895680d7 0x222444d8729173e) (w 0x106e1818b9e8467 0xafc15c8dd30772 0x1ac11981a119d6 0x1ae3d5837704c2)) (q (w 0x172423d82950cd1 0x8cc5d188948467 0x219c448895b104e 0xddc1de80f11132) (w 0x318465083d28ec3 0x1d840cb8c9704c2 0x1c24abc7ab00d6 0xf7c211844f0c0e))) (q (q (w 0x6040bd83ed0822 0x292409f8df301f2 0x7f41038333065e 0x123c0528b870412) (w 0x65c3868c6107a6 0x3c42b4895709a6 0x1eac64b8761077a 0x8ca0c0c06b04c2)) (q (w 0x1f5443988f5105e 0x2e7c1668cf5192a 0x2a4404e87ab04c2 0x1ae0c08c9700d6) (w 0x6066308f2907a5 0x34a103d019173d 0x3742069c8851312 0x34c119c3a70e52)))) (q (q (q (w 0x222444d8981141a 0xee21f6c06b06ee 0xf4c58082bf02a6 0x6843d58261059e) (w 0x3b2a0a9c06b07da 0x2dc4303cb9f1e22 0x181a394c1a10746 0x2a443b0cb9f0606)) (q (w 0xfb40a987290fab 0x1ae03587ab04c2 0x2e7c10382cd1041 0x1ac27687ab04c2) (w 0x2b841de80f106ee 0x13b44338b27111e 0x224c44483bd01e2 0x5c4119837700d6))) (q (q (w 0x34c0a38d2882a7 0x329443340d3910a 0x2834500889508a6 0x164c4c0870920b6) (w 0x8740698153112e 0x222444d88931122 0x34e3d5806b06ee 0x1dd443783b510f5)) (q (w 0x4041668981141a 0xf4c0fe8333065e 0x1ac1678dd3032e 0x9845b9406b81a6) (w 0x34e0358a910f56 0x1f520a9c6211ccd 0x1ac06987ab04c2 0x2c8a069c21900d7)))))) (q (q (q (q (q (w 0x34c44285351d86 0x1ac1af83611136 0x1ae1d583770ad2 0x1ac4c08a0d0c25) (w 0x2d3c4a388a480d7 0x81e2c98aaa81a7 0x2172119c39500d5 0x221429a8b2319c6)) (q (w 0x305c44a86210466 0xef40788bb31126 0xb3e1b083771136 0x22f21f6c361181d) (w 0x21344ad87f1072a 0x226c44c82cf07da 0xddc1de80f104c2 0x7746ee42cf80d6))) (q (q (w 0x318a229ccd707db 0x3df444084ed8202 0x114c1c98d1b185a 0x1fc43ca461386be) (w 0x16d4547472992b6 0xef4078806b06be 0x1e56310885c8eeb 0x213c1ca87671de9)) (q (w 0x24dc497892912b6 0x114c5d986130eea 0x3c403582cf06be 0x1d9c5ac4453877a) (w 0x2dac0b3841c8c27 0x3adc5e0800b0c96 0xcc410183d30252 0x34cc7a6870d14be)))) (q (q (q (w 0x9841768cd716aa 0xe5422983bd01e2 0x107603582cf06be 0x11ec42786f71105) (w 0x1454541885912b6 0x1a8455c87e51dc2 0xe240d081290dd2 0x2f2c1e98a350666)) (q (w 0x297c67881b9099a 0x3c42b48261109a 0x1ac1af8395077a 0x1dd66168e6488f7) (w 0x21643ba846b125d 0xe5420e847b0ece 0x114c167835f00d6 0xe4c5e081bc859f))) (q (q (w 0x225a20ec2ed0722 0x312c20e4453908e 0x8cc442853508a6 0x1ac1de80f104c2) (w 0xb3c1bb889b0d9a 0x2f140d08b008467 0x2f7c19981dd037a 0xd7c1ca8c170722)) (q (w 0xef4078806b0466 0xdde10485bc859f 0x8cc1af82cf1629 0x30b45e242cf80d6) (w 0x8cc035835f072a 0x21642618ee0883b 0x4ec3d283050712 0xccc15b82010342))))) (q (q (q (q (w 0x1ca42698bdf0662 0x8cc1af83950ad2 0xb3c1de80f100d6 0xe4c771413b883a) (w 0x4ea119c3d30722 0x3782035c06b072e 0x1a8c5ce413b811e 0x4f415b8046859f)) (q (w 0x32c2048048856f 0x1a1c4854409818a 0x236c49b88b11266 0x83e1078f3c883b) (w 0x22d2229c01d1fd1 0x1594479447b84c2 0x1a1e3288da08987 0x11da124c2490071))) (q (q (w 0x1c2c44344778e3e 0x119638584648e53 0x2ed23bac35b1e59 0x6e47c747ab8ca2) (w 0x1f961b78f908fab 0x18a2410c71f12fd 0x29ec73746298e22 0x1b4e32a86d2905f)) (q (w 0x3a5a168c5e705a1 0x1c2c1a2484d8e2e 0x21767d68cfa868b 0x2d2443c3091e19) (w 0xf6c0bb40b58612 0x15460ca855082ef 0x1de203ac36500e9 0x6841194779836e)))) (q (q (q (w 0x1fd638c87f49113 0x2e42421c70f1085 0xd847c248978e26 0x22960dc8f469133) (w 0x18aa3cfcfad0f3d 0x1c645b7462b8e1e 0x22f62028cfe916b 0x1d21d7c71b075d)) (q (w 0x1c4459840758372 0xaf615e850892af 0x2f72284c46d08b5 0xf74668497f80d2) (w 0x262672084a9097e 0x3ca24fdc2550379 0x93c11f4a499812 0x2a0e15f8eba849f))) (q (q (w 0x14dc36a8da90de9 0x211c1a6894b1416 0x1a8c590885f16ee 0x1ab41a98f4a9557) (w 0x1b6c33186690d5e 0x2f4c4884ae18daa 0x2c9e03588f2962b 0xd341a980730161)) (q (w 0x1cfc08e81050206 0xa544ad8c891642 0x23ec43988f90116 0x23f444688ff1146) (w 0x11cc46487be9663 0x322408f8975020a 0x138404582950e12 0x228c43988f909b2)))))))) (q (q (q (q (q (q (q (w 0x47e47e8b31111a 0x1efc143814514f9 0x1d0c50680730162 0xd4c0828103023a) (w 0x2c844318981069a 0x1afa039c8730116 0x1efc7ae87c70a72 0x283442784d909c2)) (q (w 0x26044ad8073020a 0x23ec439808b10c6 0x1ce44688ff1146 0x69c0d280b191fa) (w 0x3fc208ecb27033e 0x312c62f435395ea 0x28340808d010e1a 0x22c130898110c6))) (q (q (w 0x69c0cf811d10e6 0x4761cb8b27034a 0x14e64c08a0d1a01 0x2c9c0cf81a7023a) (w 0x1d0e28e8ecc823b 0x32443d385b50109 0x40468083330662 0x22c4c08863141a)) (q (w 0x67c08e836110e6 0x14e41cb8b27034e 0x16d659381a7033e 0x18461b086111359) (w 0x18440d3819f0a71 0x4745938a430b6a 0x14346ee411d84c2 0x16345f484fa8b6b)))) (q (q (q (w 0x1e9e5248c608c23 0x39f459048c987a6 0x14ac42349ad908e 0x23c46e98a499146) (w 0x22ca57ac8ff11fa 0x14ac44f4b3182a2 0x102c3084b6f919e 0x3c825b8c58d0d02)) (q (w 0x6f25b9cba11642 0xe541c8811f1506 0x378a5c3c11d0726 0x24344598b918116) (w 0x14ac4514bb59106 0x28345da884711e2 0x2e444574bc19302 0x23f25e9c87f1212))) (q (q (w 0x26045068bd31782 0x2e1c1af8889072a 0x3e8413081809113 0x222408f83a3074e) (w 0x2bd447d411f823a 0x47e08e811f1506 0x6061e982610f4d 0x222408f811d06be)) (q (w 0x47c5418af4823f 0x3aa208fc8fb023a 0x25c465e47a78926 0x13ac56888898b16) (w 0x6f457ac7e509e2 0x2c9c5c383910726 0x6045c3c11f023a 0xe9c29c4181823a))))) (q (q (q (q (w 0x2e1c0c083571f42 0xbe431588f88303 0x118427d84ad037a 0x14742c585891606) (w 0xa0c4ad8827108e 0x23fa315c8ff04ae 0x18ac1e98337135a 0x4740c08a83164e)) (q (w 0xb220c0c8fb11fa 0xd7c1e9825715ea 0x3a145a1858c8593 0xb24060853d0a7e) (w 0x60408f8261164e 0x374c039411f823a 0x47c162811d0a1a 0x1224058407391fa))) (q (q (w 0x3e841d3825f16e2 0x23cc0398af107a6 0x1ce08f811d00d6 0x404058ca0d169d) (w 0xe8c05a8981114e 0x14342da81bd11a2 0xd7c1e98257185a 0x211c28e8cc08303)) (q (w 0x2ed45688cc08593 0x23645a788ae8b6b 0x4fc27585b50592 0x2d40808111008e) (w 0x3b4461683b9061e 0x95c6ed8981141a 0x1ac0c0850d07a6 0x47408f807306be)))) (q (q (q (w 0x47408f850d1ba6 0x220427680b48303 0xf4c12b8181037a 0x1434039835f185a) (w 0x6f2039c11f023a 0x47e12b8391099a 0x6e41818bb3173d 0x30d420741818772)) (q (w 0x24440c083a31132 0x23443848e19043a 0xa0c0358261023e 0x1cc1b083d304ae) (w 0x82444c4181823a 0x374c1dc42c98372 0x112c05480c6899b 0x247818e85163e))) (q (q (w 0x290c373820f0f1e 0x79c1b086e909d2 0xc0c18880f5173e 0x9840c08c61099a) (w 0xf4c164811f04ae 0x606039811d06c2 0xc0c18882d10dcd 0x176c303444b86c2)) (q (w 0xb240c0844b1132 0x1cc1b083d3023e 0x6f2039c11d04c2 0xe5c1d483d31e52) (w 0x5cc08e8073074a 0x1884426407380e6 0x23fc47e88f511ee 0x396a0b9c95b104e)))))) (q (q (q (q (q (w 0x18847f5899d1336 0x21cc7a488f48303 0xb2647e895b104e 0x3cd2266c46f12f9) (w 0x13ae1f78b030a3a 0x13b614183cb1475 0x23342dac3931e01 0x18ae08e84ed07a6)) (q (w 0x213c413818111ed 0x168c5bb881712b6 0x90c34187a302e6 0xd7477f83a711fe) (w 0xf4c03985b50c56 0xe0a0b9c11d09da 0xe9c0b98c290f2e 0x2ddc4eb835d1dfe))) (q (q (w 0x13b41e985b50c56 0x266c6d54173823a 0x18841da821d0706 0x275c4ad884f11ee) (w 0xe9c3d1418196ee 0xed62da835d037a 0xa241da818111fd 0x2bc43418315051e)) (q (w 0x23e4039811d07a6 0x5ce276862b02e6 0x60675c893f1741 0xa262c68ac516a1) (w 0xa24230902d0cd1 0x23fc7e38a630302 0x3bfc12e82c911fa 0xd7c1ae833700d6)))) (q (q (q (w 0x2ecc08e84ed07a6 0x1384818428982e6 0x184436d86d708c2 0x223447a84eb0b92) (w 0x6045318841109e 0xd7c19b8fc712b6 0xa3c47e88ff07a6 0x474276806b0512)) (q (w 0x5ce47c81731766 0x16746de8b130b11 0x3d40df8e0c8513 0x386410e81bd10f6) (w 0xa0c430870913d6 0xb1408e83d304ae 0x4742868ba307a6 0x2bda147c62b02e6))) (q (q (w 0x3bfc12f8b710512 0x47428680731746 0xa3c1e5835f02e6 0x5cc60b806b11e6) (w 0xd742ca83d280e7 0x1cc1d28a3f023a 0x4762a0858a80e7 0x1afa0b9c2ad116d)) (q (w 0x1e942b787f31416 0x28c4bf8a6511e6 0x9dc78981130342 0xbac1ca83870712) (w 0x754765832f0666 0x1cc0b981b9116e 0x3c4c089428986ba 0xccc1c380e704ee))))) (q (q (q (q (w 0xee445b81d5065e 0x6e41448f93033e 0xd740398173036e 0x7543298a1a82e7) (w 0xa3e175800a8513 0xb260f186550be5 0x245448982cf121d 0x65c75c42cf9232)) (q (w 0xed63d28bc512c2 0x13ae5d08b731e65 0x39a2276c14716c1 0x17245ce895b1d6a) (w 0x234c62c88788b2b 0x1afa2f9c8f90b2a 0x19a423085870a3a 0x17244ad8827109e))) (q (q (w 0x17cc47a88f909a6 0x1a8c3108e928be7 0x6841da88f28c23 0x184c49743b59956) (w 0x374c309c95b0fe2 0x22dc76f83b5122e 0x22421dac17300e6 0x329c491891f1556)) (q (w 0x18ae4ad8841108a 0xd3426c84e113c9 0x223437a86d70542 0x172479b88ff10e6) (w 0x2104427862b11ea 0x23f42f988f912b6 0x1b4c45b42a19bba 0x6940d382a1069b)))) (q (q (q (w 0xf341e783b5033e 0x245a0b9c07302e6 0x3c1c52d43b59a42 0x17ce643804689b3) (w 0x1cc315d06b116d 0xb520b9c1730f1f 0x39ac37c86f50a56 0xab46ee42d58dea)) (q (w 0x21161c98fa08f47 0x22dc3d18af107a6 0xb3a448c07302e6 0x184c48b42cf98b6) (w 0xb3e76182b3059e 0x260445380b111a1 0xee405a810118b6 0xacc1538a45059e))) (q (q (w 0x24a43b38ac88163 0x213c2758917126e 0x185a167c95b1972 0x167c16786138ca6) (w 0xb3e761825104be 0xb3c0f1865504f1 0xee419b835f04a2 0x2c60588af107a6)) (q (w 0xb3e15382ad1ba2 0x2bc41e983a71f41 0x22dc44880b1059e 0x22da058c17300e6) (w 0xacc15042cf80e6 0x1cc45b8a45055a 0x22dc1568dd30162 0x165411e42a180e6))))))) (q (q (q (q (q (q (w 0x1634767813e847b 0x8f44698b608b1b 0x404088858d09a6 0xa0c1dc830f016a) (w 0xd7c15382b3055a 0x291415680b11ba6 0xa840398891116e 0x404276423d82e6)) (q (w 0x6f41d180b51162 0xa8408d823d117e 0xc5415682b3054e 0x2c42b48173077a) (w 0x2d60398891116e 0x1afa11ec4eb1971 0x162428e82a196f6 0x2c447e823d09a6))) (q (q (w 0x5cc05a83d3066e 0x2c603988b71dbe 0x143445b82b512b9 0xaec4f488b6816b) (w 0x1cc0b980b1016a 0x29ec1c88d928163 0x5ce38682ed116e 0x1c3211eca15116d)) (q (w 0x8f4172832f04e2 0x8f603980b1116e 0x2dfc4b1819b1151 0x66c440427192c2) (w 0x13ae591855f0ece 0x134c5a087431de9 0x172447b88ff09db 0x2dfc451458d969a)))) (q (q (q (w 0x17b448c459591e6 0x11e623c87c48e87 0x256c3f8855f10e5 0x1d0c2ca819b11e6) (w 0x9c4487455f9d86 0x13ac48b42719246 0x3b0c47c82710abe 0x9c64ad87f10d06)) (q (w 0x2d0457080af031d 0x209c47b88730296 0x2604506895b1082 0x63c057884c89d7) (w 0x224c0a386211682 0x23342758867110a 0x2604506895b104e 0x13b447b44eb8b92))) (q (q (w 0x23fc47e85c909d6 0x67c0d388f511f2 0x392c4ad884f04e2 0x2c40398173116e) (w 0x65c0d0869084e3 0x3b7c13888f9034a 0xf4a138c073116e 0x22a211ec271047a)) (q (w 0xcdc5a6818116fe 0x3b0c1da8ec3047a 0x13ae83783d2876b 0x3ffc0de82430369) (w 0x1abc2ea85d31646 0xd743c886db0302 0x2104275833706ae 0x245a0c0cec312b6))))) (q (q (q (q (w 0x22dc1da8181193a 0x606761827100e6 0x24dc48c85ed1245 0x3b0c05886830302) (w 0x12f427d418191f2 0x1a842c48b0313e6 0x1be437a851d1eaa 0xed646d89290c42)) (q (w 0x8f419b858d11e9 0x213c1388e4b076a 0x22dc5bb89d712b6 0x604058807302e6) (w 0x8f419b858c876b 0x392c1da89371246 0x1cc45b895b109e 0x86427541818302))) (q (q (w 0x1cc45b81810433 0x17420c0c8f904e2 0x8f652281e30caa 0xd7c1e987c90e19) (w 0x392c138823d0302 0x2c40398173116e 0x52479d40738f1e 0x5ce31182768163)) (q (w 0x25d45a781470365 0x1bca0c0c7090e72 0x11e20d9c6ad0a6e 0x220a11ec1b508e6) (w 0x6e42ee4271811a 0x11ce14a84cc876b 0x234223cc35d14d9 0x14ac61744cd962a)))) (q (q (q (w 0x13b60a3838089d7 0x249a239c08b08e5 0x157e45788d9181a 0x21ba2c6c2831bcd) (w 0x1656467889f1722 0x1ca2e8c35d0769 0x30f45cf45d3872e 0x124624882788bab)) (q (w 0x1cc1d483b51a85 0x23d21dac5d3059e 0x3b0c47c88fd169a 0x21cc0a58c588bbb) (w 0x1774348c19f034e 0x174c1da833706be 0x23d42f688f2876b 0x23e434186ef11fa))) (q (q (w 0xdfc10981728bbb 0x40446687090e72 0x7545d48333059a 0xd7c1d481bd055a) (w 0x167435885dd1d86 0xb3c1da8e4b0d22 0x6f21bfc0730ba6 0xdfc1d283a91d7a)) (q (w 0x2d921bfc2cf00e6 0x6fc77d43b58202 0xdfe3c7837e8ba7 0xb3e1bf8edf059d) (w 0x19a1bfc2290379 0x27c81945dd83aa 0x29ec6b38e4e8bdb 0x1674599469185da)))))) (q (q (q (q (q (w 0x2bf2356c2ed16d6 0x195a379c2ed15da 0x400444a4743884a 0x256c3d78c9d11d2) (w 0x36bc6a34767859e 0x1ebc31487c71802 0x222c7e3895b14c6 0x136c2a389451282)) (q (w 0xb3c3b384df09aa 0x20c468345478ad2 0x1c323b3c10f14be 0x14740b085170e86) (w 0x2f6459188ad120e 0x3274005893116fe 0x250a3a1c5470ece 0x34123c7cfff1b72))) (q (q (w 0x147445689070f4e 0x2c8c5bf8bd90b26 0x24b4725891d124a 0x1d0c64e89311ea6) (w 0x237c14981d08e87 0x23e4167895b116e 0x23ac30888e683a3 0x3d9c426461191de)) (q (w 0x1a8c0a98629123e 0x54e26d84d50d9e 0x54c47b86211df1 0x256c41387af1b5e) (w 0xb3c725861111fe 0x74447c895b109e 0x5845ef41538e86 0x1d9c45b800b0d5a)))) (q (q (q (w 0x54c38686910de6 0x351c4a141538a8e 0xe20e8c4b90f8e 0x54e0a98547859e) (w 0x2c3c63b87030a2d 0x2dac1c7859d00de 0xb3c46f461185da 0x184600486108c53)) (q (w 0x1a463148749116d 0x23e2367c3510975 0x30fc34746918d22 0x1474292883511c2) (w 0x11ac2c98fb316ee 0x23ac0ea8f7911ce 0xb3447288a1037a 0x8d41c782ed0b3e))) (q (q (w 0x228c2928b588e87 0x351c549479191e2 0x327426d88a316b2 0x1ebc3f883c50696) (w 0xe7c3a1894312b6 0x1d0e16783a10736 0x2d345ce834b03a1 0x1d0e3a1854683a3)) (q (w 0x1e9e32982392011 0x1d0e348874302a5 0x2c8c238847503a1 0x1fc43c841d19f6a) (w 0x151c0b0816712b6 0xcdc7a044718e86 0xe6c1cf83c5037a 0x2c44682eb077e))))) (q (q (q (q (w 0x1ebc46f81d109be 0xe447a82cf12b6 0x11c43488153059e 0x8dc175838e82a7) (w 0x443a3810c83a3 0x2c2c6f18b61142e 0x260450688f11146 0x43604190548023)) (q (w 0xcdc14182770666 0x25ac0ea84bb1286 0x54c47c4471846a 0x1c841e2415391fa) (w 0x12ee1778d2288eb 0x22da348c6110d59 0x11c472644af895e 0x93423888fe8e43))) (q (q (w 0x1c8459184db1146 0xb3c25788df12b6 0x14843e3424d8d22 0x23fc29182a088e3) (w 0x93434884af8742 0x27c6df424d91e2 0x15a453282a08d23 0x12bc00582eb196a)) (q (w 0xa860a98ba3049a 0xa82257c1d10015 0x8fa150c15320d6 0xe3c128906b1746) (w 0x9340a982a105da 0x1d9c367888e8543 0xa84470800b20d6 0xe40a982cf049a)))) (q (q (q (w 0x2cdc4d9424d859e 0x252c28e8461154a 0xa8642f8b231f6a 0x1a7a2eec2b10bb9) (w 0x9e2367c2ef1096 0x193c158872183aa 0x12bc2128bdc8e87 0xa2c10d41d183a2)) (q (w 0x86e45b88ff1286 0x1a40378c9304f9 0x1d1e327800917ba 0x1b5437a85c70cf5) (w 0x17fc1758aca8cf7 0x1a8c37889270016 0x213c40b82830cf6 0x2ddc4a184611082))) (q (q (w 0x104c591896112b6 0x54c32786290a2e 0x38222ffcb75049a 0xbac2c9851d102e) (w 0x24d44958b2316ee 0x1d1c2ff800b1246 0x18a412681530436 0x17fc0e8821a8bff)) (q (w 0x1bda0e8c629049a 0x23fc79b8daf0f1e 0x256c42787af09b6 0x7460e88629116e) (w 0x164c28e8c3f1a09 0x23ec79b88f7108e 0x86e12688ff11ea 0x12bc11b84251eed))))))))) (q (q (q (q (q (q (q (q (w 0x9342cf821b03a2 0x205c10388e683a3 0x2ddc150851d106e 0x23944758b2310be) (w 0x164c3988458840f 0xb3447a88fb0d1e 0x13f4026806f071e 0x124c25484ad0fae)) (q (w 0xd3c0058943050a 0x145c62488530696 0x147421a88370a2a 0x2c8c4b0898110be) (w 0x9340e888b7040e 0x54c15082cf02a6 0x2f3c47b404d83a2 0x327c42c859308c2))) (q (q (w 0x36cc39887db1526 0x20dc1e286d10696 0xa0c142828b0f5e 0x228c4a1895b10be) (w 0x13f41d088f511f6 0x22dc46f84db09aa 0x74412682cf009a 0x1360a9906b02a6)) (q (w 0x33820e8c0ef1755 0x13401c42079096 0x1ab4005404d859e 0x145425180390437) (w 0xa86126804d059e 0xe410d84a306a5 0xb3c150824d009a 0x2e8c3088cb48437)))) (q (q (q (w 0x13410d803905da 0x54c83582cf02a6 0x86e29a8846809b 0x594126c1670015) (w 0x23c429288a28543 0x2c0b083539646 0x57c1a94459809a 0x140a1a9c04d08b2)) (q (w 0x14945b087e901b2 0x23c445189810022 0xc5400581610023 0x135426f804d0282) (w 0x420b0c35309b6 0x50418a816102be 0x136c26a84df009a 0x4602682a106a6))) (q (q (w 0x41ac0a0875519c1 0x5840758b8282c3 0x54c8358011009a 0x304407684a68023) (w 0x4402682ed0e9e 0x3c5a0b0c5470b3a 0x934026435381d6 0xd4c167803902c2)) (q (w 0x4602680110b3a 0x460088ba302a5 0x24a2026c5931b95 0x265c5aa41619746) (w 0xa04102837e849b 0x18e45f6437f84fe 0x8d41c7445987b2 0x285450181bc895f))))) (q (q (q (q (w 0x14961758cb489bf 0x1bd22a3c3dd199d 0xa0c13c45ff93a6 0x18a67ad8ae88c23) (w 0x20231cc3dd1881 0x1a8468f467b84b2 0x3bd447f46ad866e 0x3fa368c8f711f2)) (q (w 0x3fe09b813d0616 0x2302378c63317c1 0x1c3c49847479072 0x2cc448647678e2e) (w 0x1c3c388892e8f1f 0xad457884de8f23 0x1f26041809d116e 0x140e3f3815b0a05))) (q (q (w 0x3e0a3edc71110a1 0x8847e947e79316 0x23c67e856e8443 0x1aec5dd483188da) (w 0x212e1608e769073 0x1c32428c1c913f9 0x11b44d548538042 0x20fe222883e910b)) (q (w 0x2e6a1c2c5030709 0x5443f345038bce 0xdc45758e768fcf 0x1d9e3b389369123) (w 0x38ca44ac2ad1ced 0x3e6c43b48bf811e 0x134c5eb48c18336 0x236620b8b3a91a7)))) (q (q (q (w 0x249248bc4851715 0x241a48fc9290e2e 0x1a02493c90b0e2e 0x1c5c48e492f8576) (w 0x11bc440491d9242 0x11bc39a49378e2e 0x3a745ca86808e6b 0x1d9e3c88766927f)) (q (w 0x16524a0c1491a4d 0x233c46e889f18ea 0x3adc2f38cda8b2b 0x24943fc8d74928b) (w 0x258e04e88508ff3 0x16be32681b70b5d 0x1f3e32a81d90f9d 0x2a4bec6551d59))) (q (q (w 0xd0c57d497f846a 0x12fc2658ff09317 0x309c40189189337 0x26ae389806a9007) (w 0x262a4d6c9f71dd1 0x1d8a4e9c7b30b92 0x2f8c43b49f3840a 0x240445389111226)) (q (w 0x27f63ab8ee893ef 0x6fc13d4a038f5e 0x64419182830106 0x1ee44ba879b0792) (w 0x3d3c184833084f7 0x38fc1994a3b837a 0x29163858a3b03aa 0x29963e58d090379)))))) (q (q (q (q (q (w 0x7545cd820900cd 0xa02532c70b14ca 0xbac195800b004a 0x2a4e0128f7094db) (w 0x3052555c70b1ee5 0x3eb449a4ac58e2a 0x24b638e8713125a 0x22da49ac2570f95)) (q (w 0x9f445b4ac986fe 0x2b46041808f1597 0x34e2570c5e71af5 0x36145704aeb86d6) (w 0x3eb40dc85e706e2 0x162257acddd15db 0x6941b984f31b02 0x3a8c4e4868095f7))) (q (q (w 0x81457349c995ee 0x3cac33f8ea51f2e 0x190c31a859d0bb6 0x1c5447f4ae79cda) (w 0x34cc01c4b0b91be 0x13bc6978b0a962b 0x113c03086189663 0x29c018800b0846)) (q (w 0xb9417481eb014a 0xad415d804b037a 0x179c1f48b31058a 0x19f45fa86770b3a) (w 0x2bdc56a8e6d15ce 0x13cc277869d0d32 0x230c7de8a3280c3 0xb4445b809d1f76)))) (q (q (q (w 0xa0c2798659056a 0x33bc31a867d1616 0x2b5457b8e6d0b3a 0x190c7528b0a8d3b) (w 0x2b5434e8bf50bb6 0x13bc697869715ee 0x2fcc3ef469d80c2 0x190c3404ae78d3a)) (q (w 0x2b5458583d1188e 0x15943718af70b16 0x6f41c982f29663 0x1b9c2f38b0b0606) (w 0x2c6c0444b319662 0x27446688f70296 0x2c3c5858cc1033e 0x192c32788b71662))) (q (q (w 0xb34077856515ce 0x18434e869b0fbe 0x2c2a030c4ef1a5e 0x1aec077c1bd0582) (w 0x34bc03086dd14e6 0x2b5452b864d09de 0x18436e864d15ee 0x19dc32180ee8d3b)) (q (w 0x3be57b8ad51caa 0x7c437986cf0225 0x24ba0f8c0450422 0xcc09146438c86) (w 0x85c29b80f30f8a 0xcec14386fb036a 0x3f743c08a0b0e96 0x7243ac875b135a))))) (q (q (q (q (w 0x187c7dd88c30322 0x7c4340800d16aa 0x228c0f982c11522 0x23d444681bd10e6) (w 0x27447f864311ee 0x1aec3508b1f033e 0x193c45b870b0b3a 0x2b546608b0b0856)) (q (w 0x1a74077870b15ee 0x13bc69784f309a6 0x18437086dd0d76 0xce03086dd19de) (w 0x3ce2030caf70b1d 0x17946bc40ef8c96 0x27540de40f382ee 0x18d433e82bb07a2))) (q (q (w 0x18407780f307be 0x107a030cae10c96 0x1aec0de40ef8576 0x20e40de40f38fbe) (w 0x3bc079859d0247 0x2b8457b8ea10aca 0x3a82030c03300c2 0x18601980610e16)) (q (w 0x3be35b89c11a5d 0x1b9437586bb19e5 0x5dc71185e504b6 0x1840778b0a83e3) (w 0x20c3be40338066 0x1904184894c80c3 0xf3458540ef977e 0x1ae4374858f01de)))) (q (q (q (w 0x34a077c03309d2 0x134424985951462 0x267c3e480fd116e 0x186420984270012) (w 0xe9c51c82510b3a 0x15f40de8fbb0726 0x122423083dd0aca 0x2bac02b8bfd0e1a)) (q (w 0x19d43368b17183a 0x3bc5c48bbf0dca 0x2c2c01984e90d72 0x13a40778b89177e) (w 0xce47d80330d72 0x1a02077c6b9162d 0x2b540f843d195c6 0x1f7c7368af713ce))) (q (q (w 0x1adc2a785530a82 0x15941e689ce83e3 0x7c458585e50dd6 0x39ca215c8fb0066) (w 0x1aec570842b20a6 0x7c458585e50dca 0x8a215c8fb0066 0x6f41c986b917fa)) (q (w 0x7c45858ae120f2 0x15822cac03311f6 0xaec41f8595074e 0x2c2c83c8ae1037a) (w 0x2fcc47d803303e2 0x2354602889e8ac3 0x8744824595919e 0x275c2498383070a))))))) (q (q (q (q (q (q (w 0x3ea416687590d3e 0x2742ca8faf160e 0x2b7407983a70726 0x39b43278b13116e) (w 0x2b8421585610c96 0xcc0f88b0b0a3a 0x2c040de40f391f6 0x212c3ef86bb0dc2)) (q (w 0x7c4585870d1cda 0x15cc2c084e911f6 0x3cc672803301e6 0x33b456e40338066) (w 0xcc3418fad19ca 0x161c1ee8bbc81e7 0x7c62b2864b1d42 0x1a021c2ca0d1dd1))) (q (q (w 0x336c3b0442b879e 0x8c6628aac8ac3 0x7ac05380310016 0x29421586e30ac2) (w 0x11f458f88890096 0xfa466984430842 0x7c427484ef197a 0x193c5768afb01e6)) (q (w 0xcc341864b0c9a 0x12e5f985651f5a 0x181a053c02703dd 0x34945fe8b9f060e) (w 0x16845db40f386c2 0x2b5457581bd0c6e 0xff433f84471caa 0x5dc7d685db0faa)))) (q (q (q (w 0x9446ee8fb682ef 0x5dc0f7802704fa 0x9020f8cfad1daa 0x19c13c82511bba) (w 0x7c67d68ed503e2 0x108623e866f17c1 0x2e8c215c57b0dd1 0xf4c0cf83b90622)) (q (w 0x1a0c0f882371f5a 0x2bb40f745618066 0x158471b827d004e 0xcc3418177188e) (w 0x38dc6ea827c8ac3 0x18dc11686790b03 0x1a0c0bb81f10ac2 0x167c21041778066))) (q (q (w 0x7c633e83fd0cf2 0x161a2b0c41711ed 0x2bb45bc45958fda 0x181c01146358d06) (w 0x1a0c57682610c6a 0x2417b8f048c6b 0x5dc5588f130146 0x22dc15a81bd0726)) (q (w 0x2bb40d381a50c6a 0x10ac83546358d06 0x27646f146438622 0x23c445188cd0ffe) (w 0x18d632186348cdf 0x1a0c69280f30c9e 0x3eb454883610066 0x15ec60b40f3833e))))) (q (q (q (q (w 0x251c7dc40f381e6 0x3cc7e04643831a 0x8c33783611522 0x3eb40cf8261013a) (w 0x78c31a404b8096 0xd8401986830cb6 0x22dc15a864f02ee 0x21746ed404b8096)) (q (w 0x1a0c57a40f38726 0x12e02580338066 0x5de47f871111f1 0x1c4431ac39711fd) (w 0x23415189ba8cdf 0x135c26e87c68d3b 0xcdc141834c89bb 0xd361e38fcf078a))) (q (q (w 0x1b3e1ad8ec70dd1 0x1f3c27786b31bf1 0x1712359cd0d06ca 0x14842b746e38b42) (w 0x147477a46fb88c6 0x1d863278dc28e97 0x44a3e4c1631ec5 0x1ef23f6c0050012)) (q (w 0x2cf23ffc4b101ba 0x11d439848398c9a 0x1643974475a02a 0x9ac13480d5002e) (w 0x1d5c4a98ee9031e 0x19046ef483f813a 0x24be0a08f629113 0x7742ef8363195d)))) (q (q (q (w 0x253629a8d1e928f 0x254e5fa825b1071 0x267e3dc8a011599 0x26ee0c3893b027d) (w 0x33a4e0c0091e39 0x4be03f8187025e 0x273e32982371565 0x3122024c40d0091)) (q (w 0x163a38dc3510e36 0x1ca4eac1a31686 0x24b449940739486 0x29b4199492d8e32) (w 0x194c11b81d5065e 0xbac072838e9267 0x295e1758f749463 0x1c2c55583271edd))) (q (q (w 0x5940748e4094db 0x2ab61b283309523 0x159a078c0f111c5 0x1c2c0f84ab382ca) (w 0x8427c41f18aca 0x20c04e8ac8959b 0x18f433f4ac98e16 0x1ba231ec70b0bce)) (q (w 0xeb468a4ae18612 0x56c0a48a9c95c7 0x2b863618ae0953b 0x2b9e12b825d019d) (w 0x18f631e8579162d 0x19dc33c85791a1d 0x24a2575c70b0bce 0x256401c4aed8b26)))))) (q (q (q (q (q (w 0x97c380863d15eb 0x18f63b488df1456 0x6f257dcaaf0379 0x2b8657d857315c2) (w 0x15d423e848318dd 0x1c2c5758ae11112 0x18f43b488df1456 0x18f646f871f11f2)) (q (w 0x22262ed8cef1775 0x237c38a863d11fd 0x172e2e586308c7b 0x18c646f871f11f1) (w 0x13a438aca2b11bd 0x18f466044e98ed2 0x13a43b4857f0b0a 0x1d1e41487468aff))) (q (q (w 0x1b1a414c54119a5 0x2b5438a4a2b8aa6 0x6a45854ae18ed2 0x1b744e480390362) (w 0x35c431f8aaf19be 0x2b842a9857f0c7a 0x1da438a84f31616 0x3a142c541a989d2)) (q (w 0x6a60d4863089d3 0x3a8436f86ff07a1 0x6a431e8a2715ee 0xf4658586c10d86) (w 0x15044f38583196d 0x18f404e862a8aff 0x17946bb462b8c62 0x1c542a4854507be)))) (q (q (q (w 0x151658581a90c62 0x1da42c38d7d1d41 0x6a4585863d0a8a 0x3a7a2a2c7150c62) (w 0x161c2c486c10912 0x18f43b480391d42 0x18c42f381a91616 0x34442d045498e2a)) (q (w 0x179c516864d175e 0x15841e889dc8d87 0x6443ae89cb08b6 0xdd43408fbb08c2) (w 0x2c5c37586ff040a 0x140c2f3862b1a22 0x18c438a85450a92 0xe21e8cb0b0352))) (q (q (w 0x289a2a2cb0b073e 0x1da42a281bd0612 0x6a4318871507a2 0x233a0d4c63d1616) (w 0x2f82069c0d30c86 0xd121e8c615087e 0xfc070454583aa 0x14ac3f3403f93ce)) (q (w 0x2ac46038eda8a93 0x1a1c4bb80691ef2 0x8dc2b2870b0b36 0x18c611688148c57) (w 0x18f63858a1504fd 0x116a0c4c1bf0311 0x8b45dc46438ac2 0x19c05147158e16))))) (q (q (q (q (w 0x3e0a3b4ca5d03aa 0x69458047e78a56 0x398c47a48158ace 0x38b40df85c70b4e) (w 0xf84046829504d6 0x26364c688cc9393 0x199c151839511bd 0x22dc4c68a1d0c3e)) (q (w 0x104c20b88f71392 0x234237845d08b6 0x378c502893c931b 0x6a446f83bb025a) (w 0x41c5b049c982e2 0x69c0d08c8d1006 0x27241cb83d30176 0x20bc14482031186))) (q (q (w 0x5240418279037a 0x41e11b865304fa 0x295c7f8852b0d59 0xe7c0f788df11fe) (w 0xbc407681b70726 0x3fc40f746ad846e 0x1ab408381b90622 0x2c178859b01da)) (q (w 0x8dc13e80a104f2 0x13f432985ed1cc2 0xcdc4db8a04820f 0x378c3ab87af078a) (w 0x237c2b38221111a 0x3774461870d0352 0x167c6ec81e30b66 0x20c7308149020e)))) (q (q (q (w 0x194c13e82790bda 0x250a083c4fd046e 0x346437544fd8352 0x105422d46ad8666) (w 0x36c437c8ad11906 0x213c141829d052e 0x256c4a187d70f72 0x22dc11b89810e12)) (q (w 0x2b1447b864b0a76 0x23c432c851d08c2 0xad473883d2852f 0x6f214ec64b046e) (w 0xf4c33c89c9841a 0xe4c59a8c5115e2 0x49c47e49dd9746 0x39b433686e50d32))) (q (q (w 0x23fc49d851d13ba 0x6a414b88de824f 0x23fc2ba8583024e 0xf7c25f84cb13ce) (w 0x2b746da88a3088a 0x23da093c48910e6 0x1b945d985c71682 0x23ec42388fd15d2)) (q (w 0x23e4265851d1336 0xa4c08388b6852f 0x2812083c8f90506 0xf0c2e383370dda) (w 0x1c2453187b90cd2 0x23e4388810710c2 0x1b42083c8ff077a 0x147414b810716f6)))))))) (q (q (q (q (q (q (w 0xf7c2658db51146 0x23e43888add11e2 0x23d2083c9e711fe 0x1c3447e865100aa) (w 0x298c33485c70dca 0xa5e47c846110c2 0x23d46c784e11699 0x213c5d986f90dee)) (q (w 0xdc444688fd12b6 0x6f419b81f306de 0xa5c1418af107a6 0x132c47f87db11ee) (w 0x1214742839313ce 0x160c2ba893b0a3a 0x23e43888ec111f2 0x41a14bc54f11fe))) (q (q (w 0x118426283dd07b6 0xa5c46f8ec10aea 0x6f2083c3db024e 0x9e46ec85b318e6) (w 0x23ca14bc23720be 0x23e4388806b00e6 0x374c1d5850d11fe 0x8c7ce8197116e)) (q (w 0x4444e140738072 0x1ddc09a436f8076 0x9dc2f388ba8787 0x28141418211018a) (w 0x1ebc1e283c7066e 0xac012818d0eae 0xec1b783c30202 0x5f40d488df037a)))) (q (q (q (w 0xe741cc817b0716 0xee4ef8141072a 0x26020bec5230ad9 0xf0e506836f8352) (w 0xea25fc03b00e5 0x3a14066403b82f2 0x3e407b8119004a 0x1bac09f813d0412)) (q (w 0x5e601e819506ea 0x163c0128183018d 0x3e407b8e850232 0x24f40c844c5832a) (w 0x4fc0ff8ac90997 0x6e40ca8101098a 0x131677881a9007a 0x3a142c78183019d))) (q (q (w 0x4dc09e80f9040a 0x8c0bc8a05098a 0x3bc446f803d032a 0x60e30088f882f3) (w 0x4bc15782c3116e 0x15e42798b4311fa 0x3bc446f81790ae6 0x8a0bcc1951186)) (q (w 0xec0bc44c5965a 0x5e60118551098a 0x8c0b18567097d 0x27c225fc179032a) (w 0x40426540b7816e 0x6a409f8137066e 0x20c011839511be 0x60e2738182898b))))) (q (q (q (q (w 0x81406788b711fa 0x4f403b809f06ea 0x237c46181190016 0x3dc07c8023072a) (w 0x132e0ca803d098a 0x60c0678411103d 0xdd4102820d11fa 0x9401488b7027a)) (q (w 0x131407c84cb0142 0x237c01e81951186 0x1f1a0c1c023072a 0x1b643d784b9107e) (w 0x13d447e8a050792 0x147447c81b1025e 0x1184233846b08c6 0x1ff442485710ada))) (q (q (w 0x5e44798195148e 0xe5446f81a90372 0x4be26984bf0046 0x12e62ef864d0cfd) (w 0x1a0432583a10c8d 0x13da262c1b70cfe 0x834205813501f2 0x4c405b84c48997)) (q (w 0x6545c284cb0422 0xdd45b34131807a 0xa0c14988f90262 0x9401388b7025e) (w 0x237c01e81790142 0x4c625f8023072a 0x131603f8481019d 0x19fc02f864f0151)))) (q (q (q (w 0x3e427344e1819e 0x255227bc195016e 0x171c26586db0202 0x23f450284f709c2) (w 0x5e40ca84c509ea 0x8c1ca81a9007a 0x4c42698083097e 0x281432f44cb8306)) (q (w 0x23cc03f84f511fa 0xe5446f81a902f2 0x23e40c184d30046 0x3f3c45b44e18996) (w 0x1ff400587b9013e 0x118405b8bff01ee 0x132c47c84e1019e 0xf40bc88f3032a))) (q (q (w 0x8c1ca88df0352 0x60c09884d3097e 0xabc09788b6816f 0x2de0c180b70506) (w 0x5e4097cca911e5 0x271c01183950352 0x8c1ca88df0352 0x1bac50241318506)) (q (w 0x171c0c1c8df1042 0xa4c4108669066e 0x84225fc8df0352 0xffc0eb8031024a) (w 0x3dc1ef800b080e 0x197c47e44cb81f2 0x132c09f833706ea 0x1ee40d484bf116e)))))) (q (q (q (q (q (w 0x2ffc3fb8a630ffa 0x8c1ca88df08c2 0x132e27a901c897f 0x2ffc3fe87b9097e) (w 0x314230807700fe 0x23cc0ca8131019a 0x237c0d4803d02f2 0x4c605b8023072a)) (q (w 0x12fe46f81a90995 0x3ba445b864f06fd 0x4fc09b81ff0202 0x1ff43dc8975097e) (w 0x11842738bff01f2 0x23e40d884c5019a 0x5e447981950262 0xe5446f803d0372))) (q (q (w 0x11c2098c0b70046 0x14c06d815d0e5e 0xc84191856f0026 0x5b44e28191031a) (w 0xf143d787b70eae 0x33426d84d508c2 0xdd4102810111fa 0x230c09f8137066e)) (q (w 0x23cc0ca817106f6 0x237c0d4803d02f2 0x134c05b8023072a 0xffc01840138262) (w 0x1dc03f800b07be 0x49410281ff018a 0x3dc07c803d032a 0x84403f8af880a7)))) (q (q (q (w 0x280c0c140c5818a 0x3141578209116e 0x4f408081190056 0x65427388f900a6) (w 0x2dc01e8023072a 0x3dc07c813109a6 0xb420840538026 0x1fc09e800b07be)) (q (w 0x31c102820900ee 0x3e407b8053019a 0x2dc09884d30026 0x8c596803d032a) (w 0x14e1848d868027 0x1de310839f11fd 0x188403b895911fd 0x1bac279888c80ef))) (q (q (w 0x2a8a03fc3370682 0xa41f540b786d6 0x3f6c3cc863c818b 0xe4c0de81d90f9e) (w 0x33a45d740f79dbe 0x9e2092c70b0bc6 0x22dc40c82831b1a 0x16cc3a488611286)) (q (w 0x14c0d488df0b62 0x166c47b80770722 0x8c0dc8dd70b22 0xce429b8cd88263) (w 0xa7c59786d10dea 0x256c4a187b9109e 0xe7c45188ff0e12 0x6f459680770486))))) (w 0x23dc36686590d06 0x17f41098dd880ef 0x21844a188190506 0x16d8c42)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,220453289410566),(7,479173073410974460017327329520702634205198),(8,614087780911355058662230925409),(9,100066095472785),(16,123160269013145),(17,1523894),(25,9187564039925564661889),(26,1139543212648267957),(28,1573050),(29,102814874558617),(31,344403144344318552367708622395994472128657),(32,954875282531164297),(36,977373488317800582),(37,9187564039925564448897),(38,13355960682153648021546),(39,83021718044686),(41,16712007861),(42,4722911480553876881456),(43,1121530462734917785),(48,130853493915663),(51,1071953480082833547),(53,869295341987176495),(57,122058274218137),(58,9335174024610325127337),(59,41377150573751656209253508149160714295),(63,9187523507520327327799),(66,623997044361407791257462661287),(68,1414189110826254383),(72,1089998668676251814),(82,11678122127),(83,1035927981128999055),(86,626472924550591456755938697361),(88,3948013103322346209294),(90,8892199938872944361518),(91,1121529913448865973),(95,1121528812863299737),(96,1013431976714248337),(97,596754504224666594391851450513),(98,13423403151),(105,1288149352678916118),(112,534854176828936409132123234440),(119,1121529912375287977),(120,67708074011067850603102255),(121,9187568552321285054647),(122,12282405030),(123,9187518986336702202031),(127,534854175943384603354314457224),(131,1013431426489131195),(134,10134610048),(138,1058469622188753101),(139,13577312604388663763017),(142,9335065933273680707744),(143,9298280515572252205233),(145,75264598474125007253766312),(146,1121523315976691881),(147,8892344074954224500923),(150,1139547611231748280),(151,1585390222727585880),(152,9187573050422616039537),(153,1008926170479853643),(157,1360149213027319825),(161,4381495706021261492624337325392006),(165,12483526683),(166,13651113095330943262770),(167,576524531696156722),(169,614090803521227667738425557089),(171,66498779112442267255906444),(174,27202970889757340920266758),(176,1117025213638180970),(180,102265051635847),(181,128646820257835),(182,4685669948539124559241065026830401),(185,6494042137350181486614),(186,134702188298408),(187,16913399937),(190,12987084357369814802520),(192,828762945340530717),(194,14832279698),(196,166037463359530),(201,1771099121151069306894),(212,1572993),(216,132503232192657),(217,114852675792889122365546525),(218,222104838832168),(225,31131758528153741401669642),(230,4612203994514123972650),(231,623997044324505297010300420268),(232,116010826260627),(239,222654258888719),(248,616567288468599684212614488240),(251,576519582752784426),(259,599232500034115663481835536518),(261,9187577560622870315190),(263,128103306305670),(266,8966189605742276034694),(267,32340684347767820887670790),(268,869295345141809309),(269,563016481593106461),(271,15533207919153485086776),(272,576496490122526745),(274,173174826385422),(281,869297544769044625),(286,34155253821937817462571025),(292,12483534993),(294,76171477315281164759916679),(295,1053939631262097546),(312,138548129792015),(313,12081045672),(317,8782872670736650212201589620793366),(324,8670811988390934077609),(327,842273747645841542),(331,596759038692830533901805322415),(334,8892389095555858817184),(336,120409073868934),(338,4722884455657577725994),(347,4381495706021814894946548746158214),(350,9187564047073665196177),(356,74962256293718160435437736),(359,1117014766332076160),(360,75264524651099022461124785),(361,8892344075504718160017),(362,7707939644315490162491626085097580),(364,9150404801458388541468),(366,1071985917487882413),(376,1094477525197996179),(378,8929066404872709161106),(381,34456525915544701768908806),(382,626472924366146514227314466984),(386,116560246309013),(398,238047421874214),(415,864793944402690076),(418,8228076619823022727334),(420,1441222253865246745),(422,11806956639301940420673),(425,133605830647955),(426,70375254458385),(436,106115288629401),(439,3506368),(443,8781690634856362746022),(444,1116998273120706712),(446,9150639005139001606187),(447,71937986182618902122774670),(450,28790087702),(454,9298240007917839073450),(470,1085495617529675945),(471,11806461178466844139537),(474,10134487057),(475,138555109933185),(479,824242854582894726),(480,175933739245624),(481,2351296),(488,8781713157805590659281),(491,220457719136328),(502,1040437629345521831),(508,4427619444241717592088),(510,1121528814205984944),(516,435805674616520401644369838214),(519,5111783787408652625982233968566452),(524,104576326562183575138156550),(525,8486331036855291986088),(526,517286693199944774364586859855298941681784),(527,75264524673627467636146349),(528,596759038692839540553854697681),(533,9187577550726460014753),(537,101167352037399),(540,9335137998015349260457),(542,999919527894032538),(549,9187564022332707479729),(553,114910240563337),(556,1139544861915750605),(562,8228076619823022727303),(569,4612194984013112664081),(570,517282369436115808021056931732311337435176),(571,1657386792259166225),(572,8929264569304701395113),(573,1080969473349263407),(583,131956429430928),(584,71939720181063231424790694),(589,4206235996809310306322),(594,644085119820627990),(599,842270998598467723),(603,8523238035800989048982),(604,1085494517749383337),(605,1094498968963309715),(608,481917599077490726),(609,14967070816),(612,14462490561363849658374),(614,4746638500612454566952378854408239),(620,5111781311226268831380319266767016),(622,1837521980254421017),(623,71938207521027039251513483),(627,132505379938449),(628,8302034753247081922705),(629,1032515441575166157706720682010),(630,172627285393437),(634,136903761952921),(638,12885434416),(640,576519582350270546),(641,1121528812863414441),(644,1504255606821888014),(645,576522879072927791),(646,1085473625350676640),(647,1085496717980573866),(658,626468388938756412872705859722),(668,837755302262603823),(669,70373106638865),(674,8228076619823022727337),(675,8929291606847666217165),(676,8965694149300729634845),(677,136904768422005),(678,97315369525304),(682,828762947891232782),(684,1094504467595583661),(685,1040432130579177622),(686,1135030266232520860),(687,94909606117824643493412911),(688,15704219723),(703,76473487400253688637005985),(704,596759038619039029267589882026),(710,1360184405452513294),(714,75264561508574317994705080),(715,70370489188366),(722,8892402621749917253808),(727,9298244509318174343337),(730,106115422953655),(731,128106460790951),(733,1071984270166999249),(736,102816418168989),(741,307042983687456023622700843014),(742,8707921672963121168558),(744,8929093428670369226921),(745,13208620921142909927527),(746,8486331036855090684078),(750,8892402600856377434251),(758,8781708621766947119243),(761,72846562074686396581355654),(767,4722929496601989226552),(768,544997681681326127),(771,599232499111769452597506064552),(773,8892389112049942503569),(776,1071952929991475249),(777,1062978719843737770),(781,1090000867967975594),(785,9597616150),(788,623997044361407791259945992392),(789,73450914551758589800177839),(790,562999985562935343),(792,8781708621217057087630),(794,12953542780),(796,8966171584196203208917),(798,8228117150570334437518),(801,1504330924509757454),(813,1089973376754573478),(814,6899906536868456636566),(821,9335138000213970198737),(823,106115422494833),(829,918831641232777354),(835,1094503917571096746),(838,576524531696025650),(840,1085463728873414795),(846,576522879072649233),(854,9187523493234663153830),(856,1139544311555612853),(857,9187519003928619770025),(858,921139219441970303187357696050),(863,14020660539481039831132),(865,9335174030110903435433),(867,9335169527061703000269),(871,1121515066753458342),(872,1711506412973932636),(873,1040432681274704047),(881,8929296117045101379750),(888,76473450493254742402875596),(889,73450729886136376067539078),(893,1585337444088897613),(900,3539072),(906,1058470172212715693),(909,8120705049),(912,8781474434586324058281),(913,213856219643910),(914,157242646298638),(915,216055242899462),(916,8228072111824878878862),(917,213308745809960),(918,222652312666118),(919,224851335921670),(920,224853617901608),(921,3449143),(922,38689795660238891082186769),(923,1292559484488826894),(924,3547451),(925,11677990934),(926,3350793),(928,3481873),(929,1085468127255675049),(930,138548934877277),(931,1116998272919207993),(932,7583834159),(933,1711489362825191531),(934,11806492703664235683857),(935,1094498968359362743),(936,175934277034049),(937,136901614207129),(938,10134487066),(939,3383583),(943,8264843976938936033294),(944,1085463729074946190),(945,76473745663680668939780273),(946,36269877760486248263516184),(947,138555110064257),(948,589317796122938477440385810566),(949,9664061455),(950,1139547611231617208),(951,3186983),(952,8892402629446632841386),(953,3186987),(954,1121523862846480534),(955,12416188481),(956,76171514199760463455395985),(957,1013416031245574167),(958,130853494702126),(960,211692274780913678),(962,316946806048744545341571121166),(963,9187573052623585460403),(964,3186995),(967,9298140883638609731611),(968,136355549028477),(969,136905372786861),(970,4722929496602325114972),(971,1080966175620202523),(973,3547447),(974,106114750824494),(975,75264524673617020665036969),(976,3383611),(977,106115422888111),(978,131951059804241),(979,1058470171944280203),(981,1094503917638443208),(982,136355885244595),(988,3547457),(989,3187015),(990,3099395317538511470598),(991,157239826833434),(992,3285347),(993,3318099),(994,222656742391880),(995,224306009833544),(996,8080516178031825715357),(997,16443080872),(998,1121502421430018193),(999,1121523314097250473),(1000,3383631),(1001,190770636734478),(1002,9298280542513239957673),(1003,3514703),(1007,1099011914909565140),(1008,1425423),(1010,8302034751046783672473),(1011,73448811159008440851079194),(1012,3514715),(1014,10201784459),(1015,576496490189807633),(1018,4464634536726706651192),(1020,4868357726706999575875812679983118),(1021,229252134223898),(1023,28110587807869520008265734),(1024,1878071421747232876),(1025,138554573062273),(1026,1049461873043996824),(1027,9187577550176569983128),(1028,3449191),(1029,576517933821083686),(1030,9187564047073396727953),(1034,8228229747708448317593),(1035,3416427),(1036,3481963),(1037,8781492448434943303822),(1038,623997043402050974995499638963),(1042,126455515504777),(1044,626470808524578762636744360140),(1045,3022976),(1046,576511335945814042),(1047,1022418831984132266),(1048,4722803382616001470481),(1049,1135009373095297180),(1050,3416435),(1051,3449203),(1052,1121528813870252208),(1053,1085496717980688557),(1057,4612231017761222754360),(1058,869297544836341940),(1059,68727597850716),(1061,1121528811319795872),(1062,13577348635934797389872),(1064,4722830383870988599310),(1065,130856917516441),(1068,70375254491216),(1069,8781474434036165386382),(1070,9187568552321285021865),(1071,3440768),(1072,3473536),(1073,8590114830),(1074,2629760),(1078,96723215973965199523192879),(1090,576514084791599121),(1091,12282405014),(1092,9187577559523358728417),(1096,1121515067424448672),(1098,1121502421832769696),(1099,4612122915974116999197),(1100,76171514204269011489185972),(1102,1139547609419391129),(1106,623996742166819330510323900585),(1114,193522167455817),(1117,1080959577744744497),(1118,1135044011537080521),(1119,4722830383871055749137),(1120,554655474211205496263647387707),(1123,25390246441301327309316143),(1124,4908937393640095039091412451983504),(1129,119305401016412),(1132,13356005721448725102683),(1163,8302034751047320412305),(1166,1117024664419311718),(1167,1117024664687747178),(1171,1117024663614005338),(1174,1089977221353717857),(1175,6899906535768945041435),(1177,71031291813405979881840778),(1178,16443121832),(1179,1116971881083052113),(1180,8264925050529462878257),(1181,14832836817),(1183,614091105973980459235259318432),(1184,1288079524898250777),(1185,8590467120),(1186,616566985831226315848868618414),(1187,72846303851798961763590289),(1188,4722659247634904170513),(1189,3449209),(1190,4612208489314839363613),(1191,238047489024038),(1192,1094503917638443206),(1193,1121528813870252205),(1195,563012083009585200),(1196,139100771680424),(1197,3383424),(1198,869291496649851040),(1199,1135026965348057115),(1200,70375254458448),(1201,576517380843626538),(1202,3481959),(1203,4722884455657577693222),(1204,100617260703894),(1205,16980074664),(1206,1040455773703159951),(1207,74962256325246109491986630),(1208,119311240405195),(1209,576522881690370096),(1210,3547423),(1211,8670987650769452613770),(1212,1058448728514674830),(1213,828762948495417479),(1214,1121523315976298665),(1215,842269349062525062),(1216,3506304),(1217,2351232),(1218,2547840),(1219,626472924476808986261361860760),(1220,73148646162831085275332746),(1221,8539496120686536751460355525763110),(1222,7464753769374508975686403467468817),(1223,6161789040199125565487),(1224,1094477525801844870),(1225,576496489585786897),(1226,11437526296992653131814),(1227,76171477315281164759933111),(1228,14020102025499160444981),(1230,13577348635934796931113),(1231,1072111387911986405949902807054),(1232,1085496714558021771),(1233,216198623455821838),(1234,226507985788984),(1235,1013431426891849881),(1236,70376864882743),(1237,869295341785849903),(1238,252231818856939542),(1239,15906463915),(1240,8154325639884241059904),(1241,1139543212648366288),(1242,1013430877135569050),(1243,1121523865665077401),(1244,1139547611231568050),(1245,4239479217460481894408915371786376),(1246,86319984803898),(1247,8965959893569615552647),(1248,1071953480082743435),(1250,3514721),(1252,128105521250476),(1253,3481935),(1254,8191340772507713200275),(1255,1058448728514699406),(1256,76473745663680668939780263),(1257,6511255160321369749598027043495974),(1258,8302025739450220486801),(1259,3416379),(1260,2580767),(1261,1121529912375025817),(1263,102814874558598),(1264,10134487087),(1265,76169447916704787734986908),(1266,37783101318056363772248104),(1267,139103322218696),(1268,9150670528687260426413),(1269,3481903),(1270,828762948696539183),(1271,1013430877135978650),(1273,76473745663680668939722921),(1274,136903694680245),(1275,72544183262030420321108064),(1276,76472860111866094232944800),(1277,130304208887976),(1278,27716345878),(1279,576487143736918030),(1280,3547439),(1282,136352328237113),(1283,1040432131183337622),(1284,139103053766856),(1285,3416445),(1286,3514655),(1287,9187573042176412975271),(1288,9298244511517399384240),(1289,106115422953625),(1290,106114953126063),(1291,213310893555784),(1292,15101321306),(1293,8781708627814328426662),(1295,1139547611231699122),(1296,1094504467595583658),(1297,7674638263315078430856),(1298,3416411),(1300,9298280537558256320614),(1301,9335169527061703041229),(1302,1139547611231748312),(1303,5111711971772808855189187672096916),(1304,842273747041968275),(1305,136904834941030),(1306,1121502422369714342),(1307,136355549806721),(1308,9003105606937009897652),(1309,842273747176325270),(1310,1085494517078286505),(1311,139101174399144),(1312,15637840049),(1313,1121520015226888345),(1314,67404514350054094482522262),(1315,238052857880624),(1316,702630269467648091),(1317,1044962120432017583),(1318,1040432130981970062),(1319,8781492448434473517195),(1320,8634085096041432768608),(1321,1008926173768187931),(1322,216198623187353614),(1323,842274297670353043),(1324,8892402614600339890343),(1325,74962293218737005958398120),(1326,8781519474430888452238),(1327,842274297670213779),(1328,1085498366644265136),(1329,3481969),(1330,75263860491745677156909195),(1331,130857655943341),(1332,1135039063399211180),(1333,1414189110826229786),(1334,67404514359065691985125515),(1335,6494024117452704669832),(1336,3383667),(1337,76171219038350535755694252),(1338,623994626362167563072124059817),(1339,7084382987553988771984),(1340,1657386792527921249),(1341,16040878255),(1342,1918659564040838266886),(1343,9187573055923462537397),(1344,9335174031211085889705),(1345,869295344739156113),(1346,1711502557166149740),(1347,13651153631026661179442),(1348,7969817691493806317718),(1349,576519580135317530),(1350,3947868971642804027406),(1351,828762947891232815),(1352,70730351788215666627207306),(1353,8781474434036232544391),(1354,1071985919098314891),(1355,70374851469341),(1356,1071985919098216587),(1357,1121528813870022824),(1358,864759304283488283),(1359,111609020809230),(1360,12885950512),(1362,1139544862318485724),(1363,990912328102002771),(1364,74962367014719950362878150),(1365,1004398935782244491),(1366,1121496924475957398),(1368,130853629173902),(1369,1008928924628115603),(1370,10552672637127211581454),(1371,828762948696744074),(1372,134706416476306),(1373,1589829496293703727),(1374,576519582283071502),(1375,8781695141208057757735),(1376,12987084357369814777885),(1377,12323893270796965593160),(1378,563008783400837149),(1379,1080943079768596527),(1380,8228090131721684828175),(1381,1071953479747092526),(1382,8265145767050023076014),(1383,183632468197390),(1385,134704738697353),(1386,136904298930380),(1387,71939793995057819854397504),(1388,9298280542513307254996),(1389,1121528813870317752),(1390,123709890977992),(1391,8634112159971199967296),(1393,76473450479738445022986409),(1394,136903694680169),(1395,936843840987472008),(1396,9187577558973267247304),(1397,9187564045975026393257),(1398,9150638968851158327395),(1399,8486326530506415587462),(1400,106115020226720),(1401,8966158054153451397289),(1402,139101107224744),(1403,132506252378321),(1406,1094477526070509718),(1407,1094477526070542490),(1408,106115221528736),(1409,1013431976714641568),(1410,139104060383445),(1411,119857236893723),(1412,436884901674221593),(1414,436899747295928368),(1415,1099011914909311159),(1416,9335110971468977643707),(1418,73450729908654924564381864),(1419,136905573990569),(1420,1058470172212813997),(1422,11585037213481465954351),(1423,8302034753246612430993),(1424,563016481593032760),(1425,70375254491224),(1426,1071983718934585510),(1427,1008912431685042223),(1428,8634089657373206134988),(1429,11678179456),(1430,12550733981),(1431,175930249584696),(1434,1135037413930541228),(1436,8892402629997260972201),(1437,13356005721448725102666),(1439,576529478290374685),(1440,563012083009781840),(1442,1558304301117038621),(1443,98967926169768),(1444,119305602342992),(1445,108203104088588605979025455),(1447,157234122432534),(1448,515043509127709532471063355532),(1449,8590319642),(1450,1094477526137757831),(1451,76171292834334579537576138),(1452,193521630584924),(1453,981870489264152590),(1454,2744448),(1455,70373710807054),(1456,8590147606),(1457,70374851321878),(1458,8590114833),(1460,17531121683048928624328710),(1461,8966176068551893532811),(1462,70726883331909815030439983),(1463,8043618171438351753274),(1467,3408000),(1468,106115422912680),(1469,3121280),(1470,70377133736044),(1471,576529478290440221),(1472,71939757254709658328088714),(1478,837765199746654355),(1479,16912490593),(1481,213858702778378),(1483,157234122432526),(1484,109413756493959),(1485,1121523865061089449),(1487,8486331036855090659496),(1489,16175161566),(1490,13208413754460270772294),(1491,824256049930616982),(1494,1071985919098437707),(1495,9187550532427432263849),(1496,1121529913046130869),(1497,15772475614),(1501,1121530463808970968),(1503,1139547611231781084),(1505,32438747480093),(1507,8966180598543021744346),(1508,1080992019110232231),(1509,623997044361407791257462669479),(1510,1121529911972389045),(1511,1139543212648169648),(1512,76171477315286115515269330),(1513,86447125308448151752818735),(1514,1121528814004240556),(1517,43985162944529),(1518,599230082477696399194557923467),(1520,8781713157805590659276),(1522,69823805015474982675021977),(1523,1139544312227045589),(1525,32438411829262),(1527,65288156192370657376403591),(1528,98417969029258),(1531,19193348113),(1532,133605830860978),(1533,101167352135815),(1534,1121530462130938039),(1536,8389140528),(1537,66524816007216),(1539,16309305525),(1541,19193315345),(1544,133605831123122),(1545,40686628061198),(1547,16175128798),(1548,9298244509318174679241),(1549,9335151511563212128460),(1551,1558314197728321565),(1552,172629432950834),(1553,1040432681274515591),(1554,94909827478753528008081455),(1557,70373106712624),(1558,1085473625417654417),(1560,226507985788976),(1561,1080959577745260609),(1563,43985431379985),(1564,62127373238289),(1565,8597223194669492920498),(1569,238052857880632),(1570,70377133318200),(1572,8590467128),(1574,563009333559427101),(1575,1008875043591266321),(1576,132504104689841),(1577,71939166783244619765596315),(1578,101167351095319),(1579,70374851321870),(1580,8590147601),(1582,132506923573467),(1584,72542670448848202592682128),(1586,11807037737636243439681),(1587,13577366650333239771233),(1588,12416549032),(1589,175934276608065),(1590,14020088508102268952605),(1592,9187564047074940698824),(1595,1094498968896159890),(1596,12987588770975521185884),(1597,13355960682703672369243),(1598,72542412068313880431288347),(1599,9335169527061367455961),(1600,4722929499351238410332),(1601,33853944816841031007174696),(1602,224851335962634),(1605,1085498367919333552),(1606,8892402627796627103889),(1607,70729023428980979499384970),(1609,11879317569),(1612,576522881690099729),(1613,1378133375638200343),(1614,70376328274008),(1617,1085473625417711761),(1622,175934746394680),(1624,183632065593358),(1625,1071983720075436198),(1626,76473192009122789901680778),(1629,1139543212648243404),(1631,828762947153215635),(1632,8892344075504718610592),(1633,106115154485398),(1635,9298212957725321977899),(1636,623994324130717185556325417147),(1638,999920078253408331),(1641,73148646162831639393763532),(1642,74962367014719950362837190),(1643,1094477526137757862),(1645,75264118642582117221253288),(1646,71939646596776408078729384),(1648,599232499111764944048062873734),(1651,869297544702091432),(1652,1071984270166999257),(1653,1121502421899804825),(1655,9187564045425740357849),(1659,1121523865061171353),(1660,623997044361412299258291044568),(1665,981886977240703003),(1666,576524531696156754),(1669,16443654365),(1670,1121523315305275561),(1673,623997044361407791259610415304),(1675,981886983817609243),(1676,14564253847),(1678,1121529912375042229),(1679,563013731270271032),(1682,9187564043225643098295),(1683,157233853972505),(1685,8191340771957957787802),(1689,73450729886136926427529384),(1693,9335174029561080512725),(1694,9187564044322335940742),(1697,139101174333608),(1698,16980123816),(1699,1842034374364004401),(1701,19194404878),(1704,8892402627796627038377),(1705,1085498366040080557),(1706,1085497268072095913),(1708,75264635367617004037791970),(1709,1121523315305160857),(1713,1139547609419415733),(1716,1139547610829095096),(1721,252231819058159630),(1727,1085498367650693293),(1729,1135041812513890484),(1732,1824016677990449158),(1737,9298276039463032750258),(1738,116009685147786),(1739,32038674276311596202786826),(1742,1058448728716075162),(1743,37782510941179012280868881),(1746,1558304301117038618),(1751,1441220608355999797),(1753,1747432393037717551),(1754,123709890822301),(1755,13429788193594314203180),(1756,1819489987075645487),(1757,102816485294234),(1758,133605831155925),(1760,1094503917571219660),(1762,119861331779730),(1764,75264524642109965081100456),(1765,1630361895557619754),(1768,106114416181405),(1769,12953387165),(1771,1121529913046163637),(1772,1040428282691272873),(1773,106115422847144),(1774,12953542824),(1775,1085498367919390893),(1777,157236269916174),(1778,9335052420824927109274),(1783,1008921229120831632),(1784,8191340776356541169818),(1785,98416425255046),(1786,8966135548799832473746),(1787,70428415436174596618125454),(1788,1040432681274695830),(1789,71939609680754869359984774),(1793,111225898334040836727963696),(1798,1360113478899384337),(1799,1504264404458881038),(1800,55012618834602977764950150),(1801,1071983720074961031),(1803,96722330359104077384130607),(1805,133055739748498),(1806,9187564047074940698790),(1808,9335174031210079281335),(1810,9335174031210683580598),(1811,139100771745960),(1812,1071985919098724522),(1813,824256600088977543),(1815,8590319638),(1817,4722830383871055749134),(1818,1008885488952279121),(1819,1085464278964977830),(1820,102816283992218),(1821,1071983720075149446),(1822,8966189605742276296870),(1823,1071958427885191337),(1824,8634076146023963771018),(1826,9335169526511208620205),(1827,1139539913509036205),(1829,15772401839),(1832,1013431976446263389),(1833,123159598211216),(1834,8892402627797768110256),(1838,1504261105521393734),(1839,1504261105521393678),(1840,8670987648018593210506),(1846,16175194339),(1850,76170628670473784838586524),(1851,1121502421899878560),(1852,623989789920938289459811844252),(1855,1013432525933666450),(1856,6494042137350181625991),(1857,788223404620783751),(1858,123709286916241),(1861,1085496717980590253),(1863,1080992019110371495),(1864,9187577558973266985127),(1866,9335174031210683621558),(1869,914332989407846546),(1879,981901281160921287),(1880,56221839824645732097507474),(1881,596759038692839543301761269936),(1883,1121523865061171383),(1884,123155503849561),(1886,869295345141883040),(1887,134704335896755),(1888,131955691233424),(1889,136354475475033),(1890,1135035757280059467),(1893,8929061902373466046630),(1897,1071984816164249742),(1898,76171514199768713148104873),(1899,1121498024323219628),(1900,1044958271201542233),(1902,8634098642579275219111),(1903,15503966383),(1904,76170591776981236353024093),(1906,106114953126033),(1908,19193520150),(1914,1711436585461702748),(1915,175928370536504),(1916,68727597858924),(1917,13208386729564038815782),(1921,9187577550725185020087),(1922,6789226075723660411014),(1924,224308023345251),(1925,119860794843274),(1929,101167351849095),(1930,75264635363083714307678375),(1939,8929296117045168758982),(1941,1121530463808970936),(1944,76171182144862937689718954),(1947,138554706436213),(1951,1013430877135913114),(1953,1139543212648317098),(1959,842273747646120104),(1960,1135041812513841332),(1963,869297544702058663),(1964,128656887865482),(1966,224852074258438),(1967,1841985993033531402),(1969,6899906535768945041562),(1970,6899911046515666509959),(1972,136903225057464),(1973,9187491977930661314694),(1974,9298262511619103187123),(1975,8781492450084345192587),(1980,8670987630975357599883),(1981,1040432681274720431),(1982,8523238036351483216022),(1985,73448811159008440918695962),(1988,8671010152272834715817),(1989,8781708649252657422470),(1990,9298280542513306992820),(1993,1013416030842986649),(1995,136901614297260),(1996,824254950418882710),(1997,70374851567633),(1998,106114617417881),(1999,12416549031),(2001,8892199934474763706503),(2002,828762948898177171),(2004,1288149350664855566),(2006,139104932995265),(2013,12215058455),(2019,28455182449),(2020,183623408468015),(2023,1441222257086570543),(2024,166029477404710),(2032,1121530462734844057),(2037,109412398870107956040917039),(2038,837769598330101899),(2040,1099011913835569335),(2041,1076485117055426698),(2042,563012083009323025),(2045,136352328237169),(2046,576527280542384184),(2050,15053052124236838740040),(2054,8486484175187554525358),(2055,98967926202513),(2060,1094475326778867880),(2061,37783396502000237560561704),(2062,11807033205447032045633),(2065,824257699600760999),(2069,1117015863091535952),(2071,9187573055923462873297),(2075,1094498966614499475),(2076,1914089222441812010),(2077,106113677860892),(2080,114855074148844080863207521),(2084,1116998272919011393),(2085,11879292993),(2090,10134487054),(2094,1085466478122492072),(2095,132503232192687),(2099,1071953480082833423),(2101,16175055023),(2102,100065759723534),(2108,1121529912375124149),(2109,119855156797469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568800 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4b420080c506fd 0x16440b688ff145a 0x178c4be81d90f9e 0x6a432a88f700ee) (w 0x3cc207bc0f711be 0x166c74a82370e2a 0x230c32a8edf01ee 0x3de09886590046)) (q (w 0x4940de825f0ab1 0x237a092c59b1766 0x6dc1c981a900ee 0x3be6de80ee80ef) (w 0x2df20b6c74911bd 0x1a840bcc6210e22 0xdc41cb86e711fe 0x1dc0de85e302da))) (q (q (w 0x3dc45b812511ee 0x1de09880231186 0x255a07bcff511fd 0x28642c5412588d6) (w 0x3bd4451851d0a56 0x3fd443981a7072a 0x237c230812511e6 0x256c4278c0312ae)) (q (w 0x13a2098c8f70e2e 0x22dc14a8873034e 0x23c42b286391dbe 0x14741ca88a30a56) (w 0x65680e88de8307 0x1c243dc8ef50306 0x23dc38b895b109e 0x230c03b88fd0262)))) (q (q (q (w 0x3eec5b241318046 0x41040ca418390e6 0x1ee4427813111e6 0x1c5c011870912b6) (w 0x23fc47b807711fa 0x6560d280208263 0x4c414fc3970045 0x6f2098c0771ff6)) (q (w 0x22340ca8be51632 0x166c6c982cd1ae6 0x301c45b809d072e 0x237a190c59b1766) (w 0x23f446183210c02 0x22dc011813100ee 0xf4c7728c608643 0xd1c446819517ca))) (q (q (w 0x230c1908337140a 0x301c03b88fd0cb2 0x1de098859b1766 0x6f40ec83771bb1) (w 0x1dc11b8a2104be 0x4c42cd8651180e 0x184442640778046 0x1ed44c58a63037e)) (q (w 0x28142e483c50f66 0xe5c47e81a911be 0x185c798861f1c4a 0x196401188c3046e) (w 0x4c6385807711ea 0x23f450285c90e69 0x3da190c8df0352 0x81443983210ec6))))) (q (q (q (q (w 0x1964141900f055a 0x1c4455040f791ea 0x45c23a86f886d7 0x218453187090f72) (w 0xdde388895b109e 0x23cc2b28a850fbd 0x3bc1b5829906ee 0x213c46f862103e6)) (q (w 0x1ee480e871112b6 0x23fc38888df0e12 0x23cc2958a1881df 0xe548208ef51146) (w 0x1c44011895b109e 0x23dc47a80ef11fe 0x3be03b81b70262 0xe1c71f89d104f1))) (q (q (w 0xa8c190436b943e 0xdac824432191be 0x3bc14f81a911be 0x6dc09888f701ee) (w 0x301c38580770cb2 0x29c13c40ef8046 0x8a412b80a784fa 0x8c60380ef037a)) (q (w 0x2a82077c70b00ee 0x8c1c880f78352 0x88401d888c8263 0x1a4c6ce81410776) (w 0x237c190812d0dce 0x38fc15682090352 0x403c4398273036e 0x23d446182830262)))) (q (q (q (w 0x3bc2ce82370e16 0x23c201dc02300ee 0x36740a08c530fce 0x202a110c2370e16) (w 0x277c45143218e22 0x3a443498d9d0442 0x1c4419085c911fa 0x6fc2c888f50cb2)) (q (w 0x1c2c2ce823704f2 0x23f44e983c48443 0x27440d488df140a 0x230c11088ff072e) (w 0x7fc0df88f50cb2 0xec053827903ae 0x8c077859d046e 0x8ca01dc0770e16))) (q (q (w 0x22dc3b580ef834e 0x26d44d387e48443 0x23cc26181a518c2 0x378c62788f10ad2) (w 0x63c1ca81411146 0x1c2443189751f76 0x21cc01186590e22 0x8c31a88b70ed6)) (q (w 0x25c7ae90048643 0x2d8442c83f709ae 0x23fc29a8b7f10c6 0x3eec38e88a3072e) (w 0x684479819b111a 0x8c19080ef0466 0x25e45b816d116e 0x142a0b6c76b04d5)))))) (q (q (q (q (q (w 0x22dc04b83370e3e 0xc8627889168467 0x237a1b5cfbb1359 0x8ce0118233072e) (w 0xc8a1b5c36b1185 0x230c384879b1f76 0x8cc47f8711066e 0x25c011839306d2)) (q (w 0x3ae450c858886ef 0x2c8428e852b09a6 0x23d403b88fb108e 0xda447e83770392) (w 0xe4c6ee8e771146 0x8c1e583cd072a 0x25c19b88b71186 0x237a1b4c23311fe))) (q (q (w 0x23fc38883690a16 0x22dc04b83370466 0x237c0d48776812f 0x134c279812e8467) (w 0x118472888f2825f 0x171c5a08c670f2a 0x1db437586a111fe 0x1fc4413812f0dd2)) (q (w 0x1c3432988f712b6 0x31245028341111a 0x230c47d803b0466 0xda646f81a9012e) (w 0x1ba21bbc1a912b5 0x3cc42cf8d5b0f96 0x185c2d986ea8797 0x95c12f8279014e)))) (q (q (q (w 0x8dc32983cb036e 0xcdc01180970cb2 0x230c1a0888d140a 0x2a1437443cb91be) (w 0x6a41e588f70c42 0xddc4278a05066e 0x4bc1b4868311fe 0xd044468a050352)) (q (w 0xddc3f888df1186 0x259c6ad88f48797 0x208c1cf862f15ea 0x29e4334824b1a8e) (w 0x15c41fc83fb07e6 0x8c297853308d6 0x1bbc41383390686 0xddc3f883cb025e))) (q (q (w 0x230c1a0888d06d2 0x2d640d48a0511be 0x228c1bb87f111e6 0xda657284768497) (w 0x1ba4360803f0159 0x21ca01fc1a3113a 0x92c01f80ad86d2 0xf2c0978827066e)) (q (w 0xd0444683770fe2 0x6a450288df1186 0x92c00980ac8497 0xddc3f88827025e) (w 0xcdc5028341111a 0x269446f81a91186 0x6a44ad81a911be 0x92e7ce8fba815b))))) (q (q (q (q (w 0x13cc47e8b210c69 0x28640d2858909a6 0x23fc77a851d0a56 0x23ca1b4c8f7072e) (w 0x3eec1b486352082 0x8c191824b1146 0x1ccc05680971186 0x256c42788f710be)) (q (w 0xe5c82088fe8497 0x1e8c011436991ee 0x2cec2158ccc8797 0x1bd428e86a10d0a) (w 0x50431a86211dea 0x349c19288fd11e2 0x3eec45183471282 0xf4c0d2819f111a))) (q (q (w 0xcdc1b488f30796 0x2064506884f0496 0x21844c0895b0e66 0x8c04b88c310be) (w 0x8a125c8f7015a 0x92e056824b0cde 0xe5c47f8b7b2081 0x2b447b80230e3a)) (q (w 0x18e458183de86d3 0xbea1e5c1a7163e 0xc940a280870676 0x3eec69388630646) (w 0x14ac47883cb10e6 0x28344278ef50a3a 0x217c4c0895b0e66 0x228c7c98711111a)))) (q (q (q (w 0xe5c1ca8ddd11fe 0x9841bd88c30f3a 0x25c47d803b11ee 0x23cc056824b0046) (w 0xec725408786d2 0x167a125c097010e 0xe5c6ee8f311f12 0x92c3298393046e)) (q (w 0x8c32c8097010e 0x1e7413c4087815a 0x9841bd82370ca6 0x21c0df8023012e) (w 0x15c0778182815b 0x410437a88f30d42 0xe5c47f86210e22 0x37741b880ad11ee))) (q (q (w 0x23fc3888b7b0046 0x8f20c1c023072e 0x17244268b410536 0x1dc1e588f510e6) (w 0x3cdc35788f10076 0x6cc479851d0a56 0x213c8208ef50dea 0x23f4430895b14c6)) (q (w 0x7cc38886210306 0xe546ee88ff1146 0x25c05688f7072e 0x2864060403b8046) (w 0x23fc368851d0a56 0xfe45184f3007e 0x228c47f85350da1 0x23d42c986b480ef))))))) (q (q (q (q (q (q (w 0x6f43b68d5b11f6 0x1bbc1cf839b025e 0x4c01f88f300ee 0x351c4468873107a) (w 0xd0c19c83170546 0xf1c19b8a050682 0x19644618023078a 0x1ebc2fa88df010e)) (q (w 0x217c41b884f0fe2 0x6a44ad803b0352 0xc6c431403f8076 0x8dc13c82831856) (w 0x6fc4bc80830ca6 0x6a446f803f11ee 0x8c04b80870076 0x8dc7a1403b9186))) (q (q (w 0x171c2dd867e807f 0x8c1cb81a880ef 0x16fc1ff80c4810f 0x177c0ec84b904fe) (w 0x21c62440978c9e 0x1b3414f8a0511be 0xe6c5ea8678810f 0x84c11485fd0c3e)) (q (w 0x13d437640ad8c9e 0xd0431f8701111a 0x16041e28e3f0cf2 0x193c46180ad014e) (w 0x256c3d788df0046 0x3eb40d488611032 0x417a056c03b11f2 0x23d42c980ad0736)))) (q (q (q (w 0xec47c88f70046 0x25f43c98af4815b 0x21c47e8fad015a 0x23e401188fb007e) (w 0x193c6ac40878076 0x33e2056c8fd0bb6 0x4be47e864f0dc2 0x2b40978ce915b5)) (q (w 0x23f42ed864f010e 0x1ec2056c03b11f2 0x237c50283c91002 0x19fc097c283056a) (w 0x8c11b86170c3e 0x60e01d88f90c9e 0x171c6ee8a051085 0x6ce30f86cd0046))) (q (q (w 0x23e432785bb0305 0x1b3409741838076 0x8dc30b861f0e1e 0xec47c864f0046) (w 0x37640d98182825f 0x8c11b8617025e 0x1b3401d88f90c9e 0x193c508412f8e1e)) (q (w 0xad460188de8307 0x23e446181b38506 0x310c424423d8076 0x1b3446f8a050dae) (w 0xa6e6ee870f0497 0x376403b802311fe 0x6cc01d88f90c9e 0x1de01d88f91186))))) (q (q (q (q (w 0x171c0d9cddd0495 0x8a411e85af14e6 0x1c3c79b812f00ee 0x23e43278023015a) (w 0x1de04388ff0076 0x8a453985c71ff9 0x23fc387864f046e 0x2ec7c540ad856a)) (q (w 0x38fc33f8a7307a6 0x160413e81b71f46 0x4be15a864f014e 0x3e4c451821b11e5) (w 0x13641a3888d072a 0x4bc11b8229015a 0x193c01188c3056a 0x1b3447f803b11f2))) (q (q (w 0x86e2e3824a815b 0x237c47f870f1891 0x23ec05686cd140a 0x2a7a056c077010e) (w 0x19fc041861d08c2 0x29c2c0827d1daa 0xbee01d88f90c9e 0x189c16b8d890369)) (q (w 0x17f4345801b038a 0x20dc2d482f90b56 0x171c0de89651032 0x164c152886110be) (w 0x8a447b8a731daa 0x324c17d8213046e 0x23ec46181a911be 0xec47c864f0046)))) (q (q (q (w 0x1dc47a808711fe 0x377200dc0ad11fa 0xad432782371daa 0x23f400d812f825e) (w 0xec47c8023015a 0x8a00dc077010e 0x2b601d88f9025e 0x189439883e30f8d)) (q (w 0x16ac2fe81c50c4e 0x171c4b288190b52 0x23dc539859310c2 0xbec10982370452) (w 0x23e432788c30046 0x1aa435588f50076 0x1a8c47e80ad0352 0x6a446f8c9311fe))) (q (q (w 0x6c35188fd015a 0x23ec04388ff00ee 0x1de11e88fc8037 0x367468f8c5320f5) (w 0xc0c46f8a051146 0x3cdc03b8ddd165a 0x3cac47e81b911fe 0x167c14b83090622)) (q (w 0x8dc01d88f90c9e 0xe6c011801b0b42 0x6c2d0859f052e 0xec47c80230c9e) (w 0x203c3dd8ac28037 0x1b6436b83fb0bae 0x41c57b40778826 0x2a9428e856f11e6)))))) (q (q (q (q (q (w 0x23f450280770d42 0x1b0c3e8894b138a 0x32ec3d787b30f6e 0x237c230843f078e) (w 0x35544d982830352 0x6f40f985df0872 0x167c2d1839b073e 0x168431980230c36)) (q (w 0x21ca03bc03b11f2 0x237c0d482c31326 0x2b64ac8022810f 0x22dc05680870871) (w 0x167c01d88f90036 0x8c03b82310426 0x1de01183970b42 0x3be2043c1410f7d))) (q (q (w 0x1f5430f88fd1e6e 0x23e40118ddd1aaa 0x1dc47f859f0076 0xd0c79b85fe820f) (w 0x58c28c412f91fe 0x148c27c88f1097a 0x23cc102837514c2 0x1a844448f2b1776)) (q (w 0x2dec37c86f50a3a 0x6f41dd812f11fa 0x39b430f86090c6e 0x6a447f859f0b42) (w 0x360c56d412f91be 0x6c453b81c59e56 0x26a447e83fd0f26 0x237c0d4859f025e)))) (q (q (q (w 0x13fc028815c825f 0x1efc34480b30ade 0x1d044e2810b0212 0x1edc4a4875714e2) (w 0xebc3b587af0f6a 0x3ae400988730522 0x8c1bd88f30fea 0x164400d88b711f6)) (q (w 0x237c46183430352 0x228c03b8f37020e 0x12243f7887280a3 0x23cc4a680508167) (w 0xec47c84610166 0x6a447f801b116e 0x41c46f88c30686 0x4ba028c0771e6e))) (q (q (w 0x23e400d8077020e 0x2ce01188c30076 0xec47c85db00a5 0x1eca097c0b30b3e) (w 0x1441d7867f043e 0x4bc47e8a051e6e 0x22dc4618873058e 0xec47c8e6d0036)) (q (w 0x41c46f81a900ee 0x4be05981bb0372 0x19fa0aec1a90435 0x1440ae821ba096) (w 0x23e473688fd1e6e 0x237c03b88ff0076 0x300447f4051820e 0x41c46f807702bb))))) (q (q (q (q (w 0x23cc5a48bba843f 0x73c2308489061a 0x176c10f82830cfe 0x2cc0dd812f00a2) (w 0x167c03b81070352 0x14601d88f91cda 0x4c44683411ded 0x1de46185351146)) (q (w 0x23fc80e86c118c9 0x122447984e700ee 0xef4269803b11f2 0x258442c895b0f5e) (w 0xec47c848911e6 0xe54451407788c2 0xe5c47f80b38a6a 0x23cc42c807711be))) (q (q (w 0xec47c80230912 0x2cc42c407788c2 0x4be23088f3020f 0x175a10fc0871e7d) (w 0x214413486d7051a 0x13941098f37068e 0x20443f1861d09c6 0x105c3e283d711ee)) (q (w 0x12b410f88f1082a 0x15a42418af7024e 0x210447c88ff025e 0x1c244ba8a0112b6) (w 0x11741f9845b0826 0x26043eb8873011e 0x23d2097c39708c2 0x2144136823d957e)))) (q (q (q (w 0x23dc30e84210426 0x49c10f88f1082e 0x104c439808f0906 0x1d34584800e824f) (w 0x1f1c46f873d0522 0x12d421783f3025e 0x49c479885912c2 0x23c22d845d07c2)) (q (w 0x25d43eb807710e6 0x1ebc39f87f11402 0x8c4ad87091302 0x22dc01d88f91186) (w 0x3e23080510036 0x26cc11882090159 0x23e40118f43179e 0x9a2056c0510076))) (q (q (w 0x49e14182c50ed6 0x179c47e8f370de9 0x19fc097c8ff1bba 0x49c10fc67d0c3e) (w 0x1c24500895b109e 0x92e79b824a84d3 0x40444680370061 0x2c18f83250682)) (q (w 0x21cc53e80d105ae 0x26c047828b050a 0xbe41338083012a 0x72442883e903d6) (w 0x28cc2ed85e5037a 0x171c12588fd0bce 0x23ec01d88f91186 0x22dc384879b1402)))))))) (q (q (q (q (q (q (q (w 0x86c018c8df0036 0x8ec118826911be 0xec47c80230426 0x6c45b80ad11fe) (w 0x15742684095801e 0x13d40d180fb0d8a 0x83c0de83df0026 0x32406585e70bca)) (q (w 0x109403188fd0956 0x92c00280091532 0x19fc43985c70062 0x23fc60082830522) (w 0x3c00d88b7015a 0x187401d88f90a1e 0x237c02880951c52 0x1f1421a86f88063))) (q (q (w 0x213c1328db908b6 0x30044c087d712b6 0xbe42d684ad07c6 0x17940de81c907be) (w 0x92c47e85e71466 0xec47c88c30b8e 0x6c45b886112ca 0x291a04dc8df11fe)) (q (w 0x26c07dc67f0506 0x1c2405688df0062 0xec47c850f001e 0x187c30e84131c52) (w 0xc602880950c2e 0x8f204dc61f025d 0x117c1f0826b1c66 0x4bc646876a825f)))) (q (q (q (w 0xc404d867f0506 0x25430e86170826 0x213c50087d7015a 0x8c4ad87091302) (w 0x14401d88f91186 0xc600d88b7001e 0x23f454380dd0f7d 0x23d410b8dc905ae)) (q (w 0x9ac71981c1038e 0x21cc0de808f05f2 0xaec16282c1024e 0xec47c88c30506) (w 0x25d4500805111f6 0x22dc42f88370e12 0x23fc10f80958036 0x23dc007803b11f2))) (q (q (w 0x8c018895b109e 0x16f204dc023072e 0x38cc0df88f51466 0x6c4439808f04d6) (w 0xa0c60188fd0736 0x2b63848a0111f2 0x2d2c47a84b912b1 0x19fc33e85c70c82)) (q (w 0x23e44618023015a 0x3c02888fb0076 0xc4430896511ee 0x26c46f801b116e) (w 0x2d2c51988fc80a3 0xec46185c70496 0x21844b288b711f6 0x237c02880fb0036))))) (q (q (q (q (w 0xc447b87090136 0x3e007803b11f2 0x6446f1903b1f75 0x1465b688fa8063) (w 0x97c3238b350a8d 0x187c2fd841711e2 0x23d447b85930e16 0x218440c88fb0c9a)) (q (w 0x3c01d88f90c96 0x2541e388de8137 0x23fc04d86810506 0x23d402885c711ee) (w 0x1ebc46188b70c9a 0xec47c864b12b6 0x6c204ac00f0036 0x38cc04788730736))) (q (q (w 0x26e32688f50506 0x23ca056cd4b0a2d 0x2b428e854110b2 0x115c20b845111e2) (w 0x1a0430f85fb0826 0x1c2c01180950136 0x72447b89670b26 0x23d402885c711f6)) (q (w 0x25d446188b70c9a 0x192c43088190e12 0x3c00d803b11f2 0xf6c241856280a3) (w 0x11146958395072e 0x237c47880ad010e 0x116c1488413082e 0x1dc439808f04d6)))) (q (q (q (w 0x25d43eb805108c2 0x72438489811402 0x193432588f511ee 0x230c011800f0e16) (w 0x6c45b803b11f2 0x23f401988f2801f 0x6e0d4870f0e26 0x8c00781a90c6a)) (q (w 0x3d72007c03b11f2 0xce0c781910216 0x237c028c1a91891 0x281204ac29f00ef) (w 0x6f404a83371502 0xa7c007803b11f2 0x8c1cf80230736 0x6c2f39048812b))) (q (q (w 0xec47c809511fe 0x1e2a04dc8df0046 0x35c16f85990f82 0x72418f83230b56) (w 0x23fc00d8c4481f7 0x214a093c8df0217 0xd04374888d09e6 0x237c0938337140a)) (q (w 0xec47c80951186 0x146a093c2610046 0x20c444284130282 0x23cc3b883df093a) (w 0x260c018412f90e6 0x23e404a88ff0036 0x3c22018c0230076 0x202450685ab0066)))))) (q (q (q (q (q (w 0x84c136877f0f06 0x14d401888f1025e 0x65461688f30ed6 0x1a0c1a3888d1f26) (w 0x25447f801b001e 0x23f42f482610b8e 0x8c10683d30bce 0x177c47a81c90582)) (q (w 0x23dc461803b11f2 0x1b5c35780fa8063 0xce4a587331012 0x6844798ec31581) (w 0xcc42f40ef81de 0x1a0c1bd88c30062 0x25447f801b001e 0x8c2f388fd0b8e))) (q (q (w 0xec47c85df11ea 0x17dc4cc872a8063 0x9b40c88b93050e 0x21cc3b5814504d6) (w 0x259407785ab0f7e 0x1fc44278a0112ea 0xc44ad870910c2 0x23f447a83d30392)) (q (w 0x179c2ef820d1146 0x37741ca81f30582 0x23fc00d88c3024e 0x8c01d88f9012a) (w 0x167434d40ef8b8e 0x160411b80fb870e 0xdec3ce8ddd0bbe 0x22dc01d88f9001e)))) (q (q (q (w 0x29a093c02301de 0x28141418f2b01f6 0x21941e283c7066e 0x6c00785f50136) (w 0xec47c809511fe 0x237c01180ef116e 0x2b04479409b824e 0x1ba444684d309e6)) (q (w 0x6c4618a050682 0xec47c809511fe 0x417a07dc8df0046 0x23e405382830262) (w 0x26c47b82370076 0x4be01180ef116e 0x166c38a8c070775 0x3c596812f1dbe))) (q (q (w 0x8c07788b7012a 0x49e04d88f7024e 0x49c15882031c6d 0x22dc04d88f7046e) (w 0xec47c802301de 0x3be10b826c8137 0x23f419e809d0212 0x280446181f30bce)) (q (w 0xec47c801b0e12 0x42604a88ff0046 0x377459680fb1145 0x16b400c83370212) (w 0x1e6c4b28325063e 0x1c2443082cd0fe2 0x22dc34d81c912b6 0x193c73688f511ee))))) (q (q (q (q (w 0x230c04d864d0c96 0x25447f801b001e 0x171c011803b11f2 0x16ac2fb89628137) (w 0x213c4b286f501f7 0x23dc0e4895b10c2 0x426326864b11ea 0x21844b281c901f5)) (q (w 0x177c0d988fc81f7 0x1bd407d88f51466 0x6c461895b109e 0xec47c809511fe) (w 0x26c35085c70046 0x177c14d88fc81f7 0x23e401188f51466 0x171c04a88ff0076))) (q (q (w 0x1eca093c09b0d42 0x237c50283c50066 0x3c341837b1186 0x23e404a88ff0036) (w 0xce47e80230076 0xcc1ca80311145 0x8c36583db0be2 0x26c18885c7012a)) (q (w 0x107a018c1270b46 0xf7c12b8a67087e 0x179c2f286b9037a 0xec47c88f70062) (w 0x3ec04d8311001e 0x23fc00d88c30212 0x8c01d88f9012a 0xc604d86a10b8e)))) (q (q (q (w 0x6f42ce85e71b25 0x16041148237070e 0xc445b864f20be 0xec47c8095001e) (w 0x168c04d83110046 0x2540854031824e 0xce011803b11f2 0xec47c801b1925)) (q (w 0x26e04a88ff0046 0x23e404d8c5111bd 0x57204dc0230076 0x2b0445140fb812a) (w 0x23cc44684d30026 0xcdc03f83410dd6 0x1e6c4ca831f11fa 0x6c4ad87090fe2))) (q (q (w 0xec47c809511fe 0x230c0e480310046 0xb3407d829110e6 0x4266168fba81f7) (w 0x230c18f8325066e 0x2614085c03b11f2 0x23e404a88ff0036 0xf4a093c0230076)) (q (w 0xc7c19283370ef6 0x23fc00d87090f36 0x26c01d88f9012a 0x237c16688c30392) (w 0x2b2097c02301f6 0x148c28488f10826 0x21644ba87d70a3a 0x11b4056c7091302))))))) (q (q (q (q (q (q (w 0x6c33f870b011e 0x1c2c04780ac8263 0xe4c53940ad8036 0x1741438d96828b) (w 0x23c284826b04da 0x1f4450586fd05fe 0x14d42b787f10fe6 0x1e6c18f83951146)) (q (w 0x17d4439837b1402 0x17600d81c908c2 0x1743fe80b30add 0x51431b81bd03e6) (w 0x118405686790c3e 0x21cc09788f30262 0xb3407d88df024e 0x23e404a88ff0036))) (q (q (w 0x26c01880230076 0x1c2202ec8c30392 0x23e404a88ff0036 0xdaa056c0230076) (w 0x230c009888d0682 0x21cc148816c8027 0x280446181c90026 0x281446986ea8027)) (q (w 0x228c29a8b2f066e 0x25447f88df0026 0x4e05687b90062 0x23e2059c3191dd1) (w 0xdaa07dc03b0212 0x2cc19180fb1426 0x8c46181c90216 0x4c423081068167)))) (q (q (q (w 0x1e6c00980b310e6 0x23fc00d80ad12ea 0x8c01d88f9012a 0x9b2009c09b0062) (w 0x21c1c782130ed6 0x2ac3848a0112ea 0x212c6c940878036 0xe4c64681bd1cda)) (q (w 0x21c43981a70912 0x1fc01940ab91fe 0x122433f8e6d1b26 0x4c47980ab11be) (w 0x26c46181c900ba 0x23e400780950062 0x22fa019c0230076 0x237c01988730522))) (q (q (w 0x17400988f30156 0x25447f801b001e 0xc4011803b11f2 0x2fe2019c8c30392) (w 0x21ca02ec2e71cda 0x17433f8489010e 0xcc173801311e6 0x3c01d88f90392)) (q (w 0xc404a88ff0046 0x35fa009c8c30136 0x23e400988f50c9a 0xce04d80310076) (w 0x29cc02ec59b0b75 0x23d4326867f0066 0x254018809b0026 0x4e01d88f9001e))))) (q (q (q (q (w 0xa741c7815f0775 0x2ec0dc89910016 0x1eac2f680a703ae 0x19e431b867f090e) (w 0x60c11b827d1c6e 0x26c00780950062 0x22dc01d88f90c9e 0x28a019c0230026)) (q (w 0x41b203fc27d1382 0x6c2bc857d027a 0x9f4041867f11fe 0x38dc100864f1c7e) (w 0x23e40188183046e 0x4c45b809b0076 0x9ea043c0950046 0x1ff446f8a051f76))) (q (q (w 0x5fc2b783951376 0x146428e8563030a 0x21c4798e530ace 0x1a5c08c906b039e) (w 0x264454c806900be 0x230c03f8d9d05e2 0x118422388ff0036 0xcc33c86370cfe)) (q (w 0x80471f827d004e 0x8dc71b864f014e 0x3c04a80310306 0x22dc04d803b11f2) (w 0x60c02e80230026 0x4c45b864f0cfe 0x3c04a80310136 0x312007c03b11f2)))) (q (q (q (w 0x3b7451e827f164a 0x1c4c59f4013837a 0x8e2418adc8037 0x25da018cb010351) (w 0x3a6c28a40338b36 0xd843b3403b8a26 0x21141a2405d8352 0x36542ce874e80ff)) (q (w 0x8d411b8cd703c6 0x2560d48862810f 0x285404dc38704ed 0x2b60d48b768157) (w 0x2ce6868d190f9d 0x316495852b1155 0x235a07dc1bf13fd 0x2cd2083c90702b6))) (q (q (w 0x296a084c25f0e0a 0xf4a085c1b70c82 0x13b208fc361023e 0x75403f412793b2) (w 0x6f41568ddd0372 0x2a097c3910726 0x19e385806708ca 0x6a411a84a50501)) (q (w 0xccc080870b10e2 0xcbc17580670506 0x152c440413183aa 0x30ac41a83510d16) (w 0x21ec43c8593015a 0xb449988671496 0x824098800b12f6 0xbac43f80670506)))))) (q (q (q (q (q (w 0xcbc66b8333059a 0x19e0ea88710352 0x19c19b805110e1 0x8941c04067825e) (w 0x102c2f7412f828e 0x10420280c88263 0xef427e404187be 0x2f3c10489b2828b)) (q (w 0x57e08883be82bb 0x27c6ec859f1cc1 0x5b64e78237055e 0xee20bfc0691e15) (w 0x3af40ea819719ae 0x3220c1c35f037a 0x16920c2c20f1bee 0x9408941959276))) (q (q (w 0x3b2c50a818304ee 0x75419980e70766 0x1c7c34e4183837a 0x2c45ee890c832f) (w 0x11bc0cb89bd1166 0x37cc04f80691106 0x39c0808083004a 0xe24176837b1262)) (q (w 0x9dc329892b0e16 0xbb47c6820904f2 0x75419987430306 0x3f8408940b1837a) (w 0x62c63c8a528307 0x215c42a8975138a 0x3b042c38ee10dee 0x23e403f809f0e22)))) (q (q (q (w 0x1a428c83950106 0x62e0d380a480ff 0x62c0d9c80310c5 0x2c20c5c0830202) (w 0xe246f9818b00fe 0x18a46898f51070e 0x224410485eb072e 0xbb40db885d1a1a)) (q (w 0x94195810105c2 0x2ff43508eb70652 0x6ca03fc2e116f2 0xb841cb8d830306) (w 0x217419480830202 0xbac012807f19ce 0x6a4086407f85da 0x2072086c07f0163))) (q (q (w 0x3e342f783db0816 0x38da0c5c2e105da 0x6ce170874320ba 0x53a0e0c1a920a9) (w 0x290c089414f8b26 0x7260d489e0838f 0x2d920ebc85d19b5 0x2d1c42d80670352)) (q (w 0xb84232863d1526 0xa3c789832b0202 0x1cea0f5c3290e16 0x4041cb81f38352) (w 0x1c2c53483d08403 0x86e0d48e2e841f 0x87e08081eb03e5 0x109c2f1859f1991))))) (q (q (q (q (w 0x3db41c983dd037a 0x87c079811f0856 0x8047c685650e16 0xb8419482ed03d6) (w 0x326438888fe843f 0x22b43fc8906844b 0x27443982251262 0x47c0cf81a7116e)) (q (w 0x87c0f9856501e6 0xbb41008f8d0b8e 0x7ac194810105c2 0xe5c4018e2e8403) (w 0xbb4080821b01e6 0x7ac45b82010437 0x806528890e83d7 0x87e2f3883b0379))) (q (q (w 0x3d4425484bd0dd1 0x19a4141809a844b 0x11ac64e8ed90b8e 0x23e44308a6311e6) (w 0x72445b870d0c9e 0xca4789832b0352 0x26e0f5828f0222 0x22dc1cb8803164d)) (q (w 0x26c05582ed01e6 0xca4195828f1e26 0x884431409b85c2 0x3cc080839702ee) (w 0xb841948f130156 0xbb4195828f0136 0xbb45208f8c81e7 0x239a110c2e10652)))) (q (q (q (w 0x8c60d486211286 0x198a11ec1a91055 0x23c2118c1a90462 0x6744518e410292) (w 0x2bc0a08873019a 0x11840d48b6110c6 0x23da057c1a90cc2 0x8c4057819d8c42)) (q (w 0x94c11f40af847a 0x2bc47f42318192 0x7c789810111f2 0xa3c11280f303d6) (w 0xbb47c685c705d6 0x88417083290136 0x2442f18e26815f 0x89654e88e08443))) (q (q (w 0x39041418b611286 0x12a41c3838904ee 0x8f637781a907ba 0x34ec1ef8f690b29) (w 0x88432b823d15aa 0xbac17680af0e1a 0x3c4c195810105c2 0xca404d81eb005a)) (q (w 0x7ca04dc28f01e6 0x3cc04d832b12f2 0xca4080828f1e26 0x1c3432781f28137) (w 0x7ac04d80f30202 0x2be0db896a8137 0x21ec43f814f10f1 0x6a416180950116))))))))) (q (q (q (q (q (q (q (q (w 0x120434040f39f5a 0x4ac56980450c7e 0x22da022c211081a 0x1a8402282b101e6) (w 0x6f42f385030dce 0xb8417682cd015e 0x26c002832b0202 0x8d40d940458652)) (q (w 0x1143268e1c815f 0x11619582ed0b42 0x167c2118cbb15b5 0x8ec7a186330c36) (w 0xca404d82ed008a 0x3ce27a8112808b 0x7140eb81c9116d 0x11404d832b015e))) (q (q (w 0x116170832905da 0x2424095c14d1209 0x22bc0a688aa8367 0x240a0a6c1b30292) (w 0x20d40a688a90292 0x6ce0d480ad16c2 0xe840d48c9d13ed 0xabc3758f8d09a6)) (q (w 0x23e412b81bd0412 0xca4055804505da 0x26c11a827705c2 0x1408941d78656) (w 0x22da0f5c2eb0136 0xcac170807f0156 0x9dc104818a80ff 0xbb47c6810d149a)))) (q (q (q (w 0x114195832905c2 0x10f2055c09b046a 0x8d414081d70e16 0x25ac059859f1ef2) (w 0x26c17680ab0712 0x17c22740b38656 0x342c38080b300d2 0x1b9c24780f31572)) (q (w 0xbb410482af0dd6 0x25ac022800505d6 0x22dc055809b0652 0x6a4195810102e6) (w 0x1fc45b809b046a 0x392c6f281b2808b 0x25ac53286b30bd6 0xb341c4839f0742))) (q (q (w 0x22dc055809b0202 0x3f8455c86a100fe 0x13cc37582ed05d6 0x11619481eb008a) (w 0x1fe498829311dd 0x112055c1c90089 0x71c05540458436 0x114175809b000a)) (q (w 0x1e9471a8912808b 0x23dc1498e028137 0xe32055c8ff11f2 0x3ce38580b38476) (w 0x43600280790811 0x5ce19981c503d9 0x6ce1b285e71f19 0x19f42448c4901e1))))) (q (q (q (q (w 0x1c2c0de81b104be 0xd8445b81a9066e 0x11400281b302e6 0x29605282ed05c2) (w 0x12ac26886df1afd 0x2bdc56a85650aea 0x1c2078c70b08fa 0x122c6f7807b0712)) (q (w 0x95c07881ad021a 0x6f411780a5117a 0xbac1b085c101fa 0x140d9817306ce) (w 0x1c617082ed008a 0x95c03dc70b1aa5 0xb840d981bd00e2 0x4d427c407185da))) (q (q (w 0x394c7b683050dd2 0x240a052c045035e 0x63c22d814d0ac2 0x26044ba88350fae) (w 0x1ba43508709015a 0x29423e8ad50aca 0x20c2f2867d08c2 0x3e340d4825f0be6)) (q (w 0xe4c15589a10ec2 0x29142e081e3064e 0x1c411a8691015e 0xb8417682cd0366) (w 0x1c6002870b008a 0x2aac53681e31795 0xb841768235148a 0x3b5c19940a5808a)))) (q (q (q (w 0x212057c04505c2 0x2bc19380f19efa 0x2aa057c04505da 0x209c46f88b70352) (w 0x3e340d485c712b6 0x3cc1c982e105da 0xc9c0f68f8d0b66 0x6dc00282e105da)) (q (w 0x29603880a5015e 0xcdc4ad87af1959 0x294199836100ba 0xcca02ec04500e2) (w 0x6f41b281b301e2 0x1c602282e105da 0x1c2c0de82ad0e41 0x2c9c45b40a585c2))) (q (q (w 0xe4c1c380a50157 0x184a052c397076e 0x1c405240af846e 0x408a052c393072e) (w 0x20c3c040f18722 0x295c04082130082 0x44c3f681ab07b2 0x1b9c35c839509f2)) (q (w 0x80c0fe8f8d1736 0x47c45b8ddb0372 0xcc408081bf17f6 0x28d41c980f10042) (w 0x1061cb8361014a 0x3c41cb83b71655 0xcc419783930082 0xd12020c5b5014a)))))) (q (q (q (q (q (w 0x29615681d506ba 0x2940de40f39a8a 0x3cc1db8980814b 0xe0c2fc892a81e7) (w 0x51c2d5845b14ce 0x171c23080bb1bde 0x19f446e88b31246 0x200c3898c8b0cf2)) (q (w 0x20c0df81e31306 0x94412f8ab104f2 0xd841d483a707a6 0x275c40489cb01e6) (w 0x1d643ad875d141a 0x3ce15380410e16 0x1c2c55880830e49 0x23cc0798041074e))) (q (q (w 0x3f61d388a681e7 0x1045c7814b16c1 0xe94661810111e6 0x3cc052410d8746) (w 0x2b345cd40a5821a 0x192410183d907ba 0x44c073879f065e 0xd8405280210e16)) (q (w 0xf64530864881e7 0x1b9c44c86b909f2 0x3cc19982031736 0x6f405280210e16) (w 0x22c54640f386c2 0x1ac48888d110ee 0x226434988030b9a 0x6fc10186e71672)))) (q (q (q (w 0x1c2c5568333059a 0xd8402080a5116e 0x1ac1da88768117 0x22c3cf81359006) (w 0x1f3445b870b01e6 0x29402083b9037a 0x4d4199408b86c2 0x22c0ed879f01e7)) (q (w 0x22dc38583b90f9a 0xd840de80a50082 0xafc16080f28117 0x29445b808b03fa) (w 0x3b2a045c361037a 0x23e2079c1fd13e6 0x22dc479806b0e3a 0x22e0458fad014a))) (q (q (w 0x1ac38983a911fd 0x22c05288b711e6 0x2743af88d08117 0x275c1668c20826b) (w 0x1c6447e414d865e 0x29445b88f300d6 0x6ae1d281738116 0x2aa0d6c31102e5)) (q (w 0x4340b940ab814a 0xa4c31088e6821b 0x6a4334866100fe 0x6be15488b680ff) (w 0x29fa0d8c46f08b9 0xd9c4db41b386b6 0x69c15983d2838b 0x47e1cb811e838f))))) (q (q (q (q (w 0xcc41c981d51e9d 0x75424841c98666 0x24e452a41d7837a 0x95c80c41eb9226) (w 0xd8454183d30cb6 0x49c5a741f3946a 0x69c5418d44824f 0xf4c0fe8c608423)) (q (w 0x28dc10887668437 0x2dc7478a348423 0x2e7a05bc2e520f2 0x2e5c45142219536) (w 0x8be1358783141a 0xcba11ec3b7059d 0xe4c0e4804501e2 0x11419940f186c2))) (q (q (w 0x7261b08a35008b 0x28c2125c027137d 0x9447cf425384a2 0x3fcc3a7426595fe) (w 0x2451880e904a6 0xcc4132833484a7 0x16e4379426585da 0xcd4132835314f6)) (q (w 0x94e176800704a6 0x239c472814f11d5 0xac404b414f8352 0x99e1d68e54812f) (w 0xcb2022c045065d 0x9a608881db06c6 0x9ee0ed83650089 0x6a2143c92d0351)))) (q (q (q (w 0x193c2ee428d821a 0x12e02581a8852f 0x3f3a108c2110351 0xb0c4a3429b8e3e) (w 0x4762b2811c853b 0x420bec71302f9 0x2454840118e32 0xa960048524853f)) (q (w 0x7ca057c25f015d 0x34944a241f3823e 0xafe6ee81a8854f 0x152161c71316fd) (w 0x1c7c1a640558e2e 0xb5638782d485af 0x1ebc1de81a9078d 0x4216fc1910eae))) (q (q (w 0x192c37840118d9a 0xbc63878c8085cf 0x327217dc35b05f9 0x159441442fd8e3a) (w 0xc16156876885ff 0x1e02186c15b14d5 0x176c0e74317813a 0xc660b384ae839f)) (q (w 0x228a18dc28320cd 0x23dc466821d17d6 0xb3c38c88f2863f 0x6ac1674323851a) (w 0x2ac11e41ab8646 0x41aa055c1ab076e 0x2ac47e41ab821a 0x8f620d89e28157))))))) (q (q (q (q (q (q (w 0x23746638bc3116d 0x1c3c2a188b3116e 0x2ac2b282cf0a82 0xc9638788fe8647) (w 0x6f416085e90d01 0x4261c881090726 0x14f41ef80230646 0xb3c2a087670a7e)) (q (w 0x422191c0ab0aca 0x14fc29e83df0046 0x159416785410ece 0xdf45e140238156) (w 0xc8c458802311b6 0x41ac0558543116e 0x159416785410ece 0x15043b38ba30156))) (q (q (w 0x8e0558565059e 0xb3c084c32511f9 0xe5c191c0ab0aca 0x1d6463e87fa864b) (w 0x27439288cd045e 0xb340df81d5116e 0x67c1ae83310666 0xca605581a7064a)) (q (w 0x1c1c22186051835 0x5a41978f3f0f5a 0x1c3419481130056 0xc8c01185650076) (w 0x2ac192819f034a 0xd740e8403b86ba 0x39465f41698076 0xd7401d81690a2a)))) (q (q (q (w 0xee05580230aca 0x236a0b4c93711f1 0x1e5c38b88b1028e 0x220438b887c828f) (w 0xec6a28322834b 0xca662e80aa8077 0x41ac45b809d063d 0x67c192803b0652)) (q (w 0x2ca201dc0ab0aca 0x330423e84bd1976 0xcba18fc11d0aca 0x3af4383821b0f5a) (w 0x6f422389f906ba 0xc7c108848d1d82 0xea42c483a51606 0x159419182cf023a))) (q (q (w 0x8e01d80230156 0x193c72283a503ad 0x67c451403b856a 0x75e62c8149023b) (w 0x21ca08ecde30239 0x69c01188f103ae 0xc7e08481d78156 0xc8e485870f1219)) (q (w 0xc96441870f1101 0x22da194c02311e1 0x1d3c466803b163a 0x37c1f385a30b3a) (w 0x285c24d87bb0002 0x14a429384690926 0x2d1461b8c130a0e 0x21cc47d88f7082e))))) (q (q (q (q (w 0x1d6451289d70292 0x69c18f8329023a 0x2ac0cf88a30156 0x28fa000c71711f2) (w 0x2e8c2be83a502ba 0xc7c055800111f2 0x1c5c47c40018e2e 0xd46aa81bc8077)) (q (w 0x28ac173857f0b3e 0x2ac1d4803b0c66 0x4341831f0046 0xe5c52c865a806b) (w 0xe940de835d0582 0x2ac385857d0752 0xee0008683063e 0xe0a06fc64311e1))) (q (q (w 0x275c4668b0702d6 0x67c01187250eb2 0xe5c2e888b70156 0xd40008683063e) (w 0xe5c1e68606806b 0x305c18f906b074a 0xec0008683006a 0x647e871711f2)) (q (w 0x2ac00089830239 0x42a000c02311e2 0xe940de827f03c6 0x69432782b514ba) (w 0x274046886b03ae 0x69c18f80010106 0xea405a40018156 0xd60008325034a)))) (q (q (q (w 0x8443278ab10169 0x27404688b7006a 0x21ca01ac0830002 0x2ac44ae403b811a) (w 0xb3c38580830566 0x401d8a83006a 0x1c2c73a40358fc2 0xea41d3867d127e)) (q (w 0x237201dc2bb04be 0x1412085c8db0e1e 0xaec4f4411d8fa6 0x1e3c38788b082bb) (w 0x3120a8c32302a2 0x1ce41c1821d1746 0xd422d811d0fb2 0x2ac191803b08c2))) (q (q (w 0x42c0a8815d116e 0xe9c1d482cf0726 0x582062c0230002 0xc8c06284170e1e) (w 0x47601183a9059e 0x105c08e8ba31255 0xea41678323018a 0x299c47b40c58046)) (q (w 0x116c4788413082e 0x314385810916ba 0x2ac1d4803b08c2 0xee00080350046) (w 0xf4c07a828301f5 0x2d401a88330772 0x14346ee80010076 0x6fc0c940c58002)))))) (q (q (q (q (q (w 0xd407a83310202 0x4578828306ae 0x5440de8303016a 0x428682bf0216) (w 0x350c01180c50076 0x3744000803b0a1a 0xee01d80010a1a 0x86c1cb87670aa9)) (q (w 0x6f41ae8a831d7a 0xd400083910726 0x26345ad40b58076 0x23c443988f9119a) (w 0xec00088c8818b 0x28340624109816a 0x260453189eb1396 0xec3c8803510c2))) (q (q (w 0x2332062c023016a 0x42e47888731f36 0xb5208ec0010431 0x167c20e8715033a) (w 0x2ddc5058a2513ae 0x2d420a8c6ef0f22 0x299c0bf842707b2 0x23e40a88d930b3a)) (q (w 0x9e404f81e3064e 0x9741af82511562 0x71c08e8af10772 0xec055870b0566) (w 0x2a0c01180b50dde 0x2a208ec001018a 0x2b9c065801d00d2 0x299c209845b08c2)))) (q (q (q (w 0x8f2054c2b904ba 0x39e20a8c0b50002 0x32c5a8801d0092 0x37c12e846115ce) (w 0xd7c0de82b90152 0xd4011815106ae 0x2a0c37780ab0e16 0x7608e8001018a)) (q (w 0x40628a831ba5 0x2bc42c680f48157 0x22aa065c0350002 0x54648288d50a92) (w 0x26745b7901b1fd5 0x5443108ef502f2 0x90c05488f9184a 0x742d180cb037a))) (q (q (w 0x282c53189eb1396 0x2ddc43089d7102e 0xec3c8870b006a 0x40628a830046) (w 0x2ac05a811d116e 0x1a8c0bc88f6803b 0x2a447c855f02a3 0x272c20e80cb037a)) (q (w 0x275c5128a0b13d6 0x2ac00e8b7710c2 0x314541811d116e 0x401186ef0f22) (w 0x1c2c05a803b006a 0x422055c8ff003b 0x316000835d1506 0x314055cd450155))))) (q (q (q (q (w 0xc3446640c584c2 0x233c5838a8a8213 0x275c05a80230212 0x22b2084c8f716ee) (w 0x30da08ec8b10e2e 0x5a448f8417028e 0x4241088927034a 0x42605a803b0046)) (q (w 0x199c33285a71239 0x1864343826b0c3e 0x104c1098a6313d6 0x30e45ed89a30eba) (w 0x51e14a846f031e 0x23e20aecb071a05 0xec01a815d028e 0x8c08480c5016a))) (q (q (w 0x84c5d641478e16 0x22a409d845b0b36 0x218402a89eb1396 0x22b438b846f052a) (w 0xec01a81471162 0x15608480c50e16 0x21ba062c95f18b1 0x8c02a81a516b6)) (q (w 0x15605a803b006a 0x280405480cb0379 0xd44c087090fae 0xec108870b04c2) (w 0x42402a80011506 0x22dc75e80aa80ab 0x220a02ac00100aa 0x8c1d58767018a)))) (q (q (q (w 0x15400e80b50076 0x7605a80550492 0x7416783ab0ecd 0x1c5c46d40558076) (w 0x5343ac40a991ae 0x86c02a811d1bc6 0xd41ae82110152 0x249c05a80011d7a)) (q (w 0x74167803b0046 0xb3c3b383a5147e 0x3ca000c03b003a 0x760dc800106c2) (w 0x11e2011c1d5116d 0x41b085e3025a 0x6f400ec01d006b 0x1561e9803b874a))) (q (q (w 0x195a054c71d11e5 0x1c3422c824104ee 0x10ac78180051e26 0x3b2c07386b70306) (w 0xd41b08a350666 0x41d483a5037a 0x233414a822e8157 0x6fc0ea88b710e6)) (q (w 0xe941d481bd0156 0x69c0b8866f079e 0x2a638888ff0152 0xf4c018803b11fd) (w 0x41b080a9023e 0x274011403b8e22 0x9c2054c01d0156 0x3dea05ac919034e)))))))) (q (q (q (q (w 0x6f445b82fb0606 0x41b080a9013a 0x16744c385d08153 0xacc1d286d3037a) (w 0x22e443b8e4b0342 0x41b0809d011a 0x2d41d480a9051a 0x41b080548153)) (q (w 0xc4478a87e080ab 0x1544f180c581ea 0x41b080a90062 0x2d2018c7110e3a) (w 0xec018811f072e 0x5c4000871d0e22 0xccc09488048063 0x16743b6812d1b7a))) (q (q (w 0x6f401a85d103aa 0x41b083a91c96 0x180c4038bbe8077 0x1adc3868657130e) (w 0xd400083611d96 0xc601888f88153 0x6f43b681290151 0x1541b083331d96)) (q (w 0x15600081c90752 0xb9468c86550dc5 0x28d40dc8d6305f6 0x2a600083610666) (w 0x5dc01883ab1145 0x95c06281bc8063 0x27fc000836107a6 0x6fc1888f15116e)))) (w 0xa0c12b81bd01ea 0xc4000836107a6 0x16b 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644579511),(1,220453289410566),(7,182),(8,8486502173637977514081),(9,40047821165932021996191961378496831660),(13,68725986951197),(14,76473413397077670831202473),(16,123160269013145),(17,100616656707630),(24,131954348843137),(25,73450914551757489952866442),(26,9335092938926311530665),(28,1573050),(29,5132004293963976737216328552013985),(31,9335137998015013806255),(32,1008928925031030967),(34,1121499123901980838),(36,977373488317800582),(37,1121528813467213953),(38,13355960682153648021546),(39,83021718044686),(40,12885434424),(41,16712007861),(42,5132043908650766721873912456921254),(43,1121530462734917785),(46,76171514118675878886400139),(48,130853493915663),(51,67404514350054094280982544),(53,869295341987176495),(56,9298280512273448853676),(57,122058274218137),(58,9335174024610325127337),(59,1572920),(61,1085490119702872237),(63,7464550728467797665528642026471471),(66,623997044361407791257462661287),(67,73449143452635238231269527),(68,1414189110826254383),(69,9187487477632387702964),(72,1089998668676251814),(74,12885082126),(75,1085494518957334697),(77,131956428898385),(82,1008928925030998191),(83,71939572589096243238879400),(84,626470204061524818691053969574),(85,5132043908951928234096096936509601),(86,3408064),(87,1058470169796796589),(88,12886139023),(89,76171182144862937689841803),(90,1080970025723297952),(91,75264598469620856327168181),(95,1121528812863299737),(96,1013431976714248337),(97,596754504224666594391851450513),(105,1288149352678916118),(111,1504330933032583182),(112,534854176828936409132123234440),(119,6125552635188981368508883293814790),(120,1121502422638190767),(122,12282405030),(123,1572912),(125,752171509736661006),(126,1008912431013691420),(127,534854175943384603354314457224),(131,1080983769819512859),(133,119859250856064),(134,123160269168823),(138,1058469622188753101),(139,13577312604388663763017),(143,1121502422638190752),(145,75264598474125007253766312),(146,563012083009724464),(147,32438948700182),(149,916146359274931756155043266610),(150,1139547611231748280),(151,265739867751890958),(152,1080992019110371496),(153,1008926170479853643),(154,8264979100323067723823),(161,4381495706021261492624337325392006),(162,532528),(165,12483526683),(167,73148646198845036336513074),(168,1053911040402546801),(169,614090803521227667738425557089),(171,66498779112442267255906444),(175,100615582834826),(182,73148683038287243408384145),(185,1008928925030998196),(186,134702188298408),(188,68727262290027),(190,1585335794821455960),(192,828762945340530717),(193,75264635295529717749399686),(194,317181384845330884921201120547695771091078),(196,166037463359530),(197,5111783786803820587637561634480296),(202,1085498366912831664),(203,62126769225745),(212,1572993),(213,1085490668452110511),(214,1103505068974940343),(215,97318390079534),(216,1504264402646474766),(217,9187573055923462529205),(218,222104838832168),(224,12886138894),(225,31131758528153741401669642),(226,1121523865665069209),(227,1013416031379906705),(228,1121502422638190758),(230,4612203994514123972650),(231,623997044324505296460544606380),(232,116010826260627),(239,222654258888719),(245,4868332954607587000011497868017678),(248,616567288468599684212614488240),(249,9187347844051894534289),(251,576519582752784426),(256,8634112177563386011744),(259,599232500034115663481835536518),(261,9187577560622870315190),(263,623994324019996187069093912748),(266,8966189605742276034694),(267,32340684347767820887670790),(271,75264524660128214834176180),(272,616566984133977235132457009320),(274,981890280205058075),(280,4746598883509989897574609851596936),(281,1573049),(293,1094477526070321287),(294,76171477315281164759916679),(295,1053939631262097546),(297,1094506113641406611),(306,1094477526070411414),(307,72846562295386971605172393),(308,824256599686324359),(313,12081045672),(317,1121499123834757255),(323,133049564938337),(324,8670811988390934077609),(327,842273747645841542),(331,1085468127255666827),(333,175929444278319),(334,8892371075658583056529),(335,8634076146022420242579),(336,120409073868934),(338,76473192009125538680750227),(339,75264524574537829064302766),(347,4381495706021814894946548746158214),(350,9187564047073665196177),(353,68725987016733),(356,74962256293718160435437736),(360,75264524651099022461124785),(361,8892344075504718160017),(363,1441278886633414721),(364,9150404801458388541468),(366,1071985917487882413),(367,35737349308430),(376,563016481593196636),(378,8929066404872709161106),(381,76473745650164369345388712),(382,7584096344),(383,76473487368722993284546764),(386,71938207534537838200750214),(395,25841342136342),(396,986391134678147211),(397,1071952929722081295),(398,238047421874214),(400,1013431975439179921),(415,864793944402690076),(420,1441222253865246745),(425,133605830647955),(426,70375254458385),(439,3506368),(443,3383488),(444,1116998273120706712),(447,71937986182618902122774670),(450,28790087702),(454,9298240007917839073450),(480,175933739245624),(481,2351296),(488,8781713157805590659281),(502,1040437629345521831),(519,5111783787408652625982233968566452),(524,104576326562183575138156550),(533,9187577550726460014753),(537,101167352037399),(549,9187564022332707479729),(553,114910240563337),(569,4612194984013112664081),(573,1080969473349263407),(603,8523238035800989048982),(604,1085494517749383337),(605,1094498968963309715),(608,481917599077490726),(612,14462490561363849658374),(614,4746638500612454566952378854408239),(620,5111781311226268831380319266767016),(622,1837521980254421017),(623,71938207521027039251513483),(627,132505379938449),(629,1032515441575166157706720682010),(630,172627285393437),(640,576519582350270546),(641,1121528812863414441),(645,576522879072927791),(647,1085496717980573866),(668,837755302262603823),(669,70373106638865),(674,8228076619823022727337),(676,8965694149300729634845),(678,97315369525304),(685,1040432130579177622),(715,70370489188366),(731,128106460790951),(741,307042983687456023622700843014),(742,8707921672963121168558),(744,8929093428670369226921),(745,13208620921142909927527),(746,8486331036855090684078),(771,599232499111769452597506064552),(773,8892389112049942503569),(777,1062978719843737770),(785,9597616150),(789,73450914551758589800177839),(790,562999985562935343),(792,8781708621217057087630),(814,6899906536868456636566),(821,9335138000213970198737),(829,918831641232777354),(835,1094503917571096746),(838,576524531696025650),(854,9187523493234663153830),(856,1139544311555612853),(863,14020660539481039831132),(867,9335169527061703000269),(871,1121515066753458342),(889,73450729886136376067539078),(893,1585337444088897613),(900,3539072),(909,8120705049),(913,213856219643910),(915,216055242899462),(916,8228072111824878878862),(918,222652312666118),(919,224851335921670),(920,224853617901608),(923,1292559484488826894),(929,1085468127255675049),(930,138548934877277),(931,1116998272919207993),(932,7583834159),(933,1711489362825191531),(935,1094498968359362743),(936,175934277034049),(937,136901614207129),(938,10134487066),(944,1085463729074946190),(946,36269877760486248263516184),(950,1139547611231617208),(951,3186983),(953,3186987),(954,1121523862846480534),(955,12416188481),(956,76171514199760463455395985),(958,130853494702126),(960,211692274780913678),(962,316946806048744545341571121166),(963,9187573052623585460403),(964,3186995),(969,136905372786861),(976,3383611),(978,131951059804241),(979,1058470171944280203),(981,1094503917638443208),(982,136355885244595),(988,3547457),(990,3099395317538511470598),(993,3318099),(995,224306009833544),(996,8080516178031825715357),(997,16443080872),(998,1121502421430018193),(1003,3514703),(1007,1099011914909565140),(1008,1425423),(1012,3514715),(1014,10201784459),(1023,28110587807869520008265734),(1028,3449191),(1029,576517933821083686),(1030,9187564047073396727953),(1034,8228229747708448317593),(1035,3416427),(1036,3481963),(1037,8781492448434943303822),(1042,126455515504777),(1046,576511335945814042),(1047,1022418831984132266),(1051,3449203),(1052,1121528813870252208),(1053,1085496717980688557),(1059,68727597850716),(1061,1121528811319795872),(1068,70375254491216),(1069,8781474434036165386382),(1071,3440768),(1072,3473536),(1073,8590114830),(1074,2629760),(1078,96723215973965199523192879),(1091,12282405014),(1096,1121515067424448672),(1098,1121502421832769696),(1099,4612122915974116999197),(1100,76171514204269011489185972),(1106,623996742166819330510323900585),(1114,193522167455817),(1117,1080959577744744497),(1120,554655474211205496263647387707),(1123,25390246441301327309316143),(1132,13356005721448725102683),(1175,6899906535768945041435),(1178,16443121832),(1180,8264925050529462878257),(1181,14832836817),(1185,8590467120),(1191,238047489024038),(1192,1094503917638443206),(1193,1121528813870252205),(1197,3383424),(1200,70375254458448),(1202,3481959),(1203,4722884455657577693222),(1204,100617260703894),(1205,16980074664),(1206,1040455773703159951),(1207,74962256325246109491986630),(1208,119311240405195),(1209,576522881690370096),(1210,3547423),(1211,8670987650769452613770),(1212,1058448728514674830),(1215,842269349062525062),(1216,3506304),(1217,2351232),(1220,73148646162831085275332746),(1223,6161789040199125565487),(1224,1094477525801844870),(1227,76171477315281164759933111),(1231,1072111387911986405949902807054),(1237,869295341785849903),(1239,15906463915),(1240,8154325639884241059904),(1244,1139547611231568050),(1250,3514721),(1252,128105521250476),(1253,3481935),(1254,8191340772507713200275),(1255,1058448728514699406),(1256,76473745663680668939780263),(1258,8302025739450220486801),(1259,3416379),(1261,1121529912375025817),(1263,102814874558598),(1264,10134487087),(1266,37783101318056363772248104),(1267,139103322218696),(1269,3481903),(1270,828762948696539183),(1271,1013430877135978650),(1274,136903694680245),(1277,130304208887976),(1278,27716345878),(1280,3547439),(1283,1040432131183337622),(1284,139103053766856),(1286,3514655),(1287,9187573042176412975271),(1288,9298244511517399384240),(1290,106114953126063),(1291,213310893555784),(1292,15101321306),(1293,8781708627814328426662),(1295,1139547611231699122),(1296,1094504467595583658),(1297,7674638263315078430856),(1298,3416411),(1300,9298280537558256320614),(1301,9335169527061703041229),(1303,5111711971772808855189187672096916),(1306,1121502422369714342),(1308,9003105606937009897652),(1309,842273747176325270),(1311,139101174399144),(1313,1121520015226888345),(1314,67404514350054094482522262),(1315,238052857880624),(1316,702630269467648091),(1318,1040432130981970062),(1319,8781492448434473517195),(1321,1008926173768187931),(1323,842274297670353043),(1327,842274297670213779),(1335,6494024117452704669832),(1338,623994626362167563072124059817),(1345,869295344739156113),(1347,13651153631026661179442),(1348,7969817691493806317718),(1350,3947868971642804027406),(1351,828762947891232815),(1354,1071985919098314891),(1355,70374851469341),(1356,1071985919098216587),(1358,864759304283488283),(1363,990912328102002771),(1364,74962367014719950362878150),(1366,1121496924475957398),(1368,130853629173902),(1369,1008928924628115603),(1370,10552672637127211581454),(1371,828762948696744074),(1373,1589829496293703727),(1374,576519582283071502),(1378,563008783400837149),(1379,1080943079768596527),(1380,8228090131721684828175),(1381,1071953479747092526),(1383,183632468197390),(1386,136904298930380),(1387,71939793995057819854397504),(1388,9298280542513307254996),(1390,123709890977992),(1391,8634112159971199967296),(1393,76473450479738445022986409),(1395,936843840987472008),(1396,9187577558973267247304),(1397,9187564045975026393257),(1398,9150638968851158327395),(1399,8486326530506415587462),(1401,8966158054153451397289),(1402,139101107224744),(1403,132506252378321),(1406,1094477526070509718),(1407,1094477526070542490),(1408,106115221528736),(1410,139104060383445),(1414,436899747295928368),(1415,1099011914909311159),(1416,9335110971468977643707),(1418,73450729908654924564381864),(1419,136905573990569),(1425,70375254491224),(1430,12550733981),(1437,13356005721448725102666),(1443,98967926169768),(1449,8590319642),(1450,1094477526137757831),(1451,76171292834334579537576138),(1452,193521630584924),(1453,981870489264152590),(1454,2744448),(1455,70373710807054),(1456,8590147606),(1457,70374851321878),(1460,17531121683048928624328710),(1461,8966176068551893532811),(1467,3408000),(1472,71939757254709658328088714),(1478,837765199746654355),(1483,157234122432526),(1484,109413756493959),(1485,1121523865061089449),(1487,8486331036855090659496),(1489,16175161566),(1490,13208413754460270772294),(1491,824256049930616982),(1495,9187550532427432263849),(1496,1121529913046130869),(1497,15772475614),(1503,1139547611231781084),(1507,8966180598543021744346),(1508,1080992019110232231),(1509,623997044361407791257462669479),(1510,1121529911972389045),(1512,76171477315286115515269330),(1513,86447125308448151752818735),(1520,8781713157805590659276),(1523,1139544312227045589),(1527,65288156192370657376403591),(1528,98417969029258),(1531,19193348113),(1533,101167352135815),(1534,1121530462130938039),(1539,16309305525),(1541,19193315345),(1544,133605831123122),(1547,16175128798),(1548,9298244509318174679241),(1549,9335151511563212128460),(1551,1558314197728321565),(1553,1040432681274515591),(1557,70373106712624),(1560,226507985788976),(1561,1080959577745260609),(1565,8597223194669492920498),(1574,563009333559427101),(1578,101167351095319),(1579,70374851321870),(1580,8590147601),(1588,12416549032),(1589,175934276608065),(1590,14020088508102268952605),(1592,9187564047074940698824),(1595,1094498968896159890),(1597,13355960682703672369243),(1599,9335169527061367455961),(1601,33853944816841031007174696),(1602,224851335962634),(1607,70729023428980979499384970),(1613,1378133375638200343),(1617,1085473625417711761),(1624,183632065593358),(1625,1071983720075436198),(1626,76473192009122789901680778),(1629,1139543212648243404),(1635,9298212957725321977899),(1641,73148646162831639393763532),(1642,74962367014719950362837190),(1643,1094477526137757862),(1646,71939646596776408078729384),(1648,599232499111764944048062873734),(1653,1121502421899804825),(1655,9187564045425740357849),(1659,1121523865061171353),(1666,576524531696156754),(1673,623997044361407791259610415304),(1675,981886983817609243),(1676,14564253847),(1678,1121529912375042229),(1682,9187564043225643098295),(1689,73450729886136926427529384),(1694,9187564044322335940742),(1704,8892402627796627038377),(1705,1085498366040080557),(1709,1121523315305160857),(1716,1139547610829095096),(1729,1135041812513890484),(1737,9298276039463032750258),(1743,37782510941179012280868881),(1746,1558304301117038618),(1751,1441220608355999797),(1753,1747432393037717551),(1754,123709890822301),(1755,13429788193594314203180),(1756,1819489987075645487),(1757,102816485294234),(1760,1094503917571219660),(1762,119861331779730),(1765,1630361895557619754),(1769,12953387165),(1771,1121529913046163637),(1772,1040428282691272873),(1774,12953542824),(1775,1085498367919390893),(1777,157236269916174),(1784,8191340776356541169818),(1785,98416425255046),(1786,8966135548799832473746),(1788,1040432681274695830),(1789,71939609680754869359984774),(1798,1360113478899384337),(1799,1504264404458881038),(1800,55012618834602977764950150),(1801,1071983720074961031),(1803,96722330359104077384130607),(1805,133055739748498),(1808,9335174031210079281335),(1811,139100771745960),(1812,1071985919098724522),(1813,824256600088977543),(1815,8590319638),(1818,1008885488952279121),(1819,1085464278964977830),(1820,102816283992218),(1821,1071983720075149446),(1822,8966189605742276296870),(1824,8634076146023963771018),(1827,1139539913509036205),(1829,15772401839),(1834,8892402627797768110256),(1838,1504261105521393734),(1839,1504261105521393678),(1840,8670987648018593210506),(1846,16175194339),(1851,1121502421899878560),(1855,1013432525933666450),(1856,6494042137350181625991),(1857,788223404620783751),(1858,123709286916241),(1861,1085496717980590253),(1864,9187577558973266985127),(1879,981901281160921287),(1880,56221839824645732097507474),(1881,596759038692839543301761269936),(1883,1121523865061171383),(1886,869295345141883040),(1887,134704335896755),(1888,131955691233424),(1889,136354475475033),(1890,1135035757280059467),(1897,1071984816164249742),(1903,15503966383),(1908,19193520150),(1917,13208386729564038815782),(1922,6789226075723660411014),(1929,101167351849095),(1939,8929296117045168758982),(1941,1121530463808970936),(1951,1013430877135913114),(1959,842273747646120104),(1963,869297544702058663),(1964,128656887865482),(1967,1841985993033531402),(1969,6899906535768945041562),(1970,6899911046515666509959),(1972,136903225057464),(1973,9187491977930661314694),(1975,8781492450084345192587),(1985,73448811159008440918695962),(1988,8671010152272834715817),(1990,9298280542513306992820),(1995,136901614297260),(1996,824254950418882710),(1997,70374851567633),(2002,828762948898177171),(2004,1288149350664855566),(2006,139104932995265),(2013,12215058455),(2019,28455182449),(2020,183623408468015),(2024,166029477404710),(2032,1121530462734844057),(2038,837769598330101899),(2040,1099011913835569335),(2054,8486484175187554525358),(2055,98967926202513),(2060,1094475326778867880),(2069,1117015863091535952),(2071,9187573055923462873297),(2075,1094498966614499475),(2076,1914089222441812010),(2090,10134487054),(2095,132503232192687),(2101,16175055023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568800 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b5447b81150215 0x2a0c47f887308e6 0x23e475f8ebd116e 0x7f451a82090dce) (w 0x2d4448836107a6 0x23340188001023e 0x52a05ac001023e 0x21a2062cc59033e)) (q (w 0x67c1b080c50302 0x401880b5034e 0xfb402240c5919a 0x32e062800106c2) (w 0x3dac079c2530e19 0x80c5cd83310af6 0x37747b280711796 0x11406583930722))) (q (q (w 0x41b080b5018a 0x2740189054816b 0xea40de81d5116e 0xe5c1e980ab074a) (w 0x3160008361016a 0x81c0758df116b5 0x2334062833119c2 0x22dc277857b013a)) (q (w 0x80c0ea8b9b03b6 0xea405581bd13a2 0xd841e983a5072e 0x405a83ab0062) (w 0x7417d8a3e8157 0x2ac1cb80c58002 0xd40de40ab816a 0x2ac1d283970752)))) (q (q (q (w 0x24e47064035816a 0x1ac09a40ab90ee 0xd41d58031116e 0xe5c045803b072e) (w 0x41b083d3074a 0x2a40de403b806a 0xea40f180a51c96 0xec062801d006a)) (q (w 0x1544c78910803b 0x23441d2808b1766 0x31400e88b700d6 0xa0c01a80310002) (w 0x3f200ec3970076 0x2f2c69988d10a92 0x1ac48c81bb036e 0xc401a801d116e))) (q (q (w 0x21201dc00106c2 0x41b08b9f2032 0x23041dc4055803a 0xf4c00580f311a2) (w 0x7f40ed8bcb0116 0xd8401d80550372 0x7445b806b0002 0x273201dc031006a)) (q (w 0x1c34198859d0c1e 0x2c17781d10976 0x6b40dc81db1796 0x41b08e91003a) (w 0x13b445340a9806a 0x27ac4eb80ab0336 0x2d65808fc716ee 0x154166818b11a2))))) (q (q (q (q (w 0xec48080a9173e 0x244c0008361037e 0x7445b806b1232 0xd845478031006a) (w 0xee01888b70002 0x11cc43b819b03e5 0xe8c0458bb31222 0x40404e812f114e)) (q (w 0x72419982cd11a2 0x244c0008361146a 0xc445b806b1232 0x15601d801d006a) (w 0xb8c46880b50379 0x246448982cd05d6 0xd401888b700d6 0x41b081bf003a))) (q (q (w 0x7740f3800b13da 0xd8445b803b00aa 0x392a01dc0310002 0x15601d8035014a) (w 0xc1c36781310dcd 0x741b0840f0ba2 0xec01a80a51dbe 0x2a600081c9146a)) (q (w 0x3c4c02a8a15191d 0x2a405b81c906c2 0xec01a80a51dbe 0xccc073800b0002) (w 0x1560008361146a 0x2a60008361206d 0x2a05ac6211899 0x167402a81e10152)))) (q (q (q (w 0xec01a80a51dbe 0x3161888e908153 0x29476f80a91796 0x7402a803b006a) (w 0x294725800106c2 0x228a01dc03b006a 0x23ca02ac8ff0036 0x283c5e540a9806a)) (q (w 0x2ff41988333060e 0x1cc1d384d30226 0x23fc05a88a312c2 0x24002800106c2) (w 0xc405487a50076 0x22dc72588f7003a 0x1ce01880a900d6 0x23e2054cb5d01bd))) (q (q (w 0x1fb4670407380e6 0x5cc0528021016e 0x1401a800100e6 0x1bca039c03b0012) (w 0x2745e581eb0202 0xc445b831100d6 0xec002801d006a 0x1cc0228e91037e)) (q (w 0x1147ab800106c2 0x1ce000836100e6 0x59c3ac84eb1201 0x4045b58ee90282) (w 0x1c438686f30cae 0x6dc48c88a71796 0x22dc0f6806b0372 0xec002801d0062)))))) (q (q (q (q (q (w 0xd40208361008a 0x1cc000811f0336 0x41b080451eae 0x32420284f88083) (w 0x1e40c28eb70092 0x137c0de86b904ea 0x3a440ea8311081e 0x104002801d006a)) (q (w 0xf4c0d0803b013e 0x1cc00083610566 0x9dc11583b88093 0xf4c0cd804901ea) (w 0x41b082b3013e 0x104039803b003a 0x66c09388a68093 0xccc0f982cd0202))) (q (q (w 0x23440008361146a 0x6dc3e683b880f3 0x1ac03c81ed0372 0x1cc0208049116e) (w 0x7401a80310002 0x1e2020c03b000a 0x2eca024c0010392 0x24e426680f50116)) (q (w 0x1ac48989190092 0x7401a8031116e 0x12600081c90082 0xd402480a51dbd) (w 0x25446c140498082 0x1b9c75b83e10622 0x1e143eb85c708ba 0x1334055808f0f06)))) (q (q (q (w 0xd8449c88771c6a 0x246448981bf0002 0x1240f188b700d6 0xd4018801d0082) (w 0x27439b8b96803b 0x23440ee8dd3114e 0x78c45b803100d6 0xd402481bf0082)) (q (w 0xb343f6833080e7 0x2e5c3ac89d709da 0xa0c1e981a1013a 0x374c45388d100e6) (w 0xd8401d81dd003a 0x78c45b806b0002 0xc401a80410092 0x1041f68048803b))) (q (q (w 0x1754340401d803a 0xf647b48c190c8e 0x400e8fad06c2 0x1b9c263803189f2) (w 0x9841538d3d0252 0x1140868ba31eca 0xe4c0388331023e 0x41b0801d1f5a)) (q (w 0xee0788000806b 0xd601d8035116d 0x72020c793039d 0x31543c040499746) (w 0x1244958cc7151a 0x4347d688dd013a 0x41b08035003a 0x8840db803080e7))))) (q (q (q (q (w 0x3adc02984c70252 0xcc40158d3d0dce 0x41b083d3003a 0x244426088d08063) (w 0x26ac1308031059a 0x12401a81bf00e6 0x4345d14031821a 0x34647934049803a)) (q (w 0xb443268d250366 0x41b083310baa 0x7415d82c1037a 0x243c10085aa80e7) (w 0x1dd448a8f2b0b8e 0x1cc1959019060e 0x9ac3bf88090092 0x9841b08877011e))) (q (q (w 0x6f41628283037e 0xc400e82bb0582 0x3bec51440798002 0x40643ba82870b8e) (w 0x196449580730656 0x9ac3bf880904c2 0xb040de89ab013a 0x400e8fad0576)) (q (w 0x2e8c03581bf0506 0x74086803100f2 0x2241c287a88063 0x2374024892b00d7) (w 0xd400e8fad1356 0xccc0808a35059a 0x12600083610062 0x40451a82cd00d5)))) (q (q (q (w 0xd446883610666 0xc602480310002 0x1240188ba31221 0x22da018c01d021a) (w 0xc600e80310356 0x161457b86b917f9 0xbdc0de825f0cfa 0xec32780310606)) (q (w 0xd8400e82b507a6 0x28c0048f050002 0x7432781c7060a 0xd8478980311486) (w 0x69c65140358002 0x95c22581bc8077 0x41b0884b07a6 0x12c4f04049803a))) (q (q (w 0x12415a88b70002 0xcca035c01d0062 0x22dc04e806b01f6 0x12c1b08283056a) (w 0x7401880490002 0x7401a876080d7 0x14e445b407384a2 0xec7d683b900e6)) (q (w 0x1240cf804b06c2 0x4181801d0062 0x3eb41c980708077 0xee01d8001003a) (w 0x19fa020c64d0081 0x16147b583b904a6 0x3eb475b80531132 0xc4024819f003a))))))) (q (q (q (q (q (q (w 0xcc4197802b00d6 0x12e00083610076 0x60c0048ba30481 0xd4188827d0856) (w 0x34f46ee81bd0c9e 0x12400e804b0bce 0xcbc015806b0062 0x41b0803b0662)) (q (w 0x6dc0398b9e8063 0x1ac01d80410062 0x41b0801d1f5a 0x5f200ec0390003) (w 0x238c47388cb1576 0x385a018c8ef11c2 0x1e844e287af0ae2 0x367c48240358f52))) (q (q (w 0x224495887b1222 0xa442918b0c8077 0x234446e886f119e 0x202a01ac0350076) (w 0xee48789150402 0x6fc00081a900aa 0x1e4c1ce8d33008a 0x1f5c06f4041836e)) (q (w 0x22dc024c09d06de 0x1c3410f80410aca 0x118400e8d330b3e 0x95c0dd80010cfa) (w 0x171c3c981b704be 0x21e477d887a8083 0x237c1e38bd30522 0x21843d78a0d12ca)))) (q (q (q (w 0x32445b895b1302 0x7b40028f131312 0xe241ce81bf104a 0x6a4303804505d6) (w 0x97412b81bb0002 0x458a81b7173e 0x1c2c2e38793036e 0x106020866d0c96)) (q (w 0x139c28980350061 0x118426981a91276 0x1a04166800112e2 0x192c38586eb098e) (w 0x22dc12f82570cf2 0x34cc5cf86e70d2a 0x1e4c0dd80411f1a 0x11f456a4031836e))) (q (q (w 0x10437586810062 0x1f7a018c25f04ae 0x17940ca8a091cda 0x1db40968bbf160a) (w 0xc41cf86070d6e 0x1e4c12b81b70376 0x404a403184be 0x295c7b7800a806b)) (q (w 0x784327801d05da 0xc412b82511c6e 0x4040418034803b 0xd601882510ec2) (w 0xbac835805d0015 0x7841cf80350662 0x95c01882511c6e 0x61c3608054806b))))) (q (q (q (q (w 0x2164269851d0dd2 0xaf405d803b12c2 0x1e4c0d480a30912 0x118433c85c704ba) (w 0x1d8412f82570cfa 0x94471b81e1037e 0x2412b80310c9e 0x6ec17b80e301d6)) (q (w 0x400e8331006a 0x742cf86130382 0x97c00087610106 0x763c9803104a2) (w 0x273a018c09d01bd 0x6f201ace611532 0x364a01dce8b012e 0x2bc72380331fda))) (q (q (w 0xec0de82c9045a 0x19245f0403b8b36 0xce11680328083 0x1c2c0de822d014d) (w 0x3ea468b818e8097 0x1ae0fe8ba680a7 0x28a038c06502dd 0x1f82039c0070012)) (q (w 0x3b1448640799036 0x22e4c180d28113 0x232a047c3370279 0x6a447088711f36) (w 0xa241028cd6812b 0x82433b409783aa 0x21d2051c70b0cfa 0x386c28d40a58522)))) (q (q (q (w 0x27ec30e40a78a2e 0x400740ab8c2a 0x1baa01cc039016b 0x2ebc05540b795aa) (w 0x2ec410540bb8b36 0x32e05580c98d76 0x3f82069c2b10a89 0x2b9c04040e386ce)) (q (w 0xc2c09b405f80be 0x2b5c4164081827a 0x155c02f40e78352 0x17e2bb85750aa6) (w 0x5240ad896b113d 0x13c04040eb840a 0x20c0d485730aee 0x6f412d80e6809f))) (q (q (w 0x3ac0278b470792 0x17c0678283040a 0x15d42ab851d0e16 0x1ebc50c81a90aee) (w 0x462027c33706ee 0x240de80ff06b2 0x81412c867b000a 0x155c02780c7019a)) (q (w 0x15dc2ba85530a9e 0xc3c070404f8ae6 0x155c027805f827e 0x13e2b985770a9e) (w 0x2d846158101011d 0xa0c0d485730aee 0x20646f8a190292 0x20445083771861)))))) (q (q (q (q (q (w 0x20614185570352 0x19fc32083091391 0x1c2c1e48ac70cfa 0x219445b83370352) (w 0x23e0d4857511be 0x9f40ff822918d1 0xe402f808f04fe 0x15dc2a7870b0102)) (q (w 0x17e2ab804f0ae6 0x17c03980b101fd 0x153c2bb8573009e 0x10c713404f8aae) (w 0xe6c027803913ce 0x228a021c0b50072 0x2d40d4804f96c6 0x20c03c405f8aae))) (q (q (w 0x25d45fb818f10e6 0x4141f784190fd6 0x23ec44689e70292 0x1c2c4518039037a) (w 0x17c2ab80430a3a 0x13a02fc56511e2 0x2d40d48a190aae 0x9e41c38052809f)) (q (w 0x1ca40ea8083066a 0x228a029c06b0e16 0x22dc03cc09d1bc6 0x4047dd80530103) (w 0x6a44c08a0d009e 0x15942ab8043016a 0xe2027c05f1432 0x1adc58b405f9c4e)))) (q (q (q (w 0x129c0748afc811f 0x26c2058cff103ba 0x1c243dc83c5153a 0x6a42b486ef16c2) (w 0x2d402187471f76 0xe43ef859d0162 0x17c04785650a9e 0x10e3818573009e)) (q (w 0x1c0c7f880b12019 0x13c2a78565012e 0x155c1d8804300be 0x3c05a805f036e) (w 0x2b2a021c0390736 0x13e3858083013a 0x28a02fc48913a9 0x2f9c571408f95ee))) (q (q (w 0x3b4c45b40a38c66 0x80c022800e8163 0xe41ba86eb018f 0x3ba404180b0819b) (w 0x2604506870b10c6 0x83410180451f76 0x218a058c1a90072 0x7fc0d480e19592)) (q (w 0x2c45cd8fbb0dd6 0xe41cd81bd019a 0x7fc7dd80e08163 0xe5c0d4839b06ca) (w 0x8a066c4f30072 0x38600780451c5e 0x33401c80c71ad1 0x39e0ee8044818f))))) (q (q (q (q (w 0x237c3a48079120d 0x3eec02281d5116e 0xe844c08a0d01c2 0x13cc01c83970352) (w 0x2baa066c565019a 0xe5c05880cd018e 0x2c601c839b037a 0xbd447c81b100cd)) (q (w 0xf84014800b00ca 0x8244c080910fae 0x3e240ec8dd90352 0x273c2cf808300e6) (w 0x1c2c11b816d006a 0x228454b88e08053 0x1ebc01c83a10536 0x22dc2b281a912b6))) (q (q (w 0x159401c81bd0052 0xe6c01c839711f2 0x5243aa40298072 0x19600788a312d2) (w 0xe841cd81bd11e2 0x19e2b281a90072 0xf4067828301ed 0x23e40cb8872818f)) (q (w 0x14c61940cd91be 0x2604506800f11be 0x14e06681010352 0xf7422684fb018e) (w 0x15ec63f864507b2 0xe841cd81bd0af2 0x2c401480430072 0x159402940c78aca)))) (q (q (q (w 0x22dc157804e80a7 0x2604506807910c6 0x291404040cd8352 0x33408080819f76) (w 0x6a44c08a0d0346 0x26045068080819f 0x20608083a10352 0x404040803d026d)) (q (w 0x11fc60d84cf019a 0x14c067858f1d0a 0x23c40338387018e 0xe41cd83a1037a) (w 0xe5c02180290aca 0x283403c40298072 0x6a43a188b71302 0xa0c0278de280a7))) (q (q (w 0x14c1e2894305b2 0x28344ad87af070e 0x237c03281a91302 0x29445b40538352) (w 0x231444780d300be 0x250c19b834306a2 0x14c470890b078a 0x6f40d4895b0f5e)) (q (w 0xe41cd83970742 0x10c01486c70aca 0x2c3c00740298162 0x250c14182670d7a) (w 0xe6c0de870b0352 0x237c01c83970052 0x21b2021c039072e 0x122400988b715e6)))))))) (q (q (q (q (q (q (q (w 0xa0c1e284b9066e 0x167438489430f72 0x1c2c051804311be 0xe6c0de80290162) (w 0x4e01c83970352 0x4c1ee863f011d 0x4e01c839b037a 0x27f43d7829b11f1)) (q (w 0x1ddc19781d5116e 0x3c17689690202 0x6f41cb81a90026 0x237c01c80290736) (w 0xe41cf8039072e 0xa614988f88027 0x17ea021cf990cb9 0x1762029c42d086e))) (q (q (w 0x194471e405f9026 0x19e1908adc80cb 0x372c02c83e50f79 0x14c1f88497092a) (w 0x14042c98da508be 0x20644e584171cbe 0x14e4c087e910c2 0x8c203cc03717dd)) (q (w 0x3a41324081849e 0xbb43a78c7701da 0x28605088b6811f 0x28e2f38d510dd5) (w 0xe32052c2e518ed 0x1f1a058c2370ca6 0x2c8c4b0851f08ce 0x26044e286fb09ba)))) (q (q (q (w 0x2d8406c8506818f 0x3364c087e902aa 0xae015802512f1 0x281a00dc46b0035) (w 0xef402840cf8602 0x34e00088de80a3 0x38615880f50379 0x145a074c6510429)) (q (w 0x3ae59d84130e96 0x3972076c6a302f1 0x164c46c40f196ba 0x19603288fa81e7) (w 0x3d628f8521142d 0x27ba07bc0b50351 0x1a7c47d40fb8a82 0x3fe5e388fa81fb))) (q (q (w 0x23ea082c0131765 0x364c47d41099372 0x43634d88fa8217 0x316208acc1111f5) (w 0x3b4474411d81ee 0x48a08fc8ef11ce 0xbb47c1412392a6 0x23fc56288f0824f)) (q (w 0x159446f88a311ee 0x49c00741298026 0x3dc0a4852b0072 0x23fc451856511e2) (w 0x3dc5a941278026 0x2f843388e10825b 0xf7411c8a9912de 0xba43ef800b07b6))))) (q (q (q (q (w 0x166c385803b060e 0xee07485b703b2 0x166c3858aa90081 0x20ec2ef81bc8083) (w 0x293a074c59b180e 0x39dc0de412f8e16 0x4c63858a151562 0x141c03f84171249)) (q (w 0x134437284930b8e 0x11840bd8e850d72 0x28940a084890aea 0x256c4138ceb015a) (w 0x3a12056c0f709e6 0x2ec57481358d72 0x2ee24284890e16 0x18c742806d02ad))) (q (q (w 0x241a031c47f084e 0x22dc05688e10a16 0x40bc12b8ab1008e 0x28e451781370b3a) (w 0x6f4094839d01f2 0x2c5c02b8119066e 0x1ae44ed80e30dd2 0x15f42bc85750e16)) (q (w 0x2400280130aca 0xc2023c0f707b6 0x159423089810fae 0x1b140de403181ee) (w 0x29bc3a9803d1fc2 0xc445b827d0456 0x15e742857d0e16 0x1b61b686c51fc1)))) (q (q (q (w 0x1b48078031116d 0x27e04f88b6815b 0x3a1405680570062 0x2743be81bc8063) (w 0x118438580df0106 0x3dc2b289810fae 0x941b3811880af 0x1cc2298137027e)) (q (w 0x2fc036805680e7 0x3a02bc5791d82 0x18dc0f886b901c6 0x2fc0368057037a) (w 0x12202bc5791d82 0x1184385859f07a2 0x7a404840498aca 0xb74213800507d6))) (q (q (w 0xb1c0248c710b42 0x19cc2b2870b116e 0x1d840de40498cea 0x1ae426780730092) (w 0x2d1c0e28cf70dca 0x3b0405f80570cea 0x15f41ed83dd00da 0xdd413940498af2)) (q (w 0x4c56c86eb13b6 0xb2a02bc0490af2 0x8241b9807384ae 0x2460248af700ae) (w 0x1f2a039c20900e5 0x15947f08073102a 0x15c104804915ee 0x1a4c61d40578122)))))) (q (q (q (q (q (w 0x1a7c19585c480e7 0xadc0878e7f00e6 0x15e43858c2307d6 0xeca039c4070afa) (w 0x17bc5e481b719ae 0x12400986c900e6 0x38c2be805719d6 0x15e0e2840706ce)) (q (w 0xc1c1898bfb0285 0x2bdc02b40738372 0x38c1b3840700e6 0x1242bc857d038a) (w 0x1e40f74049801e 0x9fc04180de80af 0x12e2b2870b0096 0x1c2c0de825f07a1))) (q (q (w 0x12c45b40738aca 0x1cc06f809d015a 0x15f4230837500ae 0x2ba4267806d0b3e) (w 0x1f5c2bc84851a26 0x159402484891302 0x17ba025c0f70026 0xf6375813f007a)) (q (w 0x133c01e83670095 0x15e40098d1315d2 0x12424284890afa 0x12e07b8e2e807b) (w 0x22da02bc367001d 0x6f4318806d8096 0x40401e8d5b0e16 0x133c09f80b90272)))) (q (q (q (w 0x15e47f080130d92 0x1ce2be804900ae 0x39471c81870115 0xc46f981bd0016) (w 0x40401b80bd00e6 0x1b242678139027e 0x1242be85750026 0x3f8401e8d5b0aca)) (q (w 0xc607b857900ae 0x3f8401886c51d09 0x3f82018c04900ae 0xde0188049026a) (w 0xe74038804702dd 0x3e426881870942 0x1f405d8e850d72 0xdd40de812700c6))) (q (q (w 0x12401889db006e 0x15e42be85750aca 0xde07b89728063 0x4c201ec39d024d) (w 0x15f402588b70c46 0x8cc00080311f76 0x3dc4c0403181ee 0x12607b8862808f)) (q (w 0x6f2018c3090061 0xc437585e7003a 0x1ba4188800f0af2 0x9aa00ec5790062) (w 0x1c24500809d0052 0x187c1e8405781ee 0x15c474866100fe 0x16cc45b895b104e))))) (q (q (q (q (w 0x1140df8bc903c6 0x3da423080130e16 0x15e401886eb0b8e 0x3c07b8565003a) (w 0x224449a401d8072 0x1ba42be801d07a6 0x24ba00ec5790062 0x4045fb82371512)) (q (w 0x218c50688a3116e 0x23dc4c08c570a76 0x23c4439808d157a 0xe42be857908c2) (w 0x237c07b8565001e 0x2232018c00f0002 0x3c06988fd0e36 0xc6018801d00af))) (q (q (w 0x18e01c808f001d 0x96c055804f1961 0x83c0dd81b704aa 0x4c2b2870b07a2) (w 0x544018848908c2 0x18c47d89810fae 0x159447f88fd11f2 0xc4244801d0026)) (q (w 0x7d44f2404f81ee 0x16ac01b866107c6 0x256c41385c9174a 0xde07b885f1012) (w 0x36bc01b82d711e9 0x23f447c800111be 0x256c3d7800f11fe 0x13c74284ad0b22)))) (q (q (q (w 0x118400e80310912 0x23ea00ec0f70026 0x166c06440319442 0x13e17488fa806f) (w 0x23ea038c69911f5 0x264447d40738b36 0x1f634185a080f3 0x1b5203fc0f70791)) (q (w 0x128c47d408b81ee 0x2b607b86f48123 0x23ea05cc0f70add 0x1ae447d40bb85da) (w 0x2fe07b83c4817b 0x167a071ca0f11f5 0x2bf447d40e58d06 0x4665e688fa81f3))) (q (q (w 0x23ea094cbd111f5 0x3dc4ad413192a2 0x4de07b8708826b 0x2dda09cc0f710bd) (w 0x3dc430413b81ee 0x4fe07b8500827b 0x334a0a1c0f716c1 0x1f7c47d41478d06)) (q (w 0x53668e88fa8297 0x23ea0a8c68318fd 0x3dc1a4415799aa 0x58671088fa82bb) (w 0x25820b4c20b11f5 0x2d5c47d416b81ee 0x5be6eb88fa82db 0x34120b8c0f712cd))))))) (q (q (q (q (q (q (w 0x287c47d417381ee 0x5e64cb88fa82ef 0x21620bdc7ab11f5 0x2d5447d417f81ee) (w 0x60e66b88fa8303 0x23ea0c2c8a511f5 0x3dc5af41879bea 0x64e35888fa8317)) (q (w 0x23ea0cacbb111f5 0x1a0c042419798ee 0x66e34388fa810b 0x67634180f70d7d) (w 0x23ea0a9c0f702a5 0x93447d41a18976 0x6961a988fa8347 0x28aa0d3c78711f5))) (q (q (w 0x3dc37d41a98d06 0x6b607b8a468357 0x26220d8caff11f5 0x1a0c17f41b38d06) (w 0x71607b8c2a8383 0x23ea0e3c0f7133d 0x21c47d41c98c56 0x73e07b8c56810f)) (q (w 0x165a0eac0f703ed 0x1a0c0a741d781ee 0x76613288fa829f 0x23ea0f4c0f70d19) (w 0x1a0c05341eb8496 0x2a607b80a8814f 0x23ea019c03311f5 0x25c47d40c98192)))) (q (q (q (w 0x32e06588fa812f 0x14ea0f7c0f70a99 0x29447d41f181ee 0x7ce6e088fa814b) (w 0x31a029c0f700a5 0x3dc1aa40c781ee 0x23e04788fa83eb 0x3c2066c0f70199)) (q (w 0x48c47d40f181ee 0xee01d88fa81ef 0x23ea020c04111f5 0x49c47d40e981d2) (w 0xf601e88fa8247 0x23ea031c06311f5 0x19c0604037806e 0x239402688e080cf))) (q (q (w 0x49e0db8a748183 0x7de11c807d1c75 0x7fe09e85932071 0x3372102c3370389) (w 0x259409e42078162 0x82e14181448413 0x50a106c1490259 0x8b403e420f8202)) (q (w 0x1c2c13f827912da 0x2a108c1e3037a 0x1f44b641f783ee 0x1c2c13c827f046e) (w 0x86608081c6842b 0x1fa08fc11f11d9 0xcdc197421b866e 0x27408081d6843b))))) (q (q (q (q (w 0x434188810a83af 0x43609384d88217 0x6ec1ad8f650089 0x5e64178178824f) (w 0x25d403f831b0321 0xa4c0e341bb8f72 0x88613d81bc843f 0xf41794127824e)) (q (w 0x2e02115c30702ea 0xf740ab842701d2 0x65c115814b07b6 0x80c03986510e1a) (w 0x1940f281e70262 0x65a0abc005000e 0x10fc22085870456 0x32c05e86dd07be))) (q (q (w 0x19440ab81690bc2 0x1c098820300e6 0x37ea05ec06503ce 0x2f432880731dbe) (w 0x65c0d3803a8197 0x10201dc073030e 0x13c01b81151d66 0xcc4bb81bd04de)) (q (w 0x4c0e4803b0012 0x19446fd80cb003a 0x194098820300e6 0x18342e64033817a) (w 0xde0478b8112ee 0x6f4037850f0719 0xdc00480a50156 0x80c03986510026)))) (q (q (q (w 0x19401981e30262 0x18ec09440339766 0x7741938175016e 0x38a41ef8cb30062) (w 0x161a01bc0730ca2 0x81a01dc0130dfe 0xec0948baf01ee 0x65c2538037030e)) (q (w 0x100c213814b0012 0x66c01883df07fe 0x1cc3288e2903e6 0x141f540098066) (w 0x1944714819b084e 0x1cc00483db0066 0x4a436e817a8013 0xcc0398eaf00e2))) (q (q (w 0x1b7c7584031820a 0x3f4003802f005a 0x3abc1f5817b007a 0x2ebc2c381bd0296) (w 0xcc03986510192 0x3abc094402d8062 0x3fc1ec802d805a 0x1cc32883d117c2)) (q (w 0x2f82018c1050066 0x1cc328803107ba 0x3a413f8b808063 0x14709802f0ce2) (w 0xcc32883eb02f6 0x4141ee816d07b6 0x1cc00480310c1a 0x1124223802c805f)))))) (q (q (q (q (q (w 0xc4082803307be 0x23c5c6402d805e 0x9bc0ba8cdd032e 0x5b472a814b03fa) (w 0x19441ec8cb30806 0x1834082803300e6 0xbc004803104aa 0x5640c74009805a)) (q (w 0x40c7af402d8126 0x1240aa8c84805f 0x31c016802f031a 0x4dc4ba88e31116) (w 0x22dc0eb80f8805f 0x8840de817903b6 0xe641ce89df0302 0xcca018c1410742))) (q (q (w 0xaa47404033840a 0xee3858a1a806f 0x1c2c00e8cef0145 0x17ac6da403d8bce) (w 0x48c27986eb0b1e 0x74091819906ea 0x167403140418ace 0x77435685c2809f)) (q (w 0x3c2f1870b06ca 0xa4c16f404f809e 0x25a447c809d0202 0x25c05d803d116e) (w 0x13c01c800f11be 0xee4071803a807b 0xab444a819f0af6 0xdc400981b70372)))) (q (q (q (w 0xf40008fbb00da 0xee2b38041009e 0x173c2d483f30115 0x3d41f980f0807b) (w 0x80c02240418ad6 0x2bba027c3651736 0x1594033406384c2 0x19e107833080cb)) (q (w 0x2fa036c1010095 0x6c2037c7af066e 0xdec01c40318062 0x1ce4ef803880e3) (w 0xd2045cb2d0071 0x171c2e940358ca6 0x17ec1238b68812f 0x3712051c4171b96))) (q (q (w 0x82477d40a583a2 0x2f61418fd08157 0xa44437862d10e9 0x4d403783328193) (w 0x34c0f3804b0202 0xac03e85c480df 0x8140f38df91732 0x1bc45b82150506)) (q (w 0x34c0f380390e16 0x1c2c1cc837e8057 0xe40f3818303d6 0x712037c02b0246) (w 0x2041bc88391176 0xcdc037823f049e 0x24018801f0222 0x3e40c181eb0246))))) (q (q (q (q (w 0x40f380d30056 0xe400e8565000a 0x84c18e8136803f 0x3e40918031037e) (w 0xcd2015c06d0072 0x1b4130800517e2 0x144bb82130312 0xac09b8a0101ca)) (q (w 0x1fa015c01f0aca 0xcdc08688df0052 0x28ec03581db0666 0x4c38580010056) (w 0x4d43d7806d0072 0xcc46f402b803e 0x1ea019c00100da 0xa4019406b803a))) (q (q (w 0x446f802b00d6 0xccc19b88df0782 0x4d43d7806d0002 0x4dc50080bc8053) (w 0x1ae4a781368067 0x11ea037c01d1445 0xcc035806f1aa6 0x9e0df8825004e)) (q (w 0x7438580010052 0xa6015801f04c2 0xccc19b800100ed 0xa4093802700da) (w 0x74385800104c2 0x237a013c01f0072 0x9e478982830436 0x1c2c00082290502)))) (q (q (q (w 0x1ebc01388b703c2 0x23da014c039026a 0x23e447888ff01e6 0xae09e881911ea) (w 0x159400f859d011e 0x9fa019c0390026 0x1ae0f0870b01c2 0xcd408682e120bd)) (q (w 0xcc03580251e26 0x4c3858029024e 0x22dc0f0801f0072 0x3940f54025804e) (w 0x7840128e6112f2 0xe400f8027116e 0x1de200fc0050aca 0x33c6fc402586ca))) (q (q (w 0x116c217817e804f 0xa602387d708c6 0x39a019c70b1019 0xb6a035c07506ca) (w 0xf9422f406d82ba 0x56c465406f8132 0x1c9c264407591c2 0x1ee13b88b680ef)) (q (w 0x16602c805b03a9 0x27d202ec05d051d 0x8a445b407f86b6 0x1fe03f800e8103) (w 0x2f602e82a11c71 0x1c2c024804b00c1 0x184090805080c3 0x1fc46f804f037a))))))))) (q (q (q (q (q (q (q (q (w 0x15c2698039111a 0x48a03fc00f0002 0x159a065c039165a 0x225c45140cf8026) (w 0x2bd2071c33701c3 0x3c02b806b00c2 0x32ec02781ec80c3 0x5c201fcb11007e)) (q (w 0x23dc0b5804908aa 0x49c02281bf007e 0x15c03f839f1f2e 0x4c4798039001e) (w 0xfe07288f5019e 0xfc027c2fd11f1 0x4c479807f00c2 0x11840198872807f))) (q (q (w 0xcc40b58f4f03ea 0x15c03f839f1f2e 0x4c4798039001e 0x23cc01f804f0202) (w 0x22a019c07f0026 0x22dc43988a310b6 0x12c60581490106 0x3c38581430092)) (q (w 0xcc201fc047141a 0x17401f810118d6 0x1fc0be88f3003e 0x23fc01c800f00ae) (w 0x4d43d78047138a 0x27ec5a3867c807f 0x118401287c90732 0x5ac43988f91146)))) (q (q (q (w 0x23cc0fa82fd0586 0x23fc01f88f10aca 0x3c01c88df0066 0x9602b807f0e16) (w 0xec019c0cb0acd 0x49c089403f80ae 0x1444048839f03b2 0xe405d80570212)) (q (w 0xc5c45b404f801e 0x44c52b8213010e 0x49c0228331037e 0xe405d80571f2e) (w 0x58c071405d801e 0x17405e8e390302 0x1594479804f11fe 0x2ec02b807f007e))) (q (q (w 0xca01fc00f0072 0x2ec01f8101155a 0xce00780570072 0x13c0b180e111fd) (w 0x32c19b88f30066 0x4040ec8aad0662 0xe446f80bb007e 0x9402b807f001e)) (q (w 0x5340528118804b 0xce01d81bd1f2e 0x2a012c0b50049 0x20c19b812f14be) (w 0x9438581910376 0x78c10582148077 0xfe007803911be 0x308c6fc810f03ed))))) (q (q (q (q (w 0x6ec0418337149a 0x78c012870b0322 0x84419b81ee809f 0x4042ad8df9004e) (w 0x9401080d3009e 0x3c0238a0d026e 0xe40af8042804f 0x1e9c027c00f004a)) (q (w 0x2bc466405781ca 0x394012802100ae 0x15e01380710ace 0xa5c7a783190acd) (w 0x1760128021009e 0x38dc1cf80971421 0x23dc02e82ab0452 0x94010870b11ea))) (q (q (w 0x9c01c81391012 0x1474553402780ae 0x9e013800e80af 0xc64080832b0075) (w 0x940278043000a 0x25ac3a2403b8072 0xec0db82290f92 0xe446f88f916b2)) (q (w 0x283409a87f1026e 0x940108567008e 0x9e00788f3004e 0x3ba408080c9038d) (w 0xee04e8095156a 0x40425b86371bbd 0xec012870b1dd2 0x283409b8013003a)))) (q (q (q (w 0xfc45b8565008e 0x404443403b804e 0x182c0de88b71dd2 0xec012829d003a) (w 0x9c0238a0d007e 0x73c19f84b68077 0x23e410f88e100ea 0x4b4774809d0202)) (q (w 0x4dc01f88b7004a 0xfe2b28047141a 0x36ea01dc0270076 0x8dc01a81bd152a) (w 0x15943858039009e 0x9c01d80e51d16 0x19740618872806b 0xe446f883b03e2))) (q (q (w 0x747748101004a 0x9c0238a0d01ca 0xd601a88b70076 0x10e00980b10071) (w 0x13e083821f00e9 0x2bbc02780b3051d 0x4b404e8ee90202 0x11c50681370e16)) (q (w 0x39401a8043116e 0x7c2b280130076 0x97c25b4035804e 0xa0c33e8039004a) (w 0x274774826b0202 0x11c50688b70e16 0x6fc0f181371402 0x7c00e870b1c76)))))) (q (q (q (q (q (w 0xee01a807d004e 0x228c3a180731ec5 0x23fc0268c1f0426 0x159401c88f711e2) (w 0xd447a801f0026 0x4ec40b80470fd2 0x6f2021c0270076 0x21cc170825f0186)) (q (w 0xa4433e80250072 0x40457781c70506 0x22dc04e8ee911be 0x11c09b8a0d0086) (w 0x7c00e870b0076 0x9c01f801d804e 0x4c01a801d0056 0x2d400780270aca))) (q (q (w 0x9e04d816a803b 0x2c0878ab303b1 0x7405d83191c56 0x3c2b380250042) (w 0xd8c0c240218072 0x277c71c8b2d0066 0x4c012801f0176 0x7401085650012)) (q (w 0x840918039001e 0xd8c55b4009803a 0xc42ce823b165a 0x74012808f0176) (w 0x48c00780210aca 0x2401c801d0042 0x392a009cc170013 0x24835401d8012)))) (q (q (q (w 0x245d1401f916e 0x118c29880b88043 0x7600e88b6804b 0x3b7a015c0090e19) (w 0xb4a019c8b70012 0x110c60d40358012 0x77c6dc81448077 0xfe09a87af1b5e)) (q (w 0x1a3c34584b30931 0x63c02d8e0e8087 0x242c3404d8126 0x16e0048146809f) (w 0x4202ec0091c81 0x240a940118012 0x1ae00481b280c3 0x29a039c009053d))) (q (q (w 0x2407540758012 0x1f60f088b68013 0x22da03fc235116d 0x98465a4087855e) (w 0x25674188b68127 0xa9204bce2b116d 0xc6445b40a584c2 0x2be4bf88b6814f)) (q (w 0x15a01bc037116d 0x2cec5ac868f0826 0x23bc47488e715be 0x20dc09a87f111c6) (w 0x15e09d88170272 0x23a447080f311cd 0xd2058c8e511de 0x1f419740358aae))))) (q (q (q (q (w 0x2e61d080388167 0xe205ec2e10071 0x1e401c40c38736 0x3260b3803880f3) (w 0xe2065c1650071 0xe2401c40cf82c6 0x38e1c7803881c3 0xb6a072c071044d)) (q (w 0x1c411140e780e2 0x2ee05d803881d3 0xe2040c0810071 0xbac01c407f80fe) (w 0x3ce1c3803881d7 0xe207bc39f0071 0x3e401c40ff8716 0x40e0b0803881f3))) (q (q (w 0xe2082c16f0071 0x1c464d40938126 0x4267a78038820f 0xe2086cf630071) (w 0x68c01c410f92d6 0x44e0d880388223 0xe2039c0730071 0x29401c41158f92)) (q (w 0x29e0538038814b 0xe2022c0450071 0x7ac01c411983b2 0x23e04780388243) (w 0xe2057c0af0071 0x49c01c4123851e 0xc60188038824f 0x1b201cc0710145)))) (q (q (q (w 0x6c455406d80e2 0x24407e401b9256 0x1aa038c0af00f2 0x3fc030800700fe) (w 0x11ac04b902a80f3 0x18403c80bb0123 0x3c00e88f311f2 0x254761802680f3)) (q (w 0x23fa013c06104d2 0x43c451801b18da 0x23e407180cf004e 0x1aa00dc135109e) (w 0x14003801b01c2 0x18200dc8f300c2 0x2ec47988f90122 0x7400780790036))) (q (q (w 0xd9401180448037 0xd6c0628fa4804f 0x20409380af037a 0x3c00d8061804e) (w 0xdc04d805480f3 0x2c093807d021e 0x38c05380cb004e 0x6c03c8027022a)) (q (w 0x2140224055801e 0x25602883370123 0xb3400080f700ae 0x7407080270212) (w 0x156007801b00aa 0x49c01bc07d006d 0x32c08e800b10ee 0x15e07180a70282))))))) (q (q (q (q (q (q (w 0x2607b80091231 0x474091803710ed 0x42400481410192 0x4f4427881900ae) (w 0x1544888201026a 0x1e4013801d11f2 0x1ea004c00f0036 0x2c12b807d0242)) (q (w 0x65405383bb006f 0x2405d81030342 0x6c0138079022a 0x3c000801d0b3a) (w 0x6e57689208013 0xe2004c01f0011 0x1dcc0744055819a 0x14b408b8245142e))) (q (q (w 0x1340e68621024a 0x240c482802516b2 0x1fc409b8975120e 0x11c3eb8135104e) (w 0x2242c98054804b 0x4f440c89231256 0x13609b8975005a 0x1f1c07a8495027d)) (q (w 0x22d4066872f0e46 0x23c420b81ab005a 0x1fc409b897511ee 0x23f4008800d026a) (w 0x15600e800f0012 0xe404c83e50315 0x80409980cd005a 0x15448789011222)))) (q (q (q (w 0x4dc09e89751032 0x16740478009003a 0x1560078009003a 0x243202bc027021d) (w 0x543914025804a 0x2d6472f8041019a 0xbf420b80f1005a 0x25d43f887d708d6)) (q (w 0x4d402388f7004a 0x2447c8057026e 0x560078055003a 0x105c2c9806f0071) (w 0x5600f8014804b 0x1f5c40c802d0049 0x11c066813d141a 0x243c48089110266))) (q (q (w 0x56004801d002a 0x2400e859d011d 0x1c2004c00f002a 0x3d64027401580fe) (w 0xec79f40399e7e 0xee2a0801f0e0e 0x2412020c0c111cd 0x241c481890d039a)) (q (w 0x15e193808480ab 0x3cc00a809709f5 0x10a425e815107b2 0x150479f8039135e) (w 0x1742ce800f0012 0x3b443d406f80fe 0x46c03287651106 0x2b7427d803880cb))))) (q (q (q (q (w 0x16c28e819c8073 0xbe4032803907b2 0xa8c1968023037a 0x51419b81f90532) (w 0x23e418a800900a2 0x48c0408135109e 0x174057849f00e6 0x3c000811f00fe)) (q (w 0x742ce801500de 0x1c0358110802b 0x3c03f806f002a 0xea003c01d0b3a) (w 0x224a00ac0fb0f5a 0xa8c032889b01da 0xd3c1a8834b0532 0x5408f8051028a))) (q (q (w 0x1c08988fd01c6 0x7400083150012 0x142003c00f11f2 0x20640208009843a) (w 0x6f4011808f027a 0x167400080f30186 0x84c003801d001e 0x26439640158102)) (q (w 0xbe445181b5039e 0x7e414c81bd0116 0x2402881450046 0x283404088f9005a) (w 0x20640008041008e 0x23c1098055027a 0x1f400440398b3a 0x10401c80d1015e)))) (q (q (q (w 0x4109813d1032 0xe62ce800f011e 0xee046846f0151 0x23c47b80ed11f9) (w 0x23c026800f0b3a 0x10600e859d001e 0x7400380150071 0x48c00680408073)) (q (w 0x5404780550072 0x742ce821300fe 0x56003800f11f2 0x1ec14181450449) (w 0x4040c881430106 0x402883370666 0x8c46f813712ea 0x1bbc07b80e30212))) (q (q (w 0x3c00a80070002 0x43452488fe8073 0x422020c1130046 0x48a026c087035e) (w 0x10403d80a1013e 0x38c01d8873009a 0x5447e803911e2 0x3c47c801d000e)) (q (w 0x56030800e800f 0x1ac034805700f5 0x42407b825700ea 0x44c01380e301d6) (w 0x3dc08480e28073 0x2c404a80e28077 0xe401d813d1032 0x1c01380150226)))))) (q (q (q (q (q (w 0x7c00e800f0002 0xb40668024800f 0x239447388e1082e 0x206402387d7141a) (w 0x2cc0054025827a 0x446f80bf066e 0x32c00781370f72 0x384005c0070192)) (q (w 0x24012402d800e 0xb40de80230002 0x7400380e10186 0x3e2004c00f01ee) (w 0x8c0de4025841e 0x3dc0048193004a 0x3c00381410b3a 0xcdc0334009803a))) (q (q (w 0x50409b87b9017e 0x2400580b1000e 0x400e813d1032 0x10cc0a1400b801e) (w 0x8c3a8807a8047 0x63c04181370f72 0x1a011c047141a 0x42a012c00b01c2)) (q (w 0x3c00480250176 0x2600f801d0b3a 0x29c0474015802a 0xc40d283bb006e) (w 0x4005810502ee 0x24003801d0b3a 0x237a005c015001e 0x3dc04883270046)))) (q (q (q (w 0x5400580bb0212 0x9c00381410002 0xcc00f800f0012 0x1e2c036868a800f) (w 0x85c00180770d4e 0x72c21885ca8013 0x27ac13681ff03aa 0x10ec3ff400b827a)) (q (w 0x5c200ac847015a 0x16400a81cb0032 0x11c5068049031e 0x4f44b2803d109e) (w 0x17a00ac1351082 0x641fa81fb0e5e 0x760b880ab04d6 0x27409b82190095))) (q (q (w 0x1da011c293003f 0x3540ac872f018e 0x237c01188f8804b 0x8e00780070002) (w 0x3a013c34b017d 0x540b9402d81a6 0x4e0098022802b 0xb343ee802f0085)) (q (w 0x11419a800306ce 0x16400e81bf0396 0x280441b810101aa 0x4dc09c804b025a) (w 0x27447388e515be 0x72001c6cd0002 0x164c02c800b04c6 0xbe09b8a0101aa))))) (q (q (q (q (w 0x1bbc36688f711ea 0xa1404e812d0096 0xc0108659003e 0x8c32c80210026) (w 0x112001c007001e 0x2f40de81bf06ca 0x35402c8063003a 0x12c0968a010202)) (q (w 0x239c4728adf026e 0x27409386cd0002 0x19ac31f86808063 0xd942f38503016e) (w 0x40403180bd037a 0x1c00f804b0506 0xc407b81270056 0x1c07b80210cb2))) (q (q (w 0x4c011800f0006 0x1140df801c8007 0x1442c9833700b2 0x1dbc0e980ee8057) (w 0x53a019c28b1b66 0x70c19a86ab059a 0x16406a801d037e 0x12c0968a010202)) (q (w 0x23bc0188243026e 0x447388e515be 0x23da000c09d0d9a 0x280406a88f50056) (w 0x1b3409b804b025a 0x19640108001013a 0x3c0098003000e 0x17e434540018046)))) (q (q (q (w 0x5c0738fc904da 0x36cc01987890032 0x5e072826c8007 0x20dc02387d70005) (w 0x27409b8a010272 0x37406d8a868007 0x20dc0a18049007e 0x3640f440198272)) (q (w 0x1a94463402b81ae 0x8401140318d4e 0x6b4142802e8067 0x4b402589291242) (w 0x7a017c137013a 0xb3424981e90062 0x22d4002809300ba 0x11c4e280110052))) (q (q (w 0x7e0968141013a 0x70c10b83e502e1 0x9c142828b0016 0x243c10081ad00b2) (w 0x2743dc801f1222 0x12c09680d5026e 0x4ac481401f805e 0xb340d68031004a)) (q (w 0x22d4002800d0126 0x271418a80110052 0x12c09c8837008e 0x4b40a08137013a) (w 0x1405c8a52800b 0x16017812d003e 0x12f42098acf009d 0x3ec2a081c100ea)))))))) (q (q (q (q (w 0xd4454400d8352 0x240c0f8820d10f2 0x14c27f81728023 0x27447b88f10b26) (w 0x31ec478401f800e 0x1cc44118db711ee 0xa14145801f0d4e 0x4dc09d8817035a)) (q (w 0x4406f8007025a 0x1f5c0528005001a 0x4b40a0809d008e 0x160038659005e) (w 0x98c0b883e50011 0xa1414580590016 0x248c49581ad0b26 0x4b406a802f000a))) (q (q (w 0x196418a809d0096 0x4e441b81370f72 0x8c0078033000e 0x1601680010026) (w 0xf542588c8305e1 0x1e240738a870932 0xa2c6dc8db30f86 0x1ee46d781ad050a)) (q (w 0x70c3b980168013 0x28040d682851b66 0x2c0ac80088017 0x20dc0238a0d031e) (w 0x4dc3dc8daf0272 0x142004c0190056 0x1aac3c6868b020e 0x740e581c30e5a)))) (q (q (q (w 0x6c0d68059050a 0x4e441b89291242 0x35409b8a01013a 0x6b2005c04b025a) (w 0x35409b891b0006 0x52001c04b025a 0xc35180090b26 0x27400586a31b5e)) (q (w 0x1401081370f72 0x1c0008013005a 0x8c32c800f062a 0x4040a081188003) (w 0x40038ee9031e 0x3c1e18007013a 0x16a 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h43 h55 h59 h61 h79 h94 h95 h107 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u97 := (R (R Z4082 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2568800 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3771,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z999 82),(R u98 Z1827 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R Z298 u66 66),Z3916,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1181 u95 95),Z2053,(R Z2911 u128 128)⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,(R u82 Z1316 82),(R (R Z2297 u47 47) u61 61),(R u94 Z3221 94)⟩,⟨(R u94 Z714 94),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2474,Z3540⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1043,Z1887,Z2755⟩,⟨⟨Z332,Z3946,Z332,Z332⟩,Z1201,Z2100,Z2965⟩,⟨⟨Z575,Z4156,Z575,Z575⟩,(R (R Z1364 u31 31) u59 59),Z2331,(R u63 Z3274 63)⟩,⟨Z820,(R u94 Z1536 94),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3589⟩⟩,⟨⟨⟨Z186,Z3858,Z186,Z186⟩,(R Z1074 u81 81),(R u98 Z1936 98),Z2794⟩,⟨⟨Z396,Z4035,Z396,Z396⟩,Z1226,(R u98 Z2151 98),Z3003⟩,⟨Z618,Z1400,Z2358,Z3395⟩,⟨Z922,(R (R (R Z1627 u16 16) u30 30) u31 31),(R Z2644 u123 123),Z3635⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3884,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1129,Z2011,(R Z2880 u55 55)⟩,⟨⟨(R u65 Z434 65),Z4069,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1262,Z2243,Z3113⟩,⟨Z652,Z1427,Z2380,Z3467⟩,⟨Z960,Z1746,Z2681,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3787,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1009 82),(R u98 Z1838 98),Z2732⟩,⟨⟨(R u39 Z307 39),Z3924,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1186,Z2057,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u15 Z524 15),Z4130,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u94 (R u82 Z1325 82) 94),Z2303,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u15 Z735 15),(R u94 Z1479 94),(R Z2484 u128 128),Z3553⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3827,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1051,(R (R Z1901 u97 97) u103 103),Z2767⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3955,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1211,(R (R Z2114 u97 97) u107 107),Z2971⟩,⟨⟨Z598,Z4160,Z598,Z598⟩,Z1370,Z2338,Z3321⟩,⟨(R Z824 u79 79),(R u94 Z1541 94),(R (R Z2615 u55 55) u59 59),Z3595⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3864,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1088 18),(R u98 Z1948 98),(R Z2805 u114 114)⟩,⟨⟨Z402,Z4048,Z402,Z402⟩,Z1231,(R u98 Z2158 98),(R Z3016 u114 114)⟩,⟨(R u15 Z622 15),Z1406,Z2363,Z3424⟩,⟨Z935,(R (R Z1631 u16 16) u31 31),Z2652,Z3642⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3896,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1153 u31 31) u55 55),(R u39 Z2018 39),(R Z2884 u55 55)⟩,⟨⟨(R u65 Z447 65),Z4075,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1271,Z2261,(R (R Z3120 u123 123) u128 128)⟩,⟨(R Z665 u79 79),Z1432,Z2435,Z3493⟩,⟨(R Z964 u81 81),(R (R (R Z1793 u97 97) u103 103) u107 107),Z2692,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3799,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1021,Z1850,Z2739⟩,⟨⟨(R u15 Z314 15),Z3934,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1190,(R Z2062 u103 103),Z2946⟩,⟨⟨Z546,Z4136,Z546,Z546⟩,(R u94 (R u82 Z1332 82) 94),Z2315,(R u63 Z3266 63)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u94 Z1527 94),Z2488,Z3572⟩⟩,⟨⟨⟨Z139,Z3832,Z139,Z139⟩,Z1058,(R u34 Z1911 34),(R Z2779 u50 50)⟩,⟨⟨(R Z374 u16 16),Z3959,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1215,(R u34 Z2122 34),(R Z2989 u50 50)⟩,⟨⟨Z607,Z4164,Z607,Z607⟩,(R (R Z1390 u95 95) u123 123),Z2343,Z3328⟩,⟨(R u18 Z890 18),(R u94 Z1547 94),Z2621,Z3615⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3874,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u94 (R u82 Z1107 82) 94),(R u39 Z1959 39),(R u127 Z2843 127)⟩,⟨⟨Z406,Z4056,Z406,Z406⟩,Z1242,Z2166,Z3087⟩,⟨Z628,Z1413,Z2368,Z3452⟩,⟨(R Z940 u17 17),Z1649,Z2656,Z3680⟩⟩,⟨⟨⟨Z244,Z3903,Z244,Z244⟩,Z1162,Z2025,Z2898⟩,⟨⟨Z455,(R (R Z4114 u43 43) u107 107),Z455,Z455⟩,Z1280,Z2267,Z3194⟩,⟨Z671,Z1438,(R (R Z2460 u16 16) u47 47),Z3505⟩,⟨(R Z969 u81 81),(R u34 Z1800 34),(R Z2697 u114 114),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3806,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1032,(R u39 Z1867 39),(R Z2750 u125 125)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z3938,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1197,(R (R Z2086 u33 33) u43 43),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4140,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,Z1344,(R Z2327 u125 125),(R u63 Z3270 63)⟩,⟨Z816,(R u94 Z1532 94),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3578⟩⟩,⟨⟨⟨Z173,Z3842,Z173,Z173⟩,Z1065,(R u34 Z1918 34),Z2787⟩,⟨⟨Z386,Z4025,Z386,Z386⟩,Z1222,(R u34 Z2134 34),Z2994⟩,⟨Z614,Z1395,Z2349,Z3339⟩,⟨(R u82 Z907 82),(R u94 Z1551 94),Z2633,Z3619⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3880,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1114 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2859⟩,⟨⟨(R u1 Z421 1),Z4062,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1254,Z2239,(R Z3094 u59 59)⟩,⟨(R u15 Z633 15),Z1423,Z2374,Z3462⟩,⟨Z950,(R u98 Z1735 98),(R Z2673 u50 50),Z3688⟩⟩,⟨⟨⟨Z276,Z3912,Z276,Z276⟩,(R Z1177 u95 95),Z2030,(R Z2907 u128 128)⟩,⟨⟨Z498,(R (R Z4120 u43 43) u107 107),Z498,Z498⟩,Z1288,(R Z2271 u107 107),(R (R Z3201 u30 30) u61 61)⟩,⟨(R u94 Z700 94),Z1446,Z2466,Z3525⟩,⟨(R u18 Z981 18),(R u34 Z1811 34),Z2719,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3773,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1000 82),(R u98 Z1828 98),Z2727⟩,⟨⟨Z300,Z3917,Z300,Z300⟩,Z1182,Z2054,Z2912⟩,⟨⟨(R u15 Z513 15),Z4127,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u94 (R u82 Z1319 82) 94),(R (R Z2299 u47 47) u61 61),(R u94 Z3222 94)⟩,⟨Z715,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2476,Z3542⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1044 u17 17),Z1888,Z2756⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z3950 u43 43) u107 107),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1202,Z2109,Z2966⟩,⟨⟨(R Z587 u16 16),Z4157,(R Z587 u16 16),(R Z587 u16 16)⟩,(R (R Z1366 u31 31) u59 59),Z2332,Z3317⟩,⟨Z821,(R u94 Z1538 94),Z2594,Z3591⟩⟩,⟨⟨⟨Z187,Z3859,Z187,Z187⟩,Z1076,(R u98 Z1937 98),Z2795⟩,⟨⟨Z397,(R (R Z4039 u43 43) u107 107),Z397,Z397⟩,Z1227,(R u98 Z2152 98),Z3004⟩,⟨(R u15 Z619 15),Z1401,Z2359,Z3397⟩,⟨Z924,(R (R Z1628 u30 30) u31 31),(R Z2645 u123 123),Z3637⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1130,(R u39 Z2013 39),(R Z2881 u55 55)⟩,⟨⟨(R u65 Z440 65),Z4070,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1264,(R Z2244 u43 43),Z3117⟩,⟨Z654,Z1428,Z2381,Z3488⟩,⟨Z961,(R u39 Z1752 39),Z2682,Z3729⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3789,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1010 82),(R u98 Z1839 98),Z2733⟩,⟨⟨(R u15 Z308 15),Z3925,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1187,(R Z2059 u103 103),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u15 Z529 15),Z4131,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u82 Z1328 82),Z2304,(R u127 Z3260 127)⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u94 Z1481 94),(R Z2485 u128 128),Z3559⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1052,Z1905,Z2768⟩,⟨⟨Z353,Z3956,Z353,Z353⟩,Z1212,(R (R Z2116 u97 97) u107 107),Z2972⟩,⟨⟨Z600,Z4161,Z600,Z600⟩,Z1381,Z2339,Z3323⟩,⟨(R Z825 u79 79),(R u94 Z1542 94),(R (R Z2616 u55 55) u59 59),Z3596⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3866,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z1089 18),(R u98 Z1949 98),(R u127 Z2834 127)⟩,⟨⟨Z403,Z4050,Z403,Z403⟩,Z1234,(R u98 Z2160 98),(R Z3017 u114 114)⟩,⟨Z624,Z1407,Z2364,Z3434⟩,⟨Z936,(R u94 Z1643 94),Z2653,Z3661⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3900,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1154 u31 31) u55 55),(R u39 Z2019 39),Z2888⟩,⟨⟨(R u65 Z449 65),Z4076,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1273,Z2262,(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z667 u79 79),Z1433,Z2446,Z3495⟩,⟨(R Z965 u81 81),(R (R (R Z1794 u97 97) u103 103) u107 107),Z2693,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3800,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,Z1852,Z2745⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z3935,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1191,Z2064,Z2947⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z4137,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,(R u82 Z1334 82),(R Z2323 u125 125),(R u63 Z3267 63)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u94 Z1528 94),Z2499,Z3574⟩⟩,⟨⟨⟨Z159,Z3833,Z159,Z159⟩,Z1059,(R u34 Z1912 34),Z2781⟩,⟨⟨(R Z377 u16 16),Z3960,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1216,(R u34 Z2125 34),(R Z2990 u50 50)⟩,⟨⟨Z609,Z4165,Z609,Z609⟩,(R (R Z1392 u95 95) u123 123),Z2344,Z3333⟩,⟨(R u18 Z894 18),(R u94 Z1548 94),Z2624,Z3616⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3875,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1108 82),(R u39 Z1962 39),(R u127 Z2847 127)⟩,⟨⟨(R u1 Z408 1),Z4059,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1247,Z2223,Z3091⟩,⟨(R u15 Z630 15),Z1414,Z2369,Z3456⟩,⟨(R Z941 u17 17),(R (R Z1657 u95 95) u128 128),Z2664,Z3682⟩⟩,⟨⟨⟨Z249,(R (R Z3907 u43 43) u107 107),Z249,Z249⟩,Z1167,Z2027,Z2901⟩,⟨⟨Z460,(R (R Z4115 u43 43) u107 107),Z460,Z460⟩,(R Z1282 u81 81),Z2268,(R Z3198 u61 61)⟩,⟨Z680,Z1439,Z2462,Z3517⟩,⟨Z970,(R u34 Z1801 34),(R Z2699 u114 114),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3809,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1037,(R u39 Z1868 39),(R Z2751 u125 125)⟩,⟨⟨(R u39 Z319 39),Z3939,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1198,(R (R Z2088 u33 33) u43 43),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z565,Z4153,Z565,Z565⟩,Z1349,(R Z2328 u125 125),(R u63 Z3271 63)⟩,⟨Z817,(R u94 Z1533 94),Z2525,Z3579⟩⟩,⟨⟨⟨Z175,Z3848,Z175,Z175⟩,Z1069,(R u34 Z1922 34),Z2788⟩,⟨⟨Z388,Z4030,Z388,Z388⟩,Z1223,(R u34 Z2137 34),Z2995⟩,⟨Z615,Z1397,Z2351,Z3341⟩,⟨(R u82 Z910 82),(R u94 Z1552 94),(R Z2641 u123 123),Z3620⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3881,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1115 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2872⟩,⟨⟨(R u1 Z423 1),Z4063,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1256 u17 17),Z2240,(R Z3096 u59 59)⟩,⟨(R u15 Z634 15),Z1424,Z2375,Z3463⟩,⟨Z951,(R u98 Z1736 98),Z2678,Z3697⟩⟩,⟨⟨⟨Z283,Z3913,Z283,Z283⟩,Z1178,Z2031,Z2908⟩,⟨⟨Z501,(R (R Z4121 u43 43) u107 107),Z501,Z501⟩,(R u18 Z1290 18),(R Z2273 u107 107),(R (R Z3202 u30 30) u61 61)⟩,⟨(R u94 Z703 94),Z1447,Z2468,Z3536⟩,⟨(R u18 Z983 18),(R u34 Z1813 34),(R (R Z2721 u55 55) u61 61),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1007 82),(R u98 Z1836 98),Z2729⟩,⟨⟨(R u15 Z302 15),Z3918,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1184,Z2055,Z2921⟩,⟨⟨(R u15 Z517 15),Z4128,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u82 Z1322 82),(R (R Z2300 u47 47) u61 61),(R u94 Z3223 94)⟩,⟨(R u94 Z716 94),(R (R Z1473 u31 31) u61 61),Z2479,Z3543⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1046 u17 17),Z1898,Z2761⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3951,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1205,(R (R Z2111 u97 97) u107 107),Z2968⟩,⟨⟨Z594,Z4158,Z594,Z594⟩,(R (R Z1367 u31 31) u59 59),Z2333,Z3318⟩,⟨Z822,(R u94 Z1539 94),Z2598,Z3593⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3860,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 Z1077 18),(R u98 Z1942 98),(R Z2802 u114 114)⟩,⟨⟨Z400,Z4040,Z400,Z400⟩,Z1228,(R u98 Z2154 98),Z3007⟩,⟨(R u15 Z620 15),Z1403,Z2361,Z3399⟩,⟨Z926,(R (R (R Z1629 u16 16) u30 30) u31 31),(R Z2646 u123 123),Z3639⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3886,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1132,(R u39 Z2014 39),(R Z2882 u55 55)⟩,⟨⟨(R u65 Z443 65),Z4073,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1265,(R Z2245 u43 43),(R (R Z3118 u123 123) u128 128)⟩,⟨Z663,Z1429,(R u127 Z2411 127),Z3489⟩,⟨Z962,(R u39 Z1765 39),Z2690,Z3733⟩⟩⟩,⟨⟨⟨⟨Z88,Z3792,Z88,Z88⟩,(R u82 Z1011 82),(R u98 Z1840 98),Z2736⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R Z3929 u43 43) u107 107),(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1188,(R Z2060 u103 103),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z536 u43 43),Z4132,(R Z536 u43 43),(R Z536 u43 43)⟩,(R u82 Z1329 82),Z2307,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1490,(R Z2486 u128 128),Z3560⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1053,(R u34 Z1906 34),(R Z2776 u50 50)⟩,⟨⟨Z357,Z3957,Z357,Z357⟩,Z1213,Z2117,Z2977⟩,⟨⟨Z604,Z4162,Z604,Z604⟩,(R Z1388 u95 95),Z2341,Z3325⟩,⟨(R Z826 u79 79),(R u94 Z1545 94),(R (R Z2619 u55 55) u59 59),Z3613⟩⟩,⟨⟨⟨Z194,Z3868,Z194,Z194⟩,(R u18 Z1095 18),(R u98 Z1950 98),(R u127 Z2837 127)⟩,⟨⟨Z404,(R (R Z4054 u43 43) u107 107),Z404,Z404⟩,Z1235,(R u98 Z2161 98),Z3071⟩,⟨Z625,Z1410,Z2365,Z3445⟩,⟨Z937,(R u94 Z1644 94),Z2654,Z3665⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3901,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1155 u31 31) u55 55),(R u39 Z2020 39),Z2891⟩,⟨⟨(R u65 Z450 65),Z4077,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1274,Z2265,(R Z3123 u128 128)⟩,⟨(R Z668 u79 79),Z1436,(R (R Z2458 u16 16) u47 47),Z3496⟩,⟨(R Z966 u81 81),(R (R (R Z1798 u97 97) u103 103) u107 107),(R Z2694 u114 114),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3801,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1025,(R u39 Z1854 39),(R Z2747 u125 125)⟩,⟨⟨(R u39 Z316 39),Z3936,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1192,Z2070,Z2948⟩,⟨⟨(R (R Z561 u79 79) u107 107),Z4138,(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,Z1341,(R Z2325 u125 125),(R u63 Z3268 63)⟩,⟨Z814,(R u94 Z1529 94),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3575⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3835,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1063,(R u34 Z1916 34),Z2782⟩,⟨⟨(R Z378 u16 16),Z4019,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1217,(R u34 Z2128 34),(R Z2991 u50 50)⟩,⟨⟨Z612,Z4166,Z612,Z612⟩,(R (R Z1393 u95 95) u123 123),Z2345,Z3335⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u94 Z1549 94),Z2627,Z3617⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3878,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1109 82),(R u39 Z1965 39),(R u127 Z2850 127)⟩,⟨⟨(R u1 Z417 1),Z4060,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1248,Z2235,(R Z3092 u59 59)⟩,⟨(R u15 Z631 15),Z1418,Z2370,Z3458⟩,⟨Z948,(R u34 Z1723 34),Z2665,Z3684⟩⟩,⟨⟨⟨Z261,Z3908,Z261,Z261⟩,Z1168,Z2028,Z2904⟩,⟨⟨Z472,(R (R Z4118 u43 43) u107 107),Z472,Z472⟩,(R Z1285 u81 81),Z2269,(R (R Z3199 u30 30) u61 61)⟩,⟨(R (R Z694 u16 16) u30 30),Z1440,Z2463,Z3521⟩,⟨(R u18 Z971 18),(R u34 Z1802 34),Z2700,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1038,(R Z1877 u33 33),(R Z2752 u125 125)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3944,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1199,Z2096,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z573,Z4154,Z573,Z573⟩,Z1355,Z2329,(R u63 Z3272 63)⟩,⟨Z818,(R u94 Z1534 94),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3582⟩⟩,⟨⟨⟨Z184,Z3849,Z184,Z184⟩,(R Z1070 u81 81),(R u34 Z1924 34),Z2789⟩,⟨⟨Z392,Z4032,Z392,Z392⟩,Z1224,(R u98 Z2145 98),Z2997⟩,⟨Z616,Z1398,Z2356,Z3359⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1606,(R Z2642 u123 123),Z3632⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3882,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u94 (R u82 Z1119 82) 94),(R (R (R u39 Z1983 39) u47 47) u55 55),Z2875⟩,⟨⟨(R u1 Z424 1),Z4064,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1259 u17 17),Z2241,Z3111⟩,⟨Z643,Z1425,Z2378,Z3464⟩,⟨Z952,(R u98 Z1739 98),Z2679,Z3703⟩⟩,⟨⟨⟨Z287,Z3914,Z287,Z287⟩,(R Z1179 u95 95),Z2051,(R Z2909 u128 128)⟩,⟨⟨(R Z506 u66 66),(R (R Z4122 u43 43) u107 107),(R Z506 u66 66),(R Z506 u66 66)⟩,(R u18 Z1297 18),Z2276,(R Z3203 u30 30)⟩,⟨(R u94 Z705 94),Z1464,Z2470,Z3538⟩,⟨(R u82 Z997 82),(R u34 Z1814 34),(R (R Z2722 u55 55) u61 61),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1008 82),(R u98 Z1837 98),Z2730⟩,⟨⟨(R u15 Z305 15),Z3923,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1185,Z2056,Z2922⟩,⟨⟨(R u15 Z518 15),Z4129,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u82 Z1323 82),(R (R Z2302 u47 47) u61 61),(R (R Z3224 u125 125) u128 128)⟩,⟨Z719,(R u94 Z1478 94),(R Z2482 u128 128),Z3547⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1048 u17 17),(R (R Z1900 u97 97) u103 103),Z2762⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3952,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1210,(R (R Z2112 u97 97) u107 107),Z2969⟩,⟨⟨Z596,Z4159,Z596,Z596⟩,Z1369,Z2336,Z3319⟩,⟨Z823,(R u94 Z1540 94),Z2604,Z3594⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3861,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1083 18),(R u98 Z1943 98),(R Z2804 u114 114)⟩,⟨⟨Z401,Z4041,Z401,Z401⟩,Z1229,(R u98 Z2157 98),(R Z3015 u114 114)⟩,⟨(R u15 Z621 15),Z1404,Z2362,Z3422⟩,⟨Z934,(R (R (R Z1630 u16 16) u30 30) u31 31),Z2647,Z3641⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3895,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1151 u31 31) u55 55),(R u39 Z2016 39),(R Z2883 u55 55)⟩,⟨⟨(R u65 Z446 65),Z4074,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1268,(R Z2247 u43 43),(R (R Z3119 u123 123) u128 128)⟩,⟨Z664,Z1430,(R (R (R Z2430 u79 79) u103 103) u107 107),Z3491⟩,⟨Z963,(R (R Z1770 u33 33) u43 43),Z2691,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3793,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1012 82),(R u98 Z1841 98),Z2738⟩,⟨⟨(R u39 Z310 39),Z3930,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1189,(R Z2061 u103 103),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z541,Z4135,Z541,Z541⟩,(R u94 (R u82 Z1331 82) 94),Z2313,(R u63 Z3265 63)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R Z1499 u95 95) u125 125),(R Z2487 u128 128),Z3561⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1057,(R u34 Z1910 34),(R Z2778 u50 50)⟩,⟨⟨Z363,Z3958,Z363,Z363⟩,Z1214,(R u34 Z2119 34),Z2978⟩,⟨⟨Z606,Z4163,Z606,Z606⟩,(R (R Z1389 u95 95) u123 123),Z2342,Z3327⟩,⟨(R Z827 u79 79),(R u94 Z1546 94),(R (R Z2620 u55 55) u59 59),Z3614⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3873,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1103 82),Z1955,(R u127 Z2841 127)⟩,⟨⟨Z405,Z4055,Z405,Z405⟩,Z1236,(R u98 Z2163 98),Z3085⟩,⟨Z626,Z1412,Z2367,Z3451⟩,⟨(R Z938 u17 17),(R u94 Z1646 94),Z2655,Z3670⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3902,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1156,(R u39 Z2021 39),Z2897⟩,⟨⟨(R u65 Z452 65),Z4078,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1277,Z2266,Z3177⟩,⟨(R Z670 u79 79),Z1437,(R (R Z2459 u16 16) u47 47),Z3498⟩,⟨(R Z967 u81 81),Z1799,(R Z2696 u114 114),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3803,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1027,(R u39 Z1866 39),(R Z2748 u125 125)⟩,⟨⟨(R u15 Z317 15),Z3937,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1196,Z2083,Z2958⟩,⟨⟨(R (R Z563 u79 79) u107 107),Z4139,(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,Z1343,(R Z2326 u125 125),(R u63 Z3269 63)⟩,⟨Z815,(R u94 Z1530 94),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3577⟩⟩,⟨⟨⟨Z172,Z3837,Z172,Z172⟩,Z1064,(R u34 Z1917 34),Z2783⟩,⟨⟨Z383,(R (R Z4023 u43 43) u107 107),Z383,Z383⟩,Z1218,(R u34 Z2132 34),Z2992⟩,⟨⟨Z613,Z4167,Z613,Z613⟩,Z1394,Z2348,Z3337⟩,⟨(R u82 Z906 82),(R u94 Z1550 94),Z2630,Z3618⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3879,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u94 (R u82 Z1113 82) 94),(R u39 Z1971 39),(R Z2855 u103 103)⟩,⟨⟨(R u1 Z420 1),Z4061,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1251,Z2236,(R Z3093 u59 59)⟩,⟨(R u15 Z632 15),Z1421,Z2371,Z3460⟩,⟨Z949,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2670 u50 50),Z3686⟩⟩,⟨⟨⟨Z275,Z3909,Z275,Z275⟩,(R Z1176 u95 95),Z2029,(R Z2906 u128 128)⟩,⟨⟨Z486,(R (R Z4119 u43 43) u107 107),Z486,Z486⟩,(R Z1286 u81 81),(R Z2270 u107 107),(R (R Z3200 u30 30) u61 61)⟩,⟨(R (R Z695 u16 16) u30 30),Z1441,Z2465,Z3524⟩,⟨(R u18 Z972 18),(R u34 Z1810 34),Z2707,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1039,Z1886,Z2753⟩,⟨⟨Z329,Z3945,Z329,Z329⟩,Z1200,Z2097,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z574,Z4155,Z574,Z574⟩,(R (R Z1363 u31 31) u59 59),Z2330,(R u63 Z3273 63)⟩,⟨Z819,(R u94 Z1535 94),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3587⟩⟩,⟨⟨⟨Z185,Z3854,Z185,Z185⟩,(R Z1072 u81 81),(R u98 Z1932 98),Z2793⟩,⟨⟨Z394,Z4034,Z394,Z394⟩,Z1225,(R u98 Z2148 98),Z2998⟩,⟨Z617,Z1399,Z2357,Z3392⟩,⟨Z917,Z1624,Z2643,Z3633⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u94 (R u82 Z1120 82) 94),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2878⟩,⟨⟨(R u1 Z426 1),(R (R Z4068 u43 43) u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1260 u17 17),Z2242,Z3112⟩,⟨Z650,Z1426,Z2379,Z3465⟩,⟨Z953,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2680,Z3704⟩⟩,⟨⟨⟨Z288,Z3915,Z288,Z288⟩,(R Z1180 u95 95),Z2052,(R Z2910 u128 128)⟩,⟨⟨(R Z510 u66 66),(R (R Z4123 u43 43) u107 107),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1303 18),Z2283,Z3220⟩,⟨(R u94 Z713 94),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2472,Z3539⟩,⟨(R u82 Z998 82),(R u98 Z1826 98),(R (R Z2724 u55 55) u61 61),Z3765⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
