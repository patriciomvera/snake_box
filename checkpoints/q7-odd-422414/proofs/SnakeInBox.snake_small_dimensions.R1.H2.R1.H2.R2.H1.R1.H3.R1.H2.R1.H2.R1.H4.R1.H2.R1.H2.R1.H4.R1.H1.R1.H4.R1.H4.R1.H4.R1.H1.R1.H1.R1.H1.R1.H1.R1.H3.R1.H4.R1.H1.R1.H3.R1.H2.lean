import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s2259468 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62125695672337) (lf 66527500755017) (lf 119856968712216)) (node (lf 2080497675) (lf 1876173) (lf 2007157) (lf 11677769774)) (node (lf 31337759301641) (lf 132506252353741) (lf 3326245) (lf 136355548954736)) (node (lf 1384611) (lf 1558296054712647706) (lf 3342691) (lf 1384611))) (node (node (lf 4764852231) (lf 63225475784723) (lf 1630362445917274154) (lf 15033171996)) (node (lf 82209907429036952849072140) (lf 7047159881) (lf 13872528070710125199448) (lf 16241279034)) (node (lf 32437673615379) (lf 7718199315) (lf 3506487) (lf 32437673615379)) (node (lf 7046766631) (lf 123709890978005) (lf 3342701) (lf 7046766631))) (node (node (lf 110511187435657) (lf 170427658059798) (lf 16175177933) (lf 10604027934)) (node (lf 12013707411) (lf 981896882577490058) (lf 3162371) (lf 14630559834)) (node (lf 10478164982626875817996) (lf 14564368533) (lf 3244363) (lf 10478164982626875817996)) (node (lf 58827026554891) (lf 123709890961617) (lf 3187075) (lf 58827026554891))) (node (node (lf 13624369291) (lf 1507504) (lf 132506990543024) (lf 1876131)) (node (lf 1677910023) (lf 15906611405) (lf 3277077) (lf 15704342629)) (node (lf 18144022437905) (lf 6510288921) (lf 3490135) (lf 18144022437905)) (node (lf 1360113478899417126) (lf 958565) (lf 9664225296) (lf 1360113478899417126)))) (node (node (node (lf 1597575) (lf 132503030849705) (lf 108807751456828358694338600) (lf 126454038577176)) (node (lf 3154239495) (lf 598087) (lf 16712114419) (lf 131953073193006)) (node (lf 828746454143238280) (lf 123709085524113) (lf 3457325) (lf 828746454143238280)) (node (lf 3154452519) (lf 120960977617050) (lf 3457383) (lf 3154452519))) (node (node (lf 9597689991) (lf 92487031319405306755432466) (lf 129758144512170) (lf 15704342556)) (node (lf 792713258540826760) (lf 15638077641) (lf 16712016089) (lf 15033983072)) (node (lf 50031738740763) (lf 1089987672217763986) (lf 3473723) (lf 50031738740763)) (node (lf 12416524455) (lf 14832853197) (lf 3482023) (lf 12416524455))) (node (node (lf 1812062219) (lf 8120639513) (lf 62129722695729) (lf 131951999451166)) (node (lf 12013756563) (lf 6241755211) (lf 3293443) (lf 131956025983066)) (node (lf 17044242358287) (lf 5973368855) (lf 3408207) (lf 17044242358287)) (node (lf 129204361715851) (lf 15101264080) (lf 3383707) (lf 129204361715851))) (node (node (lf 24740957888523) (lf 811075) (lf 64329148555347) (lf 15704809578)) (node (lf 188435) (lf 183623811153990) (lf 3244315) (lf 16241279077)) (node (lf 53328528777241) (lf 66526963769369) (lf 3473755) (lf 53328528777241)) (node (lf 97318524510351) (lf 2007269) (lf 15369109520) (lf 97318524510351)))) (node (node (node (lf 1335443) (lf 11879653521) (lf 136905372803273) (lf 136349643374616)) (node (lf 96216999387271) (lf 6912794631) (lf 2040051) (lf 1597498)) (node (lf 972878684850651272) (lf 1080978823225868432) (lf 3506479) (lf 972878684850651272)) (node (lf 88859811084653856798556166) (lf 53332555817045) (lf 3211625) (lf 88859811084653856798556166))) (node (node (lf 11208417415) (lf 7852171315) (lf 1941613) (lf 10603487262)) (node (lf 1204243) (lf 1663051) (lf 2007277) (lf 15705071722)) (node (lf 120407194820755) (lf 7852433491) (lf 3547567) (lf 120407194820755)) (node (lf 15637815465) (lf 1843297) (lf 3178869) (lf 15637815465))) (node (node (lf 5033517067) (lf 16711622809) (lf 13577380161132188991536) (lf 11678277678)) (node (lf 29139004497941) (lf 7315628109) (lf 3482023) (lf 15369764960)) (node (lf 1288046537603203086) (lf 188022394601494) (lf 3539279) (lf 1288046537603203086)) (node (lf 3288703019) (lf 106994141370980030466244642) (lf 3506559) (lf 3288703019))) (node (node (lf 1140973579) (lf 1859779) (lf 1666395641519816754) (lf 16241680498)) (node (lf 87421443301523) (lf 1712209) (lf 3440927) (lf 128658296356966)) (node (lf 352291) (lf 123709622395033) (lf 3342685) (lf 352291)) (node (lf 96768768688270) (lf 1612345848116297766) (lf 133050571571216) (lf 96768768688270)))) (node (node (node (lf 2617319431) (lf 1080961229026295952) (lf 9150666052578913616040) (lf 11677319196)) (node (lf 783705509597364358) (lf 5973286983) (lf 2039929) (lf 1876026)) (node (lf 50029725442067) (lf 63228026200147) (lf 3359031) (lf 50029725442067)) (node (lf 1035920284480454790) (lf 51133398229021) (lf 3457387) (lf 1035920284480454790))) (node (node (lf 84122371432583) (lf 3422871575) (lf 13429734148748914294828) (lf 10603749406)) (node (lf 5570256915) (lf 7181262859) (lf 3129472) (lf 16241942642)) (node (lf 51129505521691) (lf 14564368595) (lf 3260741) (lf 51129505521691)) (node (lf 32438747504683) (lf 12987084341976316444752) (lf 3252619) (lf 32438747504683))) (node (node (lf 10403045515) (lf 172627285393434) (lf 132507057660081) (lf 14630469667)) (node (lf 1237015) (lf 15906480331) (lf 3522823) (lf 133055940280416)) (node (lf 87421510402190) (lf 6510288981) (lf 3359063) (lf 87421510402190)) (node (lf 1433647) (lf 8929278099347788546210) (lf 86871082516496) (lf 1433647))) (node (node (lf 25840603766799) (lf 1679561) (lf 16443662547) (lf 11677491246)) (node (lf 83573018345606) (lf 7584096337) (lf 3178789) (lf 131957099724906)) (node (lf 1400995) (lf 1794139) (lf 3490145) (lf 1400995)) (node (lf 26941189365777) (lf 1908841) (lf 10939990040) (lf 26941189365777))))) (node (node (node (node (lf 1138823) (lf 11216124826914660876304) (lf 66528037642313) (lf 123155503644696)) (node (lf 3154239499) (lf 1876181) (lf 66528306159669) (lf 15369355310)) (node (lf 84628054252200188107210772) (lf 123709085556881) (lf 3211559) (lf 136355683172466)) (node (lf 1876137) (lf 1558296054712582170) (lf 3359079) (lf 1876137))) (node (node (lf 2617434119) (lf 3959840787) (lf 1630361895557480490) (lf 827420)) (node (lf 82209907429036952849072136) (lf 7047028745) (lf 13872528070710125068344) (lf 16643981370)) (node (lf 50029859659795) (lf 63228026183699) (lf 3522871) (lf 50029859659795)) (node (lf 7046832169) (lf 123709890977997) (lf 3285391) (lf 7046832169))) (node (node (lf 110512261177481) (lf 1515577) (lf 1080994218402152652) (lf 15369224222)) (node (lf 10403111059) (lf 1053954476615417994) (lf 3187075) (lf 15369715802)) (node (lf 1302559) (lf 16443482325) (lf 3342667) (lf 1302559)) (node (lf 58827831861259) (lf 123709823844560) (lf 3219847) (lf 58827831861259))) (node (node (lf 13624500363) (lf 581699) (lf 132506722107568) (lf 15435874339)) (node (lf 204823) (lf 5436432455) (lf 3424537) (lf 15705350250)) (node (lf 53328528793625) (lf 8120901657) (lf 3539287) (lf 53328528793625)) (node (lf 1360113478899417102) (lf 1876195) (lf 13087408144) (lf 1360113478899417102)))) (node (node (node (lf 1204363) (lf 11879702673) (lf 108807751488355205353373736) (lf 128653061865496)) (node (lf 3154370575) (lf 6912811079) (lf 16443662549) (lf 133052584837166)) (node (lf 972861642219094152) (lf 132505178546321) (lf 3408175) (lf 972861642219094152)) (node (lf 3154436103) (lf 120960977551514) (lf 3506535) (lf 3154436103))) (node (node (lf 10134560903) (lf 12013813906) (lf 129758144315562) (lf 16107044892)) (node (lf 936845489248256140) (lf 14027399305) (lf 16712016057) (lf 1876163)) (node (lf 50031738707987) (lf 1744981) (lf 3506491) (lf 50031738707987)) (node (lf 15637749927) (lf 15101305045) (lf 3391859) (lf 15637749927))) (node (node (lf 5033287691) (lf 66524279021593) (lf 70926084153425) (lf 133051511095326)) (node (lf 14161240211) (lf 7315497035) (lf 3326211) (lf 133055537627226)) (node (lf 1288047087694594070) (lf 5973270551) (lf 3440975) (lf 1288047087694594070)) (node (lf 95668988559498) (lf 1859683) (lf 3408255) (lf 95668988559498))) (node (node (lf 24740957921293) (lf 1630403) (lf 64329148424243) (lf 16107044899)) (node (lf 2080563207) (lf 183623811153934) (lf 3490077) (lf 16242221170)) (node (lf 53328528777233) (lf 136904298930389) (lf 3490139) (lf 53328528777233)) (node (lf 96218744414351) (lf 1892455) (lf 126453501706256) (lf 96218744414351)))) (node (node (node (lf 1597587) (lf 16174686377) (lf 136905372803241) (lf 10603446300)) (node (lf 96217938927759) (lf 109964519030918) (lf 2040039) (lf 14630469690)) (node (lf 1269787) (lf 1728595) (lf 3522863) (lf 1269787)) (node (lf 96218610196615) (lf 53332555817037) (lf 3228009) (lf 96218610196615))) (node (node (lf 13745036271623) (lf 7852204085) (lf 62129722712141) (lf 10940039198)) (node (lf 1812127763) (lf 6107537483) (lf 2007261) (lf 16107044931)) (node (lf 120407194820747) (lf 5704933397) (lf 3178821) (lf 120407194820747)) (node (lf 12416524425) (lf 53332555800657) (lf 3277173) (lf 12416524425))) (node (node (lf 9597722763) (lf 136351858360472) (lf 13577380161132188794928) (lf 475171)) (node (lf 10182981059645284720658) (lf 100344827939109294114947084) (lf 3514795) (lf 126458870415456)) (node (lf 10671571094) (lf 188022394503190) (lf 3162451) (lf 10671571094)) (node (lf 7315234859) (lf 133606435250403) (lf 3539327) (lf 7315234859))) (node (node (lf 17043571204103) (lf 11953940565911115726914) (lf 1666395641519685682) (lf 16643981347)) (node (lf 87421443301511) (lf 6510223437) (lf 3473695) (lf 131956831289446)) (node (lf 417827) (lf 136904298930329) (lf 3318163) (lf 417827)) (node (lf 96768768655502) (lf 1612345848116068390) (lf 136349106503696) (lf 96768768655502)))) (node (node (node (lf 4764803079) (lf 1466419) (lf 1925227) (lf 475164)) (node (lf 783713206178758790) (lf 7047028807) (lf 66528306077753) (lf 15435874362)) (node (lf 32437539397643) (lf 63227623530515) (lf 3408183) (lf 32437539397643)) (node (lf 1384489) (lf 53332555767837) (lf 3506539) (lf 1384489))) (node (node (lf 92918464454791) (lf 170428060811302) (lf 16175177963) (lf 13087522846)) (node (lf 5570453523) (lf 99740291233316286277107722) (lf 8658034801) (lf 16643981379)) (node (lf 51129237069845) (lf 14832804051) (lf 3293509) (lf 51129237069845)) (node (lf 58827026571307) (lf 12987084341976316444704) (lf 3375481) (lf 58827026571307))) (node (node (lf 11476787339) (lf 172627285327898) (lf 132506789224625) (lf 14631067738)) (node (lf 1677910035) (lf 14832771277) (lf 3178761) (lf 136354475212896)) (node (lf 18144022470681) (lf 8120901717) (lf 3408215) (lf 18144022470681)) (node (lf 26941189349415) (lf 827491) (lf 10939924496) (lf 26941189349415))) (node (node (lf 2080514063) (lf 1745097) (lf 134706483716307) (lf 13087653934)) (node (lf 86871620378758) (lf 6510223377) (lf 3195173) (lf 133056611369066)) (node (lf 1466531) (lf 51133398278219) (lf 3514795) (lf 1466531)) (node (lf 62125695688749) (lf 66528037642343) (lf 95667712540696) (lf 62125695688749))))) (node (node (node (node (lf 1204359) (lf 11879702697) (lf 66528037642281) (lf 10201374744)) (node (lf 25840603750407) (lf 1026937276964864194) (lf 13724904574675183108148) (lf 126455514972206)) (node (lf 84628054252200188107210760) (lf 132505178579089) (lf 3309863) (lf 84628054252200188107210760)) (node (lf 15302197410) (lf 1558295504352788506) (lf 3408231) (lf 15302197410))) (node (node (lf 4765048839) (lf 7718002739) (lf 130307900334283) (lf 1875996)) (node (lf 114908697059465) (lf 14027399367) (lf 13872528070709319761976) (lf 14631329882)) (node (lf 32437673615371) (lf 102158438020455122562727954) (lf 3391803) (lf 32437673615371)) (node (lf 7046897705) (lf 15101305051) (lf 3375473) (lf 7046897705))) (node (node (lf 110512261243017) (lf 3825639449) (lf 1974385) (lf 126454441230366)) (node (lf 12013723795) (lf 1679437) (lf 3195139) (lf 126458467762266)) (node (lf 18144022454295) (lf 14832803989) (lf 3375437) (lf 18144022454295)) (node (lf 90067113590792198824411146) (lf 15101296856) (lf 3416479) (lf 90067113590792198824411146))) (node (node (lf 15944059559947) (lf 614467) (lf 1085497268139327664) (lf 15436374118)) (node (lf 2080563219) (lf 5436432399) (lf 3490073) (lf 16107044965)) (node (lf 53328528793617) (lf 66526963769429) (lf 3391835) (lf 53328528793617)) (node (lf 1360113478899384334) (lf 1908965) (lf 119856431841296) (lf 1360113478899384334)))) (node (node (node (lf 1335435) (lf 16174686383) (lf 132506789404873) (lf 131951596797976)) (node (lf 87420906365067) (lf 843847) (lf 16712114389) (lf 136351119769646)) (node (lf 972878684850667668) (lf 132506252353681) (lf 3440943) (lf 972878684850667668)) (node (lf 6912598055) (lf 120410617757850) (lf 3539303) (lf 6912598055))) (node (node (lf 10134610055) (lf 16241811618) (lf 1062978719843958954) (lf 16241279004)) (node (lf 936845489248256136) (lf 15638143177) (lf 1121530463204868280) (lf 15435874371)) (node (lf 50031738707979) (lf 5973385299) (lf 3522875) (lf 50031738707979)) (node (lf 12416589993) (lf 15101305037) (lf 3424627) (lf 12416589993))) (node (node (lf 2885902347) (lf 12416524441) (lf 70926084153393) (lf 136350046027806)) (node (lf 14161436819) (lf 6241787981) (lf 3350935) (lf 136354072559706)) (node (lf 1288047087694594062) (lf 5570617367) (lf 3457359) (lf 1288047087694594062)) (node (lf 1053937981793255562) (lf 63229100089443) (lf 3441023) (lf 1053937981793255562))) (node (node (lf 13691363466) (lf 1663171) (lf 63228563054643) (lf 16107462768)) (node (lf 253975) (lf 183623811121166) (lf 3359007) (lf 16643981413)) (node (lf 53328528744465) (lf 123709622493337) (lf 3539291) (lf 53328528744465)) (node (lf 792729753094504590) (lf 57731273482279) (lf 128652524994576) (lf 792729753094504590)))) (node (node (node (lf 873787397950750854) (lf 132503030800529) (lf 132506789159081) (lf 286748)) (node (lf 96217938911371) (lf 1646665) (lf 1990887) (lf 15033172026)) (node (lf 32437673631771) (lf 6107603027) (lf 3178801) (lf 32437673631771)) (node (lf 127005338443943) (lf 53332555816989) (lf 3309929) (lf 127005338443943))) (node (node (lf 22541666230281) (lf 3825623063) (lf 62129722466349) (lf 95668115193886)) (node (lf 5570224147) (lf 7181393995) (lf 1941725) (lf 16107724912)) (node (lf 86871821664394) (lf 6241853525) (lf 3195205) (lf 86871821664394)) (node (lf 15637881001) (lf 53332555735073) (lf 3309941) (lf 15637881001))) (node (node (lf 10403029131) (lf 32439015923739) (lf 13577380161131920359472) (lf 1335354)) (node (lf 117108257235091) (lf 14027432139) (lf 3547567) (lf 128657893703776)) (node (lf 10671571086) (lf 188021991850006) (lf 3277139) (lf 10671571086)) (node (lf 7315267629) (lf 8634112179769926238370) (lf 83572547584016) (lf 7315267629))) (node (node (lf 25839664226311) (lf 1646787) (lf 1666395090623021106) (lf 16644333688)) (node (lf 711652314142883974) (lf 5436448785) (lf 3490079) (lf 133056342933606)) (node (lf 811043) (lf 1008925627771322520) (lf 3375457) (lf 811043)) (node (lf 96218677297294) (lf 1612345298024710182) (lf 10200776728) (lf 96218677297294)))) (node (node (node (lf 1543626759) (lf 3959857203) (lf 1630362445917470794) (lf 1597468)) (node (lf 44532435656719) (lf 5973352521) (lf 66528305946681) (lf 15704342586)) (node (lf 50029725442059) (lf 7718264915) (lf 3424567) (lf 50029725442059)) (node (lf 3288670247) (lf 53332555702301) (lf 3178861) (lf 3288670247))) (node (node (lf 92919001325703) (lf 170428060811286) (lf 132507057873101) (lf 119857371365406)) (node (lf 10134659219) (lf 129207314784459) (lf 8658034785) (lf 16644595832)) (node (lf 51129237069837) (lf 14832836821) (lf 3342661) (lf 51129237069837)) (node (lf 32438747488267) (lf 12987084341976316379168) (lf 3424633) (lf 32438747488267))) (node (node (lf 13624270987) (lf 1414162721943142426) (lf 132506990739664) (lf 15033172003)) (node (lf 2080579607) (lf 15906513101) (lf 3490065) (lf 15435874405)) (node (lf 18144022470673) (lf 6510288969) (lf 3424599) (lf 18144022470673)) (node (lf 26941189316623) (lf 860261) (lf 95667175669776) (lf 26941189316623))) (node (node (lf 3154255887) (lf 1876169) (lf 16309313715) (lf 119858445107246)) (node (lf 1253401) (lf 7583965201) (lf 3260709) (lf 136355146301546)) (node (lf 1859747) (lf 51133398212635) (lf 3162467) (lf 1859747)) (node (lf 62125695688745) (lf 62129454243913) (lf 10201022488) (lf 62125695688745))))) (node (node (node (node (lf 1335431) (lf 97318524493969) (lf 108807456308923179341512744) (lf 15369175064)) (node (lf 2080497671) (lf 1630279) (lf 13724918087123332661300) (lf 128654538260526)) (node (lf 101715094462601) (lf 132506252353737) (lf 3309867) (lf 101715094462601)) (node (lf 1368103) (lf 120960977617098) (lf 3424615) (lf 1368103))) (node (node (lf 79187223900077411688054791) (lf 7717937171) (lf 129758144512202) (lf 15435874332)) (node (lf 114910844559497) (lf 14564335817) (lf 16712114393) (lf 15033172035)) (node (lf 50029859659787) (lf 133605361361107) (lf 3440955) (lf 50029859659787)) (node (lf 11879653543) (lf 14832853205) (lf 3457393) (lf 11879653543))) (node (node (lf 900812294115631238) (lf 8120639529) (lf 62129722695761) (lf 128653464518686)) (node (lf 14161207443) (lf 5436448843) (lf 3227907) (lf 128657491050586)) (node (lf 18144022454287) (lf 9003002018649834406036) (lf 3359055) (lf 18144022454287)) (node (lf 90068884532266470469812234) (lf 15101296848) (lf 3359103) (lf 90068884532266470469812234))) (node (node (lf 24740152582155) (lf 680003) (lf 1990771) (lf 15704342563)) (node (lf 2080563219) (lf 5436399631) (lf 3522841) (lf 16108003440)) (node (lf 18143888220177) (lf 66526963769417) (lf 3440987) (lf 18143888220177)) (node (lf 1360112928808026126) (lf 1941733) (lf 123154966773776) (lf 1360112928808026126)))) (node (node (node (lf 1597579) (lf 132503030849681) (lf 132506789404841) (lf 133051108442136)) (node (lf 87420906365063) (lf 581639) (lf 1117027414004498644) (lf 548922)) (node (lf 972878684850667656) (lf 1008921229187940496) (lf 3457327) (lf 972878684850667656)) (node (lf 6912532487) (lf 1810525) (lf 3178857) (lf 6912532487))) (node (node (lf 11208351879) (lf 3825639475) (lf 129207784521898) (lf 16643981340)) (node (lf 936845489248239752) (lf 14564270217) (lf 16443613405) (lf 15436636262)) (node (lf 85232590957988797898440714) (lf 6241820755) (lf 3350935) (lf 85232590957988797898440714)) (node (lf 11879653513) (lf 1008927827197329612) (lf 3539315) (lf 11879653513))) (node (node (lf 5033385995) (lf 16711622825) (lf 13577380161132188991568) (lf 11677319203)) (node (lf 15944596496403) (lf 7315529805) (lf 3449251) (lf 15033213024)) (node (lf 1288047087694561294) (lf 188022394601542) (lf 3490127) (lf 1288047087694561294)) (node (lf 128654337392778) (lf 106993846205060452603936802) (lf 3473791) (lf 128654337392778))) (node (node (lf 1171471) (lf 1728707) (lf 1666395641519816786) (lf 16241279011)) (node (lf 188423) (lf 183623408467982) (lf 3408159) (lf 16644874360)) (node (lf 319523) (lf 136904298930377) (lf 3244381) (lf 319523)) (node (lf 96768768688294) (lf 1612345848116297798) (lf 131951059927056) (lf 96768768688294)))) (node (node (node (lf 1543577607) (lf 16174686353) (lf 9150634525732254580904) (lf 1335324)) (node (lf 96217938911367) (lf 5436416071) (lf 16644980966) (lf 827450)) (node (lf 50029859676187) (lf 7718215763) (lf 3309875) (lf 50029859676187)) (node (lf 127005338427527) (lf 51133398294557) (lf 3391851) (lf 127005338427527))) (node (node (lf 9740205152083657170950) (lf 3825524759) (lf 13429720636300764741676) (lf 10603675678)) (node (lf 3422773267) (lf 6107521035) (lf 16376496348) (lf 16241279043)) (node (lf 119857170497674) (lf 7852499029) (lf 3227973) (lf 119857170497674)) (node (lf 1400875) (lf 53332287299617) (lf 3342709) (lf 1400875))) (node (node (lf 11476770955) (lf 172627285393450) (lf 132507057856689) (lf 1597603)) (node (lf 14228299922) (lf 14832738507) (lf 3383707) (lf 131956428636256)) (node (lf 10671538318) (lf 1777753) (lf 3342675) (lf 10671538318)) (node (lf 11068532859376786292748) (lf 8929260084949279064226) (lf 9663905808) (lf 11068532859376786292748))) (node (node (lf 1140973575) (lf 1679555) (lf 16443662563) (lf 11677417518)) (node (lf 86871620378770) (lf 6510223433) (lf 3522847) (lf 136354877866086)) (node (lf 1368227) (lf 1117012018828214424) (lf 3440993) (lf 1368227)) (node (lf 1450033) (lf 1044962122311188646) (lf 86871619387416) (lf 1450033)))) (node (node (node (lf 2617368583) (lf 7717953587) (lf 1630362445917470762) (lf 14630469660)) (node (lf 44533509398537) (lf 7047094345) (lf 70926621024345) (lf 16107044922)) (node (lf 50031738724379) (lf 6107586579) (lf 3473719) (lf 50031738724379)) (node (lf 3825541159) (lf 12839352759550854397980) (lf 3244397) (lf 3825541159))) (node (node (lf 92919001391241) (lf 170428060712982) (lf 15906726093) (lf 123155906297886)) (node (lf 10403094675) (lf 129207314768011) (lf 8657969249) (lf 123159932829786)) (node (lf 10478164982626875818004) (lf 16443449557) (lf 3162443) (lf 10478164982626875818004)) (node (lf 58827831894059) (lf 12987084341976047943712) (lf 3449251) (lf 58827831894059))) (node (node (lf 11476885643) (lf 1515697) (lf 132506990739632) (lf 15033720928)) (node (lf 2080579607) (lf 14027432077) (lf 3522833) (lf 15436914790)) (node (lf 53328528793629) (lf 8120967257) (lf 3473751) (lf 53328528793629)) (node (lf 25841409253391) (lf 893029) (lf 9664151568) (lf 25841409253391))) (node (node (lf 25840603750411) (lf 1745101) (lf 1099011914909499570) (lf 123156980039726)) (node (lf 31338296188951) (lf 62128917192721) (lf 3309861) (lf 133057014022256)) (node (lf 10773348927599370633250) (lf 1558296054712647754) (lf 3309923) (lf 10773348927599370633250)) (node (lf 62125695688721) (lf 62129454243881) (lf 13087473688) (lf 62125695688721))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c162f381ff0cfd 0xba2383c3df086d 0xa9c142470985f2 0x13b62e484ec8e17) (w 0x1b6a386c5bf0a19 0x16f2387c6d307f6 0x4a434a47118b7e 0x16f42df85768e27)) (q (w 0x1c5e1fd84a08e2b 0x1c6636281290d35 0x12e2276c4ed0ae9 0x16ea26bc4d70b8e) (w 0x17242ba471b8b92 0x1c7e2e485c68e3b 0x1c8e25c87218aea 0x13442c44725877e))) (q (q (w 0x16ea394c3f50e4f 0x1cae25c871f8e3e 0x1c2a38dc71b0a31 0x17242d2472d85aa) (w 0x12e422a872f8b8e 0x13de26a84f68e63 0x10dc29b85b90b3d 0x15ec26e443784e6)) (q (w 0x1cce0c681e089bb 0x134c39ac5d10971 0x13542e9473789ea 0x16a427947398972) (w 0x9c4213473b8a1e 0x4a40a6473d84da 0x1d060df81e28e7f 0x5323a1c6350c6e)))) (q (q (q (w 0x3740a747458e76 0x1d2621d845c8e8f 0xf141e383390e59 0xe943a5c38b0712) (w 0x1d3e21d84268e9b 0x14e23a8c3710791 0x15e2270c4e10b46 0x16a42a647538af6)) (q (w 0x1d5e18383c88eab 0x14443acc57b0a9d 0x1d76267851c8eb7 0x14923afc4d30a55) (w 0x1d8e27787618b8a 0x523afc75f0ad5 0x5232dc6a50cb6 0x523b2c65f0d52))) (q (q (w 0x34a32ac6910caa 0x12e2069c27309c2 0x1ce429144e18b9a 0x1d9e1d582848e73) (w 0x9340c24769875a 0x1db6268850e8ed7 0x4d600780130269 0x52330c6610029)) (q (w 0x1dc6098876f8266 0x1dce136826f070d 0x148228cc5c90a31 0x13d411f877589a6) (w 0xf9c1f484b68eef 0xf1c1c3872d0ef3 0x16fc2ae477b874a 0x1dfe1a984f10efb))))) (q (q (q (q (w 0x13c23c0c5c90ab1 0x16a42e747838eba 0x143e25c850f0f0b 0x1354289478783ca) (w 0x1e262b181e50a27 0xa123c5c77d0a95 0x1e042ba43a98752 0x134e26984f48f1b)) (q (w 0x140227ac53304e5 0x552266c17f099a 0x3c40a94501812a 0x1e463b0851a8f1f) (w 0x15923c9c24104b2 0x1e5e2ad87958b8a 0x13ca3ccc58707e5 0x133c3cc479b8eaa))) (q (q (w 0x18fc25e864c899f 0x12ec25f86da8f33 0x197c36881848f3b 0x1476386851c8cbf) (w 0x53a386c34501ad 0x2f4386477f8efe 0x1e8605f80d68f3f 0xfca3d1c31d0d89)) (q (w 0x19ec00a47a587f6 0xf3432347a78ca2 0x1eae1e686d48f53 0x1eb636984bd0ded) (w 0x1cee0f2873b029d 0x118422f82a9082d 0x191408a86268f5f 0x15ec2e847b18d36)))) (q (q (q (w 0x1ece39b814e8ba3 0x1e7436b84bd0e01 0xa9c15684628f3b 0x134626885a68f6b) (w 0x1dba2d3c35f0d19 0x55c0aa80f301e2 0x16b62df85ac8edf 0x16c05447b78a4e)) (q (w 0x10c422f405780ae 0x1eee02d81548f73 0x146a3dec18d0d89 0x16ec25247bf8b8a) (w 0x147628e81e68f83 0x13e43e1c5c10981 0x7043e2c17f0002 0x17142d541c18376))) (q (q (w 0x1f1e0df81e68b57 0x21a0c34101ad 0x1612260c4c30982 0x4c43b244c38ec2) (w 0x8fc38d84a48f93 0x1f2e2e2850a8e37 0x73c0fa47cd8a4a 0x5dc0bc81f48f9f)) (q (w 0x6fc34647cf8f9e 0x135429647d18d46 0x1f4e06c815889ab 0xf5a3eac18d07e9) (w 0x10ba3ebc17d07c6 0xc3a3ecc05f00c2 0x1f6e22f84610552 0x1f7602d805d085d)))))) (q (q (q (q (q (w 0x12da3efc43b0851 0x10ec25b47e18902 0x1f9611284748fc7 0xf5a3ddc05f0f75) (w 0xea21ebc4930922 0x31c0a943a9874e 0x11bc21887e08fcf 0x16662d485988fc3)) (q (w 0x69c0f847e98a52 0x1f3c02f81f4834f 0x1fb611282588fd7 0x96a3f7c1bf0841) (w 0x165a3f4c4210fd2 0x1fce28d87f18b8a 0x1fd61d38327070d 0x95a3fbc4590885))) (q (q (w 0x61c1fb47f989aa 0x165e3e585968ff7 0x1f2e136826f0719 0x14cc2a9c5c10aa5) (w 0x14fe2e0853e8ffb 0x161a3ffc7810b49 0xe8c14248018b7e 0x201619e82849007)) (q (w 0x117423081b1082d 0x20261b78284900f 0x200a3dfc7bf0ac9 0x1f8420e48038742) (w 0x202e0e481f48fc3 0x2036294876d03c5 0x17e62ff85f90029 0x14ca407c1f704c1)))) (q (q (q (w 0x14ce13980010f86 0x1f0e10e82230f89 0xa120c0c1810029 0xb6c1e24811860e) (w 0x9fc1bb88138792 0x30c0ab481584f2 0xa9c1e2481782aa 0xcfc25b4819878e)) (q (w 0xf561f183d49037 0x10e0c180430509 0xeea40ec20b03e1 0xb5c1c4481f89da) (w 0x37c0a54821871a 0x20962e284ee9047 0x128a413c303078d 0xeea38fc4b90e3e))) (q (q (w 0x1e542e547238e46 0x20ae25c837f1053 0xd601a824b0209 0x8941c087bf0479) (w 0xadc299424b863a 0x1d8c12d47bf8566 0x20be08a8823105b 0xe241c380610585)) (q (w 0x20ce109845e9063 0x159241ac1290295 0xc542994565904a 0xdb41424825863e) (w 0xfe4231483786e2 0x20261b588089073 0xe0a408c3011021 0x52a41dc2b5022e))))) (q (q (q (q (w 0x5742fa483d822a 0x69c0fa483f8baa 0x210621f8426834f 0x8f2421c2f90779) (w 0x1dd42b048458e72 0x173c25c4775847a 0x21262a685a9108f 0x1cdc0a5484b85de)) (q (w 0x12ec21d8688909b 0x214617c844e909f 0x982429c2f7077d 0x57c30c48558422) (w 0x15fc1e883ee90af 0x12e42e8856090b3 0x172c25c45d186a6 0x14f629e82728b97))) (q (q (w 0x215e1c788570775 0x162242dc0ed0ba1 0xfec1f784b90f0a 0x41c05445898d12) (w 0x10bc02d81ca820f 0x1c741dc447d88fa 0x15ec2b0471d8b8e 0x157406c83528f0b)) (q (w 0x12e42e685bf02ae 0xadc077882490bb 0xd4c1a782f305ee 0x153c2b082ed05de) (w 0x217439a806f0af6 0x18d4340864f0cf2 0x169c42ec28d10b6 0x218617883c890bf)))) (q (q (q (w 0x160c2e485a5089e 0x160e1ab83fb07de 0x218e19f83430789 0x10bc115800b0395) (w 0x1f640aa486588fe 0x11fc217847d0396 0xf2417882e888fb 0x10041b687bf10cf)) (q (w 0x38c07783ef0bf6 0x16fc1a9858701d2 0x15ec2e6854f0ac2 0x193c33c87350972) (w 0xf2c146832b0d02 0x218c42d863508fa 0x217c33f868d051a 0x1944342867d0922))) (q (q (w 0x21941e5858288fb 0x153e21886510d12 0x12e412e84d50ba5 0x11643b582608ac3) (w 0xf141a1854f0792 0x11f41ab83630bf6 0x1244346885f0cfe 0x1a0c328867d051a)) (q (w 0x13b40a544598d0a 0x12442d380ed10ae 0xe8430c867f02be 0x1dc41c381130c6a) (w 0x19ec3288459071a 0x13b61e2867e88fb 0x7dc2a7c24304c1 0x16ec22884a50b07))))))) (q (q (q (q (q (q (w 0x1a241fd84d70b4a 0x1a3434284310876 0x14c4291476b8922 0x38c12488448a47) (w 0x153414688668ee3 0xac425c85cf0b52 0x1dac1ab85a70cfe 0x11f6248847d0d0a)) (q (w 0x9823b5c85d0d09 0x84c2318857836a 0x19ec160845890bb 0x116623e800304fe) (w 0x11622e2c5c50b95 0xd5c1e244598fea 0xbbc037876e8feb 0x17ec2e785a90a9a))) (q (q (w 0x216c3b884b90c6a 0x1a3433d86510b4e 0x1094115847e8edf 0x11f4002848b08b2) (w 0x90222cc4950ca2 0x1244346447d8a46 0x1c5a22cc459109e 0x10fc14246518e56)) (q (w 0x1166341867b08b2 0xa3422787ff069d 0x1cae2d384bf05f2 0x52a3ffc28d069d) (w 0x1cbc25c484f81da 0x217e1fd83ee8e5f 0x149229bc53704e5 0x171612d85258b8a)))) (q (q (q (w 0x1a241fd84310e55 0xcec27686850d1a 0x1a0c21f82850672 0x125422c83130cf6) (w 0x12da22cc43b0922 0xac421544ed8912 0x1da4276472b836e 0x19ec34184bf0cfe)) (q (w 0x1efc074835490cb 0xe8c1c34867904a 0x15cc42c4869857a 0x441284c907fa) (w 0xd4c15b831f003a 0x156438482ed069e 0x15ec2e4858b0a8e 0xa341dc85790aea))) (q (q (w 0x3640ab43fd85f2 0xd4c3c683b890b3 0x14ee29d82728f1b 0x102a435c1d5086d) (w 0x6861f783f50342 0x19da38ec71d0971 0xc543df486d8252 0xd3c2008023063e)) (q (w 0x15641f783f505d2 0x15ec2e4858b0a8e 0xee43c685790aea 0x9ca18fc28d097a) (w 0x15aa2a3c3250ffa 0x194434445598af6 0x15e62c486848ad7 0x12da2b5c56b0d09))))) (q (q (q (q (w 0x18c1604589874e 0x9623c6c429084e 0xbcc2a345258a4a 0xfbc17480b50802) (w 0x161c2a68353069e 0x173c2df85a90aba 0x12da2a3c28d0b9a 0x21be24587fd8756)) (q (w 0x12da438c4bd0cfe 0x19e418f8873871e 0xef218fc6810c9e 0x95a390c4b90e42) (w 0x11fc29681b70436 0x174c1e585310852 0x1a3433b84b90af2 0x1a1414684590922))) (q (q (w 0x21d608983808a5b 0x63c15b82b310cd 0xfbc1fa82e90802 0x16a42ae85870a9a) (w 0x12e42e685cf0b7e 0x19e41bc878d0796 0x1a3433d86810c9e 0xa34195827f0922)) (q (w 0xac442482e88a9b 0x153433e83a1070e 0xa34296880705e2 0x116424886850d06) (w 0x12e441483808a5b 0xf1c19e83c88a9b 0x161e1e5831e8abb 0xde433d878d05f2)))) (q (q (q (w 0x1a3434284590d12 0x14b433f85a704fe 0x161c3c645cd8922 0x201c17883790cf6) (w 0x1a1422c86830b9a 0x19fc2d3827f0d1a 0x1a322c3c4910a5a 0x1a1414684910af2)) (q (w 0xac410d876e8b9b 0xf2c2e7c42708fe 0x1a14248828d0b9a 0x19f4296867f08b2) (w 0xe3c1dc45cd8b0e 0x17241588575070e 0xf2c25c85c70a8e 0x1a3423386810cf2))) (q (q (w 0x12442d3867d0656 0xa3433e84910b9e 0x173440382f10d0a 0x1a0c296867f0b0e) (w 0xf22296c49108b2 0x151e1ab87f505b6 0x201a2c3c769096d 0x11642c345c79022)) (q (w 0xff22e4c6830cf6 0x1a04327867910e6 0x1a1434482c50836 0xff61468578858b) (w 0x19f415e84270796 0x19f2162c685058a 0x109c1c383cb063e 0x201c17882d505b6)))))) (q (q (q (q (q (w 0x172433f85a7058a 0x19ec341852d050a 0x1a34342845908ce 0xa3417442c58922) (w 0xa142a38650863f 0x19ec341868910c6 0x1204248868d0d0a 0x218c408452d858a)) (q (w 0x19ec341852d100e 0x14b622c82c50922 0x152c2a3c28d0e11 0x120438b85bd0b7e) (w 0x122c14245bd8562 0x16f4344880705aa 0x109c296867f0b4e 0x19ec34182c508ee))) (q (q (w 0x1244346868508b2 0x1a242e3867e858b 0xb1425d84bd10e2 0x19ec34184910d1a) (w 0x532162c49508b2 0x12ec346452d80f6 0x9c43eb45bd90ca 0xf560be83d48b8f)) (q (w 0xf62247c3e9091d 0x9ac14943d982fa 0x72e0bc81ca8527 0x7320e7c179039d) (w 0x9b416041cd82f2 0xca613783288583 0x8b20ccc1770331 0x5ec115422d82f6)))) (q (q (q (w 0x110e1f384428457 0x1cb2161c26d0585 0xf9420c45c984da 0x105e1f284168833) (w 0x1c5a1ebc17d07ad 0xf7420345cd8976 0x12161f08484880f 0x71a15dc2650575)) (q (w 0xf7420441c782e2 0x102e1ee840a8813 0x8a2243c3e1090d 0xf7c21c422982e6) (w 0xc9613383248873 0x6420e2c1710389 0x5d41e7419182de 0xf460ba83d0879f))) (q (q (w 0x202a2e7c3e70fed 0x5c40e04651812a 0x1c5e13287be8383 0x2396c2671049) (w 0x132c00044c98992 0x131626280008997 0x9a000c4c70001 0x13e40bf402789b2)) (q (w 0x136627d817e898f 0x5fa27cc4fd02fd 0x14240eb417f89fe 0x13ee29a827283af) (w 0xb4a139c53904e5 0x174c25c42d38a8a 0x138e2df84e28973 0x13920ebc5a903ad))))) (q (q (q (q (w 0x15ec27544e58af6 0x137e29884de89d7 0x9a273c53109cd 0x17042be40278a62) (w 0x13162e184c489fb 0x13ea26cc5c309b1 0x16e42c944fb8b86 0x62dc800089ff)) (q (w 0x13e2284c5b90a6d 0x168c13944f98b46 0x13262b984c884e7 0x132a298c5730a75) (w 0x5dc00a44cb8a5e 0x5f60be801482ef 0x520bcc1790029 0x18cc00a417b82f6))) (q (q (w 0x14d633280148a5f 0x5229bc6710029 0x185c00a45398cda 0x151633a80148a77) (w 0x522b9c6690029 0x1c0c240158bb6 0x360068184800f 0x612008c0110309)) (q (w 0x9a41e741858cae 0xf4613483d0879f 0xf421e7c3db079d 0x1aac33043d187b6) (w 0x15f613883d48af7 0xf5a1ecc3e307b1 0x9c40be43d784e2 0x616355818482fb)))) (q (q (q (w 0x14ba2c9c2dd0b9d 0x1abc29a452f8c76 0x14de35c85368a6b 0x14ea29cc6b50a71) (w 0x1af42a2453b8c3a 0x15ce35885728a8b 0x20ba00ac5e30029 0x11e42c345a382b6)) (q (w 0xb1422c86830cf6 0xc7e15a831e858b 0xfec22784310b0d 0x152222cc6830cf6) (w 0xbc418f45a98f2a 0x34003817a8b73 0xc0422c86888b7f 0xad41c2445985e2))) (q (q (w 0x170e15a882a8b83 0x1a2228bc4c90a2d 0x16f616e83010b7a 0xe1410d831308fd) (w 0x13543ca82b504b2 0x15742dc85510a92 0x122c33b8619023e 0xf5434286870cfa)) (q (w 0x19ec3418285058a 0xc9c16288308b9f 0x19ec34182850742 0x19ec3b445cf8b9e) (w 0x45c42745d38d06 0x1d542dc83c68bb7 0x19f434285d3108e 0x201a162c2c50d0e)))))))) (q (q (q (q (q (q (q (w 0x12ec34485b98882 0x124434686830b7a 0x1cbc22c45bd8b9e 0x1a3416a838708f2) (w 0xe8c1e383a30922 0x1a142e785bd058a 0x11663cd814c858b 0x18d42dec11302a9)) (q (w 0xbac41d838300de 0x211c39a87550ab2 0x110c3fe45cf856a 0xa3c14485328ba7) (w 0x18ce26585568c2f 0x3400880070f4d 0x1ec22c82ea8caf 0x92438f445990da))) (q (q (w 0x199600281368cc3 0xb12334c2d5070d 0x16a41bf42c5892a 0x19ec34187668cdb) (w 0x1a0c12786568ce3 0xd42355c4ad0ceb 0x19c41e2476781c6 0x1dbe01781768ce3)) (q (w 0x1e6e14782890e2d 0x157a3d3c5310b29 0xf341a7841d0b32 0x1efe18e82b5051a) (w 0x28a3ebc08f02ad 0x90c080826103ee 0x14b639b852c8203 0x17ec33b82250ee1)))) (q (q (q (w 0x1a0c142867106da 0xb14345868d0cf6 0x1fde03788588feb 0x1d543be82eb06a2) (w 0x11522b4c5690ace 0x90c24d826103ee 0x1ff610c82608937 0x16942dd849b0949)) (q (w 0x19c224dc5bb0942 0x1a0c14287f506d6 0x110c25b46718cf6 0x202e1b583c48feb) (w 0x12da11ac23508e5 0x74c21c448f891e 0x195a412c423083a 0x12543b546578d06))) (q (q (w 0x18623b5c67d0d16 0xee2414c67f072a 0x1d4c1a7837f05c6 0x172c39a877d0f2a) (w 0xbe438e482b89c2 0x12840d28406905f 0xf3423484078e3e 0x167c41284e10e22)) (q (w 0xc6427d85090b22 0x172c3f882b50b86 0x10ec10b846089f7 0xbec27d85dd0d0e) (w 0xee417882f705e6 0x19e434087350ea6 0x13ee346882f0d12 0x13ea2c8c31d1055))))) (q (q (q (q (w 0x19f433f876b1052 0x1dae126865689f7 0x169c27d482584c2 0x13342d044fb8cfe) (w 0x206e19e881a8b43 0x123a10ac2150cad 0xec427d48299036 0x5a430c44fb86f2)) (q (w 0x1184154845e9057 0x219610b846290c7 0x1a2a1e9c3d3084d 0x11044184867892a) (w 0x1292436c67b0876 0x9cc20083f3046e 0x1c4440086790d02 0xe3c436867c846f))) (q (q (w 0x13843be834f0626 0xb241744401851a 0x854187486d859a 0x9ec13f845d08be) (w 0x120425083f9091e 0x132a10ac68d096e 0xbb4174804b003a 0xc942338214803b)) (q (w 0x100443682370aaa 0xd3c1a9832f016a 0x1cd43be87110eb2 0xec4346828d09c2) (w 0x8562d3838f09f6 0x85c231840f0cad 0xbec17886850bba 0x85c4124215842a)))) (q (q (q (w 0x20ac2fd816b0bba 0xd4c190801c846f 0x15c42848289069e 0x18621cfc39f0ade) (w 0x1d4c1df8237846e 0x742ab44018e6a 0xd3c1a980b5064a 0x169c10a84008aab)) (q (w 0x9841088656842b 0x17ea200c16b0bba 0x10060b484010ed6 0x193c33c8681073e) (w 0xd44235823c873f 0xe7c1ce86188adf 0xefc3ac84e10efa 0x219c17c87350ea6))) (q (q (w 0x13ec2d382150d12 0x11a42aa439f8d0a 0xa342e68579069e 0x193c33c839f07d6) (w 0xbe42d384fb0d1a 0x1d6427087110efa 0xe7e10a86890e6a 0x15ac38f823510cd)) (q (w 0xe7c197833706a2 0x854270877d0b5a 0x98210ac68d0b4e 0x12c15d4235842e) (w 0x186219bc2ed05d2 0xb44435439f8802 0x10061fd844f08aa 0x11a616882c90839)))))) (q (q (q (q (q (w 0x1c8a27dc4ff0b3d 0x8544178689046e 0xafc1c542158b4e 0xa9c1568748846f) (w 0xe2c065832889ff 0xe8c15e88690aab 0x20441e3456b84fe 0xff61fe86848ae3)) (q (w 0x4422bcc28d06a5 0x123a2d3c10f0f3e 0xf1c33882dd04fe 0x13fc3ab45cd9032) (w 0xd6c14787168ed7 0x54c06c835106aa 0x44c08b81190c6a 0x1df43ca838106fe))) (q (q (w 0x1a0418e84e10b96 0x19f414a868d0c9e 0xe3c3b483a50c32 0x19fc341867b0b9a) (w 0xe2a08cc68b042a 0x2c06585cd8586 0x15e2065c8310652 0x12540a9868501b2)) (q (w 0xe0c41d81130c6a 0x13842e5877d0f2a 0x1dac1ab8687056a 0x19f430c838f0eae) (w 0x4641628819074a 0x1c1a3cfc2150cfe 0xba427e82b30b3a 0x1a341fe828d07a2)))) (q (q (q (w 0x754342811908ce 0x1a141fd844f08aa 0xf2417885cf092a 0x19f430c838f0d1a) (w 0x4641628819074a 0x13443aa82150cfe 0xff63cf8689108e 0x1a141fd82490949)) (q (w 0x1c4408c868d092a 0xdc42fd868909c2 0x46416283fd06ae 0x4663cf82150cfe) (w 0x43c08880bd01ad 0x35e2498684817b 0x85608987ed0ced 0x17742fd82510469))) (q (q (w 0x4621fec16b02d2 0x1044419444f8926 0x123415e82850cae 0x19ec21d87e3084e) (w 0x14fc27a44a58d06 0xa341648337866e 0xcd417c854706ba 0x1a2417c83bd077e)) (q (w 0x1cd43aa8753094a 0x113c34285c7108e 0x106c33e86790d02 0x1d221cfc39f0232) (w 0xbc417c86890822 0x10412885a6894b 0x5a41ab85dd0bf6 0xef429fc3b902d6))))) (q (q (q (q (w 0x186439a8753094a 0x19ec1cf838f0752 0x19f433f81190d06 0x129614682ec873f) (w 0xe2c18982b10fc1 0x1d843f882150712 0xf3427085cb0b5a 0x1a1c345844f0d0a)) (q (w 0x186210ac39f0cfa 0xe7e17c868907fa 0x1a242ee841110c9 0xef417882f905f6) (w 0x1cd43a98119071e 0xff41cf853e87fb 0xea430c87350ea6 0x1a0c33d8215071e))) (q (q (w 0x85633e867f0232 0x1c2a1cfc25104c1 0x11721fec33d05b6 0x15541c34411887a) (w 0xaf615e88408a7f 0xba413d82b10a7d 0x35c2b5828d0ce2 0xf0c17887350eb2)) (q (w 0x85433e8119074a 0x155616a853e81af 0x19f41d283c304fe 0x9ec06543c3842a) (w 0xe9406b83c30ce2 0x35e33e82150cf6 0xf0e29f85c9078d 0x1a0c40483a306d6)))) (q (q (q (w 0x46406b867d0cf6 0x3a400e40d7842a 0xd541d9835d0a7a 0x1a0418e828d069e) (w 0xe441c9864f0cf2 0x1cd43c287590cfe 0x113c342868b01ae 0x1a241fc8748842b)) (q (w 0x8c17882f907e6 0xacc29e8717003a 0xd541ae83590166 0xa342c8838106fe) (w 0x193c33c8681063a 0x1cd42ac87850eb2 0x1a2c06b84e11002 0x19fc2278685042a))) (q (q (w 0x54c1c788748047 0x3640768635078a 0x1cd43c2855906aa 0xc742498685051a) (w 0x464011868b01ae 0x2ce40887488047 0x74c0d084fb0871 0x108c14f82cf088e)) (q (w 0x1fc417483ef083a 0x13842e587591002 0x1a141e6828d0e6a 0x8c34382b5089e) (w 0x35c08c84990d02 0xc743ff40238d16 0x1a140d0c7350f0a 0x1a2c06b8357089e))))))) (q (q (q (q (q (q (w 0x204420840238046 0xb8416c838681af 0x4642488022842b 0x4661b087668047) (w 0x123a208c4810959 0xeea223c285087e 0x3b40a7444f8e2a 0x13fc40d8284891f)) (q (w 0x3b441a44fb8876 0x1646207883289ff 0x110a2e7c35f077d 0xd42221c4b705ba) (w 0xc741a7464f863a 0x1a063af825a8ce3 0x1c1e40483a30a7d 0x195a223c769088d))) (q (q (w 0x84c32b470b8826 0x1a34385871188c6 0x1c5625f8689097a 0x1a2a3b3c8330cad) (w 0x124c34284910f7e 0x1d9c218843b0d0e 0x12f434683570e16 0x12b23cfc4bf0d12)) (q (w 0x1c2c3b386750962 0x1a2425e868d0f3e 0x19d633e867f097e 0xf241e3836f0ed1) (w 0x19d4341867b0f3f 0x1f8601184bb0d1a 0xff416e84a7096d 0x129e341867b1012)))) (q (q (q (w 0x19ec412c7690789 0x12ec34684a70d06 0xc7a415c0230d12 0x1aaa336c2b50cda) (w 0x1a1c3c684af895e 0x1a2c342831d0cda 0xe3c248849307ae 0x20ac13c82a9078a)) (q (w 0x1a343f082f1094e 0x1a0c33d86890976 0x129e01186750cfa 0xab4336c769078d) (w 0xf2438886830cf6 0x1a1625380230cea 0x11641c285690c69 0x19dc15a8167023e))) (q (q (w 0xc7427d86870c32 0xbc41ab836d0bf6 0x1a0c33d88110602 0xb14345830d0bba) (w 0x1d642cd4459860e 0xeac22c83c48ad3 0x19ec25386851022 0x8c33a867d0d06)) (q (w 0x15b4291823e88b3 0x166e38586aa894f 0x20c22eec0e30495 0x110421d82850672) (w 0xff438587670bf7 0x1a343448715054e 0x1a0c33d84bd097e 0x20a231ac4590046))))) (q (q (q (q (w 0x1a0c33d82c50bf6 0xe941e345fb874a 0x116431a867f0ceb 0x20241b585548cef) (w 0x17ec25d86888aab 0xa9c16285550d1a 0x18d433f83a50cee 0x116401186830cf6)) (q (w 0x110421d80ca858b 0x166c244848d0ece 0x1d9a244c70b0cf6 0x1a243858489095e) (w 0xb14011867f097e 0xe941e2448988b2 0xb161628459091b 0xb1433f44598912))) (q (q (w 0x8c22c868d097a 0xb1615885468047 0x28222cc11f0701 0x82c0f9406780ce) (w 0x12be15a83828913 0x155609081250995 0x7ca2cdc20d03dd 0x37c3bf40918122)) (q (w 0x18d610781f28bf7 0x125a33bc2b50845 0xb021eac3d508fe 0x19ee217842905b2) (w 0x84433ec24d04c1 0x1a160ca81ee8d07 0x184a343c1170299 0x144c0f1468d82d6)))) (q (q (q (w 0x1c2e16a830e8d57 0x7d20bdc0c502f5 0x1b52388c17902ee 0x4cc3e44715837e) (w 0x1c5638a86948ecf 0x10ba3bfc7cd04ad 0x7fc2ef478d8396 0x1f3611284728f93)) (q (w 0x11ca3f0c4310855 0x144c0f044738b56 0x2106112823a9057 0x3e23bfc77f03cd) (w 0xca2433c0030016 0x634369486b8676 0x20e6178883890e3 0x196032806b0f89))) (q (q (w 0x1f1621482d9085d 0x21ce03e808b0bb1 0x79a43ac2fd08a9 0x22c3d9450f8a1e) (w 0x1e1e0c6878690ef 0x1cea43cc2fd0bcd 0x3b41a8487b81da 0x192408a862a90fb)) (q (w 0xbe4175487f8d3e 0x214625f88509103 0x12e2267c4cf0a95 0x132428347f98ff2) (w 0x82c2f841c5838a 0x3400385369107 0x81400348858dd6 0x22261028884910f)))))) (q (q (q (q (q (w 0x34003817903dd 0x340038177030a 0x3400386549117 0x614445488d8d32) (w 0x223e04b81569117 0x4c43c7489181e6 0x16a62d482ea9127 0x7c40f780590edd)) (q (w 0x2236008888c8edf 0x1912445c0111115 0x342974895851a 0x190c0088643000e) (w 0x22660798156912f 0x7ba227c44f0945 0xb0a251c1ad0352 0x7b2161c38d1042))) (q (q (w 0xc3a0f6c1ad0352 0x2044231482184fe 0x1a541ca861a9137 0x227e21d845e913b) (w 0x25c450c1a90331 0xba2451c1f103de 0xad417548a5856a 0x7b402f81ce914f)) (q (w 0x93c00348a982aa 0x2b416f806c9157 0xb7e04780a98152 0xf408783410211) (w 0xacc396403d81e6 0x8140c2410f856e 0x22b60be867a8683 0xb0a457c49507a9)))) (q (q (q (w 0x9823f3c00b0fce 0x64c04848b1849e 0xc0c18482848123 0xb401881f29167) (w 0x208613d88208063 0x16e0f9805b039d 0x6b60d681a90946 0x22d61a7878b05d1)) (q (w 0x118a3dfc7bf0c79 0x93c25648b78426 0x104c25888329173 0x104e44b84131172) (w 0x12d422e44a98952 0x104c31d864307fa 0x20c43df43fd8952 0x124c24886450c96))) (q (q (w 0x110432382850672 0x84c22f889f0862 0xa9c1ab86430c76 0x12a42098897116e) (w 0xad431e42a787fa 0xc2e185828487fb 0x107a209c2ad0831 0x1d6c0f244a9837e)) (q (w 0xf3439488468f7f 0x1a8c1b185fc8e53 0x22e61548418916f 0x22ee1af83630c05) (w 0x22ec30883610db5 0xfce14683f29177 0x22f613d827f0621 0x22fe098813302ed))))) (q (q (q (q (w 0x1b54460c3610c15 0x183c1b086d89187 0x231e1558046918b 0x232613c88370ead) (w 0x21ca465c213112d 0x93c44b48cd861a 0x234624a864a919f 0x6ae0d881ab03e5)) (q (w 0x15ca411c15b1045 0x1b8c455800d0022 0x9c41ec48ab849e 0xf5e1f183d687b3) (w 0x16fa2c4c48b0b11 0x3cc3eb45bf8022 0x210e25f88428faf 0x712469c7731061))) (q (q (w 0x4c43f341c582e2 0x20be25f882e8fcf 0x1c1a065c7730195 0x3fc080470786d6) (w 0x40625d849a81ff 0x3de07b800501f5 0x109c21480630581 0x126e0c285be81f7)) (q (w 0x100201ec0050079 0x1a6444644018976 0x1f4e03787d28b7f 0xfc2446c38f0711) (w 0xc33248d5879a 0x16e02d81ee8ccb 0x235e037818703e5 0x23661f283e708bd)))) (q (q (q (w 0x72a3b7c05f0edd 0x236e214842700c6 0x1c4246ec09302ad 0x221c00688df8022) (w 0x14d2470c205030a 0x814443800d0022 0x340088544910f 0x11ba377c6ef000e)) (q (w 0x440be446f863a 0x238e1f18007001a 0x192472c2fd0be1 0x50409f80cf01a2) (w 0x33e108889680cb 0x1762068c3630c9d 0xc4c446414183fe 0x1a161028684911b))) (q (q (w 0x169a473c28d07e9 0x23a613083c5035e 0x9241b180e30e35 0x23ae112823c8e37) (w 0x181c00680110bf1 0x15ca2fcc607000e 0x1b8c008800d000e 0x4400381788c0f)) (q (w 0x23be08a861e91db 0x11d2478c14d0e7e 0x16b41fa8241069a 0x14a429387270eba) (w 0x195c0df818d04ae 0x1f7c30383cd0b36 0x238c0bb81790a6a 0x5de2df8225030a))))))))) (q (q (q (q (q (q (q (q (w 0x166e153807910f5 0x117410b83c1061d 0xf9c46c8779095a 0x9f41f4828107ca) (w 0x323efc007061f 0x12444428177061e 0x166a187c7df0926 0xdd40c6816b1126)) (q (w 0x17a432b83af0da2 0x7dc10b820d0782 0x1b7c31284ad08ba 0xf941f388d90ef2) (w 0x9f41f482810506 0xc3e249830f0022 0x23ba1bac1bf0fd1 0x84c458459b8252))) (q (q (w 0x2212187c30f0caf 0x34008800702ee 0x1244187824f07ce 0x97c22f41778926) (w 0x5de18784ab02ee 0x63425487f30475 0x1e9a12fc225079a 0x68c20582cb0662)) (q (w 0x108c23a84710536 0x97c0f083f107ea 0x1c9c3b683cd037e 0x146c2d5851f0b32) (w 0x7860c682250476 0x7ba12fc8d91115 0x1c82187c187036e 0xe5432d440b897a)))) (q (q (q (w 0x1c255c53b0eca 0x523d3c00d0022 0x17523efc53b02d6 0x1c923f4c16b02d2) (w 0x4a430947f3897a 0x45c30d487b823e 0x17f406f863691df 0x23d6006801491e7)) (q (w 0x3400880070a69 0x4444248f78dbe 0x2036406825a910b 0x1d6e0f1875b05d5) (w 0x8fa415c82b0971 0x45441148f981da 0x23ee045863e9047 0x5fa47ec2230481))) (q (q (w 0x23fe1f0819f0466 0x11a3e6c31d0f99 0x1bc2052c2ab014a 0xbb4175828d056a) (w 0x240e0c686f09203 0xdda482c1e50e82 0x1a041c14907867e 0x138e27185768d03)) (q (w 0x214a2bbc2bf085d 0x24c0aa485386ce 0xb4616884369213 0x130221bc599083d) (w 0xbe4392490b824a 0x243e1868460921b 0x5423dcc3f90f71 0x1302488c25b0ec6))))) (q (q (q (q (w 0x103c44f491381d6 0x15962b2883a922b 0xea241dc81108c1 0xb7441b491790c6) (w 0x246e1ca84589233 0x15c2243c331090d 0xdb4459480b9016 0x149248ec3c5078e)) (q (w 0x24c0f8491f844a 0x6d444f81ac9243 0x1c82492c2611247 0x1d843f64927872a) (w 0x1ed417082849253 0x153c11f492b88c2 0x242e090890a8a9f 0x1f0a489c0e51225))) (q (q (w 0x6e40de818b0312 0x1fe60df87f8925b 0x11d2497c8090ead 0x16dc1e78471090e) (w 0xf3c2418470890f 0x121a0bfc57f02fe 0x10ec23044838b02 0x15fe18683c6890f)) (q (w 0x20a22dbc33d1255 0xe941e383c51232 0xc16182830a9233 0xba2185c1bf04ad) (w 0x14f415d828b05ee 0x824491428b8a86 0x150e1e684748413 0x210a2d0c5a10871)))) (q (q (q (w 0x1fc42114923871e 0x22c39f492b8b96 0x24ce20a82849263 0xf123f7c2b50fdd) (w 0xf1c18189359012 0xc0c18487688607 0x6fc40649378f3e 0x24e61848750901b)) (q (w 0x1c02114c5170451 0x13a409745179086 0x99c1aa412f8002 0x2dc11444e984c6) (w 0x8a604380b782e6 0x17ba49dc28d0fa9 0x17da49ec2fb05f2 0x23b249fc0ed01c6))) (q (q (w 0x207a476c185001a 0x1ca22edc5db072a 0x221240fc18d051a 0x1f42f848858dd6) (w 0x18ac08b86c89283 0x15962b286869287 0x1a1e1ce839b0a79 0x12924a2c1291099)) (q (w 0x12823dfc18d0f7e 0x17b2250c3e107ba 0x6dc0f34947856a 0x1c00888f49293) (w 0x1f463e886fc91eb 0x42228ec51d0481 0xa3442f494b807e 0xfce0c683f290bf)))))) (q (q (q (q (q (w 0x42e19e83450215 0x3400380110a75 0x1c0088538929b 0xc7423a494f801a) (w 0xc5c2994951844a 0x11d43db825c862f 0x254e0d888ec8f6f 0x23524aac15f0c35)) (q (w 0x5dc37e4957831a 0xfec1f949598df2 0x57c0b285d692b7 0x5060a0864892bb) (w 0x257e34f81bf0df1 0x1a364ae868d0bb1 0x1dfa4aec08b0c6d 0x1f2434f477f837e))) (q (q (w 0x25861f388da8f93 0x6024b1c15d0c41 0x1eda0c0c26d057e 0x57c2ed47b7879a) (w 0x34003865a8bb7 0x57c2fa49658022 0x5a4309496782c6 0x16424b3c9670bee)) (q (w 0x1b9c4a749698876 0x25ae14686f2929f 0x23d24b2c6c312c9 0x5b42eb48f58bd2) (w 0x25323f4c7e90bea 0x1b9a4b6c5f902d2 0x85c4a7496f9086 0x25ce10888b092e3)))) (q (q (q (w 0x18924bac3610c11 0x25b64b685f902d2 0x171c4bbc43b11b5 0x25ee17d85f092f3) (w 0xfec3e0c4d70f81 0x227644e869292fb 0x1a4a4bfc2f90c91 0x21d24c0c61b022e)) (q (w 0x187a397c1ff0e5e 0x9824c1c83d106a 0x1d140f140cf819e 0x2536312894c8e8b) (w 0x5520e5c7bb0395 0x2623ddc08d0266 0xa4052405980b2 0x2960b788fe8053))) (q (q (w 0x221a47fc21112e1 0xa0406b48878dbe 0x232613a88c881af 0x1eba474c24d11d1) (w 0xf7c16847af91b2 0x24b60b9892c85a3 0x1f0a2d0c3df0b41 0x59c03247c382e6)) (q (w 0x35e13b80d680cb 0x214a464c27d1191 0x122c2e94853897a 0x16de46c85b68ba7) (w 0xca419d827f0b99 0x1f43a042c38586 0x173606f883c8653 0x6fc4af81ff0bd9))))) (q (q (q (q (w 0xf242ae837692e3 0x175a1bbc8150622 0x20fc2fb416182c2 0x19240ad862a8abb) (w 0x26162e4853e907f 0x22cc4c3c8370791 0xe8648e83a10746 0x5862ae815b02c1)) (q (w 0xf144c4c36d0ae1 0x193c14686c49317 0x1640a9498d86a6 0xbf4252405982ae) (w 0x189c08f86c4931f 0x264e1af86949323 0x18fa4cac3630c11 0x258e34685e712c6))) (q (q (w 0x231e1e488c70221 0x182431385cd0c89 0x20fc30645cd8d36 0x266638286d6932f) (w 0x17aa4cdc15b0c41 0x1d024cec6f303fe 0x1d0c323499f8a26 0x184c0b385d88e87)) (q (w 0x217a0b0c1610aba 0x6dc12b455d879a 0x1bbc1af865e90bf 0x1c041af86d69343) (w 0x26964c986a29347 0x4024d3c20504c1 0xe5436649a985f2 0x21ec2cd863c9357)))) (q (q (q (w 0x26be1af8544935b 0x1292031c06303e1 0xfc00649b185f2 0x15de0e48576807f) (w 0xa122a1c31d0a85 0xb5c16045b98b72 0x245e25a891685af 0xc5a2c9c593096d)) (q (w 0x10fc2c343178642 0xf8c4b0458784f2 0x9fc16c853e9367 0xf941f3845c85b3) (w 0x9fc19388d287cb 0x8de0998236936b 0x222a4dbc1a904c1 0x1f740aa49b99162))) (q (q (w 0x10ec07d47d98fb2 0x23ac3c887ec8fbb 0x26ee09483808f23 0x143a4dec11f0d01) (w 0x215c22f450f831a 0x26fe18483c890af 0x22c20c7c18f0f49 0xbe436449c1840a)) (q (w 0x269e12689a69387 0x218a3bbc7770295 0x1d8c12e48638876 0x1bf425d86f88ec7) (w 0x1b3425d86c8938b 0x197c25e86ee938f 0x193425d86489393 0x1f4425e86d49397))))))) (q (q (q (q (q (q (w 0x1afa4e6c023037e 0x129a4e7c6cd097a 0x18340c684590492 0x129e38086f30c56) (w 0x274637b84bb0de5 0x274e25d82fd0be5 0x17aa4eac87b04b1 0x6ac20c49d7831a)) (q (w 0x27660c686f28357 0x191a4edc357105d 0x16a41bf43fd87fa 0x1dc39645a9856a) (w 0xc7c17782f500e2 0x2da038c28d056a 0x5dc37f4077823a 0x1e541c1411d897e))) (q (q (w 0x27760f8802285eb 0xd4a32bc6571109 0x1dd41a849df8f0a 0x27860c6851c8eeb) (w 0x38c0c6878906a5 0x195e24886568f13 0x1a4c34e85650c35 0x12cc22d84ac8acb)) (q (w 0x168c313445b8792 0x168e304869b0c8a 0x1b124f1c24f1115 0x20d447749e5894a) (w 0x124c0cc48358296 0xbe0f881ef005e 0xf22477c07b029d 0x4540a649e78b6e)))) (q (q (q (w 0x27ae17882ec93d3 0x14ca4f6c2f9077d 0x14da4f7c32f0172 0x1c724f8c08f011a) (w 0x14da38ec4bd06be 0x8d24f9c0f301e2 0x1c0a083c217020e 0x2ac1cf82f10e3a)) (q (w 0x27d610888848e3b 0x1b2c02a83950e3a 0x27cc04687bb02aa 0x5a40b5860f0be2) (w 0x22c0a8471d8c5a 0x27de126888493e7 0x192c4fcc15f0c59 0x27ea38ec71d13f7))) (q (q (w 0x1bfa4fdc71d02a6 0x27dc11a810d13b6 0x2fc09886cb072a 0x18b40b585f113e2) (w 0x27ec4fc864b02ae 0x5a431640bf8e3a 0x54205fc0bf0c1e 0x84c2db471d8e6e)) (q (w 0xe0c08f80768b6f 0xd4c1a8828f021e 0x1c7c3c285590462 0x92407187710e6a) (w 0xe9438182950d96 0x1e7c1ab838f0ed2 0x1ae437583c9078e 0x1b6433786b70dd2))))) (q (q (q (q (w 0x1de316860f017e 0xadc1cc843505a5 0x13e4139832500d2 0xa3c05d85530982) (w 0xd4c1a885b10b66 0x10142018231090a 0x135c3e0871f0f0a 0x92407187710e6a)) (q (w 0xf141ab836b0e06 0xbc4459832b0756 0x1ba435c86eb00ee 0x2fc36c866f0d6e) (w 0x183c31681670be2 0x12ec49b870280d3 0x2fc36c86b90dd6 0x18b40b385f100d2))) (q (q (w 0x12d423240698c1e 0xf242db888480ef 0x1a437f830d0afe 0x183c31681670be2) (w 0x1a605f86d90d72 0x1714289892d03c9 0x2504139c4b90a4a 0x19b2169c6b70dd2)) (q (w 0x1b6446486b90dd6 0x231a195c069017e 0xf121b5c10d01e6 0xcac408836d0756) (w 0x2fc36c86b90dd6 0xb4c345432b80d2 0x2214444811f0422 0x246431686cb0d42)))) (q (q (q (w 0x1ae437587030976 0x9840fb832b0dfe 0x3c405f86d913ee 0x29c1b5432b80d2) (w 0xf2447485a70e1a 0x3c41958373078a 0x1b6403489f704c2 0xa42d3432b817e)) (q (w 0xdae1e283c911d2 0x22140d787a10211 0x55c0a9836b06da 0x1b644fb82610656) (w 0x18b205fc069017e 0x192c10885f102ba 0x27dc4428261017e 0x2c3b7406980d2))) (q (q (w 0x12f408e8702817f 0x6be15a837e823b 0x16e2195c31d0a99 0x9fc18080d7081e) (w 0x24cc05940d784f2 0xdae18e83848167 0x237a153c2a70c99 0x1a7a1bfc00d000e)) (q (w 0x7d40114435844a 0x32e1d280ca89f3 0x1e222a9c2250ee9 0x26fc41245b1851a) (w 0x16de3ab88248b67 0x19b6220843b11a5 0x1fea38fc73d0d61 0xc741aa4757850e)))))) (q (q (q (q (q (w 0x1dd6089884c8edf 0x1e264c188350d25 0xb5621382d501f5 0x172a3d0c78506a9) (w 0xac41c1447388e6 0xc344f3857e8ff7 0x20d6126803c904b 0x532444c40f08c5)) (q (w 0xbfc1de48c78116 0x247449c8768877b 0x24ce1ca838291bf 0x209c4da88190509) (w 0x24e604981f2904f 0x1da41d5840d1135 0x8d61218234881b 0x192c2e0c31d0b81))) (q (q (w 0x1f3244dc63d0c8e 0x3b443e88eb093a 0x16b43be856d0a46 0x1f2224ec31d0ace) (w 0x15b60f281e712e2 0x14f61ac835d0a79 0xe0a3e6c849063d 0xf641fb4971823e)) (q (w 0x47c4994983892a 0x7d40d381989267 0xa1c1fc8982834f 0x26d614685d0850f) (w 0xd3a4edc0d911b9 0x1df41a9472d8e5a 0x200c36483830ace 0xd5c1c786e70d6a)))) (q (q (q (w 0x156c17a89c68acf 0x159c1b78353074a 0xe3c1ab82e705ca 0xf1c1e480d90226) (w 0x1bc178815702aa 0x9840d488ec85cb 0x1a2410581f103e6 0x1b9c03d808b0bde)) (q (w 0xb96172864900de 0xe9436489430705 0x13bc3ca83c7071e 0x20fc2fd814f05c6) (w 0x37c17882e50286 0x1da206fc70106c6 0xbc437386b50ea2 0xbc406f860d078e))) (q (q (w 0x1b9c35a879e81bf 0x1bca06fc0df05e2 0x7dc34484930b62 0x253c1ab88b1040a) (w 0xbd61e483730c1a 0x96c17189df0a55 0x47c25181b7137a 0x253c102869f04c2)) (q (w 0x10aa2b3c60d01c6 0x14841ea85590ff6 0xc4c3c9823f0436 0x125437984a7031a) (w 0x72c08f824b0dfe 0x1a2425984b50d3e 0x183412480e30ace 0xbd438083ad106e))))) (q (q (q (q (w 0xe941ab862b0d92 0x19241e383c9071e 0xbc437386b501be 0x168206fc6d705ca) (w 0x11f425c424b8596 0xbd6393893a85cb 0xc921eac2250ac1 0x11f61a98355065a)) (q (w 0x1b2253c8430db1 0x2b4057805380a6 0x159e10988848ac3 0x1d222d8c0dd1289) (w 0x1d120d8c4870362 0xabc40245fb80f2 0x111a084c109021a 0x1c7a157c36d06e2))) (q (q (w 0x58c30446898876 0x1b4a3a4c6450da6 0x22341a847ab8f56 0x1fee270877d0e46) (w 0x1b5a3b7c28d0edd 0x113a402c93d10f2 0x1cdc39f444f897a 0x273425e86948e6f)) (q (w 0xbf4176473f8fa2 0x21e61058260907f 0xd84446c0e306a5 0x17d403c87469287) (w 0x1bba3a3c6130bae 0x1d1a4e6c94f0976 0x53e0a788f313d2 0x1d1e2f384bd0be5)))) (q (q (q (w 0xeea2fdc1150bf5 0x83c23148f386be 0xf1419f83c293bf 0x279e1af86fc8787) (w 0x15ca4f8c3e711d9 0x27e644987d70f76 0x2fa2e9c27f0ba5 0x12fc1de40bf801e)) (q (w 0x27b625f89ec877b 0xb622c3c2810b0d 0xf9440342d985c2 0x2ce0c180b285c3) (w 0xdfa06bc28101ad 0xdcc157437f830a 0x201e13389ee855f 0x161a18bc267062d))) (q (q (w 0x12ec4be458784ee 0x35e13b80d692fb 0x1a486c4bf1219 0x9c423f49ef849a) (w 0xd7c22748af915e 0x10842cb81e6889f 0x27ee08f86208b2f 0x37a232c41508c9)) (q (w 0x12ec30840df93a6 0x18bc08a86a293a7 0x27f60a1887f0976 0x27fe2f984bb0bdd) (w 0xc0419c84fb1061 0x19d43b987790ae2 0xe641cb85309063 0xe6648089e4872f)))))))) (q (q (q (q (q (q (q (w 0x240647a807b112d 0x192432288950f49 0x263c36249e58c9a 0x18aa500c5e50d92) (w 0x1a8a501c62f0976 0x17ba502c69f0976 0x21244c74a0780fa 0xa3426784a49413)) (q (w 0x159431b44cf8a6a 0x259c4cd86028acb 0x1d264d387489417 0xb54230895308b9) (w 0x23c221ec7c5087a 0x53222ec59b105a 0x1c823e2c8f11302 0x1f72478c16505f6))) (q (q (w 0x2434380443d887a 0x134c46349538db6 0x15a417548c78e6a 0x1ecc09382288ad3) (w 0x3742d8884d108a 0xe2c435838c8453 0x109c4f8842e871b 0x61c0c684f88b63)) (q (w 0x11602280bc89f3 0x1ffc1a880e30c11 0x21ae17c869e817b 0xcde1648265066d) (w 0x1e142bc498185d2 0x27c63df86f28af3 0x283649f83631369 0x17da507c19703e9)))) (q (q (q (w 0x5744a64a0d941a 0x20dc02287689423 0xeb41d58183049a 0x1f40ff87be808b) (w 0xb5e02e82d69427 0x45e08b887b0c35 0x2856312861d0ed1 0x45e2cd81170d25)) (q (w 0x18a22cdc6830309 0x2b250bc5ed02ba 0x10c2b0405380a6 0x8a430740438422) (w 0x2132056c6cb0d6e 0x6fc2e2422981da 0x286610988888ac3 0x2ca50dc30d02c1))) (q (q (w 0x1bca059c43b10de 0x1b2636486f90a86 0x1b34363855d0d89 0x104c45c83c8943b) (w 0x193c3cb84588827 0x38c4da4797863a 0x287e12485f49173 0x28860de80830a1d)) (q (w 0x15ba47ec0e911f9 0x123228cc7810a32 0xb3c20e448d906e 0x67c1f842cf858e) (w 0x4f4050456f834a 0xbfc26e8753077a 0x1a741e6869a8143 0x1e061af8724827b))))) (q (q (q (q (w 0xdda511c1bf0e65 0x123440c83c509f6 0x71e28381c6944b 0x19dc02682910a65) (w 0xb3c14b83230632 0x170c1e684af05de 0x16643aa82b5114e 0xa5e39a8559108e)) (q (w 0xb3e292892d0b89 0xc6618e849d1375 0xf6c360846f0dd1 0x173c369432387c2) (w 0x1e141a843db8dee 0x127625e895888df 0x2752283c31d0aa5 0x32428d81530ec2))) (q (q (w 0x86c115823d018a 0x186c283862d115e 0x13ec50f85f501c6 0x9fc19c836d067e) (w 0xd5c30e86250ae2 0x189a19fc1770c5e 0x1e141a9828d092a 0x154e106805a8a67)) (q (w 0x1254313818d0c32 0x14cc290823f030e 0x18bc124881509f6 0xd5c30e862502ee) (w 0x285419f453381fa 0x38c29945cf9192 0x124450185cf0bea 0x6bc31445338c3e)))) (q (q (q (w 0x156c27d838f0f2a 0x38c3278815067e 0x173c31685f5063a 0xd5c30e86250a66) (w 0x20c20d7c61f02ee 0x6be0d7833f874a 0x14ce17e807d114d 0x1b4a2adc07d0bd9)) (q (w 0x10c421645cf92ea 0x186624989a4885b 0x24c0f989b70331 0x1b6a0ccc0050416) (w 0x14da33bc6030e36 0x20a229bc097012a 0xdd44de8431071e 0x1bac15a81bf0b6e))) (q (q (w 0x18b408f86570d72 0x1b2c350811d0db2 0x171c2c888e286eb 0xdd437d843b12ee) (w 0x12d449a43758d16 0x1ae437586c1887e 0x1c6e24985c711b6 0x2502414c37311d1)) (q (w 0x203c458880d0422 0x18b4442811f049e 0x1a84365871b0df6 0x1bfc25d87030d16) (w 0xdd608e86d906ea 0x158438dc11f0c59 0x1cda46dc6a10d96 0x1b2c325807900d2)))))) (q (q (q (q (q (w 0xb3c11f47378be2 0x7dc496c2610486 0x9ce25c852304e6 0x3640a9866500b1) (w 0x18b408f894104e6 0x1a8437486b70e6e 0x1cde34583750d96 0x66c30780e10f85)) (q (w 0x1ba435b888513ee 0x171429281bd0372 0x18b408f89f504c2 0x24b249ac6cb0d42) (w 0x10b2496c4b90a46 0x694381845107ae 0x6e43e1823f048e 0x148c2e28525059e))) (q (q (w 0x7dc42384d10972 0x1bfc35b86e9125a 0x17c030892d042e 0x20c0aa8817026e) (w 0x24d4139806f0112 0x236c37d86e90d6e 0x1b2c350862d023e 0x192c034893080bf)) (q (w 0x134c36586a100be 0xdd434587370e6a 0x250405082d280bf 0x159c10886ff0be2) (w 0x98431681f7110a 0x1a2c034811d13ee 0xec439288c50d42 0x18608e873500d2)))) (q (q (q (w 0x85c13081b510c9 0xbe44bd86ff110a 0x186030808385e2 0x28646488031315) (w 0x24741e288bd1309 0x1bac35c80a1078e 0x12ec49642cf874a 0x202407182110e06)) (q (w 0xb6437f88850622 0xf1425b81131062 0xf0c33a88190e96 0x1bac37486b7074a) (w 0x24bc40142d38d72 0x1a8216cc80b0746 0x1b64167860f05a6 0x17e345805f00c2))) (q (q (w 0x28a030c3310649 0x2d41c242cf89ba 0x1cd42ac8123109a 0xa341af8352816b) (w 0xcc6061815485a7 0x153a1bac249047d 0x19a1c2c1f3030e 0x140c26c84c50402)) (q (w 0xcc24b83eb0322 0x137c2738035020a 0x76437486b70cde 0x1c0c1b1806900be) (w 0x17c447284b9006b 0x36402f80f70126 0x8fc03780b10c1e 0x92406c823d043a))))) (q (q (q (q (w 0x19e35087030c1e 0xe241c783a5094d 0x192c26b80ad0aea 0x8f410e80670662) (w 0x92435080d900d2 0x31c06187030c1e 0x12ec39c40678e72 0x23bc4418030815b)) (q (w 0x36402f864b01ea 0x1712018c73509a6 0x14dc0fa81b70b7a 0x1a84034805f0062) (w 0x8fc0c380670976 0x92406c84bb015a 0x2232018c7030c1e 0x245c3f1406786c6))) (q (q (w 0x3d61bd82e8815b 0x1c0a07bc3b11189 0x1c9407b835f073e 0x221207bc069023a) (w 0x80602f811d840a 0x111a041c08301ee 0x9fc13c86b90dd6 0x3de24980830db2)) (q (w 0x1bc2f888e50069 0x9240ab88dd047e 0x17c307803101c6 0x34a01ac5230e06) (w 0xe0409f82b3062a 0xc441c782950706 0x237c15783c9078a 0x1ba435b803501fa)))) (q (q (q (w 0x1b6403486b90dd6 0x156427584b90106 0x1bfc38184bb0e6a 0x1494111821d0c5a) (w 0x134c27f864b0e36 0x3dc35080690e6a 0x1bfc24987030976 0xc446e8a24806b)) (q (w 0x17c35c86eb091a 0xc604186d9074a 0x192c07687750e95 0x1a435c86eb0062) (w 0x1b641d287030976 0x124c01a86cb0106 0x2212018c6ff01ee 0xc402f820d122a))) (q (q (w 0x2212018c05f00b6 0x47402f8031032a 0x155c23e403180be 0x1c0c4be86fe806b) (w 0xf14458820906ae 0x1ae43758769110a 0x98412180310dea 0x80402f80830db2)) (q (w 0x1bd418f86ca80d3 0x1bec06580d38062 0x1cd43ac827b04f2 0x20c36c806905e2) (w 0xf241ab88b88197 0x261c30780310dea 0x1ae404186d904f2 0x32e03480cb0dd6))))))) (q (q (q (q (q (q (w 0x12ec37f820d0f69 0x1bac1e4879f0e06 0x20c36c805f0d72 0x12bc08f86a080bf) (w 0x1b2c06985490f2a 0x20641c783a50c5a 0x1a4065805f05e2 0x17e04186d90df6)) (q (w 0x20641d284b501f5 0x1b6413c80310b8e 0x25f2018c05f0106 0xc4034405f8492) (w 0x88418d84748063 0x16742cf84c10a12 0x68c22484390b42 0xa6c025802103aa))) (q (q (w 0x144c46a81e71056 0x16ac42387270972 0xf3449582cb0b96 0x1a642488a48097) (w 0x2104041c30f04ad 0x34e24a80308197 0xd741db810f05d1 0x1d6414689b506aa)) (q (w 0x1a0207bc7350f0a 0x13d208ec1bf056a 0xee209fc3910726 0x124401840f581ea) (w 0x18440bb860c83ab 0x18fa100c4bd097e 0x180a110c64d0fe6 0x59436d42018402)))) (q (q (q (w 0x284a13fc64d0be6 0x179c36b86d3100a 0x179c50986d68567 0xb2e402867f0da6) (w 0x1b4c36b83fb0ced 0xc3e3ce86db10e2 0x148218ac0e30c19 0x1c5218dc23f0af2)) (q (w 0x1cfc0bb895f097e 0x12fc24e431f8046 0x94422d82608663 0xf1419886d506e6) (w 0xdee19886d506e6 0x18a408f80e30f25 0x124c30586f1031a 0x89416c837b0d8e))) (q (q (w 0x1b5437186b10cae 0x141a16cc6f90662 0x1ac42db835701c6 0x92419886d50dc6) (w 0xcfe19f85b686f7 0x1b8c358837b0d8e 0xc6a1bdc3310daa 0x38c24a86f1031a)) (q (w 0xdec01885b706ae 0x1b5437186b10492 0x1da44c4431b8662 0xc6c30588c90b6e) (w 0x76434e82d90fa2 0xcc436a86e30d62 0x3fc12042d98df2 0x13743ae82251082))))) (q (q (q (q (w 0x24140c6850d0a22 0x1f401884930de2 0x181c10885ed0922 0x1e7c178880f04c2) (w 0x1ac422289c50dc6 0x182c45583310daa 0xb6422289c50d3a 0xf1402287fc81ff)) (q (w 0x3fc128837311be 0x1b5416c8445138a 0x76435886e30662 0xb660ec831e81ff) (w 0x159418dc15b0c35 0xc7e31b838f074a 0x63401884950d35 0x148c3be823f01a2))) (q (q (w 0x38c45385510a96 0x177c2fe807d0492 0x15c4178830d06da 0xcfc34985b7078e) (w 0x2621bdc6910d32 0x54c0aa8867005a 0x16406180f88133 0x1da02cc0990cca)) (q (w 0x1f418f4077842e 0x17f403b85df00b2 0x1da41e08837055a 0xcfc2db837b075a) (w 0x1a440ec87d1140a 0x1de07f81bf0d32 0x1f4018831d0b51 0x1a4c45985df0922)))) (q (q (q (w 0x1a441c783a50756 0x193a07cc2f10d32 0x14fc34988a70f16 0x17f427680e30062) (w 0xdcc2e4807d05ba 0x177c45e831106ae 0x3e41818819078a 0x1dc0bb879f05e2)) (q (w 0x3fc0df86910d32 0x3e617a851e80ef 0x3fe2f7807d13e1 0xb62156c21310ad) (w 0x34c438407780ee 0xbd63e9824085b3 0xfd218fc3310da9 0x16ac1e68475069a))) (q (q (w 0x1d7412088010a16 0xcc60c687330a1a 0x1f121bdc15d0bf5 0x10a1c0c1170ec6) (w 0xe4e45983c7075a 0x1e4a1d1c15d08b9 0x27f44e880ed031a 0x12540a989cb140a)) (q (w 0x8b406280c90922 0x8b21dbc21b0456 0x5840a743d78922 0x25341bd85e8829f) (w 0x85c46580110b7e 0xe221bdc1f70426 0x5743a2442d874a 0x23341e3443980f2)))))) (q (q (q (q (q (w 0x1dc1db87450893 0x54c066842d022e 0x114611580c9018a 0x15c41e3836d1435) (w 0xedc3bc84510b6e 0x32406281530026 0x1142ea44518456 0xc34055445b91ea)) (q (w 0x26e0ad809b08b6 0x26c3a288cd08c1 0x114425a83ad00da 0x4c00281d90872) (w 0x1dc1db837b0016 0x54c066842d022e 0x26e11580c9018a 0x26c0d786250b6d))) (q (q (w 0x26e1158013076e 0x233439988890c89 0x21ec294880d0eda 0x18dc44b863d04ae) (w 0xdec10d809b0c8e 0x1dc1db80c502a6 0x8ac06480cd085a 0x17dc46f88728137)) (q (w 0x190c0ee823b0492 0x286417888a68157 0x2ac3bf818d0c8a 0x14a429387550eba) (w 0x18dc44b863d04ae 0x4c10d8647054e 0x1dc1db80c502a6 0x8ac06480cd085a)))) (q (q (q (w 0x1d54453409b8136 0x1174279869d0d26 0xd1c1b68161029e 0x1dc40887690916) (w 0x2ae186830705e2 0x19f449f89e10b45 0x4c10d80ab1112 0x126c04d842d0182)) (q (w 0x3140a9837b11b2 0x8ac06680770192 0x217204dc3b7045a 0x236424d809b119a) (w 0x314064815306f6 0x26e03b83b70456 0x26c0bb808b0f31 0x1a5425e86a28157))) (q (q (w 0x14ac269848e819b 0x53e10d807704ae 0x282c4b1824d1295 0x31406080cd029e) (w 0x5dc11589c90f32 0x1e72055c0ab0136 0xbd43bf40c187ae 0x1d7424a87ad031a)) (q (w 0x33406482570a4e 0x86c0bb822b045a 0x26c18f80c10156 0x160c420409b80ee) (w 0x149c3b6875d0e66 0x63411282570a52 0x79c3fb823e8157 0x14a4293876d0eba))))) (q (q (q (q (w 0x57441689e88183 0x95a062c079022a 0x32611288d50986 0x53e35484bd0d79) (w 0x79c28887590949 0xbc4182874700fa 0x273a0d7c18d029e 0x1fc423f87ef064e)) (q (w 0xfcc2dc85850916 0x53c23183f9082a 0xfac109818302ee 0x22d415a89ce83bb) (w 0x11fc45d8313064e 0x6bc410848b0d06 0x1dc14681dd05e2 0x60c18f81770136))) (q (q (w 0xfac2be82ad0862 0x1eb204dc177019a 0x26e0bb809b092a 0xbb20d7c5690841) (w 0x2a20eec77f0eae 0x1d1c13081b30f76 0x1bc045807d0f32 0x103c44482f103ba)) (q (w 0x1fbc1e689cf0f5a 0x14a43aa8599083e 0x5dc066822504ae 0x26c01883d90426) (w 0xc7c03b82ad0862 0x47204dc1771392 0x1874348811d823e 0x17e20eec6b10d4a)))) (q (q (q (w 0x244447a80dd11be 0x6140458115018a 0xcfc1b68058818b 0x225c2bf83c50ae2) (w 0x6140ec8779018a 0x2592062c94d0b7e 0x3141c783a5023a 0x1dc30385bf129a)) (q (w 0x204423240c58136 0xeac25a81dd0ed2 0x60c04d838f074a 0x16208ec0c50426) (w 0x616109857f0cfa 0xbc40c68a190d35 0x257415a81af0b2e 0x31403b869d0d26))) (q (q (w 0x191c50b845c83bb 0x17941d1861e845b 0x8b40d782b507fa 0x11241e382f1061a) (w 0x1dc0ec818503ba 0x12dc21880c50136 0xfe42674185823a 0x19f404c82f1119a)) (w 0x634230890f08be 0x3c00986af026e 0x164410981d90012 0x133)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,15302197383),(6,15302197387),(8,15302197395),(10,657604719695413264),(14,1012735900393173226457181380626),(17,1425454),(19,130868802688602808906743815),(20,114910240563337),(23,1121493075983941800),(24,1982578),(26,123323051687098433394622482),(30,828755250840281223),(31,1026904837411922057),(33,7822356348138549485713),(34,1013431425213735065),(37,1427404240707645428194422476832271544059478050),(41,7674764365753912238216),(43,792727552393306248),(44,981880386949939344),(45,128654673043622),(47,544997684231733273),(48,12470525977662262501394),(49,914327493124669579),(50,386577386038278509654456906192164514570246),(51,188024609095705),(52,576519582283071558),(56,6774589757921594606741854156505105),(59,128651517878315),(65,11585348008035242885159),(72,792729753027223687),(76,72846488508413974697812015),(77,1085496168090181679),(80,8892357587952800907417),(82,1819518574713471015),(84,792713258540810376),(85,517970585956245546),(86,73753367385607179117019312),(89,73451135930701871549268137),(90,4722776351119813894163),(91,282270278373146871828672757766),(94,1540357526599172178),(95,96768768565387),(96,11622164869567249465382),(98,1085496164332085295),(100,34760565385583352671977510),(101,777520042916281053504120225842),(102,136354475286586),(103,101165674143774),(104,12618117945200270843926),(105,1892466),(107,9150670557277851328681),(111,9150666003644001550417),(122,7140235163120835929147448484298822),(123,2596403475142231171164166408028166),(124,170980971135023),(125,1062978719844090060),(127,72544035327731581237723183),(128,15200662114420969373776),(131,8892019777293851410572),(132,564567458592812495182448738452),(133,995412625906122888),(135,30226503171627150095958022),(139,119857370882075),(140,188022998581273),(142,1085496167888855087),(151,1825580289944514897476308764278790),(154,13087522971),(158,1053968764360220730),(159,117269494288334069109948482),(160,8855148803289835233310),(167,136354475827329),(176,86871620321313),(187,2040049),(188,873792345753075846),(189,873796744135131270),(190,124804368777350),(191,549957784193497929607120731413282958934050),(192,8670956114573656211590),(194,9003096604137948717103),(199,13208413754460270542855),(200,10847144907794660253702),(204,1035924132234158225),(208,576523981134979160),(211,1035924132972314758),(213,9150666052577034363022),(214,128655277023401),(216,132506923434153),(224,2170465435547780508135207559380998),(226,163425616307353245215308726278),(227,14905446625006609326090),(229,11678343327),(230,128654538793098),(231,15704875146),(234,2039922),(235,15680218877804174196748),(240,19940752691209069401735408180678557743),(246,833262149740863630),(256,123155503915032),(260,132503567720617),(266,130306826453197),(272,74961665669069155716038686),(276,70370891915290),(277,1466514),(282,16174424121),(283,1058466873409265803),(293,33853944677216247882252322),(303,132502963740840),(313,316942875637783672051487391758),(319,9150593953747551846433),(323,1053969317538635847),(325,555396320233986056471815510634630354583562),(329,13423403142),(331,21269980674613375845249318367881609230),(339,132501755330590),(342,16175169705),(343,73148683083344133221793945),(345,8855473106449846763567),(349,12175328519691929477130),(350,129207784661197),(352,119860459298954),(353,8929278094395086880906),(354,1504313883556110433),(357,8855473106451860422752),(359,129660245848911147956289544),(360,32947139713123221101887532),(361,1540297599927197718),(362,1062978719844090065),(363,121510666264719),(364,1008868995136610343),(367,6493970066010369228935),(368,9150670557827942711496),(370,70372099932182),(385,9187505493132220842129),(386,8892357580805304238225),(389,1414189110826254383),(391,74962256289213459215417391),(394,131951596797975),(395,284756435243629658348332335110),(396,4464630030378501365791),(397,31888052051993),(399,128657893892202),(401,203425893269605),(402,12470512453668838203410),(404,11142315338119512449041),(405,576523980396781594),(408,34760565381050615248314410),(411,55497419007054343473973257905394745414),(415,1085492869623144642),(416,13087678639),(437,1558308699096301594),(442,1396182407488675862),(443,9150666048178987663504),(447,125356070994062),(448,539789611875241581479406592014),(450,1396212653253312534),(454,1089991519904153746),(457,8412728724088966946961),(459,122407429003680743806222365),(460,12323479010009252757518),(463,16711549081),(464,8412728727937257513105),(468,1026942225773822146),(478,12987016787981905428497),(481,9039994592586930815195),(487,194620672491619),(488,194621209395299),(489,1094504467595583690),(490,576523978181787674),(493,871584749544234971136329908256),(498,16175112400),(505,196819561537583),(510,1053962170175938590),(512,500915750973232424705161973518060919259202),(515,7627077366491404415415201427030088),(516,13282196222757367775272),(517,544988887400448032),(518,72846304054487886520139952),(520,1121523865061097589),(521,1117024664621424808),(523,1117020816129196200),(524,1117024664621220008),(538,131949113770035),(539,1914089222441812010),(540,14508844018486707520487441),(542,1085496718115225818),(545,1099010266179010769),(547,614091408168631960482851913922),(551,4464634536726974890016),(556,12765561280206010277917),(564,1630361895557636173),(567,235851150409750),(569,576524531696025650),(574,103375628089504462335557650),(577,1010270902122921207444747485234),(578,1675403390463148084),(579,132506923434160),(580,96218408689806),(583,157232310509582),(592,1693423836756484184),(593,101716571013289),(594,183625354706958),(596,13355929156955920621615),(597,8265123210014256840797),(599,1558304301117038618),(604,3539072),(608,14351864145614343323654),(610,14499438098204019736582),(611,14315123789751604543522),(612,14942159955973048975366),(613,15089733908562725388294),(614,15089887040847405711394),(617,3514655),(618,3547451),(619,3383424),(622,3514641),(624,3440768),(625,2892057),(626,3514649),(628,22951780374),(629,3514653),(630,136905507045596),(634,14315123807345938333762),(635,3547423),(636,93468018663463),(637,8892389114799325806786),(638,3187043),(640,96217939001483),(647,576517380306714638),(649,3547439),(651,106394622792077815088644128),(652,15237537589268316618774),(654,1844886099645736075278),(657,3547447),(658,70372704010266),(662,576478346570055697),(663,711649014735487006),(664,14942313105852063088706),(665,12322934006825852723217),(666,1035908187906162790),(668,1080944184179867760),(669,80273610948636),(670,15052993577442018426946),(671,1089992070801293514),(673,13651108587333000847410),(674,1116972981198831736),(675,1504264404861722698),(678,576511335945879578),(679,170436113776662),(681,132506856054950),(682,123615100291544634567647238),(684,3514715),(685,1053921484755820559),(686,13208413755560453562471),(688,576519580135317530),(693,1090000317541212365),(694,91282754871981364071415822),(695,1612345298024603689),(696,8892357587952868163778),(697,1053922586415644778),(699,1058470171944280203),(701,125903880405126),(707,134156191015117),(708,133606502260949),(713,1099006966704513201),(716,3481963),(717,13087482001),(721,1035914785915191338),(723,995414277253963912),(725,3416435),(726,3449203),(728,129207784521896),(729,1026944424595701905),(731,1085492869623120066),(735,1376314),(736,1558308700170182682),(737,576519582350270546),(738,70372703944730),(739,16242229475),(740,1026940026280878283),(741,3408000),(742,10552573524947778715680),(743,1035951069798907993),(744,70374650331158),(745,1094506666551681237),(749,4722803382067185049629),(750,34760011924690156772343833),(764,11275534360),(771,15704850538),(779,247613398103512853256054390794),(780,127008626122810),(793,12507189738243388162054),(794,1085463728604979342),(807,1540294300586934294),(808,1058442130840871051),(810,80273610948666),(813,981864992377716826),(815,15033761888),(816,576527280542253081),(820,990912328639324365),(822,1085497817089925330),(824,1540294300586934342),(826,15101288656),(829,1058470171877130378),(830,11812544665),(833,11342651537),(834,127005338452137),(835,123314123386407213708361757),(836,132506923327594),(838,86871083065377),(853,1950085030084952078),(864,9187546031026962440386),(868,916148173254470455440685531186),(887,16644374648),(898,8264925050529462878257),(899,616567287988934789903635005634),(900,1504264404458881094),(901,1008921229120831632),(902,14832279698),(903,9150621011627119288416),(904,7158124910807975280774),(905,1008859099196284955),(907,247615514018863101733507317766),(908,1035947767907999771),(910,576477796478664718),(911,15839289450),(912,576514084792041504),(913,576514084792107040),(914,576514084523606048),(915,3481959),(916,4722884455657577693222),(917,129758143275051),(918,56826525286097205055880275287808753670),(919,576522881690099729),(920,576522881690370096),(921,1360143715536330794),(922,3506304),(925,14508844000472858901004302),(926,15839617219),(928,11142315338119512449038),(929,91282533240844198563004430),(930,14508844018487257410519054),(931,1117015862554927120),(932,69521499557409053551149089),(933,8412728728488691384474),(934,1026944424797028506),(935,132506923581642),(936,123709018415257),(937,3514721),(938,3481935),(940,3514703),(941,2951812344557387202574),(942,3449143),(943,2842939),(944,3416379),(946,1008886590141939808),(947,8265127720761850642528),(948,1026944424931295426),(949,132506923573449),(950,3481903),(951,1540294301392265238),(952,70376864759833),(953,14765744323),(955,2066206490635576492054),(956,1876188),(957,8302021240798932779202),(958,3449175),(960,576527279267119136),(961,2547999),(962,3514711),(963,576517380373864462),(964,1288149342343127062),(966,1058470170803421322),(967,87421510426771),(968,517946396498935830),(969,265739868355903510),(970,3416411),(971,34760011924706099892297750),(973,30226503176130749656219666),(974,136355549806721),(975,1121521666642018498),(976,235850747658262),(977,1035947768780996691),(978,13208413754460270542886),(979,1026943874973892701),(980,8633787858466026315806),(981,8634112177563386011744),(982,1117019166458519654),(983,9150670557827942449320),(984,126454441230363),(985,576478346570022926),(987,284758551601710761349782781978),(988,132502963200105),(989,120407194738827),(990,1035947767102824487),(991,463914745305882638),(992,576527279736946744),(993,247607957310045204831870730246),(995,11142315338119445266446),(996,1080943079298834479),(997,14698438810),(998,576519583088468048),(999,1053938531213361290),(1000,1117021362126258219),(1002,1612345298024710191),(1003,87421443252359),(1004,129207784169611),(1005,8892393616199057277072),(1006,1085496717980942540),(1007,5387097863744826122273),(1008,129206173646957),(1009,134156593750236),(1010,1666395090623021115),(1011,128657558593683),(1012,83572548182049),(1013,1053938531213467790),(1014,172631043563546),(1015,13355929156955450859567),(1016,3416427),(1017,544988887132012576),(1018,1099010266179010764),(1020,576519580135342127),(1021,66194370797589734380273686),(1023,188023401283666),(1024,3449191),(1025,8412728729038447247554),(1026,131956428898385),(1027,2028471242300489109506482273075206),(1030,3947868970543292301326),(1031,1507377),(1032,8892357587952331268290),(1033,15101264077),(1034,136354543018136),(1035,10671513742),(1036,15101296841),(1037,15839469781),(1038,96218677125262),(1039,576523981403512879),(1041,1288061931101593625),(1042,1085491218274975889),(1043,601709589665870997896386068625),(1044,136904298537113),(1045,576487143736950822),(1047,62128917282904),(1049,132506990739625),(1050,92919404109959),(1051,8412728726838417309849),(1052,132502963167313),(1053,72846488521928623011676336),(1054,10551803340134145040406),(1055,1504264402646474766),(1056,1396179110363332646),(1057,1585329197751697440),(1058,70372502683670),(1059,3473536),(1061,70373710807054),(1062,576478346570055702),(1063,157232310509594),(1064,1657386792527921249),(1065,1585333595798052896),(1066,12349415569),(1068,10671472663),(1069,70374650331167),(1071,172634801659954),(1072,15101263953),(1073,132506923376816),(1075,10201784459),(1076,1058469622188753101),(1077,131947905556538),(1078,183624683593798),(1079,133606502310101),(1080,1035951066040360999),(1081,86871082655759),(1082,13577380161131920097297),(1083,576486592974413846),(1084,12349464721),(1086,188022394601503),(1087,131951999451163),(1088,1504264404458881038),(1091,126455716896870),(1093,125356138160296),(1095,96217938968711),(1096,96217938993287),(1097,120407194804371),(1098,126454440976414),(1099,11275583518),(1100,87421443227783),(1101,104581012674759269210636314),(1102,123159932805178),(1103,132506923630768),(1104,126456253702278),(1105,8486335536606225973407),(1107,1504261105521393678),(1108,8633909488645743829134),(1110,8670951592830543413382),(1111,9150684072475383972018),(1112,16711549097),(1115,136349643120698),(1117,136354475475033),(1118,131955691233424),(1119,8080547694432385982598),(1120,1053925882802741337),(1121,1053965468308422745),(1123,576486592974413850),(1124,132506252288153),(1125,132503030710302),(1127,136901614092318),(1128,127004197142558),(1129,1053963273782313164),(1130,13208386729564038815782),(1131,96768767614991),(1132,16175112368),(1134,96217938968721),(1135,1026944423118971025),(1136,125356205269134),(1137,1859752),(1139,196819494387750),(1140,123709555024025),(1141,1396179110363332630),(1142,15302221992),(1143,1288047087694561297),(1144,576514084791640081),(1145,12987084355170791555104),(1146,11275468816),(1147,15436415078),(1148,170428060712991),(1149,1008893184392421391),(1150,170428262039571),(1151,11879456880),(1152,92369581113359),(1153,1053968763755814951),(1155,1117027412326547608),(1156,96217939001489),(1157,117570471193471488694116358),(1158,62128917250080),(1161,14351864145615215845386),(1163,8892357585753777651888),(1164,74962330067183109051793561),(1165,12765583798204147130397),(1167,70376462180378),(1168,792729753094447249),(1169,1585388572453380128),(1170,132502963740841),(1171,4722803382066648186909),(1172,229255892394010),(1173,576519582752784426),(1177,12765583798203610259485),(1179,1121521666641903761),(1180,792729752826011793),(1181,196819494387759),(1182,131951059804241),(1183,10604445719),(1185,188022998482969),(1186,4722776342873476685846),(1187,1053921483749416976),(1188,1360181098864492558),(1190,1376284),(1191,16107503728),(1192,1666395090623094843),(1193,9150666047623862616096),(1194,53330206531615),(1195,13208386729564038815791),(1197,1612355194636263471),(1198,86865311293455),(1200,129207986045102),(1201,123155906691105),(1202,14631108698),(1203,86871619936289),(1204,132506923622569),(1205,131956831289415),(1206,92369178075169),(1207,12987588817702684950560),(1208,12765561280205473407005),(1209,16711491729),(1211,132506923581614),(1212,1090003616747274414),(1214,544997684231733304),(1215,1080950778497736734),(1216,6774587281134563412350251209130054),(1217,1053969871657287846),(1222,12618608894186114187286),(1223,1504264404861067278),(1224,1035947767908229147),(1225,123153423212602),(1226,1035911485299933273),(1227,1080950782188978209),(1228,8855446057364291846193),(1229,1008859095303970841),(1230,8855473062466562695215),(1231,15975362285431414972430),(1232,136354475606105),(1233,1117024664016519257),(1234,136354474958906),(1235,11745435801),(1236,15200662114420969447512),(1237,9150566911255912357917),(1238,119857371111451),(1239,9150242661980829392985),(1240,1504264404861722638),(1241,15772459182),(1242,70375657111574),(1244,136904499921071),(1247,123709555286161),(1248,16711540905),(1249,1080983763846643793),(1251,1117024663614005338),(1252,136354475606145),(1253,1117024659587473438),(1254,136355549347969),(1255,1117015867520983130),(1256,1117024664419311718),(1257,1116976279129563160),(1259,1035907082286850064),(1260,1080990361922691111),(1261,96217938927639),(1262,96768432914478),(1263,1085495067505189009),(1265,1121521663957401775),(1266,108208011521560236083429406),(1267,1117021357562667097),(1269,183632468164622),(1270,1585329197751664672),(1271,125356741959815),(1273,1288055334031802390),(1276,8634062602235907547242),(1277,1008859099196514331),(1278,1117024657640513563),(1279,1117024658647949328),(1280,100954161410924687399796750),(1281,136355549028380),(1282,136355549028410),(1283,1080943082922696719),(1284,576522881622745102),(1285,1008893188150403103),(1286,5829855744812443820062),(1287,1040427732599685255),(1288,92361191579665),(1289,508963388110790673),(1290,123709890822172),(1292,132506654998697),(1294,886440030163260558101455970394),(1296,576517381112061963),(1297,11142315362309506465839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2259468,get4 s2259468 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2259468 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26410981831075 0x26c06281850962 0x6bc40d85b6835f 0x26c0c284b10132) (w 0xcfa04cc0c50306 0x26c08e80990ee6 0x1dca04cc0c50306 0x8941c0409b874a)) (q (w 0x1dc08b87450f92 0x12fc34a40c58132 0x1f0c12b411d8d3e 0x6be23681d4830b) (w 0x7764a784bf0cbd 0x78c4eb81ff13b1 0x8b604c807703ce 0x271c1d2809b0e95))) (q (q (w 0x8ee3ce8113023e 0x77217ac07d13fd 0x22c40ee43078422 0xcc2193c307061b) (w 0x12fc3794331844a 0xcc424983478da6 0xdee089874c86db 0xdcc2e4853f00b1)) (q (w 0x9442564381878a 0x1da41e082a900b2 0x12441c083a50966 0xff202cc79f117a) (w 0x20343ad81130e9a 0x191c0a0863710e6 0x7643cf82f100b2 0x1b7a02cc09900ee)))) (q (q (q (w 0x7fc01883310926 0x1b9c34c85e90922 0xaa604c80770dc6 0x14a43b684930459) (w 0x1dc018822504ae 0x8b6248814310e6 0x10e40ae837b0189 0x186c2ef87c900f2)) (q (w 0xc404c80770d22 0x8b40a182a90922 0x2ac24986ae80f3 0x1dc03c80590d22) (w 0x16615484910062 0x107c0fc82450495 0xf3419881e10846 0x1acc2f78493068e))) (q (q (w 0x26403b866b0dca 0x1e60cd831f0932 0x1e425f870506d9 0xc7c04c807703b2) (w 0x2ae0fb867c80f3 0x26403b83470662 0x1e41008493063e 0x89412b85290b32)) (q (w 0xc402c811d03ba 0x16604c80770922 0x1e602c8099064d 0x634198844d0191) (w 0x1ac434886af018b 0x32604c80770d6a 0x1b9c34c80c50dbd 0x1dc06489370dc6))))) (q (q (q (q (w 0x124c03c80590132 0x60c4e6405983aa 0x8fc42c89ca80f3 0x7dc130824311f2) (w 0x1d740f3873300de 0x96c29485270eda 0x281403c80770476 0x12544e8818d1406)) (q (w 0x316018809900b2 0x134c04580ed02a1 0x1dc4fe825d0a56 0x1640628a05044a) (w 0x84417a408b8132 0x1d74475824304c2 0x44c06c825d0a4e 0x1dc037815502ae))) (q (q (w 0x1640628a05044a 0x274c18a40c98132 0x98412188eb01c6 0x1d740f181f70cfa) (w 0x1dc29485270eda 0x26402c8a05018a 0x8ec12e40c98192 0x280c04589cb0192)) (q (w 0x2814112807900ee 0x273404c8059018a 0x55202cc09900b2 0x1e3203bc817026e) (w 0x9c402c808b83b2 0xb5204cc26d001e 0x12442e3879f0d82 0x258402c84930132)))) (q (q (q (w 0x76424984910b8e 0xe9425b40c580b2 0x1c1a064c3e907ce 0x24dc1e288bd0b92) (w 0x32424883a50cea 0x5dc04c80c5023b 0x31625d860c8133 0x1af425d86890d69)) (q (w 0x85c41241e18836 0x7e604c89cc83cf 0x1640ec88e312ed 0x31430841f983f2) (w 0x10c440d8446818b 0xe3c0eb8819078a 0x133403281b900d6 0x91412484830dda))) (q (q (w 0x5bc0c584e9047a 0x13ac3c2875d0b5a 0x14ac29380e30f26 0xc43f682250a52) (w 0x8444ff84950476 0x60c0f0841b03ee 0x31450283eb0336 0x7e44b480991406)) (q (w 0x90c3c8406580b2 0xc407182610476 0x3145028183092a 0x25a404c80651406) (w 0xfc2032c05903f2 0x13f439d83d1089a 0x6e43e184c7010a 0x63402c841b037a)))))) (q (q (q (q (q (w 0x1c0435d86ed044a 0x1d84400824904b6 0x56c27784f10eee 0x1e4c10e81731046) (w 0x112c167406b831a 0xf440f283f10a22 0x27fc27e80750066 0x7dc10887c3098e)) (q (w 0x98438086bb0dda 0x200411f82430492 0x66c02c841b0eba 0x89410e8173031a) (w 0x27fa019c1b9037a 0x8443e181e500ea 0x98435d86ed03ee 0x6f40cd82430492))) (q (q (w 0x840f240758372 0xf441f883f5089a 0x1bb43e184c709fa 0x16420d87010d76) (w 0x89410e8173031a 0x4120adc1b9037a 0xfc41fa849f0036 0x131c3e184fd07a2)) (q (w 0x56c25d86e50d66 0x147c290872709ca 0xcc2868075047e 0x6340cd80590836) (w 0x6f4112821d02e6 0xf2c07c401b8372 0xce4121847f047e 0xe4c2d982610916)))) (q (q (q (w 0x7e40c181e10422 0x1944e8818d00b2 0x203c39940338132 0x14a4060876d0486) (w 0x27fc0b3801b04b6 0xc403589cb0066 0x66c3c9821b044a 0x8ec03289d1031a)) (q (w 0x7e40c18a03140a 0x25e200dc0e30132 0x312019c0d70166 0x7e403280330036) (w 0x1640ec809903c2 0x1f405587be8037 0x1e446f80df13fe 0xec402c81e10036))) (q (q (w 0xf4a019c9cd13a2 0xa1415785c9087e 0xf1c40c83c5117a 0x237c01989cd008a) (w 0x1640f0801b00f2 0x16dc40d85708067 0x10ec46489b30ed2 0xcc0f0801b03b2)) (q (w 0x84c33e403380b2 0xac386810c808b 0x29c1558047000a 0x23a41e283c90b4e) (w 0xcc1288373073e 0x93c0ee401b8036 0xb2c25f80fe8057 0x9840fb8307100a))))) (q (q (q (q (w 0x6c0bb802b03b2 0x25a44e440338926 0x6c019879d00b2 0x1640ec897680cb) (w 0x1ae00d80330f3a 0x6c31084bd0c5d 0x1cac1c140758066 0x245c4e7811f04b6)) (q (w 0x3341f1814f071e 0x15642c684d50426 0x20cc1fc83f10b16 0x1e7402c843b11c6) (w 0x1eb403583cb031a 0x6c019807500ca 0x1f44a4842a80eb 0x122c18287470e16))) (q (q (w 0x163428980750fc6 0x20cc43183f907e2 0x53c47182130362 0x6343ce80590876) (w 0xf2c00d80330f5a 0x19403585c707c6 0x245c1d2879c8037 0xcc0c189c88067)) (q (w 0x47c2ee4033874a 0x16fc4b285f90062 0xac08e8491129a 0xe3c0bb88b1073e) (w 0x98412184b50e7a 0x129424a89d08057 0x16b44a8803101be 0x14a429383cb0eaa)))) (q (q (q (w 0xb5c12d806f084e 0xe4c11d81f3036e 0x280c4e381a90946 0xcc1308079139a) (w 0xeac1d884b50e7a 0xce015801b0046 0x2364104840d0f5d 0x16625a801b0046)) (q (w 0x1cf402c80331409 0xce0158261096a 0xcc4e482090f39 0x6c01182610056) (w 0xce23b80308057 0x1de444589250f39 0x16600d80230056 0xac3bc89251115))) (q (q (w 0xdda032c01b0046 0x134c41189cb0126 0x7cc0db825b0a56 0x206411d81a90946) (w 0x280c50280c504c2 0x222c02c867d00ca 0x6c011802b0ef2 0x19603d898e80b3)) (q (w 0xac3bc89b900b1 0xdaa015c01b0046 0xac408f87ed0ebe 0x12442d889650062) (w 0x25342df81dd023a 0x8141a089cd11c6 0x6c011802b041a 0x19d41d285928057))))))) (q (q (q (q (q (q (w 0x150c23889650902 0x181c2498887079a 0x273424880310056 0x8c106820503ba) (w 0x3243a540598036 0x47c4b283a500d7 0x16bc26a87ed0226 0x1244018822500b2)) (q (w 0x7744a689cd0682 0x6c011820d040a 0xc7408f87b680b3 0xbc4b288f7036e) (w 0x181c4a680c90926 0x1244018888b0056 0xc4112801b0046 0x16445880590922))) (q (q (w 0x1d602c8260805f 0x6c011825f1399 0xac0d6807480f3 0x8c02c802f00f2) (w 0x24944e4402b8036 0x16400d80230f3a 0xae4211402f8056 0x16418640758386)) (q (w 0xae017802b02ee 0x6c017c9c10045 0x281202cc02b0b7e 0x16fc1028059124a) (w 0x6e00d80230056 0xae0ab886700ed 0x26d202cc1330a01 0xbf450940798036)))) (q (q (q (w 0x29e10585f28133 0xe7a055c01b118d 0x6c39a40b38416 0x31600d87308183) (w 0x1472066c01b0a59 0x35e0b8817302de 0xb9206fc79b05d5 0x6c1ea822503be)) (q (w 0x3fe03e89d681f3 0x55c08980d901f1 0xc2086c06f02aa 0x11ec018411d88fe) (w 0x56e00d83be829f 0xc20b9c01b0775 0x6c229419b8916 0x6c600d83b88353))) (q (q (w 0xc20e1c467092d 0x6c22a41d788f2 0x77e00d87b283bb 0x1c8a0f0c4670b8d) (w 0x6c42241f98036 0x86e27680308403 0xc2116c01b0ee1 0x6c42d423b90de)) (q (w 0x92e2e98030848b 0x101a12ec01b09ad 0x6c25c425f8036 0xb3e00d84e08553) (w 0x211a16bc01b0b95 0x6c2e142e58036 0xc1e2c4803085eb 0x15aa186c01b1099))))) (q (q (q (q (w 0x6c0d0431588ce 0xc7e00d87248343 0x21d2193c01b0e51 0x6c39043318036) (w 0xd1e00d85248683 0x24621b6c01b1095 0x6c3fc437b88ce 0xe4e00d89268703)) (q (w 0x176a1d1c01b1055 0x6c25043ab8036 0xede00d8786875b 0x17121dcc01b10ed) (w 0x6c40f43bb8036 0xf0600d891e877f 0x1f021e9c01b0e5d 0x6c4a243d78036))) (q (q (w 0xfa600d850e87b3 0xcaa1f8c01b0a99 0x119c161432b8036 0xff645780308587) (w 0xf52018c8270061 0x6c49543d58036 0x1036233889a880f 0x23ca207c01b0f99)) (q (w 0x6c3fd44158036 0x108600d871c883f 0xf0a211c01b0ba1 0x119c15743c388ce) (w 0x10b600d8472855f 0xe3221cc01b1411 0x6c114438d88ce 0x111e00d8a0c8453)))) (q (q (q (w 0x2882224c01b0cc1 0x6c2b0444b8036 0xf6e00d83da889b 0x23c214bc01b052d) (w 0x119c19144518036 0x9ce00d82728647 0x1e0205ac01b0169 0x6c02544538036)) (q (w 0x1a600d80688097 0x3d207bc01b01ed 0x1d74167401b8036 0x1b6a22ac24101eb) (w 0x7240d3445b9356 0x10da001c003012a 0x1a6a04ac2e5079a 0x12a20d3c69d064e))) (q (q (w 0x72632286470f52 0x10de34e89570d35 0x117634f890d0d29 0x119634a889d03f1) (w 0x119e314815f0c8d 0xcaa236c08702a1 0x1df41674473823e 0x81c49c44778c9e)) (q (w 0x15d40d84195832a 0x11c01488988363 0x9441e485a70556 0xaa2014c82906e6) (w 0x81e0a6804789ee 0xeda23cc72705c9 0xeac31b447b80fa 0x186c34986951326)))))) (q (q (q (q (q (w 0x1a8c4c984648757 0x114c22d862e88cb 0x27ec35f445b8682 0x18bc08f86cc88ff) (w 0x42412680108907 0x57c31241098026 0x2ba245c6d10c86 0x85c18282850082)) (q (w 0x34c21d87ae815f 0xc6618c83fd0d06 0x140bd80c70c36 0x18bc10b800b0026) (w 0x354084448d82ee 0xd0c1d3861f091a 0x4c1c7806d015e 0xb6c230448d8016))) (q (q (w 0xeaa16dc2170882 0x1b6c084817b0632 0xcec1a183a70d7e 0x1234057815f01aa) (w 0x4c002838f1416 0xb6c036848b042e 0xc660bb800b12c6 0x23443418417113d)) (q (w 0xeac1af879707fa 0x42431e80d902f6 0x35419d8343074e 0x184c4b380af04f6) (w 0x1b418c82a70c7e 0x5dc10b848b05b6 0x14009800b12c6 0xe40884005871e)))) (q (q (q (w 0x93400640d593de 0x42401f81108213 0xcf41a280d50a5e 0x2bc0208052807f) (w 0x259c01f8305050a 0x122c002863b0c7e 0xfe4b182db042e 0x14ea020c10904c1)) (q (w 0x2a2029c76502be 0xe4057810b005a 0x10403680530012 0x85c16d803f1416) (w 0x1600289630916 0x563b281650029 0x108201cc35f12f9 0x894349403f81f2))) (q (q (w 0xd1a020c20108ee 0x54c029c2250226 0x180c0b3862080db 0x2532057c7e90bce) (w 0x177a06ac8f502d6 0x11c207cc61b02d6 0x225a052c3cf014a 0x1f840d4410b934e)) (q (w 0x5ee17d831e8223 0x25942df87a708e5 0x38c475427b929a 0xb3a16dc695054f) (w 0x89406543198b5a 0xcee04b8a0e8197 0x37e41f82fd01bd 0xcf609881330ca9))))) (q (q (q (q (w 0x1a621a1c0e300f1 0xb5c3ca84af023e 0x1de41c7827d142a 0x3ec37180c90d86) (w 0x3241f3828107c6 0x1eec3eb857a8193 0x25b424580d51126 0x3241d786d10306)) (q (w 0x3ee14082830ef2 0x15d417883e512dd 0x324368825d0682 0x32607d8779071e) (w 0x302065c2430195 0x5942f240fb8f42 0x5600a852e8307 0x9f631b81630bf9))) (q (q (w 0x1d0a02ec05d00c5 0x8c43984210282 0x1aaa031c2a90a26 0x3fe1d182a901fe) (w 0x1da2140c0c90509 0x3241d442838192 0xd160648810850b 0x421d3c0c9106d)) (q (w 0x32400640118192 0x1e0648006801b 0x15c21d4c0c909f5 0x3243cf43ab8192) (w 0xf8e064888a875f 0xdea1f2c0c911c1 0x324476437b8192 0xff6064880287cf)))) (q (q (q (w 0xdfa182c0c90609 0x3244f1437f8192 0x110606485b2882f 0xc2245c0c90b6d) (w 0x32446f40318192 0xf0e06483c2891b 0x10f2157c0c9055d 0x324050443d8192)) (q (w 0x2b606480ac8143 0x24da181c0c90605 0x3241d044918192 0xcfe064833e8743) (w 0x9ea084c0c90211 0x89416c40c98192 0x8c0df83810746 0x1a5436a81f7041a))) (q (q (w 0xb66112838084f7 0xe06011887101a6 0x197a1bac0e306e9 0x1b6c1ba86030cfa) (w 0x44c226449583aa 0xe0416c8494892f 0xb3c3ae80230daa 0x12560d683e28703)) (q (w 0x6b432f449b84c2 0x9ec34a8381035b 0x197a13dc27b04c2 0x6b41c0c261040a) (w 0x2e43198324835b 0xa3403c80fb065a 0x77c1868049010e 0xb8c07783528173)))))))) (q (q (q (q (q (q (q (w 0xbdc1f88383021e 0x3042ac8785076a 0x99c13487e485c7 0xc6634780d30632) (w 0xbc41fc89df0bc1 0xbbc17483ef00f6 0x13a42af87550e4e 0x9a4132826301da)) (q (w 0x3ea192c3190d5a 0xdb21a9c26704c6 0x98c132815700de 0xc9431c835301b2) (w 0x63423c83f4864b 0x9a413183250cf2 0x1a9a134c3190d5a 0x1c24174835710c2))) (q (q (w 0xb943be8755069e 0x99c1328263059e 0xd2131c2690d66 0x49c0a642658996) (w 0xc1423041278102 0x9a61b481f884cf 0x98c055804d1225 0x5d4473866285cb)) (q (w 0x244c09f430582de 0x7e426982f7024e 0xbde13180c1063e 0xecc09f829900d1) (w 0x98c30b431984c6 0x8f43c1814a864b 0x8f624987008297 0x9921a7c0530d3d)))) (q (q (q (w 0x1df44b58081010e 0x2c4076884f09e2 0x192408983790cd6 0x81c131834f0262) (w 0x81e09886490226 0x57436b83a10bdd 0x18ac324899702be 0x4c4009820704cb)) (q (w 0xc32103c34f01a6 0x1924076826510fe 0x34c37942658026 0x224c306836300f2) (w 0x81c0a980d90e02 0xc7a1a7c1d504ca 0xee2173c42305ce 0x217c0f7435381da))) (q (q (w 0x81c3c7826483df 0x984102894e86c7 0x54c06c82010486 0xd3c34f8225040e) (w 0x8f44ec43b584ca 0x54c06c8241045a 0xb3c3ae8265040e 0x1a7c11283630c1a)) (q (w 0x81e1da8023069e 0x6c612e82e30361 0x70211ec18d06e9 0x98c00041c184c6) (w 0x99613184c88003 0x1002171c2630995 0x98c298434f84c6 0xed613184f486c7))))) (q (q (q (q (w 0x13121f7c2630981 0x98c00e43f184c6 0xfd61318554803b 0xa2a0e2c2630389) (w 0x98c3e1428b84c6 0x1186131890a8803 0x1a1a168c26305a1 0x98c097447984c6)) (q (w 0x2de13180b6825f 0xe5a24ec2630a79 0x98c14b439784c6 0x9ce1318272852f) (w 0x612025c2630095 0x98c09f418584c6 0x2e613180b8827f 0xcfa08bc143022d))) (q (q (w 0x26c3bd42638136 0xdee04d837a867f 0x7121dac3ef0769 0x1f3c01141c583a6) (w 0x1276436849c893f 0x1286074834b003a 0x10cc20483630b29 0x6960ee81a9034a)) (q (w 0x804060846b08dd 0x102612480e30892 0x27ca173c2e703bd 0x13412c4047808e) (w 0x5b4304425984ae 0x6d4129416d8bd6 0x6d6106826108c6 0x6aa219c24d11e9)))) (q (q (q (w 0x16c20d5c3f70926 0x56431d446b91c6 0xf520acc0d901da 0x3d412081590226) (w 0x5e411281b7030e 0x7cc22b842682b3 0x9d40d583f70f9e 0x5f40ac826d04d6)) (q (w 0x56632a80d302f2 0x6ae0be826d0e9d 0x894116867d0bfd 0x9d420c84930d7a) (w 0x73a1eac4930caa 0x7a41fb83d50356 0x9ac0be815903d6 0x1e340e6415982f2))) (q (q (w 0x5e4136817d02b2 0x12c04a415981a6 0x6ae4ad853882fb 0x7ca0e6c1130775) (w 0x7a610588791142 0x1f2a09ac1350f95 0x5e432a81b7039a 0x736146836c82f3)) (q (w 0x95a0f5c0ef0e59 0x47c1dd426b844a 0x5e432d86550a76 0x6dc1354179836e) (w 0x18344b5806684d7 0xf56009817886db 0x89412480dd0295 0xbac16483408297)))))) (q (q (q (q (q (w 0xfde060875905e6 0x8414c83ef027d 0x48c1be82e905d6 0x255431b413f824e) (w 0x1b606c806c85d3 0x131a1bec8790045 0x6f423883ef07c2 0x5c60b882250372)) (q (w 0x240bc820b1241 0x10821f0c00f0026 0x21c422a441991f6 0xfc4ae8420884f) (w 0x19240af862a807f 0x3400a44558dae 0x267c1544007800e 0x19ea00ac6d50d2a))) (q (q (w 0x251c177445782f2 0x10fc10d446f907e 0x129e1c7882e8437 0x181a258c82f0df1) (w 0x12c2084c10910aa 0x182c4fc86c7072a 0x119c0b585ed02d2 0x55c02a81070c52)) (q (w 0x17b4233808d02aa 0x18a40b4860b02d6 0x54c08981b080ab 0x1f5c02a857301e2) (w 0x1b1c1ca86e10cce 0x17b40b4860b13f2 0x156314846702d6 0xd7c37e89730c0d)))) (q (q (q (w 0x18a40b585ed00aa 0x1b1c1ca834100ab 0x1c5c0778272811b 0x55c46e806f0046) (w 0x4242b980b101e2 0x1564499891b065a 0x199c046829d0182 0x1a7408f87d70dc2)) (q (w 0x7e431489f90d8e 0x27e43638629072a 0x114303408d80aa 0x17b402a817a8163) (w 0xfb412040f1811a 0x120411286f108e2 0xfe425681d50926 0x9441cf81f703ba))) (q (q (w 0x15422983490dfa 0x1be417f80f106ae 0x169404685ed0162 0x148c16b85ab04ba) (w 0x124c4f341078552 0x5ee1b3834e8213 0x1be437886e10dfa 0xfe420841b1866a)) (q (w 0x7dc11281dd085a 0x6c4128839f03aa 0x2c437c82ff077a 0x15d42d283570212) (w 0x154083825d01e2 0x23634e808d0bda 0x600085410575 0x191c07680550619))))) (q (q (q (q (w 0x45431440f1811a 0x1a74046864701e2 0x3c60598022811b 0xe32083c08d1181) (w 0x83406980bf00ba 0x243403c86f90de2 0x38c005810700aa 0x1bc202ec08d0c16)) (q (w 0x38c24980bf80f2 0x426083808d0c16 0x6c618f883907ad 0x4c434e814b0c8d) (w 0x1a7214ec3890226 0x4642b1852311d6 0x23430580e30492 0x52c04b86468233))) (q (q (w 0x65c089869d0fd6 0xc4c1c4829d0ae6 0x34c02e80550232 0x23430581090dfa) (w 0x113c28c857480bb 0x34c02e838f02e6 0x1bf4124810700aa 0x23430580e30212)) (q (w 0x182c08380e3017e 0xe54314405d811a 0x174363805503f2 0x17404688c280bb) (w 0x6f412d405d8762 0x1d84171869d0236 0x7e416b829f08f2 0x1b8433387f307ae)))) (q (q (q (w 0x92402e802300aa 0x18a408486fd06d2 0x23430580db01c2 0x1214118820080bb) (w 0x41204bc3630b6a 0xa7c151815b09c6 0xda412483d7012e 0x182c08486fd00ba)) (q (w 0xe6c3708055011a 0xda42248629073a 0x23430581090dfa 0x42437e836903f2) (w 0x25e02a808d0c16 0x182c08482690df9 0x1fb205fc055011a 0x13943b081030276))) (q (q (w 0x1a7447585210a36 0x18a402e8097017e 0x42437e824906d2 0x15602a808d0c16) (w 0x7e00f8021064d 0x86026804f080d 0x7202ec2250481 0x90200ec0e70696)) (q (w 0x2360c6893b035e 0x1b4a04bc0b90ded 0x263205fc07905ce 0x36e16780e30efa) (w 0x3860c882650a09 0x1082073c7130d7d 0x140c1f88081024a 0x23ac12082470322))))))) (q (q (q (q (q (q (w 0x41e1548523044a 0xcda02ec0ed00b9 0x210c17c835906ba 0x1a5c22e8547051a) (w 0x10ba084c69f0d36 0x466009826d02f2 0x210a08dc90d0de5 0x1b2200ec01d093a)) (q (w 0x4ee16b85ab086a 0x1a0a5c9a508b9 0xc5c07d40078022 0x5ce08b89f282b7) (w 0xbe43ff828d0035 0x6e36687010dee 0x25a0c8c20f04cd 0x3b405f835f0ce6))) (q (q (w 0xf441718580812f 0x65e1d686ec817f 0x17f20d7c18d13c9 0x83e34885df091a) (w 0x1a5434f82f90815 0x105428b42318d46 0xf741ef8850848f 0x95612a824084b7)) (q (w 0x98c1e184430ce9 0xd940bd4269874a 0x8c4486817b8b4a 0x1a7c17c869704ba) (w 0xbe409f88428463 0x1f8c0a78976827f 0xa7e0a1895c853b 0x1b4c304848d0bd5)))) (q (q (q (w 0xaee4ae80228547 0xd14385829d070d 0x218c2438267050a 0x1bca142c43b060e) (w 0xa761af82d313da 0xbbc163804f0001 0x5ec2054001894a 0xd20bdc25d121a)) (q (w 0xd5404080bb05c6 0x1e14269815108da 0x152c3be847c806b 0x4841fa80010aae) (w 0x61468145028e 0x21a42c3814f0579 0x2d409383ee8103 0xad426983190522))) (q (q (w 0x30418f80690682 0x194c34d886b0d3a 0x7448640698d2e 0x1a7c435828d0172) (w 0x9742ba86970d36 0x200418280c10eb2 0xaf43ed401d859e 0x85425b40b58876)) (q (w 0x11d424083130fea 0x3b43c440bb88e2 0x382093c0c109a6 0xff2070c19f02de) (w 0x8a0a2c3c5137e 0x82c1f1414f835a 0x41c0534151934e 0x9040c3816f03e6))))) (q (q (q (q (w 0x1ec04381210046 0xc341dc875d00de 0xfac11282cf03be 0x9240a885fc810f) (w 0x82c0f98187047e 0x1bc03d80230bbe 0xb3c0ef83b90eba 0x34c07680870d46)) (q (w 0x4840708240810f 0x21a053c22511d6 0x82c00340878926 0x5c2003c261040a) (w 0x16b40f18741079e 0x3861548513059e 0x11c2083c1db04ad 0x1d0407083cf0466))) (q (q (w 0x6241fa8581020e 0x135406b805d0316 0x4843ae85ad0a26 0xb3c1548201028e) (w 0xfac0a18225007e 0x201a070c08701da 0xa24147887d0592 0x3043c28245105e)) (q (w 0x220430c8107809e 0x1a5401f80c10eb2 0x1a5c329869f12ba 0x5c6076814301c2) (w 0x8941008243000d 0x177a0cfc0ed0286 0x1a540b2827d02a2 0x8c0438143033e)))) (q (q (q (w 0x10242fe415182e2 0x5141d0835702e3 0x57430d41db8d22 0x76c10ac5df02bb) (w 0x8ce04380e102a2 0x48c1ad80df041d 0x8cc349847701a2 0xfc06087590f0a)) (q (w 0x194c34b815101da 0x1a8c0a1895d0d3e 0xdbc1fe403f81c2 0xfa068c1450606) (w 0x27ac1e4403f8926 0x29c012842306ae 0x1d740a3812500ba 0x30416783c10eb2))) (q (q (w 0x2064188402581da 0xfac01240a7878e 0x9601f8151010e 0x1a440ed80d10d45) (w 0xe3c08b832a81bf 0x1043498357078a 0x177c43c824301be 0xfc011802502ba)) (q (w 0x9604380ed02a2 0x6e413285810149 0x96412b812107ea 0x16b411283c10616) (w 0x5bc15484d5059e 0x1c011803f8316 0x8043ae824300ba 0x8940768143059e)))))) (q (q (q (q (q (w 0x1a52020c3eb010e 0x21c0a1804105d2 0x3b401f82008083 0xb3c3ae805d044a) (w 0x8c10681ee807f 0x135402e8187007e 0x89416782a90eba 0x17f2052c02507d6)) (q (w 0x37e34880a10636 0x3b423b83570915 0x10406f86930d22 0x9604380a5004a) (w 0x6740fd818b0309 0x4940f187c70c46 0x13542898147022a 0x39a020c1bf0552))) (q (q (w 0x1152043c1290306 0x902020c1430082 0x1354167875d0106 0x9406940838552) (w 0x15602a86d4804b 0xfe01f818d00b9 0x2960fe81fb0801 0x288c0c6824110fe)) (q (w 0x49404286270c46 0x3b4427848f107a 0x134c01180550286 0x144c167875d0182) (w 0x27ca06fc0250552 0x134c06f80ed0082 0x10601180550182 0x37e01281430f61)))) (q (q (q (w 0x11d418989230711 0x9742ba8225079a 0x2e2070c2cf0b5a 0x185407080ed0252) (w 0x37c43f8113022a 0x23da06fc1170286 0x37c42740e1934e 0x6b402a80c109a6)) (q (w 0x93c2fc40df8082 0x48e0a1800704a2 0x1c12180390c5e 0x11540b1815f0286) (w 0x6b40af86270286 0x106012804101be 0x25e01281d5012d 0x1bc0c383e503e5))) (q (q (w 0x304269848f00ba 0x4a404b82cf0eba 0x25e08a862080bb 0x6dc1dd405d80ba) (w 0x17602e822881bf 0x174092c3530045 0x2fe0ba80be80bb 0x3d601180f5007d)) (q (w 0x41c4404151833e 0x198c37986f706be 0x1d644d841078dba 0x268c03c415d8182) (w 0x1d64076810702ba 0x5760ea81470182 0x20a0afc15f0c4d 0x9fc105828d006a))))) (q (q (q (q (w 0x30407681430ce6 0x3043c2815f05a6 0xde40ae817581da 0x9402e815103aa) (w 0x63412a83e882bb 0x1d640ea81068307 0x60c0a380250182 0x8c0a880ed028e)) (q (w 0x1740ae82cf0eba 0x11e0768046820f 0x41e0ae8023020e 0x23ac01182430701) (w 0xb3c3ae80ed007e 0x4146818e82a3 0x632e83790836 0xd42f3820b0105))) (q (q (w 0x1974076828d00ca 0x1b6c00080c10eb2 0x2004369837903aa 0x51c0c14001859e) (w 0x8c20c803581da 0xb3c3ae81510002 0x50c08386d30dae 0x17407680250082)) (q (w 0x20c10580868003 0x89401f80230782 0xb3c3ae800101da 0x408b403f80ba) (w 0x1bb423680f6810f 0xb4c06084d30ce6 0x3043c2817502be 0x37c0f840f781da)))) (q (q (q (w 0x3de0ea80f681bf 0x3dc083c0470045 0x174012803f010e 0x179c04e81dc810f) (w 0x7540fb820b0e1e 0x1bc12e85a501be 0x6e42b78400813b 0x88c11f83a3017e)) (q (w 0x21c4042807f014a 0x200404e8023084e 0xb3c01f84210eba 0x1b3c36986d701ce) (w 0x10420d8001010e 0x602e80ed004a 0xfe2f580ed11dd 0x8fa020c7b90129))) (q (q (w 0x1bc31a8187046a 0x21e16781df0eba 0x1d740ef88d70481 0x8d40d8409d859e) (w 0x39e45d8078814b 0x3d4076820d0105 0x1a041c001044a 0x3d60a1820d092a)) (q (w 0x3de0a180350f61 0xf8c3a4824d01cd 0x50c10680070246 0x18412f40e781da) (w 0x11841fa858f0aae 0x484094828f0512 0x1bdc1af824506a2 0x1e143ae803503aa))))))))) (q (q (q (q (q (q (q (q (w 0x30416780d70b76 0x8c076844504ba 0x20c012816301ce 0x11c02e81470002) (w 0x940b180e70046 0x25c01ac05d0002 0x41c4cd80e6808f 0x9402e8035008e)) (q (w 0xcc05a40018002 0xc1c1068191015a 0xa6423c40358876 0x1174421812f05da) (w 0x1a5434b806910d6 0x3043ac825d0aea 0x3ac17181490d3e 0x1a7409e802101ca))) (q (q (w 0x89c0e240478ca6 0xac423a8407083a 0xe3c1c4838b0626 0x1a5403488430d26) (w 0xb3c2d6825d0aea 0x4f434f82d70fe2 0x1a6c34e81df003e 0x8402380250002)) (q (w 0x4012869d027a 0x72023c11303b2 0x194c34b890d027e 0x1d64269825d0aea) (w 0x1a54023869f0182 0x134c4278001004a 0x87c0e0401d8182 0x77c1208085044e)))) (q (q (q (w 0x5f407682cf0eba 0x1a5c21b81a707fe 0xb3c400869d0ca6 0x11e012869b031a) (w 0x1fc02ec22f016d 0x77c120823f010a 0x11c030c0ed061a 0x1a6c00e8023031a)) (q (w 0x1a7c01282cf0eba 0x434a89550002 0x1a6c0c68060803b 0x9400082cf0eba) (w 0x1cc02e823e808f 0x21c0f985df030e 0x77c04e806f0092 0x8c10680ed061a))) (q (q (w 0x4167875d008e 0xecc4534047803a 0x50c4ae82f7052e 0x1a7434a86530d2e) (w 0x11c34d80c10eb2 0x1142024c001004a 0xb8c28a820308f2 0x6ec17281a3025e)) (q (w 0x2ac1f483b70042 0x69c14d804912ba 0x1a5c0a1818d086e 0x1a7434a869b0ca6) (w 0x7422282cf1002 0x3ac0128047027a 0xb8a010c00101ca 0x25420e847900a2))))) (q (q (q (q (w 0x117c17884310682 0x235414d83f908c6 0x186c02d8187034e 0x3940108023041a) (w 0x1a6c329869701d6 0xb3c400869d0d2a 0x4f400e82d70fe2 0x860008025008e)) (q (w 0x61c0db804111a9 0x8c10681f303e2 0x840ef806f053e 0x200434e869b008e) (w 0x740128001059e 0x85c0c6854e8043 0x3d407685df0046 0x1d7400e802102ca))) (q (q (w 0x1a54012869b059e 0x9940e3401d8002 0xfa41db804d03a2 0x8607280eb0292) (w 0x50c010895d0299 0x7420d869b0ca6 0x401280c109a6 0x13c171828a8043)) (q (w 0x22041fb813f066a 0x1a5c0a4845d1086 0x106c34a869b0ca6 0x9742ba869f003a) (w 0x94060875909a6 0x10600080e501d6 0x177c05982310d45 0x1a5434d8041019a)))) (q (q (q (w 0x17f4012801d0836 0x84011800101ba 0x117409f81088043 0x194c34b8021061a) (w 0x1a7c00e841b0d2a 0x1d64269825d0aea 0x7601280010182 0x26c44d2895d01e1)) (q (w 0x9f407685df00f2 0x3043ac801d02ca 0x9434d81430d3e 0xe1200ec0010d2a) (w 0xb3c3ae801d041a 0xaec07681df00de 0x40a180ed03be 0x434a814305d2))) (q (q (w 0x82c04883e28003 0x1bc01185df03d2 0x3b40ef83b911de 0x7601280c109a6) (w 0x9040c3885f03e9 0x1354167875d044a 0x8c0ef806f0552 0x185405c40218772)) (q (w 0x41d0803f0083 0x9406084d306f2 0xfc02085cc807f 0x30418684d3022a) (w 0x50c09a8379004a 0x3b4010403f8042 0x196405c4021803a 0x9418683d90e32)))))) (q (q (q (q (q (w 0x74076803f0042 0x86212811c803b 0x9c4004800f0231 0xd5c0a285de807f) (w 0x1a6c34f807900ca 0x3043ac80ed0002 0x1dbc3494041804a 0xdd435140478d36)) (q (w 0x168a024c18d0bfa 0xf8c03c84a3036e 0x51443c820b06ae 0x3b400081430742) (w 0x2844219404d804a 0xaac0b085a7134e 0xf241e288130622 0xe9c0b0404f8286))) (q (q (w 0xd5c1a8831310d2 0x40a1804d009e 0x74060878501da 0x1e43d889f2809b) (w 0x40a1814506ae 0x9406084d301da 0x21cc07b8420809f 0x1040768143009e)) (q (w 0x13e01282a90a46 0x74027804d0045 0x2840f38160809b 0x740008143009a) (w 0x1bc08b8420809b 0x82c1f1809103d2 0x96012804d01da 0x108403783e501bd)))) (q (q (q (w 0x3b40128215022e 0x5ca00ec04d003a 0x304269804d01da 0x9400e8022804b) (w 0x2642ef401d807e 0x32c01840258d36 0x135429188790416 0x13433480a6809b)) (q (w 0xf1c1ab887d0626 0x3043c282a9078a 0x740008041074a 0x8c02781250083) (w 0x10600082630082 0x1a7c2fe805f0d45 0x104093404d8d36 0x7b402b80a8809f))) (q (q (w 0x21e410582530366 0x124424681730046 0x108403780c109a6 0x4020811701da) (w 0x15e4d3890080a3 0x1084028816100c6 0x50c08b804f01da 0x85200ec041003a)) (q (w 0x21cc011820d01be 0x3b4210806f03ce 0x740008143009e 0x1872000c041022e) (w 0x20742f1401d822a 0x5e44f9807b0046 0x1bc00780090026 0x134c00e80ed0842))))) (q (q (q (q (w 0x600086910182 0xc2a00ec38f0681 0x12c3ea4041844a 0x7241e6818d0097) (w 0x1fc416788010c8a 0x6fc318864105ae 0x8940368240809f 0x1bc24b815480a3)) (q (w 0x17615485130f8e 0xf8a02fc8930a89 0x25dc10682610412 0x74c15082d080c3) (w 0x7dc12b80c50352 0x5ec32688cf04c2 0xcd415484d50c82 0x25fc2d2890d0682))) (q (q (w 0x1914324822504ba 0x106c00086370c7e 0x1d4c3ac810880c7 0x96c4c040658182) (w 0xd6417c8843051a 0x2244306406986ba 0x14d2036c2070a72 0x1a430488931122)) (q (w 0x1ce1bc836100da 0x2014049897306fd 0x15dc0e18073063e 0x1d4c3ac81e10836) (w 0x1ce12e85a50182 0x94429a803d11ed 0x8dc1ed85cf1126 0x243417c8843071e)))) (q (q (q (w 0x1cc01189d9031a 0x1d4c291806500a2 0xde420d80c10552 0x223c3b3406580c6) (w 0x90c10080d902a6 0x14443880230702 0x1a5411282a90a46 0x72032c06300ca)) (q (w 0x763dd8237100a 0x982039c1e100c1 0x19203dc20d082e 0x24c244406580e6) (w 0x70c4e080c880ff 0x1a4c3de80508107 0x19ea042c2a90a46 0x78404180878396))) (q (q (w 0x18c0f087d900c6 0x6344c8406380ca 0x18c0f0843c8123 0x25fc229406380ca) (w 0x404ac64d00cb 0x31c4d7841e812f 0x5541c480d9005a 0x52c1e0811302a6)) (q (w 0x3043a98247071e 0x223c19e401d803a 0xac4088409d82a6 0x1bc04782eb0f92) (w 0x23e0a98157067a 0x18c249801d012d 0x10c40c0842a803b 0x203c40281a9007a))))))) (q (q (q (q (q (q (w 0x269c341824d0396 0x8b430188930cbe 0x1b6c36b80010c7e 0x9742d282250926) (w 0x18c00e803d8d2a 0x25a44718060803b 0x22ec1af805e80c3 0x4cc15f838c80bf)) (q (w 0x18400e400b8016 0x4ac192401d80c6 0xe444948671025a 0xb5c4e182cd0766) (w 0x5bc22d80c10f0a 0x16b412380510646 0xaa416787530a46 0x404a814b0182))) (q (q (w 0x1f6404340978926 0x254432f83cb134e 0x8b416786030b5a 0x25c31f86bf0db6) (w 0x4249814b044a 0x19ea00ec01d00c6 0x18400e40878fb2 0x104011401d80c6)) (q (w 0xd7400f831680c7 0x1d423484751362 0x89448688430f52 0x18c431b86450c92) (w 0x3043a987590c82 0xb5c3f882cf0b5a 0x1f9c02982c280eb 0x7c0ad405380b2)))) (q (q (q (w 0xd74250886d0572 0xa342a389b11086 0x1a6c34f845d10d6 0x3043a987590d2e) (w 0x7e1678801060a 0x7dc03784a50349 0x90c089826102aa 0xd7425088eb0782)) (q (w 0xbe412d8843066a 0x3043a98759121a 0x9742d282a90a46 0x250c02c806c812f) (w 0x8c04b896b0276 0x1d4182801f0082 0x15400081c30932 0xaa426a80c10f0a))) (q (q (w 0x7e00e82cf1002 0x21c40df804b0951 0x6b436987ab0046 0x15436786950cba) (w 0xb5c3f882cf1002 0x268a00fc01d003e 0x201418f8453012e 0x8c0c3816f00fe)) (q (w 0x1354291804100a2 0x25402a814b0552 0x7c249801d0002 0x1a540d68062803f) (w 0x15415484d5003e 0x83424d401f803a 0x13c031c0230097 0x13e02a80010c6e))))) (q (q (q (q (w 0x1d610688a304c1 0x8c06c809d0d25 0x26941df82d30342 0x1e1402a869b0d46) (w 0x256027827b0182 0x14401181870aa5 0x15402780950082 0x13e15484d50a46)) (q (w 0x13a04ac3e700e9 0x28642df404f82ee 0x124c351845305e2 0x18a027c04f04f6) (w 0xaa426a804f0082 0x7600f801d00aa 0x193200fc00100c9 0x18fc00fc01f03aa))) (q (q (w 0x292027c001003a 0x88417d85d9042e 0x238a032c64d0c7e 0xd7c03240978426) (w 0x18fc02781d50c9a 0x2012027c01d0002 0x1e14229829d13b6 0xed2032c0c10ea6)) (q (w 0x3a4077832f0896 0x65c3ff886b05e6 0x91c14e83050236 0x16ec3c2835f08a6) (w 0x214c167880104ba 0x19401180c10ea6 0x1a2027c04f00cb 0x16943ac841b0726)))) (q (q (q (w 0x3043a982f904ba 0x254c37b87010c5e 0x269c32f404f809e 0x19c011860300d3) (w 0x1c3c369828d07e6 0x200402786d70db6 0x13e06082cf0f0a 0x1a416586830cbd)) (q (w 0x3bc04680fa80d3 0x24ec22588fd017e 0x148c20d818d051a 0x23616788010552) (w 0x34c00e81d5009d 0x25c4bb404f803a 0x238a01ac035050a 0x10ec01a843d055a))) (q (q (w 0x24ec1e58086806b 0x13a043c0230396 0x7a027c01d006a 0x7dc07f401f8002) (w 0x19f434180230fa2 0x254c37788bb134e 0x7c0ea80d300ca 0x5200fc01d009e)) (q (w 0x8c4cc85e700fa 0x1d9401d82de802b 0x113201dc7e70f76 0x197c108803b08fe) (w 0x1a540d68023002a 0x154000801f0c7e 0x11444b4015809e 0x43268645088e)))))) (q (q (q (q (q (w 0x63402e401f82ee 0x23dc032c0230077 0x25e02280950b7e 0x19b4469827905c1) (w 0x7e418982f1071e 0x25c45d80bd063e 0x15400f80c10f0a 0x7a04ec0d302ee)) (q (w 0x24422640a181a6 0x6d4011846500ba 0x25c45d831f05e2 0x5dc02a809d0142) (w 0x5413d809181a6 0xfc00ac01d009e 0x2446984aa809f 0x9dc009800f04de))) (q (q (w 0x1d4c3548843071e 0x5435a804f0182 0x742178090809f 0x9b43548179009e) (w 0x9c4004800f0026 0x9241534015802a 0x79200ec6cd0c02 0x189c03e81ff031a)) (q (w 0x10a2027c62b0bae 0x10ec11281e110be 0x27614680668123 0xf4c01180570871) (w 0x431d848d0bb2 0x432283fb088e 0x15e00086490c9a 0x1a4434f848d0049)))) (q (q (q (w 0xce40108386804b 0xe9c14089071036 0x1ac09880810456 0x26c1d283c51032) (w 0xc160846a8043 0x20640988e9010e 0x10fc1e3803305a9 0xdc41d382830b0e)) (q (w 0x8416788010102 0x115a019c1c300ae 0x9c4004800f0026 0x3a41f784da8103) (w 0x100c2028017006e 0x7740518273037a 0x8c4ce807d01fe 0x97426e85a501c2))) (q (q (w 0x1bdc4c882fd0182 0x1a6c37986630dba 0x3f424680330bd6 0x70c02b80210102) (w 0x7ac03c4017802a 0xa541e48357032e 0xddc17882c7056e 0x24c2528a01039a)) (q (w 0xa34001807700de 0x1de3d2836c806f 0x38c05f808904e5 0x1844241844b11fa) (w 0x24ec1ee80770d46 0xdc011818d07e6 0x16ec4008305051a 0xb3c3ac87850a46))))) (q (q (q (q (w 0x106c06082a904ba 0xe0c1cb85b4806f 0x64199810f090a 0x41408180bd06ea) (w 0x1e142ac85230806 0xaa410e83d709ca 0x8b412484490182 0x1b144c8899501c6)) (q (w 0x198c36e86090dee 0xdc34d86f30c4e 0x70c02b8021002e 0x240c0284017802a) (w 0xaa426a85230082 0x181c2ae86ee8033 0x9203bc0e1134e 0x4ec03b80230032))) (q (q (w 0x15c13482cf1002 0x264425786f080ef 0x25c450a40878d8a 0xf8405382b5071e) (w 0x9dc34886a50d62 0xbd4314408984ea 0x22dc1e2838f08e6 0x287418e80bd06ae)) (q (w 0x1e1413480770276 0x1de16788010182 0xa0416e81d7096d 0x19d41e28819067e) (w 0x286125809b074a 0x2594051c2fd081d 0x384303894f11ea 0x156c2b640a5934e)))) (q (q (q (w 0x2a6154851300ba 0x275c378899d0651 0x8c01280a9031a 0x961548513014a) (w 0x96012859b0919 0x182a026c8b70099 0x1162054c6fd00ce 0x17d430085d500e2)) (q (w 0x1c42f940ab8c0a 0x19c1aa86ed0d9a 0xa3405480ab01c6 0xd5c1a185f880cf) (w 0x19c4df83090086 0xa5440c838f010e 0x27435740438502 0x13402185ff0d7a))) (q (q (w 0x2840128815060a 0x2004012c0770496 0xb3c3ac87850ab2 0x5402b80170182) (w 0x50443983b6802f 0x19e49481d48087 0xe9405383150435 0xf12038c09b01a2)) (q (w 0xb52014c3730052 0xb5203bc0a7087e 0x1c40f08077096a 0x2040ea8491075e) (w 0x89405d407180e2 0x18dc1d281d50f52 0x28c31e40778002 0x191c24885d900ee)))))))) (q (q (q (q (q (q (w 0x431d86490c8a 0x1de03882cf0b5a 0x17f4300811f1251 0xf141ab80db0bea) (w 0x17f407180468103 0xe3c27c8086808f 0x1442ac82d70102 0xaa426a826b0a46)) (q (w 0xa4023839900de 0x75413487850922 0x1d6403b83af05e2 0x150a014c0710182) (w 0x1abc35286b1044a 0x75413480290d22 0x5c03882cf0b5a 0x256c3514017802a))) (q (q (w 0x256a023c69f0d36 0x9a038c2cf1002 0xedc05f809f01de 0x17bc225893b094a) (w 0x63447e896b140e 0x2642f940278a46 0x1d64154802700e2 0x9e16788010182)) (q (w 0x24ec03c80ef017d 0xfec30640718896 0x82c0114077847a 0x177c3e4847a8103) (w 0x2760c680510133 0x1dac1d4830105c1 0x5a04fc43b0916 0x38c2fe40a1803e)))) (q (q (q (w 0x28e34e8079012e 0x29e37e823d0c15 0x148c051803b0162 0x2a602580230552) (w 0x21c11d838f0755 0x1bc400c87ef0862 0x8c054869b0d8a 0xb5c2ac87f10096)) (q (w 0x122c13183570182 0x5c00a809f0142 0x1d403286b08033 0x1abc04d81790fba) (w 0x4c13b863b0d22 0x641388009001e 0x4e00b80150002 0x634024805d014d))) (q (q (w 0x4a00cc2a90a46 0x17da009c01702ee 0x894326837b045a 0x24a200bc0010c6e) (w 0x18dc00b82d7135a 0x34a00bc00111a2 0x26b4206404984d2 0x12406980c10ab2)) (q (w 0x1a8a025c0010c6e 0x44c1e0806582e2 0xdec1e2806b06ae 0x192043c0d3074a) (w 0x3433d4065916e 0xabc47488e307ce 0x47c11685f48143 0x89400e89290906))))) (q (q (q (q (w 0xaa416b852300ca 0x21c06980a1003b 0x2860c98022810f 0x8a053c2050045) (w 0x76410c40938126 0x2b632880228157 0x8a059c7110045 0x22a401140b59122)) (q (w 0x2e61f18022816f 0x8a05dc9090045 0x269c01140bd86fe 0x3160cc8022817f) (w 0x8a063c10b0045 0xc01140c9832a 0x32e19d80228007 0x8a066c3810045))) (q (q (w 0x1a14011405b80b6 0x35e0ec81ca81a3 0x8a03ac0750045 0x1b4011407f80fe) (w 0x20e041802280db 0x8a029c0530045 0x1c011407b80f6 0x25604a8022800f)) (q (w 0x8a06dc0e10045 0x224011405980b2 0x8e05280228113 0x26004800f07a9) (w 0x200412181af000d 0x191432482cf0072 0x54000863f0c9a 0x232c133868c801f)))) (q (q (q (w 0x1404884b70336 0x135431d86370876 0x431f800f0552 0x233c0034005802a) (w 0x10c12180ce8073 0x19140c686371082 0x148c01c81d50002 0x400280150552)) (q (w 0x18dc04680730073 0xe403d80010c8a 0x7c0074005800a 0x1c4078a22801f) (w 0x22544a185f704a2 0xb3c289877d001e 0x191400286470552 0x5400086370c7e))) (q (q (w 0x3e33e80d4800b 0x20445f80a10171 0x22ea01cc0bb00fe 0x10e059807901e6) (w 0x5540ab813101b2 0xe440284a500de 0x1e606d816c80e7 0x1cc01c807b8da6)) (q (w 0x2ec062813680e7 0x364061804280ff 0x1294037815502ae 0x1cc03f880500f6) (w 0x1400a80c10eb2 0x10e0028003007e 0x224c3eb81ab0a89 0x22ec03840738f76)))))) (q (q (q (q (w 0x11c02888fd00e6 0xaa416785231002 0x9a038c18d000a 0xaa404c852300a2) (w 0x140388027831a 0x14d2038c0430836 0x1ce3dd88930fae 0x1ee30481690c4d)) (q (w 0x1cc2f5816b0c4d 0x5403886d300f6 0x9744d44071800a 0x2684377894f07f6) (w 0xfca048c0690d06 0x20043ac801b00ee 0x3042ba85230efa 0xc3c12e82a9059e))) (q (q (w 0x244013401b9176 0x189a00dc0050036 0x1b141af882f072a 0x6c36986f70de6) (w 0x6e20d804300e2 0xd2001c00300fd 0x106c21d871f0386 0xfc01c401b8036)) (q (w 0x22c162869e804f 0x148c0ea81e100a2 0x63406087590552 0x144046403582ee) (w 0x140c680350d2a 0xd600d82a90a46 0x1b4c01cc07300f5 0x543dd8027006a)))) (q (q (q (w 0x1bc05e4027800a 0xb6a021c02f094a 0x33403486030486 0x1a4021807880d3) (w 0x10e0bb880503aa 0x1a615485230139 0x1a42f5816b009d 0x9c02182b303aa)) (q (w 0xaa42918513000a 0x540bb80c10eb2 0x20c0ea40278036 0x1a6c4c880668087) (w 0xb5c4b9800d006a 0xd600d80270086 0x1e8c34d891b009d 0xacc0ea808500d2))) (q (q (w 0x1e540138043006a 0x5dc15482d70a26 0xcf200dc01b000a 0x5540ab85fd01e6) (w 0x26c4146806f1286 0x9e34d86950d3e 0xd6040809313b9 0x268408083fb01b5)) (q (w 0x3f405f806d0dde 0x97401a80af100a 0x16400d8063039e 0x1f7a021c015000a) (w 0x75202cc7e9016a 0x1df43ac802700a6 0xbc16780c1012a 0xbe00d80050086))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,31),(1,8671005662415223398446),(2,15436873886),(3,1008907482204323873),(4,1597611),(5,1058466319626756211),(6,1376395),(7,792717656721203233),(8,1376403),(9,1884192),(10,1835040),(11,136354945835166),(12,9150638990294118096943),(13,15772467424),(14,136354072821875),(15,16175120542),(16,9150643530182125936754),(17,72544183289052017884004398),(18,59489971371949790118216034392383168671),(19,846851941032611036021969379386),(20,1121528264047468738),(21,119857438982286),(23,126458871373870),(24,70730462473201303583596658),(25,614090803705731160366310957159),(26,93469159858222),(27,41210936229538608461693041898574200935),(28,69521315017897524520034337),(29,716131171536691247),(30,72544220187047067894308960),(31,1925315),(32,1414193512094064687),(34,16174620825),(35,13208985781440457687087),(36,128658364440795),(37,128658364440734),(38,1117024664419500090),(39,11142914410884639350812),(40,1396203303377264678),(42,15705309290),(43,1117024664420098206),(44,48060188427545252037247009),(45,128654672969774),(46,716131168583802918),(47,614085967411837088084580376665),(48,16175161575),(49,16175153198),(50,136349643333690),(53,1013430877135847578),(58,1085493965443293230),(61,1035911484024823841),(67,1117021915708137666),(68,856727051368749684252759810094),(71,4103791773653447813903215981377066429154017327),(73,87420906364974),(75,1085493964705046635),(77,15101288643),(79,9150670557278187036866),(81,72846414743923236228759610),(83,11879653422),(84,74962293200719304148705368),(85,1080961228623446063),(86,1058437182568620078),(87,123155504037921),(88,132506855874666),(90,87421443170350),(91,8633909485346537717806),(95,11342651438),(96,428),(99,86871686627358),(100,1040424433326628910),(101,1040424983082360878),(104,127005002899502),(105,1892466),(107,11476918319),(109,126454105686062),(124,79171347234849),(127,1035907082354024490),(134,716135566630313999),(167,128657893621806),(172,1040425531965784198),(187,2040049),(191,549957784193497929607120731413282958934050),(203,206724829847640),(225,16644882547),(234,2039922),(256,3758506006),(278,8120582169),(300,172627285393419),(302,413),(305,16175079643),(306,1823976541990764550),(308,128657961738355),(309,172634802118715),(313,3689614552960193445902),(317,132506856456288),(323,1053969317538635847),(329,13423403142),(337,8486376028315639283728),(340,432),(359,420),(363,416),(364,63229099728943),(401,203424281813093),(408,1657386792259026961),(414,986375739971518522),(419,3959832602),(437,1558308699096301594),(443,9150666048178987663504),(446,12349218862),(479,63229100089391),(480,7718002714),(499,1401000),(516,66528171720729),(521,1117024664621424808),(544,123709555228817),(556,12765561280206010277917),(567,100953939662628507013922830),(571,63228026224662),(575,1008926169741352987),(577,1117012562408857627),(581,132506252411074),(582,123708078497937),(591,1053933581800390702),(595,121503618965592),(618,3547451),(649,3547439),(657,3547447),(665,12322934006825852723217),(684,3514715),(726,3449203),(735,1376314),(736,1558308700170182682),(810,80273610948666),(833,11342651537),(936,123709018415257),(940,3514703),(946,1008886590141939808),(958,3449175),(962,3514711),(970,3416411),(989,120407194738827),(990,1035947767102824487),(1003,87421443252359),(1007,5387097863744826122273),(1011,128657558593683),(1012,83572548182049),(1024,3449191),(1036,15101296841),(1050,92919404109959),(1055,1504264402646474766),(1077,131947905556538),(1080,1035951066040360999),(1097,120407194804371),(1099,11275583518),(1107,1504261105521393678),(1110,8670951592830543413382),(1128,127004197142558),(1141,1396179110363332630),(1151,11879456880),(1177,12765583798203610259485),(1182,131951059804241),(1183,10604445719),(1201,123155906691105),(1202,14631108698),(1217,1053969871657287846),(1224,1035947767908229147),(1230,8855473062466562695215),(1234,136354474958906)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2259468 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x2dc01ac3e70069 0x1fa2021c09306fa 0xbc0a780430046 0x1400d801500c6) (w 0xec01c88708047 0x14011805500ba 0x1a6a017c0150036 0xbc02389a50146)) (q (w 0x8c00282cf1002 0x10434d402f8036 0xe615484d5077e 0x6fc01d899d01fd) (w 0x1d640578097004e 0x5416780c10efa 0x6c02a8023000a 0x24cc3134027805e))) (q (q (w 0xec3de8871056a 0xb3c400804700ba 0x15401182d70f2a 0x9e002801b004e) (w 0x9ec04b801900f5 0x8c0028015004e 0x752002c01b00aa 0x15401180050072)) (q (w 0x31c49f40058036 0x1c12182250402 0x34c00a80010c6e 0x32401a4007800a) (w 0x6e07c86948033 0x8e3f4889300b1 0x2d400881591159 0x8c3f48011817e)))) (q (q (q (w 0x1440c380ad0032 0x6c06982a90a46 0x5400280070032 0x1d9444980108047) (w 0x1b6c1168603016a 0x1440c380ad0046 0x6c11282a90a46 0x34c00a80070032)) (q (w 0x460028493000a 0x2592011c7e700b1 0x24f40378023114e 0x16c053800d093e) (w 0x34c0288063030e 0x3043ac82a90a46 0x1c00c801b0032 0x140088055029e))) (q (q (w 0x1a0c4b14007802a 0x5411685f7112e 0x144688637044a 0x1424980010c9a) (w 0x4609c8346801b 0x195200cc4930009 0x1a7c449808f01e6 0x1694005806510d6)) (q (w 0x6e060875904ba 0xc4c47f84a70711 0x17c121835104c2 0x55406c802d11d6) (w 0x148c1a3811302a6 0x894167877d0552 0x35c01e801b0016 0x3400280d300c2))))) (q (q (q (q (w 0x20d43ef401b800e 0x1fa400788930156 0x1c030803d0036 0x3400280d30016) (w 0x1f5c32a400b802a 0x16fc34180f8801f 0x6e00a869500ca 0xc8423f835f06a1)) (q (w 0x6e406c817f04ca 0x120c12b825902a6 0x62c0c483c10226 0x6c112805102de) (w 0x148c20d800707d6 0xc8c3be82a909aa 0x1406982cf0b5a 0x14249800b001a))) (q (q (w 0x3e43dd800e8017 0x44c2e0400f9126 0x1a4c23b80d902a6 0x269434a8065001e) (w 0xb5c26a87950082 0x2c02a800d0552 0x140698015000e 0x102430540058032)) (q (w 0x1404f8056800f 0x2c00b80048017 0x5dc24980288017 0x2e005800d800a) (w 0x1434d80330099 0x1401980da801f 0x189c0b38608802b 0xc00a80370bd6)))) (q (q (q (w 0x4c00581c30042 0x4422c4003800a 0x9cc0f28239069a 0x1bcc4c8807d107e) (w 0x13c36e899d0d8a 0x3f424680330546 0x4c0e180210762 0x15643ac8003000a)) (q (w 0x2c15485130182 0x38c1394011801e 0x2644304801380de 0x4401b802b0dba) (w 0x2c0e18021001e 0x1404f8003000a 0xfc0068005010e 0x1d6401280568007))) (q (q (w 0x200406085590f0a 0x2e0028003059e 0x182401589910025 0x18c34d86f1012e) (w 0xd5c0cb801f0152 0x16ec00582630916 0x2e002800304ba 0x26c01d80750111)) (q (w 0x1a4431d86b10d5e 0x3042ac800b0012 0x2e00280030002 0x16fa007c04b0009) (w 0x20641bb833d106a 0x9a41d2803100d6 0x44c1b54011800a 0xbf4453806f02aa)))))) (q (q (q (q (w 0x15643ac80430bbe 0x1a7434982b50182 0x123403240138006 0x1d6400985330bbe) (w 0xc34e80050182 0x1a7c00880d30d26 0x46001800b001e 0x1400180490015)) (q (w 0xa943a8801c8027 0x32c20989830526 0xc002800b01a2 0x7fc1438330802b) (w 0x1a00bc5ed08de 0x5c220848d06ae 0x10437e86f90d8e 0x9ac0c38015021a))) (q (q (w 0x1d6412e85a500a2 0xaa426a85230182 0x14001800b001e 0x2c06980130022) (w 0x19402285be801f 0x46007800b01a6 0x10437e80b1000d 0x34c24583570022)) (q (w 0xaa426a800f00c6 0x1e00580050006 0x1040c380630029 0x1ac404d80d300a2) (w 0x1c00486910c76 0x415484d50a46 0x1e00580050006 0xb64044400b801a)))) (q (q (w 0x1ac4348809b03aa 0x3042ac80010c76 0x14001800b000e 0x1abc01d8074800b) (w 0x18ec35880050926 0x1c00580090d22 0x10006 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h27 h31 h39 h43 h55 h59 h61 h80 h91 h94 h95 h96 h107 h123 h126 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u39 Z2399 39) 43) 63)
  have good : Claims4 f s2259468 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1198,Z2655,Z3930⟩,⟨(R u39 Z315 39),(R u98 Z1740 98),Z2965,Z4026⟩,⟨Z573,Z2051,Z3496,Z4163⟩,⟨(R u82 Z901 82),(R (R Z2299 u47 47) u61 61),Z3774,(R u82 Z901 82)⟩⟩,⟨⟨(R u1 Z101 1),Z1245,(R (R Z2724 u55 55) u61 61),(R Z3952 u78 78)⟩,⟨Z377,(R u34 Z1813 34),(R Z3092 u59 59),(R Z4062 u93 93)⟩,⟨Z630,(R u43 Z2080 43),Z3578,Z630⟩,⟨(R u18 Z974 18),Z2356,Z3817,(R u18 Z974 18)⟩⟩,⟨⟨Z185,(R (R (R u27 Z1367 27) u31 31) u59 59),(R u126 Z2793 126),Z3973⟩,⟨(R u65 Z440 65),(R Z1900 u103 103),Z3317,Z4125⟩,⟨(R Z695 u30 30),(R u98 Z2158 98),Z3665,(R Z695 u30 30)⟩,⟨Z1039,Z2472,Z3866,Z1039⟩⟩,⟨⟨(R u65 Z238 65),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z2909 u119 119) u128 128),Z4004⟩,⟨(R u27 Z520 27),(R u98 Z1948 98),Z3417,Z4143⟩,⟨Z782,(R u43 Z2230 43),Z3722,Z782⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 (R u18 Z2561 18) 34),Z3904,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1215,Z2671,Z3934⟩,⟨(R u39 Z319 39),(R u43 (R u39 Z1751 39) 43),(R u126 Z2992 126),Z4030⟩,⟨(R Z612 u80 80),Z2055,Z3531,(R Z612 u80 80)⟩,⟨(R u27 Z922 27),(R (R Z2325 u111 111) u125 125),Z3789,(R u27 Z922 27)⟩⟩,⟨⟨(R u65 Z115 65),Z1260,(R (R Z2748 u119 119) u125 125),(R Z3956 u78 78)⟩,⟨(R Z400 u80 80),(R u98 Z1837 98),(R u123 Z3105 123),Z4086⟩,⟨Z634,(R Z2114 u107 107),Z3594,Z634⟩,⟨(R u82 Z998 82),(R u126 Z2363 126),Z3830,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u27 Z1404 27),Z2872,Z3977⟩,⟨(R u65 Z449 65),(R u34 Z1910 34),Z3325,Z4129⟩,⟨Z735,(R u43 Z2174 43),Z3682,Z735⟩,⟨Z1065,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3881,Z1065⟩⟩,⟨⟨Z255,(R u34 (R u1 Z1669 1) 34),Z2920,Z4008⟩,⟨(R u43 (R u27 Z528 27) 43),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3445,Z4147⟩,⟨Z790,Z2242,Z3738,Z790⟩,⟨Z1158,(R u98 (R u82 Z2587 82) 98),Z3911,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1225 96),Z2690,Z3938⟩,⟨Z332,(R u39 Z1765 39),(R u127 (R u123 Z3045 123) 127),(R Z4052 u93 93)⟩,⟨(R Z617 u80 80),(R Z2060 u103 103),Z3542,(R Z617 u80 80)⟩,⟨Z940,Z2330,Z3794,Z940⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1297 18),Z2753,Z3961⟩,⟨Z406,Z1852,(R u126 (R u94 Z3221 94) 126),Z4094⟩,⟨Z657,(R u34 Z2125 34),Z3620,Z657⟩,⟨(R u82 Z1009 82),Z2435,Z3842,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 Z1439 96),(R Z2881 u55 55),Z3982⟩,⟨Z471,(R u34 Z1922 34),Z3335,Z4134⟩,⟨(R (R Z750 u31 31) u47 47),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3688,(R (R Z750 u31 31) u47 47)⟩,⟨(R u18 Z1077 18),Z2513,Z3885,(R u18 Z1077 18)⟩⟩,⟨⟨(R u39 Z304 39),(R u98 (R u65 Z1695 65) 98),(R (R Z2934 u59 59) u61 61),Z4012⟩,⟨Z539,Z2011,Z3463,Z4153⟩,⟨(R u18 (R u1 Z836 1) 18),Z2267,Z3749,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2616 u55 55) u59 59),Z3915,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1231 u86 86),Z2699,(R Z3943 u78 78)⟩,⟨(R Z349 u103 103),(R u34 Z1801 34),Z3071,(R Z4058 u93 93)⟩,⟨Z625,Z2070,Z3572,Z625⟩,⟨(R Z967 u91 91),Z2338,Z3806,(R Z967 u91 91)⟩⟩,⟨⟨Z172,(R u27 Z1355 27),(R Z2779 u62 62),Z3967⟩,⟨(R u1 Z424 1),(R u39 Z1868 39),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4098⟩,⟨Z675,(R u98 Z2145 98),Z3637,Z675⟩,⟨Z1025,(R Z2456 u47 47),Z3854,Z1025⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2901,Z3997⟩,⟨Z512,(R u98 Z1937 98),Z3349,Z4138⟩,⟨(R (R Z776 u95 95) u111 111),(R u43 Z2224 43),Z3716,(R (R Z776 u95 95) u111 111)⟩,⟨Z1129,Z2539,Z3897,Z1129⟩⟩,⟨⟨Z308,(R u98 Z1735 98),(R u123 Z2941 123),Z4020⟩,⟨(R (R Z562 u91 91) u107 107),(R u39 Z2019 39),Z3488,Z4158⟩,⟨(R u82 (R u65 Z862 65) 82),Z2276,Z3762,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1185,Z2647,Z3921,Z1185⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1208 u32 32),Z2664,Z3931⟩,⟨(R u39 Z316 39),(R u98 Z1742 98),Z2969,Z4027⟩,⟨Z588,Z2052,Z3500,Z4165⟩,⟨(R u82 Z909 82),(R (R Z2300 u47 47) u61 61),Z3784,(R u82 Z909 82)⟩⟩,⟨⟨(R u1 Z102 1),(R u27 Z1247 27),(R (R Z2726 u55 55) u61 61),(R Z3953 u78 78)⟩,⟨Z378,(R u34 Z1815 34),(R Z3094 u59 59),(R Z4063 u93 93)⟩,⟨Z631,Z2083,Z3579,Z631⟩,⟨(R u18 Z983 18),Z2357,Z3823,(R u18 Z983 18)⟩⟩,⟨⟨Z186,Z1394,(R Z2802 u86 86),Z3974⟩,⟨(R u65 Z443 65),(R Z1901 u103 103),Z3318,Z4126⟩,⟨Z724,(R u98 Z2160 98),Z3670,Z724⟩,⟨Z1043,(R (R Z2482 u111 111) u128 128),Z3868,Z1043⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2910 u119 119) u128 128),Z4005⟩,⟨(R u43 (R u27 Z522 27) 43),(R u39 Z1959 39),Z3434,Z4144⟩,⟨Z784,(R u43 Z2233 43),Z3724,Z784⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 (R u82 Z2577 82) 98),Z3905,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1216 96),Z2673,Z3935⟩,⟨(R u39 Z320 39),(R u39 Z1752 39),(R u126 Z2997 126),Z4031⟩,⟨(R Z613 u80 80),Z2056,Z3538,(R Z613 u80 80)⟩,⟨(R u27 Z934 27),(R (R Z2326 u111 111) u125 125),Z3791,(R u27 Z934 27)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R Z2750 u119 119) u125 125),(R Z3957 u78 78)⟩,⟨(R Z403 u80 80),(R u98 Z1838 98),(R u123 Z3106 123),Z4090⟩,⟨Z637,Z2117,Z3595,Z637⟩,⟨(R u82 Z1000 82),(R u126 Z2367 126),Z3835,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1414,Z2876,Z3978⟩,⟨(R u65 Z450 65),(R u34 Z1911 34),Z3327,Z4130⟩,⟨(R (R Z747 u31 31) u47 47),(R u43 Z2179 43),Z3683,(R (R Z747 u31 31) u47 47)⟩,⟨(R (R Z1070 u86 86) u93 93),Z2488,Z3882,(R (R Z1070 u86 86) u93 93)⟩⟩,⟨⟨Z261,(R u98 (R u65 Z1689 65) 98),Z2922,Z4009⟩,⟨(R u27 Z529 27),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3456,Z4148⟩,⟨Z792,Z2261,Z3739,Z792⟩,⟨Z1167,Z2594,Z3912,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1226 96),Z2691,(R Z3940 u78 78)⟩,⟨Z334,(R (R Z1794 u103 103) u107 107),(R u127 (R u123 Z3049 123) 127),(R Z4055 u93 93)⟩,⟨Z618,Z2064,Z3543,Z618⟩,⟨Z949,Z2331,Z3795,Z949⟩⟩,⟨⟨Z146,(R u18 Z1303 18),Z2756,Z3962⟩,⟨(R u1 Z417 1),(R u39 Z1854 39),(R u126 (R u94 Z3222 94) 126),Z4095⟩,⟨Z659,(R u34 Z2126 34),Z3632,Z659⟩,⟨(R u82 Z1010 82),Z2446,Z3847,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1444 u90 90) u91 91),(R Z2883 u55 55),(R Z3985 u93 93)⟩,⟨(R Z483 u2 2),Z1929,Z3337,Z4135⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3697,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1083 18),Z2525,Z3886,(R u18 Z1083 18)⟩⟩,⟨⟨Z305,(R u34 (R Z1729 u2 2) 34),(R (R Z2935 u59 59) u61 61),Z4013⟩,⟨Z543,(R u39 Z2013 39),Z3464,Z4154⟩,⟨(R u18 (R u1 Z838 1) 18),Z2268,Z3756,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2619 u55 55) u59 59),Z3916,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1235,Z2700,(R (R Z3945 u78 78) u93 93)⟩,⟨(R Z352 u103 103),(R u34 Z1802 34),Z3086,(R Z4059 u93 93)⟩,⟨Z626,Z2074,Z3574,Z626⟩,⟨Z970,Z2342,Z3808,Z970⟩⟩,⟨⟨Z173,(R (R (R u27 Z1363 27) u31 31) u59 59),(R u126 Z2781 126),Z3968⟩,⟨(R u1 Z426 1),Z1877,(R u63 Z3269 63),Z4099⟩,⟨Z678,(R u98 Z2148 98),Z3639,Z678⟩,⟨Z1027,(R Z2458 u47 47),Z3858,Z1027⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2904,Z3998⟩,⟨(R u27 Z515 27),(R u98 Z1942 98),Z3351,Z4139⟩,⟨Z778,(R u43 Z2226 43),Z3718,Z778⟩,⟨Z1130,(R u34 (R u18 Z2551 18) 34),Z3899,Z1130⟩⟩,⟨⟨(R u39 Z309 39),(R u98 Z1736 98),Z2946,Z4021⟩,⟨(R (R Z563 u91 91) u107 107),(R u39 Z2020 39),Z3489,Z4159⟩,⟨(R u82 (R u65 Z864 65) 82),Z2281,Z3763,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1186,Z2652,Z3922,Z1186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1213 96),Z2665,Z3932⟩,⟨Z317,(R u98 (R Z1745 u66 66) 98),(R Z2990 u62 62),Z4028⟩,⟨Z590,Z2053,Z3505,Z590⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R (R Z2302 u47 47) u61 61),Z3786,(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90)⟩⟩,⟨⟨(R u1 Z104 1),(R u27 Z1248 27),Z2732,(R Z3954 u78 78)⟩,⟨Z386,(R u98 Z1826 98),(R Z3096 u59 59),Z4084⟩,⟨Z632,Z2089,Z3591,Z632⟩,⟨(R u18 Z985 18),(R u126 Z2358 126),Z3826,(R u18 Z985 18)⟩⟩,⟨⟨Z187,(R u27 Z1397 27),Z2859,Z3975⟩,⟨(R u65 Z446 65),Z1905,Z3319,Z4127⟩,⟨Z725,(R u98 Z2161 98),Z3671,Z725⟩,⟨Z1044,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3875,Z1044⟩⟩,⟨⟨Z249,(R u34 (R u1 Z1666 1) 34),(R Z2911 u128 128),Z4006⟩,⟨(R u27 Z524 27),(R u39 Z1962 39),Z3437,Z4145⟩,⟨Z786,Z2235,Z3735,Z786⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 (R u82 Z2583 82) 98),Z3908,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1217 96),Z2679,Z3936⟩,⟨Z328,(R u43 (R u39 Z1763 39) 43),(R u126 Z3003 126),Z4032⟩,⟨(R Z614 u80 80),Z2057,Z3539,(R Z614 u80 80)⟩,⟨(R u27 Z935 27),(R (R Z2328 u111 111) u125 125),Z3792,(R u27 Z935 27)⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1283 u90 90) u91 91) u93 93),(R Z2751 u125 125),(R Z3958 u78 78)⟩,⟨(R Z404 u80 80),(R u98 Z1839 98),(R Z3123 u128 128),Z4091⟩,⟨Z638,(R u34 Z2119 34),Z3596,Z638⟩,⟨(R u82 Z1007 82),(R u126 Z2369 126),Z3837,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u96 Z1437 96),Z2877,Z3979⟩,⟨(R u65 Z452 65),(R u34 Z1916 34),Z3328,Z4131⟩,⟨(R (R Z748 u31 31) u47 47),(R u43 Z2185 43),Z3684,(R (R Z748 u31 31) u47 47)⟩,⟨(R Z1072 u86 86),Z2499,Z3883,(R Z1072 u86 86)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u86 86),(R u98 (R u65 Z1692 65) 98),Z2932,Z4010⟩,⟨(R u43 (R u27 Z531 27) 43),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3460,Z4149⟩,⟨Z795,Z2262,Z3741,Z795⟩,⟨(R Z1176 u95 95),Z2598,Z3913,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1227,Z2692,(R Z3941 u78 78)⟩,⟨Z340,Z1799,(R u127 (R u123 Z3055 123) 127),(R Z4056 u93 93)⟩,⟨Z621,(R u43 Z2065 43),Z3545,Z621⟩,⟨Z950,Z2333,Z3799,Z950⟩⟩,⟨⟨Z158,(R u27 Z1344 27),Z2769,Z3963⟩,⟨(R u1 Z421 1),(R u39 Z1866 39),(R u126 (R u94 Z3223 94) 126),Z4096⟩,⟨(R (R Z665 u78 78) u93 93),(R u34 Z2128 34),Z3633,(R (R Z665 u78 78) u93 93)⟩,⟨(R u82 Z1011 82),Z2450,Z3848,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1464,(R Z2884 u55 55),(R Z3986 u93 93)⟩,⟨Z489,(R u98 Z1932 98),Z3339,Z4136⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3703,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1089 18),Z2537,Z3895,(R u18 Z1089 18)⟩⟩,⟨⟨Z306,(R u98 Z1730 98),(R (R Z2938 u59 59) u61 61),Z4014⟩,⟨(R Z559 u91 91),(R u39 Z2015 39),Z3465,Z4155⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2271 u107 107),Z3758,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2620 u55 55) u59 59),(R Z3918 u78 78),(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u27 Z1236 27),(R (R Z2721 u55 55) u61 61),(R Z3948 u78 78)⟩,⟨Z362,(R u34 Z1810 34),Z3087,(R Z4060 u93 93)⟩,⟨Z627,(R u43 Z2076 43),Z3575,Z627⟩,⟨(R u18 Z971 18),Z2344,Z3810,(R u18 Z971 18)⟩⟩,⟨⟨Z175,(R (R (R u27 Z1364 27) u31 31) u59 59),Z2782,Z3971⟩,⟨(R u65 Z434 65),Z1886,(R u63 Z3270 63),Z4100⟩,⟨Z680,(R u98 Z2154 98),Z3641,Z680⟩,⟨Z1037,(R Z2459 u47 47),Z3860,Z1037⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1473 u31 31) u61 61),(R (R Z2906 u119 119) u128 128),Z3999⟩,⟨(R u27 Z518 27),(R u98 Z1943 98),Z3397,Z4141⟩,⟨Z779,(R u43 Z2228 43),Z3719,Z779⟩,⟨Z1135,(R u34 (R u18 Z2557 18) 34),Z3900,Z1135⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z1737 98),(R u123 Z2953 123),Z4024⟩,⟨Z565,(R u39 Z2021 39),Z3493,Z4160⟩,⟨(R u82 (R u65 Z866 65) 82),Z2285,Z3765,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1189,Z2653,(R Z3924 u93 93),Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1214,Z2670,Z3933⟩,⟨(R u39 Z318 39),Z1746,(R Z2991 u62 62),Z4029⟩,⟨Z599,Z2054,Z3524,Z599⟩,⟨Z917,(R (R Z2323 u111 111) u125 125),Z3787,Z917⟩⟩,⟨⟨Z113,(R u27 Z1251 27),(R (R Z2747 u119 119) u125 125),(R Z3955 u78 78)⟩,⟨Z398,(R u98 Z1836 98),(R u123 Z3100 123),Z4085⟩,⟨Z633,Z2096,Z3593,Z633⟩,⟨(R u82 Z997 82),(R u126 Z2361 126),Z3829,(R u82 Z997 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u27 Z1403 27),Z2871,Z3976⟩,⟨(R u65 Z447 65),(R u34 Z1906 34),Z3321,Z4128⟩,⟨Z726,Z2166,Z3680,Z726⟩,⟨Z1048,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3880,Z1048⟩⟩,⟨⟨Z250,(R u34 (R u1 Z1668 1) 34),Z2912,Z4007⟩,⟨(R u43 Z525 43),(R u39 Z1965 39),Z3439,Z4146⟩,⟨Z788,Z2240,Z3737,Z788⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 (R u82 Z2586 82) 98),Z3909,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1218,Z2680,Z3937⟩,⟨Z331,(R u43 (R u39 Z1764 39) 43),(R Z3015 u90 90),(R Z4051 u93 93)⟩,⟨(R Z616 u80 80),(R Z2059 u103 103),Z3540,(R Z616 u80 80)⟩,⟨(R u27 Z937 27),Z2329,Z3793,(R u27 Z937 27)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1290 18),(R (R Z2752 u119 119) u125 125),(R Z3959 u78 78)⟩,⟨(R Z405 u80 80),(R u98 Z1840 98),(R u126 Z3220 126),Z4092⟩,⟨Z643,(R u34 Z2122 34),Z3613,Z643⟩,⟨(R u82 Z1008 82),(R Z2377 u78 78),Z3841,(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1438 96),(R Z2880 u55 55),Z3981⟩,⟨Z460,(R u34 Z1917 34),Z3333,Z4133⟩,⟨(R (R Z749 u31 31) u47 47),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3686,(R (R Z749 u31 31) u47 47)⟩,⟨(R (R Z1074 u86 86) u93 93),Z2511,Z3884,(R (R Z1074 u86 86) u93 93)⟩⟩,⟨⟨Z300,(R u98 (R u65 Z1694 65) 98),(R (R Z2933 u59 59) u61 61),Z4011⟩,⟨(R u43 (R u27 Z532 27) 43),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3462,Z4150⟩,⟨(R u18 (R u1 Z833 1) 18),Z2266,Z3745,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2615 u55 55) u59 59),Z3914,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u96 Z1228 96),Z2697,(R Z3942 u78 78)⟩,⟨Z343,(R u34 Z1800 34),(R u123 (R (R Z3068 u91 91) u107 107) 123),(R Z4057 u93 93)⟩,⟨Z622,(R u43 Z2067 43),Z3560,Z622⟩,⟨Z962,Z2336,Z3803,Z962⟩⟩,⟨⟨(R Z165 u2 2),(R u27 Z1349 27),(R Z2778 u62 62),(R Z3965 u93 93)⟩,⟨(R u1 Z423 1),(R u39 Z1867 39),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4097⟩,⟨(R (R Z669 u78 78) u93 93),(R u34 Z2134 34),Z3635,(R (R Z669 u78 78) u93 93)⟩,⟨Z1023,Z2453,Z3849,Z1023⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2898,Z3992⟩,⟨(R (R (R Z510 u66 66) u78 78) u90 90),(R u98 Z1936 98),Z3341,Z4137⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2223,Z3706,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R Z1100 u30 30),Z2538,(R Z3896 u78 78),(R Z1100 u30 30)⟩⟩,⟨⟨(R u39 Z307 39),(R u98 Z1731 98),(R u123 Z2940 123),(R Z4018 u93 93)⟩,⟨(R (R Z561 u91 91) u107 107),(R u39 Z2016 39),Z3467,Z4156⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2273 u107 107),Z3760,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1182,(R Z2643 u119 119),Z3919,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u27 Z1239 27),(R (R Z2722 u55 55) u61 61),(R Z3951 u78 78)⟩,⟨Z372,(R u34 Z1811 34),Z3088,(R Z4061 u93 93)⟩,⟨Z628,(R u43 Z2077 43),Z3577,Z628⟩,⟨(R u18 Z972 18),(R Z2354 u62 62),Z3813,(R u18 Z972 18)⟩⟩,⟨⟨Z184,(R (R (R u27 Z1366 27) u31 31) u59 59),(R u126 Z2787 126),Z3972⟩,⟨(R u65 Z437 65),Z1898,(R u63 Z3272 63),Z4124⟩,⟨(R Z694 u30 30),(R u98 Z2157 98),Z3661,(R Z694 u30 30)⟩,⟨Z1038,(R Z2460 u47 47),Z3861,Z1038⟩⟩,⟨⟨(R u65 Z237 65),(R u96 (R u94 Z1643 94) 96),(R (R Z2907 u119 119) u128 128),Z4000⟩,⟨(R u43 Z519 43),(R u98 Z1944 98),Z3399,Z4142⟩,⟨Z781,(R u43 Z2229 43),Z3721,Z781⟩,⟨Z1141,(R u34 (R u18 Z2560 18) 34),(R Z3902 u93 93),Z1141⟩⟩,⟨⟨Z314,(R u98 Z1739 98),(R Z2963 u125 125),Z4025⟩,⟨Z571,Z2031,Z3495,Z4162⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2297 u47 47) u61 61),Z3773,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1192,Z2654,Z3927,Z1192⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
