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
private def s1865072 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7583965201) (lf 10604380176) (lf 9518817198302440800262)) (node (lf 31338296188951) (lf 123709890977997) (lf 15704899690) (lf 31338296188951)) (node (lf 102816082649227) (lf 9298226494919463764140) (lf 102816082649227) (lf 102816082649227)) (node (lf 16980074653) (lf 3350935) (lf 16980074653) (lf 16980074653))) (node (node (lf 11208351879) (lf 133605361361107) (lf 119856968712216) (lf 11208351879)) (node (lf 120407194820747) (lf 15101296856) (lf 16912957564) (lf 120407194820747)) (node (lf 96768768688294) (lf 1666395641519685682) (lf 96768768688294) (lf 96768768688294)) (node (lf 1646787) (lf 3490135) (lf 1646787) (lf 1646787))) (node (node (lf 1171471) (lf 1777753) (lf 1523870) (lf 1171471)) (node (lf 53328528744465) (lf 1612345298024710182) (lf 15704342629) (lf 53328528744465)) (node (lf 16174686353) (lf 2040039) (lf 16174686353) (lf 16174686353)) (node (lf 14564270217) (lf 3342691) (lf 14564270217) (lf 14564270217))) (node (node (lf 1204243) (lf 1558296054712647754) (lf 1523875) (lf 1204243)) (node (lf 127005338443943) (lf 129758144512202) (lf 127005338443943) (lf 127005338443943)) (node (lf 66524279021593) (lf 139104597410012) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832738507) (lf 3506547) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 1204363) (lf 123709085556881) (lf 13087408144) (lf 1204363)) (node (lf 972861642219094152) (lf 121510733455517) (lf 16912859260) (lf 972861642219094152)) (node (lf 6862972516324592599178) (lf 1657386792527921232) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 2072749) (lf 3342661) (lf 2072749) (lf 2072749))) (node (node (lf 900812294115631238) (lf 7852433429) (lf 131951596797976) (lf 900812294115631238)) (node (lf 8043618171440365453450) (lf 63229100089443) (lf 16107724912) (lf 8043618171440365453450)) (node (lf 1450033) (lf 16309182643) (lf 1450033) (lf 1450033)) (node (lf 1876173) (lf 3490139) (lf 1876173) (lf 1876173))) (node (node (lf 87420906365063) (lf 8120967257) (lf 15033679968) (lf 87420906365063)) (node (lf 1466531) (lf 66527500755017) (lf 16644874360) (lf 1466531)) (node (lf 837768498751226002) (lf 1693419988130267192) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 7181279307) (lf 3457383) (lf 7181279307) (lf 7181279307))) (node (node (lf 14161207443) (lf 120960977617098) (lf 15704342563) (lf 14161207443)) (node (lf 3825606697) (lf 1941613) (lf 3825606697) (lf 3825606697)) (node (lf 16711622825) (lf 3350935) (lf 16711622825) (lf 16711622825)) (node (lf 14027432077) (lf 3449251) (lf 14027432077) (lf 14027432077)))) (node (node (node (lf 1597587) (lf 1080978823225868432) (lf 128652524994576) (lf 1597587)) (node (lf 50029725442067) (lf 9298154428528259072156) (lf 15033909344) (lf 50029725442067)) (node (lf 1417387) (lf 132507057660081) (lf 1417387) (lf 1417387)) (node (lf 1507504) (lf 3408207) (lf 1507504) (lf 1507504))) (node (node (lf 11476787339) (lf 16443449557) (lf 12483526684) (lf 11476787339)) (node (lf 87421510402190) (lf 827491) (lf 126458467762266) (lf 87421510402190)) (node (lf 11879702697) (lf 66528306159701) (lf 11879702697) (lf 11879702697)) (node (lf 843847) (lf 3408225) (lf 843847) (lf 843847))) (node (node (lf 96217938911367) (lf 66526963769369) (lf 15704768618) (lf 96217938911367)) (node (lf 1417385) (lf 132506789159081) (lf 1417385) (lf 1417385)) (node (lf 1515701) (lf 1121530463204868280) (lf 1515701) (lf 1515701)) (node (lf 99740291233316286277107722) (lf 3375473) (lf 99740291233316286277107722) (lf 99740291233316286277107722))) (node (node (lf 1237015) (lf 1810525) (lf 1523886) (lf 1237015)) (node (lf 15637749927) (lf 68727060930637) (lf 15637749927) (lf 15637749927)) (node (lf 12550824091) (lf 3383707) (lf 12550824091) (lf 12550824091)) (node (lf 183623811153934) (lf 3375485) (lf 183623811153934) (lf 183623811153934)))) (node (node (node (lf 2617434119) (lf 63228026200147) (lf 10939990040) (lf 2617434119)) (node (lf 120407194837147) (lf 1585320401323032608) (lf 15704997994) (lf 120407194837147)) (node (lf 11879686285) (lf 132506722107568) (lf 11879686285) (lf 11879686285)) (node (lf 1663171) (lf 3359063) (lf 1663171) (lf 1663171))) (node (node (lf 13624500363) (lf 188022394601542) (lf 138548935098396) (lf 13624500363)) (node (lf 87421510402190) (lf 2007269) (lf 15369764960) (lf 87421510402190)) (node (lf 16174686383) (lf 134706483601589) (lf 16174686383) (lf 16174686383)) (node (lf 4899528713) (lf 3514795) (lf 4899528713) (lf 4899528713))) (node (node (lf 792713258540826760) (lf 123709622395033) (lf 16912728188) (lf 792713258540826760)) (node (lf 1876149) (lf 130307900334283) (lf 1876149) (lf 1876149)) (node (lf 466967) (lf 208915598835804) (lf 466967) (lf 466967)) (node (lf 1053954476615417994) (lf 3482023) (lf 1053954476615417994) (lf 1053954476615417994))) (node (node (lf 87421443301523) (lf 68725987057749) (lf 15033811040) (lf 87421443301523)) (node (lf 15637881001) (lf 132507057873069) (lf 15637881001) (lf 15637881001)) (node (lf 1532085) (lf 3522841) (lf 1532085) (lf 1532085)) (node (lf 7583965261) (lf 3473789) (lf 7583965261) (lf 7583965261))))) (node (node (node (node (lf 1138823) (lf 62128917192777) (lf 10939924496) (lf 1138823)) (node (lf 84628054252200188107210760) (lf 139103322218715) (lf 16107552880) (lf 84628054252200188107210760)) (node (lf 129205167055019) (lf 9298240007367613317292) (lf 129205167055019) (lf 129205167055019)) (node (lf 1482909) (lf 3547567) (lf 1482909) (lf 1482909))) (node (node (lf 11208417415) (lf 133605361344659) (lf 123155503644696) (lf 11208417415)) (node (lf 120409073901723) (lf 15101296848) (lf 14631329882) (lf 120409073901723)) (node (lf 96768768688270) (lf 16443662563) (lf 96768768688270) (lf 96768768688270)) (node (lf 1679561) (lf 3359067) (lf 1679561) (lf 1679561))) (node (node (lf 1140973579) (lf 6510288981) (lf 1294403) (lf 1140973579)) (node (lf 811043) (lf 1908841) (lf 15705350250) (lf 811043)) (node (lf 1466419) (lf 1990887) (lf 1466419) (lf 1466419)) (node (lf 15638012041) (lf 3359079) (lf 15638012041) (lf 15638012041))) (node (node (lf 10134659219) (lf 1558296054712647706) (lf 1597603) (lf 10134659219)) (node (lf 127005338427527) (lf 129758144512170) (lf 127005338427527) (lf 127005338427527)) (node (lf 12416622745) (lf 3162371) (lf 12416622745) (lf 12416622745)) (node (lf 15906480331) (lf 3375481) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 1335435) (lf 132506252353737) (lf 119856431841296) (lf 1335435)) (node (lf 972878684850667668) (lf 139103322218709) (lf 1523779) (lf 972878684850667668)) (node (lf 8633859947400709554314) (lf 1657386792527724592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 2072733) (lf 3162443) (lf 2072733) (lf 2072733))) (node (node (lf 900812294652502150) (lf 14564368595) (lf 138548666662936) (lf 900812294652502150)) (node (lf 10478164982626875818004) (lf 106994141370980030466244642) (lf 16913031292) (lf 10478164982626875818004)) (node (lf 62125695672337) (lf 1099011914909499570) (lf 62125695672337) (lf 62125695672337)) (node (lf 1876181) (lf 3539291) (lf 1876181) (lf 1876181))) (node (node (lf 96216999387271) (lf 6510288921) (lf 1294437) (lf 96216999387271)) (node (lf 1859747) (lf 66528037642313) (lf 16913309820) (lf 1859747)) (node (lf 1089970077883973778) (lf 1693419988130136120) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 7181393995) (lf 3506535) (lf 7181393995) (lf 7181393995))) (node (node (lf 14161240211) (lf 120960977617050) (lf 15704809578) (lf 14161240211)) (node (lf 11879653543) (lf 68727060930667) (lf 11879653543) (lf 11879653543)) (node (lf 16711622809) (lf 3449251) (lf 16711622809) (lf 16711622809)) (node (lf 15906611405) (lf 3473785) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 873787397950750854) (lf 1728595) (lf 131951059927056) (lf 873787397950750854)) (node (lf 87421711769747) (lf 1843297) (lf 1523813) (lf 87421711769747)) (node (lf 11611234445) (lf 132506990739664) (lf 11611234445) (lf 11611234445)) (node (lf 614467) (lf 3440975) (lf 614467) (lf 614467))) (node (node (lf 13624270987) (lf 16443482325) (lf 119857237147676) (lf 13624270987)) (node (lf 10671571094) (lf 860261) (lf 133055537627226) (lf 10671571094)) (node (lf 97318524493969) (lf 68727597867093) (lf 97318524493969) (lf 97318524493969)) (node (lf 581639) (lf 3440993) (lf 581639) (lf 581639))) (node (node (lf 783705509597364358) (lf 136904298930389) (lf 16107421808) (lf 783705509597364358)) (node (lf 1876137) (lf 9150634525732254580904) (lf 1876137) (lf 1876137)) (node (lf 1482901) (lf 2072701) (lf 1482901) (lf 1482901)) (node (lf 129207314784459) (lf 3408241) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 204823) (lf 68725987057755) (lf 1425475) (lf 204823)) (node (lf 12416589993) (lf 68727060930605) (lf 12416589993) (lf 12416589993)) (node (lf 12550758555) (lf 3375377) (lf 12550758555) (lf 12550758555)) (node (lf 183623811121166) (lf 3391869) (lf 183623811121166) (lf 183623811121166)))) (node (node (node (lf 9597689991) (lf 7718264915) (lf 11678187544) (lf 9597689991)) (node (lf 102815008776339) (lf 1585320401054597152) (lf 16107651184) (lf 102815008776339)) (node (lf 1941677) (lf 1990771) (lf 1941677) (lf 1941677)) (node (lf 1728707) (lf 3408215) (lf 1728707) (lf 1728707))) (node (node (lf 42333143965709) (lf 188022394601494) (lf 1294371) (lf 42333143965709)) (node (lf 18143888220177) (lf 1892455) (lf 128657893703776) (lf 18143888220177)) (node (lf 16174686381) (lf 9150688575524852891828) (lf 16174686381) (lf 16174686381)) (node (lf 14564335817) (lf 3539297) (lf 14564335817) (lf 14564335817))) (node (node (lf 936828446616682632) (lf 136904298930329) (lf 1425443) (lf 936828446616682632)) (node (lf 1026919682631073954) (lf 130307900334251) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 319511) (lf 208915598770268) (lf 319511) (lf 319511)) (node (lf 1679437) (lf 3506545) (lf 1679437) (lf 1679437))) (node (node (lf 87421443301511) (lf 68725987057693) (lf 1425509) (lf 87421443301511)) (node (lf 15637749897) (lf 139104127639757) (lf 15637749897) (lf 15637749897)) (node (lf 1532077) (lf 3522845) (lf 1532077) (lf 1532077)) (node (lf 7583965257) (lf 3506557) (lf 7583965257) (lf 7583965257))))) (node (node (node (node (lf 1204359) (lf 62128917192721) (lf 11678122000) (lf 1204359)) (node (lf 119309428007063) (lf 123709890977949) (lf 16241770610) (lf 119309428007063)) (node (lf 129204361715851) (lf 62129722695729) (lf 129204361715851) (lf 129204361715851)) (node (lf 2072757) (lf 3178821) (lf 2072757) (lf 2072757))) (node (node (lf 13745036271623) (lf 981901281160872082) (lf 15369175064) (lf 13745036271623)) (node (lf 120409073868947) (lf 15101264080) (lf 1876163) (lf 120409073868947)) (node (lf 96768768655502) (lf 16309313747) (lf 96768768655502) (lf 96768768655502)) (node (lf 1745097) (lf 3391835) (lf 1745097) (lf 1745097))) (node (node (lf 1140973575) (lf 8120901717) (lf 1597598) (lf 1140973575)) (node (lf 1368227) (lf 66528037642343) (lf 16108003440) (lf 1368227)) (node (lf 133603213615283) (lf 66528306077785) (lf 133603213615283) (lf 133603213615283)) (node (lf 1663051) (lf 3408231) (lf 1663051) (lf 1663051))) (node (node (lf 10403111059) (lf 1558296054712582170) (lf 14631067738) (lf 10403111059)) (node (lf 1035920284480454790) (lf 129758144315562) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16711622837) (lf 3293443) (lf 16711622837) (lf 16711622837)) (node (lf 14832771277) (lf 3408249) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 1597579) (lf 123709085524113) (lf 123154966773776) (lf 1597579)) (node (lf 972878684850651272) (lf 123709890928797) (lf 1597626) (lf 972878684850651272)) (node (lf 8633913990596238000266) (lf 1657386792259289136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1135009372759752860) (lf 3539277) (lf 1135009372759752860) (lf 1135009372759752860))) (node (node (lf 5033287691) (lf 14832804051) (lf 10604478492) (lf 5033287691)) (node (lf 10478164982626875817996) (lf 8634112179769926238370) (lf 123159932829786) (lf 10478164982626875817996)) (node (lf 11879702701) (lf 2007157) (lf 11879702701) (lf 11879702701)) (node (lf 1026937276964864194) (lf 3318163) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 96217938927759) (lf 8120901705) (lf 1876126) (lf 96217938927759)) (node (lf 10773348927599370633250) (lf 66528037642281) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 1482805) (lf 1693419987324829752) (lf 1482805) (lf 1482805)) (node (lf 6107521035) (lf 3359083) (lf 6107521035) (lf 6107521035))) (node (node (lf 15944596496403) (lf 120960977551514) (lf 16107462768) (lf 15944596496403)) (node (lf 12416524455) (lf 68726792478797) (lf 12416524455) (lf 12416524455)) (node (lf 1116994424494424216) (lf 3482023) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 5436432455) (lf 3506553) (lf 5436432455) (lf 5436432455)))) (node (node (node (lf 1105927) (lf 6107603027) (lf 85772107743256) (lf 1105927)) (node (lf 87421711769739) (lf 1585320401323098192) (lf 1876154) (lf 87421711769739)) (node (lf 15906218155) (lf 132506990739632) (lf 15906218155) (lf 15906218155)) (node (lf 680003) (lf 3457359) (lf 680003) (lf 680003))) (node (node (lf 11476885643) (lf 14832803989) (lf 123155772080156) (lf 11476885643)) (node (lf 10671571086) (lf 1876195) (lf 136354072559706) (lf 10671571086)) (node (lf 132503030849705) (lf 68727597867061) (lf 132503030849705) (lf 132503030849705)) (node (lf 1646665) (lf 3473761) (lf 1646665) (lf 1646665))) (node (node (lf 1187857) (lf 123709622493337) (lf 16241639538) (lf 1187857)) (node (lf 1482925) (lf 1925227) (lf 1482925) (lf 1482925)) (node (lf 2007221) (lf 1711436585663037532) (lf 2007221) (lf 2007221)) (node (lf 129207314768011) (lf 3441009) (lf 129207314768011) (lf 129207314768011))) (node (node (lf 188435) (lf 53332555816989) (lf 1597614) (lf 188435)) (node (lf 11879653513) (lf 139104396091627) (lf 11879653513) (lf 11879653513)) (node (lf 102816351084699) (lf 3490065) (lf 102816351084699) (lf 102816351084699)) (node (lf 183623408467982) (lf 3416479) (lf 183623408467982) (lf 183623408467982)))) (node (node (node (lf 11208302727) (lf 6107586579) (lf 12483493912) (lf 11208302727)) (node (lf 120407194820755) (lf 12986944727638820388896) (lf 16241868914) (lf 120407194820755)) (node (lf 97318524510351) (lf 64329148555347) (lf 97318524510351) (lf 97318524510351)) (node (lf 1859779) (lf 3424599) (lf 1859779) (lf 1859779))) (node (node (lf 918828891648401546) (lf 188022394503190) (lf 1335454) (lf 918828891648401546)) (node (lf 53328528777241) (lf 1612345848116297798) (lf 131956428636256) (lf 53328528777241)) (node (lf 11879653521) (lf 9298276040562678857908) (lf 11879653521) (lf 11879653521)) (node (lf 14027399305) (lf 3162467) (lf 14027399305) (lf 14027399305))) (node (node (lf 936845489248256140) (lf 1117012018828214424) (lf 1425571) (lf 936845489248256140)) (node (lf 1368103) (lf 130307900137643) (lf 1368103) (lf 1368103)) (node (lf 1515577) (lf 16980549853) (lf 1515577) (lf 1515577)) (node (lf 100344827939109294114947084) (lf 3539313) (lf 100344827939109294114947084) (lf 100344827939109294114947084))) (node (node (lf 83573018345606) (lf 68725718491165) (lf 1876142) (lf 83573018345606)) (node (lf 102816082665643) (lf 139104127639725) (lf 102816082665643) (lf 102816082665643)) (node (lf 1532061) (lf 3309861) (lf 1532061) (lf 1532061)) (node (lf 7584096337) (lf 3383707) (lf 7584096337) (lf 7584096337))))) (node (node (node (node (lf 1335431) (lf 132506252353741) (lf 12483428368) (lf 1335431)) (node (lf 828746454143238280) (lf 139103053766869) (lf 16644423800) (lf 828746454143238280)) (node (lf 129205167022219) (lf 62129722499121) (lf 129205167022219) (lf 129205167022219)) (node (lf 1417373) (lf 3293509) (lf 1417373) (lf 1417373))) (node (node (lf 40133852274697) (lf 1089987672217763986) (lf 128653061865496) (lf 40133852274697)) (node (lf 120409073868939) (lf 1859683) (lf 15705071722) (lf 120409073868939)) (node (lf 96218677297294) (lf 16309313715) (lf 96218677297294) (lf 96218677297294)) (node (lf 1745101) (lf 3473755) (lf 1745101) (lf 1745101))) (node (node (lf 96216999387275) (lf 6510288969) (lf 14631026778) (lf 96216999387275)) (node (lf 1400995) (lf 62129454243913) (lf 16242221170) (lf 1400995)) (node (lf 133603213598867) (lf 1693419988130267224) (lf 133603213598867) (lf 133603213598867)) (node (lf 6107537483) (lf 3424615) (lf 6107537483) (lf 6107537483))) (node (node (lf 12013723795) (lf 121510733373595) (lf 1876131) (lf 12013723795)) (node (lf 1384489) (lf 129207784521898) (lf 1384489) (lf 1384489)) (node (lf 12416524441) (lf 3326211) (lf 12416524441) (lf 12416524441)) (node (lf 15906513101) (lf 3424633) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 1335443) (lf 132506252353681) (lf 15369109520) (lf 1335443)) (node (lf 1269787) (lf 139103322218701) (lf 14631256154) (lf 1269787)) (node (lf 11879686315) (lf 132507057856721) (lf 11879686315) (lf 11879686315)) (node (lf 1515697) (lf 3359055) (lf 1515697) (lf 1515697))) (node (node (lf 10403045515) (lf 14832836821) (lf 11678220316) (lf 10403045515)) (node (lf 990878240020267148) (lf 8929260084949279064226) (lf 15369715802) (lf 990878240020267148)) (node (lf 97318524526737) (lf 68727597867123) (lf 97318524526737) (lf 97318524526737)) (node (lf 598087) (lf 3375457) (lf 598087) (lf 598087))) (node (node (lf 96217938911371) (lf 8120901657) (lf 15436333158) (lf 96217938911371)) (node (lf 1417379) (lf 136905372803303) (lf 1417379) (lf 1417379)) (node (lf 1482931) (lf 16711884985) (lf 1482931) (lf 1482931)) (node (lf 7181262859) (lf 3391851) (lf 7181262859) (lf 7181262859))) (node (node (lf 954862087519248530) (lf 120410617757850) (lf 16912769148) (lf 954862087519248530)) (node (lf 11342766217) (lf 68726792478765) (lf 11342766217) (lf 11342766217)) (node (lf 12550824107) (lf 3514795) (lf 12550824107) (lf 12550824107)) (node (lf 183623811153990) (lf 3187075) (lf 183623811153990) (lf 183623811153990)))) (node (node (node (lf 1543626759) (lf 7718215763) (lf 10604445720) (lf 1543626759)) (node (lf 102815008792731) (lf 1585320401323098144) (lf 15436562534) (lf 102815008792731)) (node (lf 1450157) (lf 132506990543024) (lf 1450157) (lf 1450157)) (node (lf 811075) (lf 3490127) (lf 811075) (lf 811075))) (node (node (lf 13624369291) (lf 16443416725) (lf 15369207836) (lf 13624369291)) (node (lf 10671538318) (lf 1941733) (lf 138553095848026) (lf 10671538318)) (node (lf 11879702673) (lf 139104664576213) (lf 11879702673) (lf 11879702673)) (node (lf 7047028807) (lf 3490145) (lf 7047028807) (lf 7047028807))) (node (node (lf 82209907429036952849072136) (lf 136904298930377) (lf 16644292728) (lf 82209907429036952849072136)) (node (lf 1876141) (lf 1630362445917470794) (lf 1876141) (lf 1876141)) (node (lf 466995) (lf 208915598835820) (lf 466995) (lf 466995)) (node (lf 981896882577490058) (lf 3457393) (lf 981896882577490058) (lf 981896882577490058))) (node (node (lf 188423) (lf 68725718605853) (lf 14631157850) (lf 188423)) (node (lf 15637815465) (lf 132507057873101) (lf 15637815465) (lf 15637815465)) (node (lf 102816283967642) (lf 3522833) (lf 102816283967642) (lf 102816283967642)) (node (lf 1712209) (lf 3441021) (lf 1712209) (lf 1712209)))) (node (node (node (lf 10134610055) (lf 7718199315) (lf 13087473688) (lf 10134610055)) (node (lf 102815008776331) (lf 123709823844560) (lf 16644522104) (lf 102815008776331)) (node (lf 792729753094504590) (lf 1666395641519816786) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 11953940565911115726914) (lf 3473751) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 918828892453707914) (lf 188021991850006) (lf 1425566) (lf 918828892453707914)) (node (lf 53328528777233) (lf 1612345848116068390) (lf 138553498501216) (lf 53328528777233)) (node (lf 16174686377) (lf 2040051) (lf 16174686377) (lf 16174686377)) (node (lf 15638143177) (lf 3309923) (lf 15638143177) (lf 15638143177))) (node (node (lf 936845489248256136) (lf 1794139) (lf 1523747) (lf 936845489248256136)) (node (lf 96218610196615) (lf 129207851638955) (lf 96218610196615) (lf 96218610196615)) (node (lf 8120639513) (lf 16980484317) (lf 8120639513) (lf 8120639513)) (node (lf 14027432139) (lf 3359091) (lf 14027432139) (lf 14027432139))) (node (node (lf 1253401) (lf 123709890978005) (lf 15436464230) (lf 1253401)) (node (lf 129204361732267) (lf 139104396091597) (lf 129204361732267) (lf 129204361732267)) (node (lf 2072763) (lf 3326245) (lf 2072763) (lf 2072763)) (node (lf 6510223377) (lf 83572547584016) (lf 6510223377) (lf 6510223377))))))
set_option maxRecDepth 65536 in
private def p1865072 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b2266c1fd03dd 0xff41e144cf8376 0x134e1f483e689a3 0xeca1eac3e907a9) (w 0x135e1f384d587d2 0xb141a344d98536 0x134626883e289b7 0x133a26ec36d0791)) (q (w 0xff41e844cf83be 0xdbe1b783ec89bf 0x49a1bac3b906e9 0x40c22044e18206) (w 0x51c00944e3887e 0x7401544e58192 0x139e26f83c2803b 0x133a274c2f50625))) (q (q (w 0x9ac15082a30456 0x58c06d44cf84da 0x96e12d808c89d7 0xec2276c1390321) (w 0x4a277c3f307ea 0x11bc2558489009e 0xdc61b883f08957 0xe52278c3b9076d)) (q (w 0x82c152439587b2 0xe8e1fe83a289e7 0x119625184650025 0x4a251c3a307e1) (w 0x63227ac48d08c2 0xe2227bc191022e 0xda61bf819f06d2 0xdfe147828b0359)))) (q (q (q (w 0x4a275c16709d5 0x284009446788ce 0xdbc1a544f9813a 0x13ee1f4839c86df) (w 0xf8c27ec3fd0731 0xdbe1b783a089ff 0xeba280c4fb0725 0xfd41f9450389fa)) (q (w 0x132c23784ea8a0b 0x36a283c17b02fe 0x132c2378489025a 0x11bc098848888df) (w 0x132e1c2819e88df 0x1254250818901b5 0x11860b1816708c2 0x2ca284c04f0169))) (q (q (w 0x143604d850b80f2 0x28c04f809b08c9 0x27c04d80128a1f 0x144e08182e48a23) (w 0xe3a28ac4ef0539 0xff41c7437186e2 0x7cc28cc3af0a2f 0xe961fa83a48a37)) (q (w 0x5ac12d451d8736 0xafc26e839e84b7 0x11d400944dd847a 0xdb41eb451f88ba) (w 0xf5e124848686db 0x10d425f82770959 0x44408d82e4886b 0xadc0f383028a43))))) (q (q (q (q (w 0xf361fe83cc8a47 0x149606880d502d9 0xa721efc3fd07bd 0x5440c6429d89ae) (w 0x149e1f1834c89af 0xf9c1ac836b07ed 0xc0615b830086d7 0xd8a294c50507c9)) (q (w 0x9441a5436387de 0x116419784568a57 0xf4e28283d28a5b 0x432297c32f0641) (w 0x43e0938125021e 0x14c606280c7024d 0x57c295410f821e 0xa76128829d0a57))) (q (q (w 0xabe06582b5055d 0x14ce01a803705cd 0x14d6018803305cd 0x2ca26fc4df071d) (w 0x294135453780d2 0x14ee07581228a73 0x49c075802301c9 0xd409340eb8246)) (q (w 0xfd41e7410f821e 0xa1c1108268879f 0x1ec03c8012850f 0x14fe05181768a7b) (w 0xe2a2a0c08f0165 0xbac1ad438b87de 0x151627e83d08a87 0xf1a2a3c2eb0615)))) (q (q (q (w 0xa040d6454987d2 0x153601a80b48a97 0xc4c18b80f705a5 0x95e12b81ac85a7) (w 0x152a189c1df0545 0xfd41cd454b84fe 0x1546127834a8a9f 0x4a291c11b0a45)) (q (w 0x64220cc41f0832 0xfc41ad455382a2 0x41b183848aab 0x55419e4363833e) (w 0x5f4148435d86ba 0x82c0d6455782fe 0xa940f282a08417 0x68c0d3825d0ab3))) (q (q (w 0x2d403280b68ab7 0xda61b480cc80cb 0x157615181bb0541 0xab22afc23106c1) (w 0x81414d42ad856a 0x158e1dc83da8ac3 0x159613781e104d5 0x159e0e381cd06c5)) (q (w 0x9ac134803703b1 0x9bc16f8176806f 0x4fc18a45698146 0x15b628c82948ad7) (w 0xb5a2b7c1fd03e2 0x140c14d457185d6 0x8541b14573847a 0x94c12b4575843a)))))) (q (q (q (q (q (w 0x82e103820a84af 0xb1412884d90699 0x14ee29d812689b3 0xeda2bbc2fb05c1) (w 0x7f418545638ac6 0x14d629a80528af3 0xa5a2bdc51903dd 0x64226ac39d09aa)) (q (w 0xaac15e457d827a 0x56411e43bf877e 0x139408a81088aff 0x12240c0842e8b03) (w 0x67a0c0c27304ea 0x22c20d43898712 0xa5c11e815d0102 0xf941d8839b0696))) (q (q (w 0x9cc1aa83f307ea 0x8c419b82370912 0x153c11e4081865a 0x2041aa807107e6) (w 0xcb419b848904e6 0xb040ad823c8103 0xff41e583990117 0x153e1db83af0772)) (q (w 0x160e08a82a705cd 0xb1415e84d10699 0xfea268c47f0906 0x13bc1aa43fb8772) (w 0xcdc2448273052a 0xc42c04585865a 0xaf22c0c32705ce 0xb140fe830909ce)))) (q (q (q (w 0x161e1dc83a089cf 0x11c4083c10709c9 0x162623a832b05ce 0xb6c238851102ed) (w 0x10fc2c4858b864e 0x11d422e83d70102 0x20624381b105d2 0xf4418481f70549)) (q (w 0xb1415e83c307fa 0x8cc15045898482 0x24084458d8462 0x4540a7816f0292) (w 0x148a0a4c32b05ce 0x95415282a106be 0xa9c268815f0836 0x2d21afc45d0292))) (q (q (w 0x160408381090a66 0x7ba083c32b05ce 0x41a2c0c2a503ee 0xd7c17c843f0b16) (w 0x11e424381b10b1a 0x11dc23a833f0102 0x1622083c45d08fe 0x11742418149054e)) (q (w 0x13ac0c8414985d2 0x52417c82a50622 0x93c20d82a10466 0x20423c81070482) (w 0x11dc0d8833f090e 0x20623f847d08ba 0x9bc083c4f9087d 0x20623a845d0102))))) (q (q (q (q (w 0xc6404680f501b5 0x574161841b05f2 0xd2c1a3852b0906 0xfcc1fa83e509b6) (w 0x161413981f706aa 0xcb4174847d08ba 0x122411b82310672 0xfec1ab4149866e)) (q (w 0x7dc0d881ef072e 0xba40a48479053e 0xcfc24381c508fe 0x8cc118832d08ee) (w 0x11e211bc3370912 0xc461eb829f8542 0xcfc1188233046e 0xce62728470846f))) (q (q (w 0x2d421f434788ea 0xd1c299803306ab 0x5fc238434785b2 0xd1c19543978912) (w 0x8de04082d9046e 0x41a1a3c1b10b01 0xcaa083c47508ba 0xce623a82330672)) (q (w 0x9aa188c2410621 0x8dc0ea8339020e 0x139a040c08105b2 0x41e23c84830362) (w 0x11dc24383d70291 0x8c419f847f053e 0x28c21f41498466 0xf641cf41d588e2)))) (q (q (q (w 0x7541354237847a 0x52611981490673 0xc241fdc5630529 0x4240c084e783fa) (w 0xb1415382e7022a 0xba422e8483020e 0x60623c800308fe 0x422275c07b0165)) (q (w 0x117419382e702de 0x17227cc2f90006 0x5f40a08049007e 0x11c40fb81ff080a) (w 0xcac153854f052a 0x11fc0d8843f09f2 0x122413982f90006 0x5241eb818105ea))) (q (q (w 0x69c040833f090e 0x11d40eb847708f2 0x5060408003034e 0x121c23f81b106bd) (w 0x6060a08149067e 0x5be195816f05cd 0x22e1cd83c50115 0x9dc1fa83f306b5)) (q (w 0x5dc04b842f0116 0x5bc153832705b6 0x12240d8843f05d2 0x11fc0c0847105ea) (w 0x2220b7c4770292 0x10fc03d80b70036 0x93c20d82a1046a 0xcfc243816f0482))))))) (q (q (q (q (q (q (w 0x11d40eb81410102 0x6e0408003034e 0x11f408385830605 0x422044c47f05d2) (w 0x41e19382e702ea 0xd6c1f983f50115 0x41c19582a70362 0x11e41eb808905f2)) (q (w 0xa1c138827f0912 0xba422e826f04d2 0x121c001847f034e 0x6c0408149067e) (w 0x22e12082a08113 0x1cc05e84d50479 0xa24275842f0836 0x10fc051826b04e2))) (q (q (w 0x11c2083c3d708e2 0x11e413f826b02e2 0xb6419581b1020e 0xcfc0a4801b0112) (w 0x6e1a1847f0102 0x20613983d709cd 0xb1404082a308f1 0xcfc134848708ee)) (q (w 0x7ac0f182e908fe 0x122417b848303ce 0x11d400d81ad05f6 0x8e200dc34308fa) (w 0x7f40d883090a8a 0xff42aa408187ae 0x2260d882390732 0x1442083c1b10471)))) (q (q (q (w 0xfbc1c240498092 0xccc155819f077a 0xc2426d82bd03f6 0xee41e883e30796) (w 0x8e41cc83a107fa 0xaf2084c1b1058a 0xf541844141858a 0x42411c81f9073a)) (q (w 0x8ea084c2c50362 0xa520a4c3b309f6 0xc44084416f83fa 0x11cc17d81eb0912) (w 0xba416a847b08b6 0x426241848708fe 0x120c16282e90101 0x8b414f847f090e))) (q (q (w 0x11f408481ad0456 0x6c109831b08ea 0x222040c33f0686 0x11fc17483d704e6) (w 0x8ac1168477053e 0xbdc24481ad0442 0xd0c19f808105ea 0x11d423e801b0426)) (q (w 0x2cc02480b68037 0xb1c1d683be8093 0x5c000857506ca 0x8e411e81cd043a) (w 0xe3c1cc84cd03e6 0xebc1dc83fd0796 0x7f40d88295076e 0x22628182948103))))) (q (q (q (q (w 0xe1c0cf4109847a 0x7c428c829882eb 0x87410a85668303 0x7bc11c82c90032) (w 0xe3c1cc82bd0582 0xebc1dc83fd0796 0x6c414a8109076e 0x67e28d829a8033)) (q (w 0x9ba0fcc3b90751 0x15b426640a7814e 0xb8401c81d683f7 0x504241423585c6) (w 0xd84244414188fe 0x64143c27104e6 0x6623d845b08e6 0x10429e854d05c9))) (q (q (w 0xd1c0f98049038a 0xa9420d81f70422 0x11d422e8241049e 0xd32024c1b1034e) (w 0xe4c02482898afe 0x10fc23883e3073e 0xf1c1fe83d907d2 0xa9c0a083c30792)) (q (w 0x69c23a825f046a 0x11fc24182c50362 0x11dc13f83388093 0xcfc2438049053f) (w 0x23c13140498036 0x1040228575016a 0x7bc0f981cd038e 0xf641f483a70726)))) (q (q (q (w 0x36a160c3c9078e 0xc542b5813b02f2 0xb0415e82c38586 0x11cc126808b04e2) (w 0x11f423d845d08b6 0xe7c14442c18362 0xf241fe83d907c6 0xb0c0d882bd0786)) (q (w 0x11f422e84710582 0x97c11a82a7087e 0x69c19f848708ea 0x83c0fb8405053e) (w 0x11fc23e804905a6 0x8da024c01b067e 0x50426883c902b2 0xa8c11782a48283))) (q (q (w 0xa261538018846f 0x97c23a823503fa 0x121c23f801b0906 0x12423c83d7034e) (w 0xa2411a429f867e 0xb4c0fb825f08ea 0x11fc00d847d053e 0x11e41eb81a7090e)) (q (w 0x7ea144c33f0092 0x71413881b103fa 0x120c0ea826f04d6 0x11e423f833f07ae) (w 0x7ee14484770092 0x9c414a81b10af5 0x754137826b038a 0xa7e19f83d708ee)))))) (q (q (q (q (q (w 0x11fa15ec0670165 0x7ec16981f7053e 0x11f402484790512 0xa92024c33f0036) (w 0x7ee120808b03ca 0xa9c17081e10625 0xdfc1b041418282 0x6c40fd81408513)) (q (w 0xb4a14fc47f03f7 0x121c00d829f0416 0x11d402481ad067e 0xa1c040429f88fa) (w 0xb5423d845b08e6 0x20623f848303b6 0x20423b81d50ac9 0xa9c00c84768103))) (q (q (w 0x77c0f282e104d2 0xf5c04082d303ee 0x1240d6829f08f2 0x6c18d847508fa) (w 0x6619f848708fe 0x6b2024c1b103dd 0x11d423e858d03f6 0x6419f848708fe)) (q (w 0x163410540818036 0x11d423e808105a6 0x20600d8019067e 0xfa41c981b10999) (w 0x71419684db07ce 0x10bc13d829483b7 0x10fc1fe8099075e 0x6c413581ef071e)))) (q (q (q (w 0x12240e2847503ae 0x77c0d683370466 0x76c24182d303ee 0xe4040847907ae) (w 0x6419182e305c2 0x11fc00d847508fa 0x661a1833f090e 0x72040c19d055d)) (q (w 0x32c156401d81de 0x76e0cd822481df 0x52a0f2c2b90675 0x31c086414b8192) (w 0x42e063810a821b 0x89a0ebc19903ad 0x314072419b8336 0x7ee15c833c81cb))) (q (q (w 0xc0a0ccc19903b1 0x8cc1ae41d9856e 0x7460c981d0844b 0x3aa061c0c30555) (w 0x64c2b340eb8a62 0x89e0ca85748327 0x332000c3670001 0xe340ee40cd86fa)) (q (w 0xa1e1c1837683bb 0xdea14fc38306f1 0xeb40ba42ab8706 0x61c0800082eb) (w 0x4a062c0c50025 0x31c00940cb8196 0x3260648012818f 0x4a067c0cf0025))))) (q (q (q (q (w 0x11b400942ad887a 0xb062358012855f 0x36a009c4030025 0x2c06d4007800e) (w 0x3e00780da8017 0x30a06dc46301b5 0x119a061c2b1032e 0xae41124197894a)) (q (w 0x32e0ce80ca844b 0xab206dc4a501b5 0x12a4157419d888a 0xabe25382c0855b) (w 0x8d2009c4090025 0x11d40d68221064a 0xac600c801b08fa 0x916126824502e9))) (q (q (w 0x6c4169808b0281 0x121c17081df03c2 0x11fc158833f064a 0xd0c00c801b08fa) (w 0x1260e580488037 0xba417582890911 0x11f423a82c50612 0xe420a0c01b0902)) (q (w 0x7dc02441df874a 0x2c00380c883c3 0xa2627f823a849b 0x91406642b18696) (w 0xcd417782ed01ce 0x5ec1ac835b0016 0x1c400f8053047a 0x120c05980b5041e)))) (q (q (q (w 0xf441328141011e 0x145c1d2850509f6 0x6c402483910726 0x11cc23d847d0396) (w 0x11dc19f848708b6 0x8dc0fb801b0902 0x11d423e81ad087e 0xcac23880e7828a)) (q (w 0xa2c11682330912 0x6b423f80ef04e2 0x50600d847508fa 0x11c423b827701cd) (w 0x5160bf848881cf 0xcac0be842f01ce 0xa84238822b0462 0x6b400d80ef08fe))) (q (q (w 0x39e0a0847508fa 0x9fc110801b006d 0x39c23a847d035a 0x8f428081f4806f) (w 0x2cc05a80710082 0x5c4112832a81cf 0x90428681db01ce 0x15642ad843f08e2)) (q (w 0x72c19f81a701de 0x6c400d848108ee 0x39e23f8475006e 0x152411e815b057d) (w 0xe4c16281b109f6 0x90410381e10906 0x11fc07385590546 0x11dc01b833f090e)))))))) (q (q (q (q (q (q (q (w 0x133a00dc01b0902 0xa0423e847503aa 0x2d200dc0370036 0xc40854037811e) (w 0x39e05a817702f6 0x42e18583d306ad 0x2c00780070a3d 0x56e00280a88283)) (q (w 0x6a103c3cf05ad 0x11d411a401b8686 0x8c60ef8260845b 0x7860e5821b03c2) (w 0x8ea122c4a304c5 0xd6215fc2630a3a 0x1224160c32f04e2 0x11f40d6828b090e))) (q (q (w 0xb0e00d848508ea 0x10fc238822d01cd 0xc8404782a70286 0xe8c1ef8263063e) (w 0x9c429182c307e2 0x121c244832f0436 0x6b413f84770516 0x6c242847508fa)) (q (w 0x11d423e81ad046e 0x8b603982b08287 0x2cc05a801f0a69 0x72c153843f0902) (w 0x98c130831f011e 0xd641f883a307be 0x9c4107821b065e 0x50c11b848908ee)))) (q (q (q (w 0x6b413f828b090e 0x6c242847508fa 0x72c10383908287 0x120415482eb0092) (w 0x148c23b8475046a 0x7dc24284830912 0xa2c23f8081046e 0x11d423e81ad04fe)) (q (w 0x7e41ed40498036 0x50c1a0804883f3 0x5940b481408093 0xbe41a8820788fa) (w 0x7842408235061e 0xd0423f847708ea 0x20413f8271046e 0x8cc11780490682))) (q (q (w 0x50c23a847d035a 0x762024c01b090a 0x1241504115822a 0x78601080c48287) (w 0xcbc107c15f0459 0x904243821b072e 0x6b40a182550836 0x6c242847508fa)) (q (w 0x8ce1b5834a845b 0x8d60d981af0325 0x6b40a1822b0671 0x11dc024847508fa) (w 0xbc41b44049845a 0x94c0a1422d85e6 0x11d423e81ad0092 0x50e12982a08093))))) (q (q (q (q (w 0x7961b0815503c9 0x157a0a0c47d0281 0xcbc1ac422f845e 0x9561a1847e84a7) (w 0x7bc01680170001 0x78c0cc401783e6 0x6b4110801884ff 0xb82110c47d08ea)) (q (w 0x742153c2f703a6 0xb60f981ef005a 0x7461ac84ef052d 0x7ea0a4c149052d) (w 0x53c0a541fb834a 0x6fc274414f82ee 0x1ac0cd41bb8376 0x82c151406b84da))) (q (q (w 0x6fe16282548337 0x4520f2c2ff03c9 0x45617082e703d6 0xb6016838b0995) (w 0x7ca0f5c24b0835 0x90c14a42558362 0x5ac0c8427984f2 0x1ae03582688547)) (q (w 0x122134c1d30aed 0x41a024c1a5034e 0x158c18541078436 0x88c052826e8553) (w 0x88e1a28308814b 0xbd40dd822f0359 0x8be0a381768377 0x792158c58707c1)))) (q (q (q (w 0x86c11d41e5834e 0xb2610d82388587 0xb4e197821b041d 0xc3216bc37f0541) (w 0x5e40a042d987f6 0x90408342e582f6 0x85c01642e9890a 0xb1c17481b10472)) (q (w 0x11cc23d834108fe 0x122417582f10482 0x1582016c1fd090a 0x11c211cc2050552) (w 0xb418642a985ca 0xed428b84fd06da 0x2fc14b8239075e 0x11c40be842f04f6))) (q (q (w 0x644094813d080a 0x122412081fd0552 0x2fc217402d8906 0x9ec05f81d08473) (w 0x11e419f802c83a3 0x5f4238402d869e 0x5040bc84708553 0x744202813d058f)) (q (w 0x45c19782a9085e 0x101410282d883a3 0x504217813d04f6 0xb14238817902fa) (w 0x744242834308fe 0x9040c881170252 0x746241848708f2 0xdb40fec1fd0619)))))) (q (q (q (q (q (w 0x574120834d07d6 0xba6197823285b3 0x13c41ad83070529 0xb641f283ed0a0a) (w 0x9ec0ae8241069a 0x9ec1748485037e 0x57412082a9085e 0xccc1168578837f)) (q (w 0xd2c16682cb066a 0xecc1b684d3069a 0x116c239847b076a 0xd6c182834c85b3) (w 0xecc28284d305b2 0x74216cc16f0762 0x120c0168487037e 0x8b2016c4790912))) (q (q (w 0x7f20dfc3350666 0x3a6166834d01d2 0x58616681610699 0x45c1a880f7058d) (w 0xb2c18640f78322 0x3a40df41d18406 0xcb407b848703a2 0x1414269835906b6)) (q (w 0xed41d883b306da 0x4a422d847308f6 0x10ba074c16f0322 0xf5a0b7c27b0552) (w 0x14141ac832d01ee 0x8e20dfc16f0762 0x814238829902fa 0x5540a0813d080a)))) (q (q (q (w 0xf5c0c8811701ee 0x120c0b780e9037e 0xb601684790912 0x3a6238817b040d) (w 0x57407482d9090d 0x7aa07bc48302de 0xb407b83d702d6 0x8b2016c4790912)) (q (w 0x49207bc2cb059a 0x8ac0ed416f8096 0x746144834c837f 0x75a0edc4fd0a4d) (w 0x75e17382e303c6 0x3920f5c1670321 0x38409040f181e2 0x81428a854283fb))) (q (q (w 0x19e03380c88407 0x49a066c12b0199 0x762095c0c7018a 0xc5c24d42058236) (w 0xc004807c840f 0x8b629483568457 0x2aa11cc3430965 0xb9a036c09100da)) (q (w 0xc32048c2e303c6 0x81417141e38402 0x4b400342058122 0x143422642898262) (w 0xb1e00784950553 0xa8413280850a81 0x6ac21b855704ee 0xb360be825f0352))))) (q (q (q (q (w 0x2c00380c70241 0xb3422642d981b6 0x1c06282d8859b 0x141c16682d98016) (w 0xb360b3816301b6 0x1254005800709e9 0xb6606d82d885db 0x131c05981710655)) (q (w 0xa8412981bf010a 0x113421b855704ee 0xae40d481ab0992 0xe8c1f882d9056a) (w 0x5040b5825f059a 0xb1c176817d0a0e 0x65a042c16302ce 0x2cc05a807b009e))) (q (q (w 0x5c6257844d0146 0x674063853f08c9 0x5c4005824d000e 0x50416382ed010a) (w 0x2160b3816301b6 0x1ec0dfc04f09e9 0x2da126c0b3016a 0x13d215ac07b00a2)) (q (w 0x93415a82b98142 0xbbe04e850a859b 0xbce22082cd859a 0x77e13281df03e1) (w 0x7de0fb8201040d 0x7140e585210931 0x9dc04781f703be 0x118421884070166)))) (q (q (q (w 0x13c02684f500f2 0x123c15a81230082 0x46c23882f30882 0x7de0bd81870222) (w 0x130c15a800b055d 0x2c065420788a2 0x48409182b70042 0xade081851305ce)) (q (w 0x81c16c81cb02e1 0x11320b8c1c5056e 0x4040058123009e 0xb1c0b882ec840f) (w 0x58c0fb80850282 0xad4226408582ce 0x65c16c4171800e 0x3a0b8c171040e))) (q (q (w 0x7820b8c1710552 0xbe0918121005e 0x59c0b1817b02e1 0x5c40bd814082e3) (w 0x11c40b8c16702c6 0x934285844083c3 0x1414129849c83ef 0x4841d880e50686)) (q (w 0x101c0ff80bf0532 0x11040028123009a 0x7dc246802f04f6 0x11040c381110862) (w 0x7dc00782ec83ef 0x12542488461093e 0x58c042817103c2 0x2160c7816702d6))))))) (q (q (q (q (q (q (w 0x6720b1c00f05b1 0x5ae22680070016 0x72c2a384df03e1 0x3c0b541718402) (w 0x8b41a4416b889a 0xc020c7c2eb058a 0x67618a831903ce 0x2e603c809b0171)) (q (w 0x6060ff81cb0301 0x78607980ed0241 0x66613785650331 0x79e07f82fd05c5) (w 0x7de13982750871 0x81e21780bd0835 0xc62116c20109b1 0x7fc0cf420b8416))) (q (q (w 0x936060822c833f 0x3a0dfc051037d 0x145c0f84275892a 0xade17a83148553) (w 0xb2c2a381750199 0x13c00940cd82c2 0x7c20b0c051009a 0xa720bac5170326)) (q (w 0x7d214ec1ff04f6 0x9ec25b41f58462 0xba20fbc1f70866 0x1224243848504ee) (w 0x15641484231885e 0x93c16942c78542 0x9dc12082be8597 0x23c04b842f058e)))) (q (q (q (w 0xb4e024848904be 0x23c15f824b08f2 0x25c217848904ee 0x17c0f4803e85b3) (w 0x6e40c941e980b2 0xe8c041823d04ca 0xeec1d7829f09fa 0xafc14b821d042a)) (q (w 0x11ec0ae824b040e 0x21420d807308b6 0x75423b8097011e 0x26c04f851f002a) (w 0x155c2ae4083887e 0x1240ea801b0346 0x86c0bf82d28373 0x106c03981b9090a))) (q (q (w 0x11e40ea8477010a 0x512041c43f0106 0x11dc217808304ee 0x20e21f81d5012e) (w 0x15ac148855d0059 0x6416d81a3034a 0x8bc19680e70656 0x9dc07c82310466)) (q (w 0x12240a08069049e 0x1f40338487085e 0x5f40bf817b02f2 0x2d4115801f01d2) (w 0x11d421f815d0166 0x97c04180850836 0xba419584848033 0x14e42b48271044a))))) (q (q (q (q (w 0x122403480e7049e 0x5fc03e8067090e 0x2d4115801f01d2 0x20c00c84770166) (w 0x57404284750836 0x93c1744019887e 0xc40a7408382be 0x15f402940e98a3e)) (q (w 0x7c00c80e90012 0x50421f80b3016a 0x7ea074c17902f6 0xb7c110832b067e) (w 0x294117856501ce 0x2960598069028e 0xcc0bb8329014d 0x3a4052851f0062))) (q (q (w 0x2cc05a801f02f2 0xb92019c17f087e 0x640c88053027a 0x2cc21f405386aa) (w 0x29400f80b4814b 0x96403e40a5887e 0xb1c0bb814b0036 0x2d4018802d0092)) (q (w 0x6421f8191027e 0x29402980090066 0xb940bc817f02fa 0xc32019c43f0166) (w 0x145c1ed81f3036e 0x9c02b837306ea 0x11ec11340278402 0x14e0e381cd08b6)))) (q (q (q (w 0x2ac1ac82290325 0xe8c15583f100da 0x9c02982630756 0x77c043841b0176) (w 0x9dc024820100de 0x116c217802d080a 0x10fc05b804108f6 0x11bc094801508ee)) (q (w 0x77a013c4830322 0x9dc10e82150326 0x116c217841b05b2 0x11dc04b808f08f6) (w 0x26c28f80150146 0x11bc21f8033013e 0x4f4013807b00e2 0xb940c880f5027e))) (q (q (w 0x25c051817f02f2 0x26c28f8019011e 0x12621f8033013e 0xec0ee82ab0159) (w 0x854113819305e2 0x9dc02180bb043a 0x10bc202841b05b2 0x54024847b08b6)) (q (w 0x1ec038848308de 0x4fc09e8477004e 0x5e4172819101ea 0x23c04b80a302fe) (w 0x27c04d851f0032 0x120c100843f0066 0x64409e8405027e 0x121200ac2e50032)))))) (q (q (q (q (q (w 0x106c16c801b0436 0x1c400a81b5005a 0x4fc23b802700f6 0x28c0bf817901ea) (w 0x26c28f808f012e 0x4f421f8033013e 0x5617280190322 0x1a00cc173023d)) (q (w 0x4c409684c502f2 0x7e418540078272 0x72c175820104ca 0xffc0938103084e) (w 0x640948137000e 0x1054215802304ee 0x2dc04780a30842 0x5402880b5056a))) (q (q (w 0x5e4144400782fe 0x105c0428191089a 0x642003c015000e 0x5e40b54019810a) (w 0x6400dc131025a 0x2d200cc015082e 0x36c0954027813e 0x644098812d02f2)) (q (w 0x21405c8015004e 0x36c0648176805b 0x4b4098811d02f2 0x12aa019c191009e) (w 0xabc01dc17102fe 0x4e408e82ad03ae 0x28c28781910252 0x2140b080cb0066)))) (q (q (q (w 0x143400a804f0082 0x5e4007402d805a 0x602019c12d0262 0xdc40f84049817e) (w 0x10a4029c2010a86 0x108c2ad8301062a 0x108413b81cb0092 0x10ac02080690332)) (q (w 0x5dc08180b3084e 0x5fc00780f902d2 0x644027815102f6 0xffc212809b0066) (w 0x19c0594033809a 0x13c20c809b0066 0xb420a841f002a 0x2d2019c0070032))) (q (q (w 0x9c20c40498136 0xcc0038019005a 0x5f400c80330092 0x14403e80b2800f) (w 0x2d4003807f002a 0x138401180b68033 0x32c0eb402780a2 0x49a013c103004e)) (q (w 0x2dc011817300a2 0x9c1578051005b 0x64051809f002a 0x1440168018804f) (w 0x1fc03e402d802a 0xea019c02d000e 0x4c15680b70082 0x5409481370272))))) (q (q (q (q (w 0x28c0168465004e 0x4e0198019013e 0x5ec0bc81e102c5 0x27c0cb819102e6) (w 0x5400c802d0026 0x66200cc0490027 0xa42013c0090a6e 0x10d2016c1a3034a)) (q (w 0x72c029403383ee 0x12ec25e840d097e 0x8e4258403b8082 0x15cc25a81b10106) (w 0x7fc039824b02d2 0x12dc20580bb001e 0x602024c433095e 0x6cc0ba40538182))) (q (q (w 0x67c10a83af035e 0x92c0ff8149052e 0x14c23484c100e6 0x104a029c0610182) (w 0x92c2b780f9033a 0x104420781cb001e 0x1572024c04900a6 0x84411b402d805a)) (q (w 0xc0418a802d035a 0x67401d40538ab6 0x3c07c816900a6 0xd3c150403b8022) (w 0x6ac25c816d0aae 0x1c03f80d30352 0x26c081802702f2 0x6408e81910026)))) (q (q (q (w 0x14c2564067802a 0x3c01d80f902d2 0x1c03f804900ce 0x5fc02680410022) (w 0x9c0bc817d02f6 0x644009809b0206 0xee00a8019023a 0x3c07c816900a5)) (q (w 0xec0fb803300ce 0x40c08e80270322 0x134008800700fe 0x5f40bd809b02fe) (w 0x54009801902f2 0x6415e81768033 0x642009c0130136 0x134c2a8401982d2))) (q (q (w 0x114c175835707ee 0x7840818451033a 0x57c22c84550a5a 0x113a019c0f908ae) (w 0x74201dc18f0686 0xb141098073049e 0xd0c077844f0656 0x674229803b065a)) (q (w 0x11640f0810308a2 0x139407c845702be 0x5e40b580190066 0x1c009817b02fe) (w 0x440048005002a 0x4c00a801b0322 0x484081819c8023 0xc240e480cc8093))))))))) (q (q (q (q (q (q (q (w 0x4c00d801480a7 0x5ac06f816e8037 0x111407e8101018e 0x12c02380c480cf) (w 0x111403381230242 0x114427181fc8097 0x9ec1168203089e 0x7c2033c0bb04a2)) (q (w 0x145c1b684d300a6 0xbac1f883f907ee 0x133c22340538402 0x1134222827104ee) (w 0x804111805280db 0xec0208333066a 0x112c221843b024a 0x150c1fc836d05d6))) (q (q (w 0x40c0b9845100da 0x48422b845902ba 0x11640ae80670892 0x100201dc45701da) (w 0x124229803b0096 0x6407680f90066 0x5fc0bc816b085a 0x6c0c8817b02fa)) (q (w 0x5400380130022 0x82410681ac800f 0x7c01181248023 0x494018810c8027) (w 0x3b406881e1002b 0xb3c18a401b81e6 0x8e127820e803f 0xc624f824f0839)))) (q (q (q (w 0x133a019c36d03c5 0x6fc220403b850a 0x12e13a82ec8093 0x3da013c09d004d) (w 0x2ec14e40538566 0xb24197836e80cf 0x1be001815a80db 0x1372017c035005d)) (q (w 0x76c11e40358362 0x15a03fc1b1058a 0x2da012c025008a 0x2440ec4057809a) (w 0x3c095408385c6 0x4c406d82890016 0x1c220400b825a 0xd61278034810f))) (q (q (w 0x2462a183d30a8d 0x94a04bc24f0585 0x86c04dc277048a 0x28e1008090813f) (w 0x12a052c0070839 0x13405a40a78312 0x2b608281228157 0x56070801503f9)) (q (w 0x66a05cc02101e1 0xadc00d40bf8286 0x95c27940c581f2 0x31609a80c48193) (w 0x7a066c2d10359 0xa200fc11b022e 0x4bc09140db8386 0xe416e827e81cf))))) (q (q (q (q (w 0x3a610b83628073 0x11c2077c11b0629 0x7fc15440f1800e 0x45403540f3875e) (w 0x1072035c1a703a6 0x4ec07740f58496 0x1740de802a81df 0xa9c035402b80b2)) (q (w 0x101c060841c80b3 0x78c26f825480bb 0xa9411b825c80d7 0x10c2060c55b0422) (w 0x1aa07bc48f04ee 0x924248406b8402 0x4c40c840fd893e 0x11e02380ac8203))) (q (q (w 0xaa041c0c70105 0x522056c1230226 0x9bc136821304e2 0x3a610f80e88207) (w 0x20e06580cf0105 0x16c02f8119007d 0x17e076819080b7 0x32e0c8852509ad)) (q (w 0x33e2a9801902c5 0xa92079c0f30531 0x59c080410d841a 0x456071816e8227) (w 0x45e091802101c9 0x4660b4816502c5 0x2e609080b90245 0x484010834101c9)))) (q (q (q (w 0x13c414a40218246 0x47e003849c8237 0x3ca004c009005d 0x1404083402f83fe) (w 0xcbc2a840f384aa 0x45e08b81208257 0xb5a090c28f03c9 0x13cc16b410d821a)) (q (w 0x39e07f80e6826b 0xe2209dc04d0249 0xb0a09ec243048e 0x4fe125829b0a06) (w 0x49e093853b01c9 0x107424e8073027d 0x7ca09fc48f0922 0x1cc11e41418402))) (q (q (w 0x33410541438496 0x260068008819b 0x3a2006c26900b1 0x3440564059832a) (w 0x3fc08b40ad825e 0xe8c0f6826081d3 0x33208bc2730436 0x86c01140cd851a)) (q (w 0x1254246837e825f 0x36e07d80da828b 0x3a07dc51d04c5 0x13d2007c183030e) (w 0x51e05a850900a2 0x2c20a4c503020d 0x1ee028807b00de 0x55c16182b10a5d)))))) (q (q (q (q (q (w 0x46a058c21b02b2 0x1b41f183ed022e 0x3f419780b10696 0x1b61398293093e) (w 0x125c1a1849d0682 0x1dc11f40b1800e 0x90c12384fb0326 0x1de12a80f30726)) (q (w 0x1340fa840703fe 0x6c4249845f0082 0x1dc0fa40f38436 0x64a03bc21b0362) (w 0xe941d7826104f2 0x45e13983910a2e 0x64c09e814904f1 0x6c408b81ef038e))) (q (q (w 0x22408341178436 0x10c0008117048e 0x9cc0ff8077008a 0x101c09b80ce8003) (w 0x3cc09380ff0002 0x9cc078808700da 0x124c22f80b10576 0x18400284950916)) (q (w 0x49402f80e48087 0x1160028137009a 0x107407a80730211 0x145c00b83c080bf) (w 0x153c08483af0186 0x3f200bc1b1052a 0x101c0ff8017067e 0x184021849d008a)))) (q (q (q (w 0xa4c07882d5010e 0x122c22f82bb04e6 0x36c1a840438162 0x54c0aa807b011a) (w 0x3f4151800b0306 0x5a036c4950482 0x1b408480750002 0x1540ff805f010a)) (q (w 0xa4c16a808704be 0x122c249845f04e6 0x10c02480b10362 0x154c025400181e2) (w 0x11c09284f501be 0x4203813701ce 0x1c07880430092 0x27c12d849e8003))) (q (q (w 0xa4218808f00fa 0x41429d8095005a 0x2c05b8153026e 0x2d403284f50012) (w 0x1c24a8491010e 0x3c41a9825f0002 0x86402980328013 0x94c04d810b07f2)) (q (w 0x804245845f065e 0xd0c004849c802f 0x60c0374009800e 0x125400480130512) (w 0x3c400380b7016a 0xa22004c08704be 0x31c05480130306 0x19400480eb020a))))) (q (q (q (q (w 0x123424a80b5016e 0x21c12f80f1000e 0x126c162806a8013 0x2ba014c1290272) (w 0x1fc031849b019a 0x24c039803d0166 0x5b420e80310ab6 0x5740428525031a)) (q (w 0x125c01481910aa6 0x125419f8343093e 0xce2038087091a 0x127404282cb0839) (w 0x13402780490066 0x12440048041010e 0xd4c0788001000e 0x2cc03c80c0807b))) (q (q (w 0x3dc0168017011e 0x12c007814d0862 0x4e4098812d0936 0x127c01e81910252) (w 0xcc24e8407092a 0x21c026804f0092 0x1c24880090082 0xd4c12f80f10002)) (q (w 0xd0404081d6801f 0x5e027825f023a 0x6408c80ff0041 0xcc00780170322) (w 0x104026804f0092 0x1c24a84910012 0x3c41a980870002 0x44400f80b88003)))) (q (q (q (w 0x4b408880208013 0x3e0b481650096 0x61c27b401781e2 0x7e00b835301aa) (w 0x101a010c1010095 0x64409481370146 0x7c010818301ee 0x97c00b84ed0936)) (q (w 0x5e000849901e2 0x60c07b803704c9 0x151c02083d10746 0x12c203820102e2) (w 0x4a4098812d026e 0x3c4043825f0322 0x7e00084990396 0x3c400f84ed0935))) (q (q (w 0x6c2a98162803f 0x127200dc4950272 0x1fc24b82cb0686 0x574292801b0936) (w 0x127c20e80730062 0x5c04280f10002 0x6ec09a4001803e 0xa04064854a802f)) (q (w 0x48400b401b817e 0xd0c08f40178682 0x25404980c6803f 0xb619f811e8043) (w 0x1282019c28304d5 0x7c2000c48f0002 0xc6c0404037846a 0x3618d800c807b))))))) (q (q (q (q (q (q (w 0x5a021c31b027d 0x41409340178636 0x4ea001c003009e 0xea027c0e10266) (w 0x5fc24b40538132 0x17602e849080ab 0x15c026822b00b5 0x43400881c101e2)) (q (w 0xa3c145818b06fe 0x34c0bf804a8023 0x51202bc18901b2 0x15c00881a102fe) (w 0x2ec0bf84068023 0x16e0bf843080af 0x2940c5801100ae 0x440bf84408023))) (q (q (w 0x62c05e805a8023 0x15c0bf849080af 0x12a008c0a50022 0x6140c484710226) (w 0x460bf801100af 0x16e10d80fb0585 0x101c20e832f00cd 0x127c25084310922)) (q (w 0x8e197802280bf 0x7a401f81a30039 0x45409280ad0056 0x9ac28282c0803b) (w 0x8c095821307ca 0x8e24f841d02be 0x1242015c2ef028d 0x9c400881c5005e)))) (q (q (q (w 0x1a4135826f0066 0x2cc0a38041080e 0x8c25080b50156 0xa6a008c4710056) (w 0x101c248805d03fe 0x5041008036805f 0xebc01780170936 0xe7c27e8331072a)) (q (w 0x10740188097025e 0x101c038806100f2 0x2ac05981470082 0x117c2498495016a) (w 0x123c000849f091a 0x1c23883410022 0x4c0c2800a8023 0x12427a805f016e))) (q (q (w 0x10c04e80a10132 0x1254203805d03fe 0x8400e400b8922 0x13c08a80470246) (w 0x1282009c137009a 0x16c247828305d2 0x23c060855d04e2 0x10740af80730062)) (q (w 0x264065401d893e 0x7409c80170002 0x123424a80130016 0x4e04e82b88017) (w 0x408981850095 0x4400582b50026 0x4600384710682 0x34c06c80070095))))) (q (q (q (q (w 0x7601d801781ae 0x14a00dc0170035 0x3440744017802e 0xbe04284ec8043) (w 0x154c0c880c50095 0x32a019c1390312 0x5e09c801b002e 0x13401c805d0205)) (q (w 0x63409283150132 0x34407680f903c2 0x124407a80870002 0x5b400480ee8037) (w 0x644039801b0096 0x5c20e81390aa6 0xbc24680330002 0x260788007010e))) (q (q (w 0x61400bc1310095 0x1fa00dc1890322 0x1074018815f00e6 0x12c02a813103d6) (w 0x21c24f81890022 0x5fc004849b08e2 0x640254011830a 0xbe0bf84710042)) (q (w 0xf401781e7002d 0x11c40c280110682 0x4b400b401182fe 0x64053401788e2) (w 0x15200cc17f002e 0x57c039807f002a 0x12c0f5841d0062 0x5c00c849f0312)))) (q (q (q (w 0x5fc004849b08e2 0x11c400d81510022 0x73c02c401182fe 0x8f418e81af0ae2) (w 0x9415082410476 0xa1c27e83cd0922 0xf44138827d04f6 0x151c048810b07ba)) (q (w 0x1284249845f05d6 0x126c10080730022 0x124200ac0bb0012 0x13ec0a1823d0116) (w 0x71413381ef0726 0x76408e82e1016a 0x125c00682050362 0x5424c8341007a))) (q (q (w 0x101c0c182010862 0x4a40968137002e 0x2424d84710322 0x1cc04380110002) (w 0x2c011400d883a 0x4400084a108e2 0xc403f8497010e 0x127c0af80090936)) (q (w 0x43a005c41d00e6 0x274009804901c6 0x2c00ac02308e2 0xc40af807f092e) (w 0x2424d800d093e 0x21c00880010942 0x125a006c41d00e6 0x127c018807f002a)))))) (q (q (q (q (w 0x425080090936 0x107403980870022 0x11c4007800d02ba 0x84025400f801a) (w 0xd040b28169002e 0x11c4006800f0016 0x21c2388001059a 0x7c005c0070022)) (q (w 0x11040028146801b 0xd2002c00708e2 0xb406e849f058a 0x126c20e8073021e) (w 0x2c00684970012 0x14238844100a2 0x110423882b5000e 0x9c0a34005800e))) (q (q (w 0x4c003844108e2 0x1c0008441000a 0x32c0208028800b 0x934248801d016a) (w 0x11420e840702be 0x126c00980830056 0xc24b848d0012 0x14016849f001a)) (q (w 0x2c000844108e2 0xc403f4001800e 0x1074038815f0007 0x2424d82b5016e) (w 0xb424f800d092e 0x110400080510016 0x127a000c00708e2 0x574004849b0006)))) (q (w 0x15c20e801b00e6 0x11c4005801f00aa 0x12a001c001000e 0x6c001816502d2) (w 0x1c23880010312 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1865072 : (runProg 5 (evenMask 217) (s1865072,get4 s1865072 0) p1865072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  intro h27 h31 h39 h43 h55 h59 h61 h80 h91 h94 h95 h96 h107 h123 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u31 (R u27 Z1566 27) 31) 63)
  have u23 := (R u63 (R u31 (R u27 Z1571 27) 31) 63)
  have u15 := (R u63 (R u31 (R u27 Z1572 27) 31) 63)
  have good : Claims4 f s1865072 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u39 Z2021 39),(R Z3897 u15 15),(R (R u1 Z18 1) u2 2)⟩,⟨Z571,Z2357,(R Z4029 u23 23),Z571⟩,⟨Z1063,Z2804,Z1063,Z1063⟩,⟨(R u94 Z1536 94),Z3613,(R u94 Z1536 94),(R u94 Z1536 94)⟩⟩,⟨⟨(R u65 Z126 65),Z2096,Z3930,(R u65 Z126 65)⟩,⟨Z659,(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z4064 u29 29),Z659⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2935 u59 59) u61 61),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u98 Z1730 98),Z3722,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨Z300,Z2223,(R (R Z3965 u15 15) u29 29),Z300⟩,⟨Z795,(R (R Z2620 u55 55) u59 59),Z4143,Z795⟩,⟨(R u96 Z1228 96),(R u127 (R u123 Z3049 123) 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u98 Z1840 98),Z3774,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨Z406,(R (R Z2297 u47 47) u61 61),(R Z3986 u29 29),Z406⟩,⟨Z950,(R (R Z2747 u119 119) u125 125),Z950,Z950⟩,⟨Z1414,(R (R Z3224 u125 125) u128 128),Z1414,Z1414⟩,⟨(R u98 Z1936 98),Z3840,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2052,Z3905,(R u65 Z28 65)⟩,⟨(R Z613 u80 80),Z2362,(R Z4033 u23 23),(R Z613 u80 80)⟩,⟨Z1070,(R (R Z2880 u55 55) u64 64),Z1070,Z1070⟩,⟨(R u96 (R u94 Z1541 94) 96),Z3641,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩⟩,⟨⟨(R Z190 u66 66),(R u34 Z2137 34),Z3936,(R Z190 u66 66)⟩,⟨Z669,Z2499,Z4096,Z669⟩,⟨Z1182,(R u123 Z2954 123),Z1182,Z1182⟩,⟨(R u98 Z1740 98),Z3739,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨Z331,(R u43 Z2229 43),(R Z3972 u15 15),Z331⟩,⟨(R u82 (R u65 Z864 65) 82),Z2655,Z4150,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1282 u91 91),(R (R Z3093 u59 59) u64 64),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u39 Z1855 39),Z3789,(R u39 Z1855 39),(R u39 Z1855 39)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2323 u111 111) u125 125),Z4007,(R u65 Z447 65)⟩,⟨(R u18 Z981 18),Z2753,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u96 Z1438 96),Z3328,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u98 Z1944 98),Z3861,(R u98 Z1944 98),(R u98 Z1944 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2060 u103 103),Z3913,(R u65 Z32 65)⟩,⟨Z625,Z2380,(R Z4056 u29 29),Z625⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2901,(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z3682,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z2157 98),(R Z3945 u29 29),(R u65 Z232 65)⟩,⟨(R (R Z771 u80 80) u95 95),(R u34 (R u18 Z2551 18) 34),Z4127,(R (R Z771 u80 80) u95 95)⟩,⟨(R u96 Z1213 96),Z2968,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u43 (R u39 Z1763 39) 43),Z3759,(R u43 (R u39 Z1763 39) 43),(R u43 (R u39 Z1763 39) 43)⟩⟩,⟨⟨Z343,Z2242,(R Z3976 u15 15),Z343⟩,⟨(R u82 Z906 82),Z2692,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u94 (R u82 Z1325 82) 94),(R Z3123 u128 128),(R u94 (R u82 Z1325 82) 94),(R u94 (R u82 Z1325 82) 94)⟩,⟨Z1877,Z3826,Z1877,Z1877⟩⟩,⟨⟨Z512,Z2329,(R (R Z4018 u23 23) u29 29),Z512⟩,⟨(R u82 Z1000 82),Z2767,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u94 Z1479 94),Z3341,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R (R u39 Z1982 39) u47 47) u55 55),Z3873,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R (R u39 Z1982 39) u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2070,Z3921,(R u1 Z102 1)⟩,⟨Z648,(R (R Z2459 u47 47) u64 64),(R Z4060 u29 29),Z648⟩,⟨(R u82 Z1114 82),(R (R Z2910 u119 119) u128 128),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3716,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3960,(R u65 Z239 65)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R u82 Z2587 82) 98),Z4134,(R (R Z776 u95 95) u111 111)⟩,⟨(R u96 Z1217 96),Z3001,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u34 Z1803 34),Z3763,(R u34 Z1803 34),(R u34 Z1803 34)⟩⟩,⟨⟨(R Z400 u80 80),Z2267,(R Z3980 u15 15),(R Z400 u80 80)⟩,⟨(R u82 Z914 82),Z2732,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u31 (R u27 Z1347 27) 31),(R (R (R Z3200 u30 30) u61 61) u64 64),(R u31 (R u27 Z1347 27) 31),(R u31 (R u27 Z1347 27) 31)⟩,⟨(R Z1901 u103 103),Z3830,(R Z1901 u103 103),(R Z1901 u103 103)⟩⟩,⟨⟨Z539,Z2341,(R Z4025 u23 23),Z539⟩,⟨(R u82 Z1011 82),Z2783,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z3439,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u39 Z2014 39),Z3877,(R u39 Z2014 39),(R u39 Z2014 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2028,Z3899,(R u65 Z24 65)⟩,⟨Z590,Z2358,(R Z4030 u23 23),Z590⟩,⟨Z1064,Z2805,Z1064,Z1064⟩,⟨(R u96 (R u94 Z1538 94) 96),Z3620,(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩⟩,⟨⟨(R u65 Z128 65),Z2109,Z3931,(R u65 Z128 65)⟩,⟨Z660,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4084,Z660⟩,⟨(R (R Z1179 u95 95) u119 119),(R u123 Z2940 123),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u98 Z1735 98),Z3733,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u39 Z304 39),(R u43 Z2224 43),(R Z3967 u15 15),(R u39 Z304 39)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2647,Z4144,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1235,(R u127 (R u123 Z3055 123) 127),Z1235,Z1235⟩,⟨(R u98 Z1841 98),Z3784,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z2299 u47 47) u61 61),Z3992,(R u65 Z434 65)⟩,⟨Z962,(R (R Z2748 u119 119) u125 125),Z962,Z962⟩,⟨(R u96 Z1432 96),Z3317,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u98 Z1937 98),Z3858,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2054,Z3908,(R u65 Z29 65)⟩,⟨(R Z614 u80 80),Z2367,(R Z4051 u29 29),(R Z614 u80 80)⟩,⟨Z1072,(R (R Z2883 u55 55) u64 64),Z1072,Z1072⟩,⟨(R u96 (R u94 Z1542 94) 96),Z3661,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z2145 98),Z3939,(R Z191 u66 66)⟩,⟨(R Z694 u30 30),Z2513,Z4102,(R Z694 u30 30)⟩,⟨Z1198,(R Z2963 u125 125),Z1198,Z1198⟩,⟨(R u98 Z1742 98),Z3741,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨Z332,(R u43 Z2230 43),(R Z3973 u15 15),Z332⟩,⟨(R u82 (R u65 Z866 65) 82),Z2664,Z4152,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1285 u91 91),(R (R Z3094 u59 59) u64 64),(R Z1285 u91 91),(R Z1285 u91 91)⟩,⟨(R u39 Z1866 39),Z3791,(R u39 Z1866 39),(R u39 Z1866 39)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2325 u111 111) u125 125),Z4008,(R u65 Z450 65)⟩,⟨(R u82 Z997 82),Z2755,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u96 Z1439 96),Z3333,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u98 Z1948 98),Z3862,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z2064,Z3914,(R (R u65 Z34 65) u66 66)⟩,⟨Z645,Z2435,(R Z4057 u29 29),Z645⟩,⟨(R u82 Z1108 82),(R (R Z2906 u119 119) u128 128),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3683,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z2160 98),Z3951,(R u65 Z233 65)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u34 (R u18 Z2557 18) 34),Z4130,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1214,Z2977,Z1214,Z1214⟩,⟨(R u43 (R u39 Z1764 39) 43),Z3760,(R u43 (R u39 Z1764 39) 43),(R u43 (R u39 Z1764 39) 43)⟩⟩,⟨⟨(R Z349 u103 103),Z2261,(R Z3977 u15 15),(R Z349 u103 103)⟩,⟨(R u82 Z909 82),Z2697,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u94 (R u82 Z1331 82) 94),Z3177,(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩,⟨Z1886,Z3827,Z1886,Z1886⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z2332,(R Z4020 u23 23),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u82 Z1007 82),Z2768,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u94 Z1481 94),Z3392,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R u39 Z1983 39) u47 47) u55 55),Z3874,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R (R u39 Z1983 39) u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u43 Z2076 43),(R Z3922 u23 23),(R u65 Z115 65)⟩,⟨Z656,(R (R Z2460 u47 47) u64 64),(R Z4061 u29 29),Z656⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2912,(R u94 (R u82 Z1120 82) 94),(R u94 (R u82 Z1120 82) 94)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3718,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨Z262,(R (R (R u43 Z2193 43) u47 47) u59 59),(R Z3961 u15 15),Z262⟩,⟨Z788,Z2594,Z4136,Z788⟩,⟨(R u96 Z1223 96),Z3015,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u98 Z1836 98),Z3764,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R Z401 u80 80),Z2268,(R Z3981 u23 23),(R Z401 u80 80)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2733,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u31 (R u27 Z1358 27) 31),(R (R (R Z3201 u30 30) u61 61) u64 64),(R u31 (R u27 Z1358 27) 31),(R u31 (R u27 Z1358 27) 31)⟩,⟨Z1905,Z3831,Z1905,Z1905⟩⟩,⟨⟨Z543,Z2345,(R Z4026 u23 23),Z543⟩,⟨(R u82 Z1012 82),Z2787,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z3458,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u39 Z2017 39),Z3878,(R u39 Z2017 39),(R u39 Z2017 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2031,(R Z3900 u23 23),(R u65 Z25 65)⟩,⟨Z601,Z2359,(R Z4031 u23 23),Z601⟩,⟨Z1065,Z2872,Z1065,Z1065⟩,⟨(R u96 (R u94 Z1539 94) 96),Z3632,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩⟩,⟨⟨Z146,(R Z2112 u107 107),Z3933,Z146⟩,⟨Z663,(R (R (R Z2486 u80 80) u111 111) u128 128),Z4090,Z663⟩,⟨(R (R Z1180 u95 95) u119 119),(R u123 Z2952 123),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u98 Z1736 98),Z3735,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u39 Z307 39),(R u43 Z2226 43),(R Z3968 u15 15),(R u39 Z307 39)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2652,Z4146,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1268,Z3085,Z1268,Z1268⟩,⟨Z1852,Z3786,Z1852,Z1852⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z2300 u47 47) u61 61),Z3998,(R u65 Z443 65)⟩,⟨(R Z967 u91 91),(R (R Z2750 u119 119) u125 125),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u96 Z1433 96),Z3325,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u98 Z1942 98),Z3859,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2055,Z3909,(R u65 Z30 65)⟩,⟨(R Z617 u80 80),Z2368,(R Z4052 u29 29),(R Z617 u80 80)⟩,⟨Z1074,(R (R Z2884 u55 55) u64 64),Z1074,Z1074⟩,⟨(R u94 Z1551 94),Z3679,(R u94 Z1551 94),(R u94 Z1551 94)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z2148 98),(R Z3940 u15 15),(R u1 Z207 1)⟩,⟨(R Z695 u30 30),Z2537,Z4124,(R Z695 u30 30)⟩,⟨(R u96 Z1210 96),Z2965,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3756,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨Z334,(R u43 Z2231 43),(R Z3974 u15 15),Z334⟩,⟨(R u18 (R Z900 u2 2) 18),Z2665,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1288,(R (R Z3096 u59 59) u64 64),Z1288,Z1288⟩,⟨(R u39 Z1867 39),Z3801,(R u39 Z1867 39),(R u39 Z1867 39)⟩⟩,⟨⟨Z460,(R (R Z2326 u111 111) u125 125),Z4010,Z460⟩,⟨(R u82 Z998 82),Z2761,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z1444 u91 91),Z3335,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u39 Z1959 39),Z3863,(R u39 Z1959 39),(R u39 Z1959 39)⟩⟩⟩,⟨⟨⟨Z88,(R u43 Z2065 43),Z3918,Z88⟩,⟨Z646,(R (R Z2456 u47 47) u64 64),(R Z4058 u29 29),Z646⟩,⟨(R u82 Z1109 82),(R (R Z2907 u119 119) u128 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3684,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z2161 98),Z3952,(R u65 Z237 65)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 (R u82 Z2577 82) 98),Z4131,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1215,Z2978,Z1215,Z1215⟩,⟨Z1799,Z3761,Z1799,Z1799⟩⟩,⟨⟨Z353,Z2262,(R Z3978 u15 15),Z353⟩,⟨(R u82 Z910 82),Z2700,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u94 (R u82 Z1332 82) 94),(R (R Z3198 u61 61) u64 64),(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩,⟨Z1898,Z3828,Z1898,Z1898⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z2333,(R Z4021 u23 23),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u82 Z1008 82),Z2781,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1490,Z3397,Z1490,Z1490⟩,⟨(R (R (R u39 Z1984 39) u47 47) u55 55),Z3875,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R (R u39 Z1984 39) u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u43 Z2077 43),(R Z3924 u29 29),(R u65 Z117 65)⟩,⟨Z657,(R Z2461 u64 64),(R Z4062 u29 29),Z657⟩,⟨Z1158,Z2920,Z1158,Z1158⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3719,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R u43 Z2195 43) u47 47) u59 59),(R Z3962 u15 15),(R Z296 u66 66)⟩,⟨Z790,(R (R Z2615 u55 55) u59 59),Z4137,Z790⟩,⟨(R u96 Z1225 96),Z3017,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u98 Z1838 98),Z3765,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨(R Z403 u80 80),(R Z2273 u107 107),(R Z3982 u23 23),(R Z403 u80 80)⟩,⟨Z917,Z2736,Z917,Z917⟩,⟨Z1394,(R u94 Z3222 94),Z1394,Z1394⟩,⟨Z1929,Z3832,Z1929,Z1929⟩⟩,⟨⟨(R (R Z562 u91 91) u107 107),Z2349,(R Z4027 u23 23),(R (R Z562 u91 91) u107 107)⟩,⟨Z1051,Z2788,Z1051,Z1051⟩,⟨(R u96 (R u94 Z1529 94) 96),Z3495,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u39 Z2019 39),Z3881,(R u39 Z2019 39),(R u39 Z2019 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2051,(R Z3902 u29 29),(R u65 Z26 65)⟩,⟨(R Z612 u80 80),Z2361,(R Z4032 u23 23),(R Z612 u80 80)⟩,⟨Z1069,Z2875,Z1069,Z1069⟩,⟨(R u96 (R u94 Z1540 94) 96),Z3639,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩⟩,⟨⟨Z159,(R Z2114 u107 107),Z3935,Z159⟩,⟨Z664,Z2488,Z4094,Z664⟩,⟨(R (R Z1181 u95 95) u119 119),(R u123 Z2953 123),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 Z1739 98),Z3738,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z329,(R u43 Z2228 43),(R Z3971 u15 15),Z329⟩,⟨(R u82 (R u65 Z862 65) 82),Z2653,Z4148,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1280,(R (R Z3092 u59 59) u64 64),Z1280,Z1280⟩,⟨(R u39 Z1854 39),Z3787,(R u39 Z1854 39),(R u39 Z1854 39)⟩⟩,⟨⟨(R u65 Z446 65),Z2311,Z4004,(R u65 Z446 65)⟩,⟨Z970,(R (R Z2752 u119 119) u125 125),Z970,Z970⟩,⟨(R u96 Z1437 96),Z3327,(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u98 Z1943 98),Z3860,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2057,Z3911,(R u65 Z31 65)⟩,⟨Z618,Z2369,(R Z4055 u29 29),Z618⟩,⟨(R u82 Z1103 82),Z2897,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z3680,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z2154 98),(R Z3943 u23 23),(R u65 Z231 65)⟩,⟨(R Z719 u80 80),Z2538,Z4126,(R Z719 u80 80)⟩,⟨Z1211,Z2966,Z1211,Z1211⟩,⟨(R u43 (R u39 Z1751 39) 43),Z3758,(R u43 (R u39 Z1751 39) 43),(R u43 (R u39 Z1751 39) 43)⟩⟩,⟨⟨Z340,(R u43 Z2233 43),(R Z3975 u15 15),Z340⟩,⟨(R u82 Z902 82),Z2678,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u94 (R u82 Z1319 82) 94),(R u123 Z3107 123),(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩,⟨(R u39 Z1868 39),Z3803,(R u39 Z1868 39),(R u39 Z1868 39)⟩⟩,⟨⟨(R Z510 u66 66),(R (R Z2328 u111 111) u125 125),Z4016,(R Z510 u66 66)⟩,⟨(R u82 Z999 82),Z2762,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u94 Z1478 94),Z3337,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R (R u39 Z1979 39) u47 47) u55 55),Z3866,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R (R u39 Z1979 39) u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u43 Z2067 43),(R Z3919 u15 15),(R u1 Z99 1)⟩,⟨Z647,(R (R Z2458 u47 47) u64 64),(R Z4059 u29 29),Z647⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R Z2909 u119 119) u128 128),(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3686,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z2163 98),Z3954,(R u65 Z238 65)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 (R u82 Z2586 82) 98),Z4132,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1216 96),Z2997,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u34 Z1802 34),Z3762,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨Z378,Z2266,(R Z3979 u15 15),Z378⟩,⟨(R u82 Z912 82),(R (R Z2721 u55 55) u61 61),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R u31 (R u27 Z1342 27) 31),(R (R (R Z3199 u30 30) u61 61) u64 64),(R u31 (R u27 Z1342 27) 31),(R u31 (R u27 Z1342 27) 31)⟩,⟨(R Z1900 u103 103),Z3829,(R Z1900 u103 103),(R Z1900 u103 103)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z2339,(R Z4024 u23 23),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u82 Z1009 82),Z2782,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3399,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2011,Z3876,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u43 Z2080 43),Z3927,(R u65 Z125 65)⟩,⟨Z658,(R (R Z2482 u111 111) u128 128),(R Z4063 u29 29),Z658⟩,⟨(R Z1176 u95 95),(R (R Z2933 u59 59) u61 61),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3721,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R u43 Z2196 43) u47 47) u59 59),(R (R Z3963 u15 15) u23 23),(R Z298 u66 66)⟩,⟨Z792,(R (R Z2619 u55 55) u59 59),Z4140,Z792⟩,⟨(R u96 Z1226 96),(R u127 (R u123 Z3045 123) 127),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u98 Z1839 98),Z3773,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R Z404 u80 80),Z2276,(R Z3985 u29 29),(R Z404 u80 80)⟩,⟨Z949,Z2745,Z949,Z949⟩,⟨(R u27 Z1404 27),(R u94 Z3223 94),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u98 Z1932 98),Z3833,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨Z565,Z2356,(R Z4028 u23 23),Z565⟩,⟨Z1053,Z2793,Z1053,Z1053⟩,⟨(R u96 (R u94 Z1530 94) 96),Z3496,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u39 Z2020 39),Z3895,(R u39 Z2020 39),(R u39 Z2020 39)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1865072 ok1865072)
