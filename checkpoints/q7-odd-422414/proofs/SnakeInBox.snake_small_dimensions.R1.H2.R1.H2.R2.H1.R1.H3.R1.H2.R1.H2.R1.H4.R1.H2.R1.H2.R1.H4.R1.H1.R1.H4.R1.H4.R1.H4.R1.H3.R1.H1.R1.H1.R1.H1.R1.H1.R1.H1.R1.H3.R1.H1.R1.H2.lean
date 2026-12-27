import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2570664 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 105565599039546) (lf 141838208024582) (lf 141838208024582)) (lf 26941189349415) (lf 7852466261) (lf 13724936103172250435636)) (node (lf 1140973579) (lf 133603213631667) (lf 1558295504352788506) (lf 3244301)) (node (lf 1253527) (lf 35738222026805) (lf 128108608413863) (lf 3260747)) (node (lf 96218610196615) (lf 119860459298954) (lf 13429788193594314162220) (lf 3539325))) (node (node (node (lf 10134610055) (lf 133053792796736) (lf 10134610055) (lf 10134610055)) (lf 1071953480082866318) (lf 1540279456911474758) (lf 1693423836756607080)) (node (lf 7674638247921714299016) (lf 30239992635415) (lf 6241869909) (lf 3522847)) (node (lf 6107389979) (lf 175930450911292) (lf 66527500754985) (lf 3342685)) (node (lf 3288670217) (lf 14832771277) (lf 16175194287) (lf 119856431841296))) (node (node (node (lf 756688309946753158) (lf 136353804124246) (lf 756688309946753158) (lf 756688309946753158)) (lf 106114751783085) (lf 999917878962077846) (lf 139104597410012)) (node (lf 14161436819) (lf 12282306713) (lf 139103053717661) (lf 3309875)) (node (lf 10478164998020038606860) (lf 118210990497927) (lf 1117024664621220008) (lf 3178857)) (node (lf 58827831861259) (lf 114912656949392) (lf 1085498367919587536) (lf 131951596797976))) (node (node (node (lf 11476787339) (lf 138554169589866) (lf 11476787339) (lf 11476787339)) (lf 1466419) (lf 119311441666201) (lf 1056881)) (node (lf 5838921751) (lf 1531963) (lf 194621209362531) (lf 3440961)) (node (lf 12886147216) (lf 13490512009) (lf 131407411962059) (lf 3539313)) (node (lf 1053944579064422538) (lf 133605092925651) (lf 133605898215603) (lf 100067235512366)))) (node (node (node (node (lf 9799024774) (lf 126456320278586) (lf 9799024774) (lf 9799024774)) (lf 1360113478899417126) (lf 14564368595) (lf 139104664576213)) (node (lf 3154239495) (lf 1089971177462849682) (lf 121510733439131) (lf 3162391)) (node (lf 1777817) (lf 33539064504349) (lf 131407143297191) (lf 3277139)) (node (lf 127004935774343) (lf 5436448843) (lf 139104127639757) (lf 3441023))) (node (node (node (lf 13355901063) (lf 1785946) (lf 13355901063) (lf 13355901063)) (lf 35737416622125) (lf 122610110882003) (lf 136905641238745)) (node (lf 1812127763) (lf 1396146124410372118) (lf 68725718605853) (lf 3309861)) (node (lf 120407060603027) (lf 696397) (lf 136905372803303) (lf 3440993)) (node (lf 11342766217) (lf 15906480269) (lf 1080995317913796782) (lf 133050571571216))) (node (node (node (lf 1006739467) (lf 131956025983066) (lf 1006739467) (lf 1006739467)) (lf 97318524493969) (lf 5973401673) (lf 139104597410012)) (node (lf 117108525703317) (lf 16711688373) (lf 1135028616763703452) (lf 3506487)) (node (lf 1812127759) (lf 126457260597382) (lf 59930564976683) (lf 3359083)) (node (lf 96218878664843) (lf 50033618231379) (lf 1085497268139327664) (lf 100066027552796))) (node (node (node (lf 13624500363) (lf 136355683172466) (lf 13624500363) (lf 13624500363)) (lf 63225475784723) (lf 1117012018962530504) (lf 3187075)) (node (lf 100615582834823) (lf 32439015923739) (lf 16242229475) (lf 3547567)) (node (lf 1482925) (lf 14564270217) (lf 1071986469458690218) (lf 3342709)) (node (lf 4094042157) (lf 133605092909203) (lf 1099011914909499570) (lf 138550143057966)))) (node (node (node (node (lf 1543626759) (lf 136351925076026) (lf 1543626759) (lf 1543626759)) (lf 97318524510375) (lf 14832836821) (lf 139104664330421)) (node (lf 79174434898054) (lf 3557187605) (lf 122610245001371) (lf 3391773)) (node (lf 1946378251) (lf 35738221977629) (lf 1044962122311188646) (lf 3424599)) (node (lf 127005875298439) (lf 7315529805) (lf 139104396091565) (lf 83572547584016))) (node (node (node (lf 40133852274697) (lf 1982578) (lf 40133852274697) (lf 40133852274697)) (lf 35737416622097) (lf 122610110881943) (lf 136905574121688)) (node (lf 5570256915) (lf 100617327796375) (lf 6241755165) (lf 3244331)) (node (lf 120409073868947) (lf 1745101) (lf 136904835915945) (lf 3539297)) (node (lf 1384585) (lf 5436448785) (lf 62129722499121) (lf 100065759117336))) (node (node (node (lf 5033287691) (lf 128658296356966) (lf 5033287691) (lf 5033287691)) (lf 106114751766673) (lf 8120901717) (lf 1949918)) (node (lf 1677910023) (lf 16711688345) (lf 14967062742) (lf 3506491)) (node (lf 19193315342) (lf 5973286983) (lf 1630362445917274154) (lf 3244397)) (node (lf 129204227498123) (lf 63228026216531) (lf 63228563054643) (lf 117658213859356))) (node (node (lf 95117487743115) (lf 63225878437907) (lf 1117012018828214424) (lf 3293443)) (node (lf 118209782145159) (lf 1414162721943142426) (lf 57731273482279) (lf 3293509)) (node (lf 56628003282983) (lf 58829979623499) (lf 1941613) (lf 3449251)) (node (lf 11879686315) (lf 1089990970819895442) (lf 66528306159701) (lf 117659958689846)))) (node (node (node (node (lf 4765048839) (lf 119859653066816) (lf 4765048839) (lf 4765048839)) (lf 131403384971431) (lf 9003002018649834406036) (lf 1135043461982617780)) (node (lf 1187857) (lf 12148170901) (lf 999920078253801626) (lf 3408159)) (node (lf 3959644179) (lf 95509714816837451367415836) (lf 66528037642343) (lf 3391835)) (node (lf 1035927981128999046) (lf 14027432139) (lf 1135037413930401964) (lf 102264245534736))) (node (node (node (lf 110512261111943) (lf 126458199326806) (lf 110512261111943) (lf 110512261111943)) (lf 62126769446957) (lf 122609976533143) (lf 14020102025498824900668)) (node (lf 12013723795) (lf 16711606453) (lf 121510733455517) (lf 3457327)) (node (lf 981886983751221386) (lf 56630687883271) (lf 136904835670185) (lf 3424615)) (node (lf 32438747504683) (lf 12396716465226405969936) (lf 13577380161132188794928) (lf 117657945423896))) (node (node (node (lf 10403029131) (lf 138553901154406) (lf 10403029131) (lf 10403029131)) (lf 132504104607913) (lf 8120901657) (lf 8658067521)) (node (lf 3691175955) (lf 1116998272919437464) (lf 193522637144144) (lf 3309885)) (node (lf 12953264273) (lf 7047159881) (lf 131407546245291) (lf 3375473)) (node (lf 129205167022219) (lf 12470404365078758055954) (lf 1666395090623021106) (lf 131951865233436))) (node (node (lf 112711552966797) (lf 102816619602099) (lf 50033349713947) (lf 3482023)) (node (lf 963870386017198214) (lf 12550815898) (lf 1612345848116068390) (lf 3342663)) (node (lf 56628003266567) (lf 129207314784459) (lf 68727060930637) (lf 3219847)) (node (lf 15906250925) (lf 6241820755) (lf 68727597867093) (lf 131953610063926))))) (node (node (node (node (node (lf 1138823) (lf 1523770) (lf 1138823) (lf 1138823)) (lf 26941189349391) (lf 5973385237) (lf 139104933028083)) (node (lf 1140973575) (lf 133602945163411) (lf 122610379350227) (lf 3162383)) (node (lf 1253525) (lf 35738222026797) (lf 131407143526599) (lf 3342667)) (node (lf 127005338443943) (lf 128656552321162) (lf 139104396091627) (lf 3359103))) (node (node (node (lf 11208351879) (lf 136352327729216) (lf 11208351879) (lf 11208351879)) (lf 1071953480082833550) (lf 1540279456911474710) (lf 1693423836756607064)) (node (lf 1204243) (lf 170427993702438) (lf 6241869901) (lf 3178789)) (node (lf 50031738707987) (lf 1441222253865304112) (lf 66528037642281) (lf 3318163)) (node (lf 7046832169) (lf 15906513101) (lf 16040943847) (lf 126453501706256))) (node (node (node (lf 900812294652502150) (lf 138552827412566) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524526737) (lf 999917328870719638) (lf 16980541676)) (node (lf 10182981059645284720658) (lf 16711606441) (lf 139103053652125) (lf 3326259)) (node (lf 14832345243) (lf 127008023044231) (lf 1925227) (lf 3211625)) (node (lf 10994520702001000833034) (lf 131955422757008) (lf 1085498367919587504) (lf 133051108442136))) (node (node (node (lf 13624270987) (lf 133057014022256) (lf 13624270987) (lf 13624270987)) (lf 32439284441139) (lf 136903762043033) (lf 8657969217)) (node (lf 84023517546404981246148614) (lf 33539064487979) (lf 194621209395299) (lf 3473729)) (node (lf 160532187676712) (lf 14564335817) (lf 131407411962027) (lf 3391859)) (node (lf 1417261) (lf 133605361361107) (lf 134156727894226) (lf 105564793733166)))) (node (node (node (node (lf 1105927) (lf 128655343566906) (lf 1105927) (lf 1105927)) (lf 1360113478899417102) (lf 14832804051) (lf 139104664576181)) (node (lf 9961448974183116652550) (lf 1089973376486105234) (lf 121510733373595) (lf 3424537)) (node (lf 14563877001) (lf 68723570860085) (lf 1071984270166999238) (lf 3293523)) (node (lf 100617059360903) (lf 6241755211) (lf 139104127639725) (lf 3473791))) (node (node (node (lf 13356032135) (lf 1884262) (lf 13356032135) (lf 13356032135)) (lf 62125695688749) (lf 119311441748167) (lf 16712114409)) (node (lf 3422740499) (lf 12282388647) (lf 8389369941) (lf 3326245)) (node (lf 102814874558603) (lf 178126521466952) (lf 132506789404873) (lf 3473761)) (node (lf 15637749927) (lf 8707854109071898132620) (lf 1974385) (lf 136349106503696))) (node (node (node (lf 2885787659) (lf 133055537627226) (lf 2885787659) (lf 2885787659)) (lf 132503030849705) (lf 8120901719) (lf 139104597410012)) (node (lf 954862087250813074) (lf 16711590041) (lf 1135028616763637916) (lf 3522871)) (node (lf 157231907782670) (lf 126458200121478) (lf 58830516477995) (lf 3391851)) (node (lf 129204361732267) (lf 63227757764691) (lf 1990771) (lf 102265050841116))) (node (node (node (lf 7453250302387237781643) (lf 138554706460786) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 32439284424723) (lf 977398781112287384) (lf 3227907)) (node (lf 118207768879239) (lf 1414163272303001642) (lf 16242262243) (lf 3178821)) (node (lf 12081004712) (lf 15638012041) (lf 1071986469458493610) (lf 3252619)) (node (lf 7315267629) (lf 133605361344659) (lf 133605831098546) (lf 102266795671606)))) (node (node (node (node (lf 2617368583) (lf 138550948364346) (lf 2617368583) (lf 2617368583)) (lf 97318524510351) (lf 16443449557) (lf 1135043461982863540)) (node (lf 95667176464522) (lf 4094074901) (lf 120410684874907) (lf 3490077)) (node (lf 3959660571) (lf 68723839311925) (lf 1071984270166769830) (lf 3490135)) (node (lf 819750800968704134) (lf 5436448781) (lf 132507057627309) (lf 85771570872336))) (node (node (node (lf 110510650499207) (lf 2031736) (lf 110510650499207) (lf 110510650499207)) (lf 62126769446959) (lf 122609976631495) (lf 2072701)) (node (lf 5570453523) (lf 100617260679318) (lf 8389369885) (lf 3309867)) (node (lf 120409073868939) (lf 14228750536) (lf 136905372803273) (lf 3162467)) (node (lf 1908905) (lf 7583965257) (lf 62129454063665) (lf 102264782405656))) (node (node (node (lf 2885902347) (lf 131956831289446) (lf 2885902347) (lf 2885902347)) (lf 132504104607917) (lf 5973385241) (lf 8658067577)) (node (lf 3691192343) (lf 16711491737) (lf 6241853521) (lf 3522875)) (node (lf 10537345169) (lf 7047028807) (lf 1630361895557480490) (lf 3309933)) (node (lf 102816082649227) (lf 50033618214931) (lf 1666395641519816786) (lf 119857237147676))) (node (node (lf 95118293049483) (lf 11289668611578937106450) (lf 1794139) (lf 3326211)) (node (lf 819738705199775878) (lf 102816351084699) (lf 56631493189671) (lf 3342661)) (node (lf 56628540153895) (lf 58829979607051) (lf 68727060930667) (lf 3506553)) (node (lf 11611234445) (lf 1089990970954113170) (lf 66528306159669) (lf 119858981978166)))) (node (node (node (node (lf 9597689991) (lf 126456722931776) (lf 9597689991) (lf 9597689991)) (lf 131403384971407) (lf 1761367) (lf 2039929)) (node (lf 44533509398543) (lf 16443154611) (lf 990912328639266970) (lf 3440927)) (node (lf 6107127827) (lf 95509714830349899516968988) (lf 62129454243913) (lf 3473755)) (node (lf 1384489) (lf 14832738507) (lf 1135039063399170220) (lf 105562780467216))) (node (node (node (lf 92919001391241) (lf 128657222615126) (lf 92919001391241) (lf 92919001391241)) (lf 35737416572945) (lf 999917878962176198) (lf 14020102025498824769596)) (node (lf 14161207443) (lf 12953510057) (lf 139103053766861) (lf 3522863)) (node (lf 1286173) (lf 1468220762355195910) (lf 1117024664621465768) (lf 3457383)) (node (lf 58827026571307) (lf 132505178579089) (lf 13577380161131920359472) (lf 119856968712216))) (node (node (node (lf 11476770955) (lf 131957099724906) (lf 11476770955) (lf 11476770955)) (lf 132503030800529) (lf 136903762043093) (lf 8658034801)) (node (lf 5838659603) (lf 1116992775226982552) (lf 1859683) (lf 3350935)) (node (lf 10470228112) (lf 14027399367) (lf 130307900334283) (lf 3457393)) (node (lf 837765199746654346) (lf 12470512451469814947858) (lf 134706483716307) (lf 133051376877596))) (node (node (lf 918828891648401546) (lf 133602945179827) (lf 1558296054712647754) (lf 3514795)) (node (lf 1253401) (lf 12550750362) (lf 1612345298024710182) (lf 3162443)) (node (lf 56628540137479) (lf 120410282221707) (lf 68727060930605) (lf 3375485)) (node (lf 15906218125) (lf 7852433491) (lf 68727597867061) (lf 133053121708086))))) (node (node (node (node (node (lf 1204359) (lf 117660227125306) (lf 1204359) (lf 1204359)) (lf 26941189316623) (lf 7852499029) (lf 136905641320661)) (node (lf 3154255887) (lf 133603213598867) (lf 122610379350219) (lf 3244303)) (node (lf 14563877013) (lf 35738222026781) (lf 131407143526567) (lf 3211601)) (node (lf 100616656707719) (lf 128657491845258) (lf 132507057873101) (lf 3383707))) (node (node (node (lf 13355835527) (lf 138551351017536) (lf 13355835527) (lf 13355835527)) (lf 1071952929991475342) (lf 1540279456911376406) (lf 1693423836756508760)) (node (lf 1543675923) (lf 170427993702422) (lf 8389369947) (lf 3227941)) (node (lf 85232590957988797898440714) (lf 175930450911280) (lf 13282160193960348811304) (lf 3375457)) (node (lf 11879653543) (lf 15906611405) (lf 16040943791) (lf 128652524994576))) (node (node (node (lf 900812294652559497) (lf 126458467762266) (lf 900812294652559497) (lf 900812294652559497)) (lf 132503030849709) (lf 1777753) (lf 16980541660)) (node (lf 10182981059645553156114) (lf 16711606425) (lf 1135028616763703500) (lf 3359031)) (node (lf 14832345229) (lf 126458200129735) (lf 59930565173323) (lf 3309929)) (node (lf 10994736881380184383498) (lf 131955422724240) (lf 1085498367919390896) (lf 136349643374616))) (node (node (node (lf 11476885643) (lf 136355548954736) (lf 11476885643) (lf 11476885643)) (lf 63225610018867) (lf 136903762026649) (lf 1056833)) (node (lf 100615582834835) (lf 33539064487963) (lf 133606435250403) (lf 3506497)) (node (lf 1417385) (lf 15638077641) (lf 129207851638955) (lf 3424627)) (node (lf 3288703019) (lf 133605361377491) (lf 134156727894194) (lf 1425454)))) (node (node (node (node (lf 1006706695) (lf 131953878499386) (lf 1006706695) (lf 1006706695)) (lf 1360113478899384334) (lf 16443416787) (lf 139104933028053)) (node (lf 96216999387275) (lf 1482805) (lf 122610245066955) (lf 3490073)) (node (lf 1269787) (lf 68723570860077) (lf 1071984270166999206) (lf 3342675)) (node (lf 127005875364007) (lf 7315497035) (lf 130307900154029) (lf 3506559))) (node (node (node (lf 7305658333200028598407) (lf 1917034) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622121) (lf 119311441748119) (lf 16712114393)) (node (lf 5570224147) (lf 12282388631) (lf 6241820701) (lf 3309863)) (node (lf 120407060603019) (lf 1679561) (lf 132506789404841) (lf 3490145)) (node (lf 1450153) (lf 1712209) (lf 62129722695761) (lf 138548129792016))) (node (node (node (lf 1812062219) (lf 136354072559706) (lf 1812062219) (lf 1812062219)) (lf 132504104607919) (lf 5973401625) (lf 3129472)) (node (lf 1237015) (lf 12953395353) (lf 1135028616360984732) (lf 3359035)) (node (lf 19193348118) (lf 1646665) (lf 1630362445917470794) (lf 3457387)) (node (lf 102815948431499) (lf 63228026200147) (lf 64329148555347) (lf 105563585773596))) (node (node (node (lf 9887797121270329483274) (lf 138555109113976) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 63225878470707) (lf 1117012018962530456) (lf 3260675)) (node (lf 118209782161559) (lf 1414163272303001626) (lf 1892455) (lf 3195205)) (node (lf 1368103) (lf 8560262142083443769480) (lf 1062978719843958954) (lf 3375481)) (node (lf 7315365933) (lf 981902380739747986) (lf 2007157) (lf 105565330604086)))) (node (node (node (node (lf 4764852231) (lf 1572928) (lf 4764852231) (lf 4764852231)) (lf 97318524477583) (lf 16443482325) (lf 1117027414004367540)) (node (lf 95667176464518) (lf 7852236853) (lf 999920078253867210) (lf 3522845)) (node (lf 6107144219) (lf 68723839311917) (lf 1071983720075411622) (lf 3539287)) (node (lf 1035927981531660455) (lf 7315628109) (lf 139104127393965) (lf 95667175669776))) (node (node (node (lf 92919001325703) (lf 2064508) (lf 92919001325703) (lf 92919001325703)) (lf 62125695688721) (lf 122609976631447) (lf 68727329235005)) (node (lf 12013707411) (lf 12953510069) (lf 105181121517887267174711324) (lf 3359023)) (node (lf 837755303000948874) (lf 1630279) (lf 136905372803241) (lf 3309923)) (node (lf 15637749897) (lf 5436416017) (lf 13577380161132188991568) (lf 105563317338136))) (node (node (node (lf 5033385995) (lf 133056342933606) (lf 5033385995) (lf 5033385995)) (lf 132503030833297) (lf 8120901705) (lf 8658067569)) (node (lf 5838675991) (lf 864791196094234776) (lf 193522637176920) (lf 3178813)) (node (lf 12953297049) (lf 5973352521) (lf 131407546245347) (lf 3342701)) (node (lf 129205167055019) (lf 63227757748243) (lf 1666395641519816754) (lf 126454307012636))) (node (node (lf 95118293082253) (lf 11289920813158069854226) (lf 51133398278171) (lf 3350935)) (node (lf 963853893275631750) (lf 102816283967642) (lf 1612345848116297798) (lf 3162439)) (node (lf 30239724199943) (lf 1486237360156401674) (lf 62129722712141) (lf 3539321)) (node (lf 15906218155) (lf 1744981) (lf 68727329415253) (lf 126456051843126)))) (node (node (node (node (lf 11208302727) (lf 128655746220096) (lf 11208302727) (lf 11208302727)) (lf 792729753094504590) (lf 48934106587159) (lf 66528306077785)) (node (lf 9731956877) (lf 2007221) (lf 999919527894007962) (lf 3473695)) (node (lf 3959644171) (lf 1581121) (lf 62129454243881) (lf 3490139)) (node (lf 3288670247) (lf 15906480331) (lf 16175194347) (lf 1179664))) (node (node (node (lf 110511187435657) (lf 131955757547606) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446953) (lf 999917878962176150) (lf 14020102025498287898684)) (node (lf 12013756563) (lf 12953510041) (lf 121510733389981) (lf 3162419)) (node (lf 51131384569883) (lf 1468229558448218118) (lf 1080992019110232232) (lf 3506535)) (node (lf 58827831894059) (lf 132505178546321) (lf 132507057856721) (lf 126454038577176))) (node (node (node (lf 13624254603) (lf 133056611369066) (lf 13624254603) (lf 13624254603)) (lf 132504104607889) (lf 119311441764505) (lf 1056889)) (node (lf 3691175943) (lf 1116998272919339160) (lf 63229100089443) (lf 3375425)) (node (lf 12886179992) (lf 14564270279) (lf 130307900334251) (lf 3482023)) (node (lf 1053937981860438154) (lf 12470512453668838203410) (lf 134706483716275) (lf 136349911810076))) (node (node (lf 918828892453707914) (lf 133603213615283) (lf 1558296054712647706) (lf 3547567)) (node (lf 1261056275853262868) (lf 102816283967642) (lf 128108608643271) (lf 3195211)) (node (lf 10847144907794660253702) (lf 129207314768011) (lf 13429734148749316948012) (lf 3391869)) (node (lf 1062946280693907596) (lf 5704933397) (lf 13724918087124272185396) (lf 136351656640566))))) (node (node (node (node (node (lf 1204363) (lf 119859250413626) (lf 1204363) (lf 1204363)) (lf 25841409253391) (lf 7852433429) (lf 136905641320629)) (node (lf 3154239499) (lf 837769598330101906) (lf 122610379350171) (lf 3178773)) (node (lf 1253513) (lf 68723839311931) (lf 127008828350631) (lf 3162451)) (node (lf 127005875314855) (lf 1679437) (lf 132507057873069) (lf 3408255))) (node (node (node (lf 11208417415) (lf 1753174) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 1540278906820018198) (lf 13872528070710125199448)) (node (lf 1812111379) (lf 170427993604118) (lf 6241869853) (lf 3260709)) (node (lf 102814874558611) (lf 1581233) (lf 13282196226605859799080) (lf 3408225)) (node (lf 1384615) (lf 14832738445) (lf 16040911023) (lf 131951059927056))) (node (node (node (lf 1138699) (lf 128657491050586) (lf 1138699) (lf 1138699)) (lf 106114751783081) (lf 5973401685) (lf 16980476124)) (node (lf 86321931657363) (lf 12953493657) (lf 995415378645057692) (lf 3424567)) (node (lf 990878240020267148) (lf 117661167575174) (lf 59930565173291) (lf 3342697)) (node (lf 102816082665643) (lf 1728595) (lf 1085498367650955440) (lf 138548666662936))) (node (node (node (lf 13624369291) (lf 138554572243056) (lf 13624369291) (lf 13624369291)) (lf 63225878454323) (lf 136903761928345) (lf 3162371)) (node (lf 118207768879251) (lf 33539064422427) (lf 15705358563) (lf 3522881)) (node (lf 1482921) (lf 15638143177) (lf 1071986469458690250) (lf 3309941)) (node (lf 4094009387) (lf 120410953375891) (lf 134156727763122) (lf 131953073193006)))) (node (node (node (node (lf 4764803079) (lf 133053390143546) (lf 4764803079) (lf 4764803079)) (lf 1360112928808026126) (lf 14295916693) (lf 139104933028021)) (node (lf 96216999387271) (lf 4094074931) (lf 122610245066907) (lf 3277083)) (node (lf 1946378259) (lf 68723570860061) (lf 8781695141208057757862) (lf 3359063)) (node (lf 127005338427527) (lf 6241787981) (lf 139104396091597) (lf 3539327))) (node (node (node (lf 1122313) (lf 1966192) (lf 1122313) (lf 1122313)) (lf 62125695688745) (lf 122610110881991) (lf 16712016089)) (node (lf 3422773267) (lf 12282290327) (lf 8389369933) (lf 3162411)) (node (lf 120409073885339) (lf 1745097) (lf 136904835915977) (lf 3514795)) (node (lf 15637815465) (lf 7583965261) (lf 62129722695729) (lf 85772107743256))) (node (node (node (lf 2885804043) (lf 138553095848026) (lf 2885804043) (lf 2885804043)) (lf 132503030849681) (lf 66526426882073) (lf 1958111)) (node (lf 1677910035) (lf 16711688361) (lf 14967070935) (lf 3391803)) (node (lf 19193348110) (lf 5436416071) (lf 1630362445917470762) (lf 3178861)) (node (lf 129205167038635) (lf 63227623530515) (lf 64329148424243) (lf 1277980))) (node (node (lf 86321394720907) (lf 63225610002451) (lf 1117012018962432152) (lf 3285391)) (node (lf 118209782145171) (lf 1414163272302936090) (lf 57731273482311) (lf 3227973)) (node (lf 30239724216359) (lf 1663051) (lf 1071985919098699946) (lf 3424633)) (node (lf 7315234829) (lf 1089988771796639890) (lf 68727597867123) (lf 1490998)))) (node (node (node (node (lf 4764917767) (lf 117660629778496) (lf 4764917767) (lf 4764917767)) (lf 96218744414351) (lf 16443416725) (lf 1135041812513849524)) (node (lf 95667109314694) (lf 1482931) (lf 999920078253867162) (lf 3359007)) (node (lf 50031738724379) (lf 68723839311901) (lf 1908841) (lf 3359067)) (node (lf 1035923583082487942) (lf 7315496973) (lf 1080994218401956012) (lf 100065222246416))) (node (node (node (lf 110511187370119) (lf 119861129461846) (lf 110511187370119) (lf 110511187370119)) (lf 35737416605713) (lf 118211661586583) (lf 14020102025498824900700)) (node (lf 10403111059) (lf 12282405017) (lf 139103053766869) (lf 3440943)) (node (lf 981870491076804746) (lf 56630687899719) (lf 132506789159081) (lf 3342691)) (node (lf 1400875) (lf 7583965201) (lf 13577380161132188991536) (lf 1245208))) (node (node (node (lf 5033517067) (lf 136354877866086) (lf 5033517067) (lf 5033517067)) (lf 106114751733905) (lf 5973286937) (lf 1056893)) (node (lf 47832447000599) (lf 1116998272919437480) (lf 193522637176912) (lf 3277117)) (node (lf 12953297041) (lf 7047094345) (lf 131407546245323) (lf 3285391)) (node (lf 129204361715851) (lf 63228026183699) (lf 1666395641519685682) (lf 128653330300956))) (node (node (lf 112710479126669) (lf 11289920815357093109778) (lf 51133398212635) (lf 3449251)) (node (lf 963870386017198226) (lf 12550815914) (lf 1612345848116297766) (lf 3211591)) (node (lf 56628540203047) (lf 1486246156249423882) (lf 68726792478797) (lf 3187075)) (node (lf 11879686285) (lf 5973385299) (lf 68727329415221) (lf 128655075131446)))) (node (node (node (node (lf 13355786375) (lf 131954281152576) (lf 13355786375) (lf 13355786375)) (lf 1071953480082866342) (lf 47834326425623) (lf 13872528070710125199448)) (node (lf 14026940559) (lf 1499191) (lf 1810525) (lf 3490079)) (node (lf 6107127819) (lf 1441222253865304112) (lf 66527500755017) (lf 3244381)) (node (lf 7046766631) (lf 13758980237) (lf 16175194343) (lf 117657408552976))) (node (node (node (lf 110512261177481) (lf 133055269191766) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446929) (lf 972895731106496662) (lf 139104664527069)) (node (lf 14161240211) (lf 16711688375) (lf 139103053766813) (lf 3277107)) (node (lf 10478164998020038606868) (lf 127008023060679) (lf 1117020816129196200) (lf 3539303)) (node (lf 58827026554891) (lf 131955422757064) (lf 132507057660081) (lf 128653061865496))) (node (node (node (lf 10403045515) (lf 136355146301546) (lf 10403045515) (lf 10403045515)) (lf 7084346957107568115856) (lf 136903762043081) (lf 8658034753)) (node (lf 5838659591) (lf 1116998272785121432) (lf 194620672491619) (lf 3408193)) (node (lf 12886179984) (lf 15638012103) (lf 130307900137643) (lf 3506545)) (node (lf 1053944578930204810) (lf 120410953392339) (lf 134706483585203) (lf 138548935098396))) (node (node (lf 1171471) (lf 102816619585683) (lf 1558296054712582170) (lf 3383707)) (node (lf 1261056275853262856) (lf 102816283967642) (lf 128108608643239) (lf 3244363)) (node (lf 100617059377319) (lf 128657491853515) (lf 13429788191944845393964) (lf 3416479)) (node (lf 1433647) (lf 6241853525) (lf 13724936101522781667380) (lf 138550679928886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f8a437c3e50875 0x1e6a438c235047e 0x1e5643887950466 0x13d2438c3630665) (w 0x2141054873866a 0x1a5e3c2869690eb 0x21e60a688778dba 0x1ef235bc7710d6d)) (q (w 0x21f628c887b88b2 0x21fe43284590f81 0x2044440c1210299 0x2dc17c4883909a) (w 0x221e33e86e6910b 0x21ec42b4889864a 0xc9433d86e490f7 0x43417c488b8d3e))) (q (q (w 0x223e3b8876e911b 0xc9431088918dc2 0x22561b184709127 0xcca44bc4e50a15) (w 0x1e1435a489988c2 0x1dbc3b887288d6b 0x187a44dc4d90edf 0x484404489d8a32)) (q (w 0x1a5c392489f908a 0x228e26c81511143 0x19ec452c78d0c99 0x544454c69f114f) (w 0x19fc3c1864c9157 0x1db2457c76d115b 0x228426c48b18f0a 0x1c943c287829167)))) (q (q (q (w 0x22d626c87838c9a 0x1e8a45bc7850d99 0x1aa245cc853076e 0xcac0b186f10e46) (w 0x22f645786229177 0x13ec39dc6790e75 0x22ce459814c917f 0x1882460c8af1139)) (q (w 0x22c436248c38eda 0x23160d585409163 0xcca463c3e50929 0x54c3df48c98756) (w 0x23363b786229197 0x53c350c67d0d41 0x1bbc3b58750919f 0x8922bfc32b0afe))) (q (q (w 0x5dc10448d183aa 0x23560db82fa91a7 0x53c46bc20b021a 0x236e2ed856691b3) (w 0xc9246ec28105ed 0x129c3ec48df8466 0x1d7434e48e19092 0xc143ec48e38d72)) (q (w 0x239e1db84d891cb 0x53a474c0eb0881 0x6f410548eb8242 0x23be36e832491db) (w 0x1af2478c2850011 0xc1c18f46bd8eee 0x23ce14e8618863f 0x23d61ad83630881))))) (q (q (q (q (w 0x170a47bc35b0691 0x18c2b548f9848a 0x9142c388fb8442 0x142422048fd8396) (w 0x238c0a748ff8ca2 0x2236446814e9203 0x240e35c86790d3a 0xa1a482c0d302a1)) (q (w 0x7d43214907852e 0x242e45b86dc9213 0x195c183832105d6 0x243e2c185c0921b) (w 0x179a488c18d0a19 0x167432849138c06 0x245e163816a922b 0x24663be877f0e4d))) (q (q (w 0x1cb248dc5330c61 0x247e372891d8e5e 0x19dc363492189ae 0x248e45084d68cef) (w 0x24963be877f0dbd 0x249e094812d0011 0x1c9438bc7850e2d 0x24ae33d86d09253)) (q (w 0x1a64496c77f0d9d 0x24ae495871c925f 0x22498c927100d 0x24c4499c1270256) (w 0x1e263c4864c9263 0x226249ac2cd122d 0x63410f489988ba 0x24e648f8322926f)))) (q (q (q (w 0x1b1249dc6790d71 0x22c415346c58f0a 0x24fe4488622927b 0xbb24a0c6c50db9) (w 0x19ec364494384c2 0x251e34f82a7128b 0x1a6c388c7710e21 0x1c3a4a5c4251293)) (q (w 0x19dc34d470f8f0a 0x16ec33e8760929b 0x22b436e46e78dce 0x1e2a4a8c323129f) (w 0x254e32686b90eba 0x19f435d4955841a 0x255e0e482208d77 0xcca4acc18d0565))) (q (q (w 0x112c3fe495b8976 0x1c3c392495d8fe2 0x25863bf877c92bf 0xbb233dc67b0d3d) (w 0x19fe36e867f0d9a 0x1afa366c24102d5 0x19be35382770cde 0x1aaa4b1c6eb0655)) (q (w 0x89233ac1630cea 0x91c36646ab80be 0xbe403282f68d9b 0x259e3c184d692cb) (w 0x10f24b4c1d30011 0x75410f496b87ce 0x25be0ea856a92db 0xbe24b8c6030bc9)))))) (q (q (q (q (q (w 0x13942b4497384c2 0x25de3bf871892eb 0x25e632c86531045 0x18c24bdc5a70ca1) (w 0x14a441c497d8c06 0x1974411497f907a 0x14b428949818cca 0x1adc36349838306)) (q (w 0x19e434e81508d6f 0x252c0a846b98d72 0x6342d385128d8f 0xc1c18287de9297) (w 0x261e28c84f8930b 0xbea445c88b02a1 0x1aae32781d30d56 0x14fa4c4c8f70b8d))) (q (q (w 0x262e2e285c306ca 0x263640481130fa9 0x1a7c3c6c72f0f19 0x198432e88648d3f) (w 0x264613c82f6931f 0x264e1b183670b8d 0x166a4cac6790eb5 0x1e143a449978746)) (q (w 0xc3c0de82ee8e93 0xb740b382d88f0b 0x5940b482da85b3 0x2666118832485bb) (w 0x16623b2c7710ec9 0x266e2e385c30746 0x26760b2816905ad 0x267e31d89250641)))) (q (q (q (w 0x26863f981771089 0xc824d1c29705f1 0x19fc19049a58dba 0x1ade35b820e8cff) (w 0x1a8c4d3c7770ccd 0x6fc4d4c1630002 0x17c431149ab8376 0x26be22c8622935b)) (q (w 0x83a3b1c77f0ec5 0x199c00049b1837a 0x17bc2eb46678cd2 0xa9c45886248cd3) (w 0x26ce0f881de9163 0x1b4a4dac90b05dd 0x17bc31d467d8cfa 0x26de0bb84fa8da7))) (q (q (w 0x1dea4dcc3071029 0x19c2b749bb916e 0xd941e049bd80ca 0x15ba4dfc5c30b8a) (w 0x18924e0c06100c6 0x160c2b449c38ede 0x19e633c86e2938b 0x8924e3c5ed0c81)) (q (w 0x272e0b689c9836e 0x1d6a4e6c415098d 0x17b432246798cf2 0x27462c18640939f) (w 0x12544adc4b712b5 0x4c41f3849c93a7 0x275e209861493ab 0x19124ecc9410549))))) (q (q (q (q (w 0x15c44e349db8536 0x122417d49c78ba6 0x277e24f89ce93bb 0xbb23a6c75d0e99) (w 0x1dfc3a549e184da 0x278e26e85528e97 0xbaa4f2c5710c8d 0x14ac2e049e78cfa)) (q (w 0x27ae0bb82a293d3 0x191a4f6c2270b8d 0x1ddc38349ef882a 0x1bea4f8c6eb0e0f) (w 0x17bc41a46fb8eee 0x1f9c11887a693e7 0x15cc31e47e78f2a 0x27de1f2849c93eb))) (q (q (w 0x1ce24fcc5730b71 0x69c0cb47398ee2 0x27f618787cc93f7 0x110a49ec93d0c41) (w 0xcca4ffc0270056 0xac2204a018822 0x28161ae843c9407 0x14fa503c39b092d)) (q (w 0x28262e085c5035e 0x282e20983690665 0x28361998411092d 0xb7a507c2610565) (w 0xa7430b4a1182ca 0x137440e4a138c62 0x17b43184a159036 0xa5c16a4a178a2e)))) (q (q (q (w 0x18c40d9853c9433 0x286e4fd82b28a7b 0xcac00089a70dd5 0x169c2d284e68dd7) (w 0x98c13589a8934f 0x287e26d85e4943b 0xbfa510c2810565 0x104c3204a238502)) (q (w 0xfe01f8332944b 0x289e32b86651049 0x1352514c35d068d 0xcc426549399272) (w 0x199449c44c98992 0x1d7e397875e8997 0x23a249cc3e50879 0x10542f14a2b9132))) (q (q (w 0x14e422f8630945b 0x28be0d986308a73 0x1e5a502ca050885 0x58a3f0c7e1010a) (w 0xe9c050466f8cde 0x168c4ba43a78742 0x28c645084d492eb 0x43424f8a33829a)) (q (w 0x281c24e4a35892a 0x28de06a814c940f 0x1a6251cc2810bd5 0x24bc0a74a3b8efe) (w 0x22f251ec30705da 0x1e0c26a4a3f8bde 0x290e4bb87869483 0x195c252864d08f6))))))) (q (q (q (q (q (q (w 0x197c18b89a4948b 0xd941ad8512934b 0x24be49782ee948f 0x125c24a80670705) (w 0x292e4a681509493 0xc5c1904a4d854a 0x177c30a4a4f8cb2 0x24fc1904a518536)) (q (w 0xe942cc493f8cbe 0x154c17485d894a7 0x145c2f6861e94ab 0x296612c85c294af) (w 0x10a52dc5730a99 0x171a00fc01f06c2 0x28ec38c43618a52 0xf4c1e486ea8e33))) (q (q (w 0xf4e3c5864c8793 0x7e4529475d8eba 0xcca3c5c5c70b82 0x28ee4c985c30b26) (w 0x532529c29b05ed 0x226c3124a5d8226 0x11fa44dc51908b2 0x24a426a4a5f894a)) (q (w 0x1a7c0a7492988fa 0x1b6c381469f8c9a 0x298600083770ce6 0x1792396c75f0e59) (w 0xecc2da475f8502 0x2514389451b8a36 0x532531c2a5128b 0x25341524a659152)))) (q (q (q (w 0x1cc43508a3694cf 0x29ae4a4815094d3 0x7645114a6d8846 0x29be24f8a409447) (w 0x1dfc538c7870c99 0x299253ac77d14e7 0x1e343894a778242 0x29023c6c4250c9a)) (q (w 0x2dc50d4a798966 0x29f62528a4094f7 0x1df63be877f0f0d 0x12943c3ca750c6d) (w 0x1bce379832a94ff 0x18f2453c8a70e39 0x12944b34a81924a 0x1c4e39787129507))) (q (q (w 0x1df6326877d0c79 0x1e3a542c1d911e1 0x2a1e32682f10cfa 0x2a263988887149d) (w 0x1e3c365c6e90d95 0x10f2545c64d054a 0x10ea014c43b0052 0x53a546c0290692)) (q (w 0x1d743ad4a8f9142 0x5323aec5b50eb7 0x22bc3124a9181c2 0x2a5628c84f49527) (w 0x14c454bc1a70a19 0x181c13d85e49533 0x2a762d186509537 0xa92377c6ef0655))))) (q (q (q (q (w 0xac1a34a9f81c2 0x1452550c50b0a1a 0x1b3a462c50b118a 0x29ce17786cf94e6) (w 0x1902551c5290c61 0x4841784aa58c06 0x2aa619a843e954f 0x127c555c4451481)) (q (w 0x2abe090847e955b 0x1252378c6f10655 0xa6c30c4ab186f2 0x15fa559c5e30bd6) (w 0x1dbc30f457f83d6 0x2ade1dd85c4956b 0x13d427d819f0a4d 0x27c64f8832a833f))) (q (q (w 0x125238ec72f0e39 0x4cc24e4ab98822 0x2af62ce8a089577 0xbb2064c0c90831) (w 0x12dc32044198d9e 0x2a2654484d48d9f 0x15a42b380690701 0x1934521847c957f)) (q (w 0x2b0629485c09487 0x1f9a4fbc4cf13ed 0x196c44e47e7863a 0x2b0e33284d8913b) (w 0x23f24d7c65d135d 0x198447348fd8b42 0x226e32e889a91cf 0x2477c65f11dd)))) (q (q (q (w 0x19cc00046718ce2 0x19ae33580008ce7 0x58a000c66d0001 0x1a940b1466d8d46) (w 0x1a9635381628d47 0xcaa0b1c6a902c5 0x1e3c326432b8dda 0x1a463bf86908c9b)) (q (w 0x1a32345c7710d15 0x1cbc349468d8e5e 0x1a5637486948d27 0x1bd2353c7770e65) (w 0x1ddc34146a98eee 0x1a263bb86888d07 0x1bf2357c7770d5d 0x1de419546e98ef2))) (q (q (w 0x19ae3b5866a8657 0x1bba351c76b0d45 0x1d5c38046ed8ed6 0x63ab80008ddf) (w 0x1c2a352c7570d49 0x1c8c33846f58e46 0x1bc639186f08ce3 0x19ca361c6db0d85)) (q (w 0x103452846738db6 0x1bf632c831e8db7 0x2a0a380c65714f9 0xd0c1f6470b8cae) (w 0x241a391c0c10012 0x22b4461472f855a 0x1d5e18283208e67 0x1dae1f680c10bc9)))))) (q (q (q (q (q (w 0x22ea3b8c3a50b89 0x7723bbc51f0a42 0x2ec50d477980ca 0x19409b477f800a) (w 0x230e05f82f88f1f 0x1b023adc75b0b71 0x44c1764a518ce2 0x9640b54a7d860a)) (q (w 0x1892562c2531507 0x2b2634d8ac7911e 0x28b2565c58f1411 0x10342f54a2d8816) (w 0x167c3284acd8bca 0x171c0fc8598959f 0x1d341e94ad18b82 0x37c06d867295a7))) (q (q (w 0x19d256bc15115ab 0x18145514ad9862a 0x2b764a7832495b7 0x179a540ca810645) (w 0x19cc39b4adf8c32 0xc94448862495c3 0x2b8e1e385e69123 0x2b96510818705bd)) (q (w 0x1e2a50fc261143d 0x89c5404ae78a52 0x14a42e085c70ae2 0x1d6e2b9875a9503) (w 0x22574c39d0c8d 0x125a575c0ef01e2 0x28dc211810d078e 0x229433d871301aa)))) (q (q (q (w 0x2bbe14082f895db 0x110a578c3e90885 0x29d431d4af38686 0x2bde4a78a4e95eb) (w 0xb2457cc2cf02d5 0x2bf64a7832095f7 0x11ec2e985450c6d 0x173c31d4aff92c2)) (q (w 0x2c0e0668a649603 0x2c162b781f50b35 0x22583c0d70845 0x17b42e94b098046) (w 0x113c06a8a6c9617 0x15f43788752961b 0x22ea0f6c1ed0ea7 0x17522bdc57b0af2))) (q (q (w 0x1be419e4b0f84c2 0x18343224b118ce6 0x2c560868a909627 0x254258bc3c70879) (w 0x1b9c1924b19860e 0x454254847c8dcf 0x1dfe060877e9637 0x110a58ec10d12e5)) (q (w 0xe6c2b34b1f804a 0x27c64f883da9643 0xcca591c6730df1 0x322592c4c10986) (w 0x19ca064c60907c2 0x19d43aa4b278162 0x28962088a249653 0xfc2595c5730c6d))))) (q (q (q (q (w 0x2cb6220843b0176 0x142a2bec7510af9 0x2cbe19f859f0a56 0x1702598c33f0a15) (w 0x170a599c35f06b6 0x23a259ac5c506ca 0x168c44b48e98686 0x2cde48e84d4912f)) (q (w 0x168c59cc4e50acd 0x18241f085e29677 0x2cfe30585e4967b 0x108421280ad07b9) (w 0x2d0e1ce83829683 0x1c7e376871f0969 0x2d162c283790acd 0x2bca487c59d121d))) (q (q (w 0xe542bf4af381e2 0x15fe28c85b50b76 0xe2e1ca838b0a99 0x13525a3c33f0875) (w 0x2d2e1908b49923e 0x2caa5a6c4cf0ca1 0xd7c2864b2b8bde 0x4bc17c4b4f8a2a)) (q (w 0x2d4e25984d496a3 0x27425aac3ad0b81 0x236e2ce858311b6 0x139459c839b157d) (w 0x2d661a1844096af 0x5325adcb330875 0xd9c4874b5d9246 0x160c5ad8b5f86c6)))) (q (q (q (w 0x9f42f24b5b8b3a 0x176c3214b618c16 0x2d9609582fa96c7 0x2d8c55f4b6783b2) (w 0x126405f83ee96c7 0x230e06088c296d3 0x16d25b5c1cf05f5 0xd6c59645798af2)) (q (w 0xcfc5964b6d865e 0x14ac5684b6f865e 0x2c5a5b8c32d0b3e 0xf1c2eb4b73819a) (w 0x3344554b7584c2 0x2de62c7864696ef 0x2fc5bdc3830931 0x2df652483ef000e))) (q (q (w 0x22f25bfc5ed1179 0x12e41994b81939e 0x221c1904b83897a 0x2a041d684d70e62) (w 0x2e1601581929503 0x142a5c3c58f0c81 0xa2a5c2c50d170a 0x2b9a5c4c2b3052e)) (q (w 0x14cc1994ae78b3e 0x117c22d83329717 0x2cc62978b30971b 0x2a825c7c0f116b1) (w 0xcca5c8c50b06ba 0x21c2232c46708ca 0x284a438c4110742 0x1252509c32f0a66)))))))) (q (q (q (q (q (q (q (w 0x16241994b6996d2 0x2e5618383209727 0x9c0d382af0325 0xcfc5cbc4410a22) (w 0x2e6e2c586469733 0x191a5cec60f0c89 0x2f41444b9f8b12 0x2e8e17b8ba185f6)) (q (w 0x70a5d2c5a309d1 0x174a5d3c66d0d5e 0x13745d4c7890eca 0x2eb613f82b29757) (w 0x265431b8a170b69 0x285e39389610e56 0xbe25d7c3c7087d 0x4345324bb184f2))) (q (q (w 0x14d40d685c29767 0x97a5dac5830b3a 0x18b42f24bb783e2 0x2eee0e782f69773) (w 0x2a645c24bbd8502 0x2f061f585ea977f 0x17225e1c95b1549 0x34c0a64bc584aa)) (q (w 0xe941ce8494978f 0x2f2e25d8aa49793 0xf942678bc91719 0x181c13e85e6979b) (w 0x2f462d48650979f 0x2f2e5c68bcd1795 0x190a5e6c3130641 0x16443214bd38c06)))) (q (q (q (w 0xccc2c78aa497ab 0x2f661f1895b17af 0x2cc23b5c76b0bc5 0x11f25edc4e50b46) (w 0xc0794bdd8292 0x2f86086814e97bf 0x2f8e197860d0a79 0xdda5f2c3ad12cd)) (q (w 0x190a1bbc9630df6 0x113458346fb8b16 0x2efe1628bbe960f 0x2b5a589cb130665) (w 0x16e256bc14f0222 0x5c19e4be78e5a 0x19225f4c4230842 0x1dbc26a4beb8db6))) (q (q (w 0x1bde19586f68edf 0x19d25f6c32f098d 0x13da5f7c239047a 0xa920b9c52102e6) (w 0x3840a84bf18b9e 0x1bc43b385fc97e7 0x10f25fac2950802 0x178a5fbc3e901de)) (q (w 0x2fee1f08bf98c0a 0x2fd631e8bf50c6d 0x160c5af8a250665 0x2ffe444873097fb) (w 0x2962600c1ad0b8d 0xa1417f4a598a5a 0x30165b388f09807 0x2efa35fc6bf04e5))))) (q (q (q (q (w 0x17625dfc64f0a52 0x10241f84c0784c2 0x142c1b388c49813 0x2ad655a84d89817) (w 0x165a606c1a50325 0x16cc1924c0f8662 0x223c36e84d90c4a 0x22943c488ad123a)) (q (w 0x30461e884228b67 0xbe2609c3d10841 0xf445364c1591e2 0x24ac1774a6d81aa) (w 0x9cc36186f29257 0x305e31f86308d87 0xa9a60cc0d31499 0x9c0794c1b8d96))) (q (q (w 0x307e0fc8642983b 0x2f9e1db8be711cd 0x1ea610c1b70a9d 0x45c23e4c23873e) (w 0x309e27288c4984b 0x30a601380bb0011 0x2542615c1d305f5 0x12cc5444c2d860a)) (q (w 0x30be0ea82fe9513 0xc7a618c23f0ff1 0x15ba490c4a51242 0xc3c31e4c3389ca) (w 0x199c34380c2986b 0x30de48e88e68187 0x290261cc67913f1 0x11645a54c3b88b2)))) (q (q (q (w 0x46408e86729697 0x8a4116866c987b 0x46c08f8670987f 0x310e18083209883) (w 0x3116114822d02c5 0x3032623c12f05f5 0x178a10ac023042a 0x88a606c4130812)) (q (w 0x75417d4c49811e 0x313612282209897 0x2b0a627c40907d9 0x144530495f92be) (w 0x88c4d9822498a3 0x1b1e06a86c69367 0xbda629c1830a19 0xe741c04c5584fa))) (q (q (w 0x11ba62bc56f0ad2 0xbe2236c46d065e 0x1994452446f850a 0x8cc28c889098b3) (w 0x316e0fc86469123 0x2c1262ec1ab0331 0x1792582cb3909ca 0x87a59cc27d0c0e)) (q (w 0x2f417b4c5f8306 0x4540a74c6185f6 0x42c0d8804498c7 0x1e144dd89f48217) (w 0x256c24b4785861e 0x31962b8854e9377 0x1102633c29b0511 0x882614c43b1852)))))) (q (q (q (q (q (w 0x16fe2cc85bf03ea 0x31a60b282451315 0x1662635c6bb0415 0xe641e04c6d83ea) (w 0x28365038a0c98df 0x11024dac9b50645 0xa6c1434c719812 0xd22639c5eb0bc6)) (q (w 0x110c21e8c7586ba 0x17aa63cc3e718ef 0xa6c2f54c7b87ca 0x26a263ec3e50bc6) (w 0xa1c2f54c7f83ce 0xc7a640c3e518fa 0x194218fc23f1872 0x7d42e14c398b42))) (q (q (w 0x14540d581929907 0xcfc1994c858a16 0x32264fd8b88990f 0x322e0bc81711351) (w 0x190c646c3a5098d 0x13742e94c8f8c8a 0x324e13685d69923 0x175a37bc6f70675)) (q (w 0x1aec1044c958ec6 0x326613682a2992f 0x110264dc29b0c85 0x1b264ec36706be) (w 0x1aa036c66b0d02 0x31d2340c1f503f6 0x31d6221843d004a 0x327e01180250a29)))) (q (q (q (w 0x110c21e833f1419 0x3286238843c941b 0x1262651c6030bc5 0x329655d83ef0816) (w 0x26ea4f2c9e50aa1 0xbaa653c33307c6 0x191a654c2630616 0x5b45074cab8b2a)) (q (w 0x32b626e884a941f 0x1d7a657c4dd0ba9 0x14cc2e04cb18c06 0x32d62c486429967) (w 0x155e2ab848d0ca1 0x19124eec9dd0c89 0x15643288cb78906 0x1dac483864313ba))) (q (q (w 0x178c0608cb5171a 0x277660686030bca 0x28bc14b86fb02d5 0x277630185e513ba) (w 0x32d62b4839d0add 0x1e7235cc6b9041d 0x34c4554cb9810a 0x32f611988149977)) (q (w 0x289c2dd83b70f39 0x254e4a9820e8b77 0x20624aac17712a9 0x3842114cbf8e02) (w 0x330e33188de9983 0x2c1a235c10908d5 0x209c3db80d714c6 0x27ac3f24a638fde))))) (q (q (q (q (w 0x11ac2338a6293d7 0x30341e3826107ca 0x1e22235c5e50bc6 0x27ac33b882f0cc2) (w 0x19442d287ef1056 0x984235876b0852 0x11ae60685e50bc6 0x76c0018a291909)) (q (w 0x1cac4ca85b693d7 0x200c08987ce8e57 0x203408987d89453 0x1f3c3958b52960f) (w 0x2a42395c661106a 0x1cac4bf8cc11292 0x89c3f785171452 0x2464f818f0446))) (q (q (w 0xa640a389eb03ae 0x1634298816b04fa 0x15bc5c885710752 0x123c2418b3b160a) (w 0x168c214876b091a 0xf1c4ee84ed153a 0x11142f285e30182 0x264a14cc46b181a)) (q (w 0x73c0b58333035a 0x1234483856f1672 0x1674214876b168a 0x3046068299122a) (w 0x15a214cc5e50bc6 0xe02235c59d0b0e 0x15bc247c2fb00ce 0x73c65a833307c6)))) (q (q (q (w 0x241c517829702d6 0x178c14c85e50182 0x1fe45f9883c8e57 0x1b8c34b89950b6e) (w 0x29324a4c3250dba 0x155c3b5497f81c2 0x1e542dd45578bc6 0x198c43345bb903e)) (q (w 0x1f9c44586590f2b 0x54434e89950b76 0xf9424745bb9972 0x15a4395832f0aae) (w 0x241c0e78cb50ade 0xa64517829702d6 0x155e2f285e30182 0x17c16880a10b75))) (q (q (w 0x1f94066800901e6 0x1cae32a85b48b77 0x28465c8a4d0fdd 0x3343f285bb0042) (w 0x277448382fb04c2 0xd941b585a50a2e 0x11ac2d1853d193a 0xa5c0b58907039e)) (q (w 0x17942f180c1145e 0x155c32782990c62 0x7e4247856c8b77 0x1741c0448f839e) (w 0x123c2dd81fb0ada 0x168c29e832d07ca 0x241c0e7846b0aae 0x304517829702d6))))))) (q (q (q (q (q (q (w 0x123e14c85e50bc6 0x15b4249c49305f5 0x124a2ddc1cf03f6 0x241c14b816b039e) (w 0x25fc3fc44938182 0x2c1665e85b693d7 0x27ac58288cf0ec1 0x8cc4a44761944e)) (q (w 0x289c3b0883d102e 0x1d841688a628ec3 0x28465c47618fca 0x1f943b0894980fe) (w 0x15c40fc82fb021a 0x1dac2dd84930ada 0xcbc1b58365091e 0x155c2d285a30a7a))) (q (q (w 0x145c0b581cf08d6 0x28bc3188907052e 0xf1c13089dd0532 0xa662f285e30182) (w 0x1aca247c9e70c99 0x191a249c1c30ce2 0x16ee2b88557893e 0x88410f805f1611)) (q (w 0x1dae17d8c610ec3 0x102c1f849e7838e 0x105430a49eb8912 0x2c263238a638c86) (w 0xaca59dc1c702d5 0x31a25c8c18b01d2 0x2b344794c698b42 0x168410f4cbd8bca)))) (q (q (q (w 0x1dbe3b78622998b 0x69c14b82ab05ad 0xd1e5a78346998f 0x1432664c4e50a29) (w 0x2fc2f34ccb89ca 0x6b40d3821e999b 0x162c5318b9a999f 0x334620583ec94c7)) (q (w 0x165a4f7c9ef0c29 0x190c0ee83a50b42 0x772669c9090c8a 0x191c0fa85970b42) (w 0x334e6698331082a 0x335611281cb1365 0x15a266bc59118d1 0x33662d281cb0b16))) (q (q (w 0x194266dc1c705f5 0xa5c17b4cdd8b4a 0x184e4f7861299bf 0x1f7a4f7c3b7105d) (w 0x1792670c4a5094e 0x11643d74ce3934e 0x11643dd4ce58fba 0x327429f4ce7909a)) (q (w 0x33ae1db889a99d3 0x2322676c59f1325 0x129c3e54cef878a 0x33ce2c185c299e3) (w 0xe0a67ac3e918ed 0xaca67bc49d140e 0xda40854cf98316 0x33ee2d28c568217))))) (q (q (q (q (w 0xbe267ec5a30a25 0xfc46504cff8512 0xbea650c32d0662 0x268c67f4d01839a) (w 0x1f4c259884e99ff 0x27cc4184ce199c2 0x17cc3bb88589a07 0x17bc42e4d058bde)) (q (w 0x1eb42f787a89a0f 0x342e20886449a13 0x34362ce859f09cd 0x165a687c4dd0fe9) (w 0x190c0ea8d11874a 0x69c1114d138c8a 0x33ee0ea8cfa9a2b 0x15ba468c5a511a1))) (q (q (w 0x17b45714d1783aa 0x3336666846e95c7 0x34463218d110c89 0x33142d081d51335) (w 0x10f401480f29a33 0x34760c08c489a37 0x23c68fc08d0011 0x348e047821c9a43)) (q (w 0xe8c1b285bd077d 0x84013822286cb 0x131a692c64f0b7b 0x2c941d08d2792b6) (w 0x191c4848d29882a 0x72c2354d2b83ea 0xf0c19683c488d7 0xf1619883c08787)))) (q (q (q (w 0x193c0fa81f9043d 0x88c03081de9a5b 0x69c0b28ccf1a5f 0x14642db4d31835a) (w 0x13a269ac2331a67 0x160c3234d378bba 0x27a62cf89e89a73 0x34a63218d290c8d)) (q (w 0x34ee294859f0b85 0x14fa69ec0670269 0x34fe2e285c90b3e 0x29026a0c60f0c85) (w 0x333409b4d438cca 0x351617b82f900ca 0xcca537ca6f0c89 0x4bc24b4d47877a))) (q (q (w 0x19542b9875c9a93 0x6cc1b385408ebb 0x6f42a74d4b8c5e 0xd9c1ae88969a9b) (w 0x28362678a0c9a9f 0x21b26a8c2ab169d 0x192a6a9c6570cba 0x199456e4d55964a)) (q (w 0x137445f83d29aaf 0x112c22687c4917f 0x356e22c87b89ab3 0xa6c2ef80c10515) (w 0x35646ad88409abb 0x1edc22688269ab3 0x10ec1af8a8c9ab7 0x3586030821e9abf)))))) (q (q (q (q (q (w 0x358e0db807f0439 0x88a47dc1d711f5 0x6ac1114d619ac2 0x14d44cd4d65835e) (w 0x35a6129816a9acf 0x19ca6b5c1130f91 0xcca6b6c6f3010e 0x2fc4f546118c22)) (q (w 0x308e02e8c2293d7 0x2d12437c4cf10dd 0x16944b74b458b3a 0x2b062cf8ac092df) (w 0x1b3a52cc59f14b1 0x167c4c146cf8c12 0x27e632a89f89307 0x27d2369c6530da5))) (q (q (w 0x169c62f49f58caa 0x33ce2ce8cf298bf 0x32267cc0f119f1 0xd8c5b640c988ba) (w 0x35be3298bcc96db 0x23ea69ac65b1a69 0x199419048fb8b4a 0x1e1632a87849ae3)) (q (w 0x359a18fc663063d 0x196c4604d6782ca 0x28fe3298a3e9183 0x2d2a4cfc659133d) (w 0x19845f34b4b8cba 0x2f3632c8bcc97cf 0x2ad2582c6611609 0x17c46824ab58cba)))) (q (q (q (w 0x35ce32987329a0b 0x2a0250bc655142d 0xc04a4a818b3e 0x1407c40938126) (w 0x198428d409581ee 0x32626080c881ef 0x2d5a07cc65b1655 0x1994490451b8b46)) (q (w 0x2cae2d18c269243 0x224258cc6591631 0x196c2bf48918cc6 0x2a063328a808aff) (w 0x22a5abc1f50b2d 0x1792613c66b0d0a 0x2c7a6bacacd0c32 0x62c5c44b1f8042))) (q (q (w 0xc00281349aef 0x35e624f8496826b 0x2cda6bdc4dd09ed 0x77a3b9c7730966) (w 0x2cde10f8d6103ea 0x16626bec2b502d5 0xe641c04599865a 0x360615d8d7c9aff)) (q (w 0x262a6c1c3490881 0x36162d0818d02fe 0x1d8229fc5990a7d 0x2d3c2a0459980ca) (w 0x14644364d878a1a 0x1a40ed4d8990b2 0xf226c5c5690ace 0x32d42cd43c9866e))))) (q (q (q (q (w 0x14644344d8d8ad2 0x9046be4d8f90aa 0xd1c28a4d91835a 0x20fc2f78842868f) (w 0x3656206843c9b27 0x10a6cbc0b7026d 0x49c17c4d9986d6 0x367602f82fa9b37)) (q (w 0xbe26cfc2ab05ed 0x5a44c88da18ef2 0x368e1408cbc9323 0x2f526d2c5910c8d) (w 0xbda6d3c5910c26 0x367c10e4da983ea 0x36ae13c816a9b3f 0x218a30bc40d0c2d))) (q (q (w 0x21326d6c8670bde 0x1b5a6d7c7dd0952 0x19c09b46a58d4a 0x188236bcc6105f6) (w 0x16943b54db18a32 0x2fc2f54db383aa 0x36de1f285e29b6b 0x19ca6dcc3e50051)) (q (w 0x19ca087c111021e 0x4bc24c411181a2 0x36f62f68db69b77 0x8826dfc37d1575) (w 0xbd26e0c5a1049e 0x2e942b642f584f2 0x2fbc3794ba58ad6 0x1b6c4f586449b87)))) (q (q (q (w 0x110c1ae8a009b8b 0x12241f64a01887a 0x2c2460786149b8f 0xd0c2894c0f9a22) (w 0x303a6e4c4e7134e 0x122c36b4dcb853a 0xbd609582f48917 0x373646885a51381)) (q (w 0x373e60781f91611 0x36366c681f90ad1 0x35e229fc53f1335 0x29d43694d79878e) (w 0x2b8c31d46d38ca6 0x1c743bd8ae388fa 0x1d826e8c8a5115a 0x112c5204dd38262))) (q (q (w 0x375e32b8a409bab 0x35e22780d71161 0x242458c26d0549 0x161c2c885bf013e) (w 0x171c00385c30746 0xb540c980f304a6 0x69c157802702d6 0x10e45518513053a)) (q (w 0xabe294859f0862 0xae42dfc2c302d5 0x169c2ac81dc9bb3 0x1a44fb4ddb83ea) (w 0x71c63049f780ca 0x377e15d816a9bbb 0x1fba6f0c4cf1051 0x17126f1c82b02ee))))))))) (q (q (q (q (q (q (q (q (w 0x44c3e94de59a52 0x37a60a788eb1bcf 0x5aa6f3c1211bcd 0x37ae16782c90b22) (w 0x27126f6c59f1709 0x14a46f649c58b3a 0x170c3158bd49bdb 0x37be6f58afb04a6)) (q (w 0x37bc6f8c5a10fc9 0x1ee460c87f09bdf 0x1ec42268a6c9be7 0x37de4bf87f31beb) (w 0x37cc6fb897f0ff5 0xbe465c8b6d04c2 0x131c0ab81430782 0x37bc5e982d1057e))) (q (q (w 0xe842e1864f0c1a 0x94c321862b0b92 0x256a5b6cdeb15f6 0x1724168815b077a) (w 0x94c6f586430c56 0x2db65b684bf15f6 0x1fec3f98df50fe1 0x202464582a69be7)) (q (w 0x9b413782650cee 0x37d60a88a4d0d36 0x1ee607080d30f71 0x37cc3dc8df51061) (w 0x2cb40fe81e1008e 0x32e41ad84bf028a 0x2f4c0f183c102b6 0x349a596c3a103fe)))) (q (q (q (w 0xe845968157077a 0x33cc2e4864f0b3e 0x18ac316860d0b86 0x94c16882bf0c86) (w 0x2db46f78deb15f6 0x1fac0de87f6965b 0x37ac596864696db 0x349e32e8966965b)) (q (w 0x1ecc61dc65d1875 0x37be61d87c29bd7 0x1f2a6f9c65d1169 0x3543f84df5822a) (w 0x1ef23dcc7b90f62 0x23aa3f8c17701a6 0x3262471c20b11c6 0xdbc2a84df782ee))) (q (q (w 0x2144714df98ae2 0x325e64b864c91c7 0x37ee3fe817710ad 0x238a6fec08511d5) (w 0x280424b48e3837a 0x37fe26783e5140e 0xd9e1af836710dd 0x38061ad836310dd)) (q (w 0xa9a701c65507a5 0x13c63f4e0581c2 0x89263fc20d0412 0x17b450f4e07834a) (w 0x1ce431082a309ee 0xc8a50fc88f0cee 0xea42cd4e098466 0x1c6638c8b1a9c17))))) (q (q (q (q (w 0x222a706c0870ce1 0x324a445c231010a 0x5dc4284c9387a2 0x383e10688ed0fee) (w 0x87a708c5731a99 0x2372709c2f70556 0xb4c0b54e15839a 0x179a70cc2cb1c2f)) (q (w 0x2e421e4e1b8502 0x28460b48a109c3b 0x53a70fc18d1a59 0x12ac3784e21810a) (w 0x2b661898ad89c47 0x1da22bcc3af0af1 0x12bc3bb4e2597de 0x12bc25586f29c4f))) (q (q (w 0x38ae1be856e9c53 0x22711c4af1c45 0x74c17b4e2d86fa 0x38c609380089c5f) (w 0x882719c3e30665 0x4345474e3583ae 0x38de3a6854e951f 0xd1a71cc4a509ad)) (q (w 0x11542bd4e3b993e 0x474333457b88a2 0x15f6351857c9c7b 0x1a8e69d81f51335) (w 0x92c71fc24502d5 0x28241af85c09c83 0x39160d281989c87 0x391e31e854908fd)))) (q (q (q (w 0x2b8e4b0897715c5 0xdda724c07f0445 0xedc71c437786aa 0x12cc4b34e398caa) (w 0x393606e86669c97 0x44727c3550dd5 0xe4c0248407014a 0x53426a84d70c76)) (q (w 0x1dec0a0813f029e 0x22dc349867b123a 0x44c25982ed0da2 0x11f2203c657061e) (w 0x14b46794e5193e2 0x191c59a8b249ca7 0x16ec26b4e558b22 0x1b944ca891d0b72))) (q (q (w 0xebc6e145bb8dc6 0x31760118c5c9caf 0x309272ccd591179 0xfec3004e5b894e) (w 0x397630186448c03 0x34c272fc26d0831 0x39860d985a119e6 0x3792731c65b1b61)) (q (w 0xeb45604de5966a 0x8cc58c4e658ae2 0x13ec1a985269ccf 0x15c46a64e6989ee) (w 0x264c1d283329cd7 0x1a844754e6d8b8a 0x39c60b782a29cdf 0x39ce08c826b150d)))))) (q (q (q (q (q (w 0x39d610781490551 0x39d40ba816f1351 0x2a1c175811d061a 0x1b2c35d8ca91ce6) (w 0x38f2175c64d0cfa 0x3647264ca98232 0x3936252863a9c7b 0xa9a247c1bd091d)) (q (w 0x1b2c3264e73819a 0x175430085d89cef 0x39e627289dc8c03 0x27a62cf8a4713d1) (w 0x58c26f85f30ba9 0x256c3224a478e6a 0x38360448e0c9cf7 0x120273ec0c1050d))) (q (q (w 0x383439a4e7f80a2 0x16742e24e8189c2 0x58a742c5831d07 0x10447364e879c1a) (w 0x33f427585109cdb 0x12940908ae299fb 0x3a2e3328afc9d13 0x3112746c4e5068d)) (q (w 0x250c7444e8f9c46 0x14d40b549438242 0x7c40fc856a9d13 0x171c2c98b8a9d23) (w 0xeec6a34b8b8b8a 0x5aa749cb8b1a8f 0x58274ac25b04aa 0x92c7304e9784aa)))) (q (q (q (w 0x3a6614e86429cc3 0x34a274dc4dd0bb1 0x183c6884e9d966a 0x253c46f4e9f82d2) (w 0x3a8613d8b3e929f 0x188431284010bfd 0x2ca659485808bff 0x5aa751c38d0b01)) (q (w 0x1d2c2a94ea58c16 0x1d1c7344ea794e2 0x170a755c6751d53 0x38346224ead8366) (w 0x2f061418bc09d5f 0x1b2758c65f1b61 0x3441cb804b03de 0x504177863d019e))) (q (q (w 0x1a5433e896114ba 0xc3c39887270d42 0x32fc412404b8226 0x7be528827680db) (w 0x1cc43658e050fd9 0x136404d832484ef 0x19ec48e86dd17e6 0x1fcc70286c90d8a)) (q (w 0x11d466043979032 0x1b2433d87131522 0xe5c25287ff1c0a 0x21b4252884c8d2b) (w 0x5b44b982a294a3 0x135439886cb0446 0xc8431a8622997f 0x1b1436e8eb38eda))))) (q (q (q (q (w 0x5b417c82610546 0x32fc41a88150446 0x134265fc8330fde 0x2fcc3f74eb58836) (w 0x3ae639886a11d6f 0x171c5f985171591 0x13641d689ef0fde 0x2b2603f8a271d72)) (q (w 0x1342518c4a51461 0x2b244194eb9825e 0x3aee22588329593 0x3af636e869717e5) (w 0x32e475e89991029 0x3b0651387ef1d7f 0x20c5488b271981 0x12bc1da86f30102))) (q (q (w 0x188c26a84d9080a 0x1a5c387888f123a 0x1b7437086e51d7a 0x89c3f78815064a) (w 0x2d92593c833106a 0x7c417d4b6583a6 0x18d426a425f84be 0x1c9475ec6230642)) (q (w 0x1a6c34b888f0dba 0x1b743b68ebc9d87 0x3af636486c5123a 0x3845488b1d0549) (w 0x289c3cb8ec31d7a 0x1e6e225879b0f5a 0x1fea75ec7010f41 0xf1c1e885e71522)))) (q (q (q (w 0x3b0c1cb86951252 0x2a444a68e04872f 0xb5c14e83970ffa 0x4bc179816d034e) (w 0x32fc1108223021a 0x2c9c76087e51592 0x19ec5484397944e 0x381408686c90ff7)) (q (w 0x268c34b8b149253 0x6b419282d70dba 0x3aec1cb494d844e 0x32fc0b68928872f) (w 0x3b043f48ac90446 0x21b43ff844b129a 0x13521cbca27072e 0x5b409782770d2a))) (q (q (w 0x1f8c5648223197e 0x1fb42258ebf164e 0x289c0af83971046 0x9dc3cd87aa84ef) (w 0xe5e59d821e84ef 0x3ae41cb82ab05f1 0x5ac1228862872f 0x24c417f46959442)) (q (w 0x1a54155818b0422 0x135447385ef094a 0x1b94447891d0c46 0xb8411383250dc2) (w 0x18d44a84397872e 0x223c48e862309aa 0x8c419286e10dca 0x57c51383970fca))))))) (q (q (q (q (q (q (w 0x18d60e38e12872f 0x30dc372469582d6 0x89c122832510ce 0x97c2e346958d2a) (w 0x43428b8867075a 0x53c31288e709b2 0x1b9434b888f123a 0x21419286dd0dc2)) (q (w 0x5ac34a87e50462 0x289c20d844b072e 0x71c75c82fa84bf 0xbec0f98146872f) (w 0x1a5c0a7810d0d2b 0x8c404283250dba 0x106c0b583970fca 0x20623cdc15f144e))) (q (q (w 0x434097814f1462 0xe5c3f280850d2a 0x2094411816b0896 0x289c20d815f0f36) (w 0x1f8e75d84d48f37 0x1e6a3f4c44b0e01 0x9dc15b82c10206 0x1a540978ebc8f37)) (q (w 0x1eac0b5844b02be 0xb0415b879b0f5a 0xc8213bc10304ee 0x1b7454884d5027a) (w 0x1b24362867b123a 0x24a666d816a8f37 0x1f3a4a6c6711889 0x7d417d4a3194f2)))) (q (q (q (w 0x289c54487ce9593 0x29e43e64a898896 0x20d42258a271512 0x21b457b87dc9513) (w 0x9dc0a98a891046 0x1a540b54277944e 0x17e402480c28d2b 0x267c0a0813f0bf6)) (q (w 0x293c36f8691062e 0x30e71181628093 0x1f92348c67b18b1 0x5b4102899f8446) (w 0x7ba58ac22700fe 0x2c5473a41ef815e 0x1aec0708a651156 0x22aa593c64d0d96))) (q (q (w 0x31ac3264c379972 0x1f943f08c6b8462 0xc9265fc16b038e 0x299c5484e138476) (w 0x26c3854a6781c2 0xc940a787970fe6 0x299436e86a101c2 0x4bc08688ad0c9a)) (q (w 0xb2c16981030d2a 0x26e0a98277144e 0x20d218cc6a50631 0xb1413b409b8136) (w 0x16342b5409b8136 0x1a5618b87ce84ef 0x1f92352c3171d15 0x1a943e74eb992d2))))) (q (q (q (q (w 0x2c9c3f2409b8136 0x5ac17d8cdb036e 0xa9436286dd064a 0x1f22593c26101c2) (w 0x33844b34ebd95ee 0x26e04d88349d7f 0x9da749c2551d25 0x26c40a4277839e)) (q (w 0x3b0e07087ee8137 0x20d2762ccb91156 0x112c3d54ec78cae 0x1f3c25988349d93) (w 0x1e0c3f1c7e31d97 0xb446a981551d9b 0x3b366a98ecc9d9f 0x266a768c9ef0f39))) (q (q (w 0x3b3c04d4ed38a52 0x3b5608a8a328137 0x31ae3f2808518d5 0xbe276bc3b10dd5) (w 0x121c17c4ed98286 0x3b7676c84c91db7 0x71c0fa85c50fcd 0xc941d6822702d6)) (q (w 0x1b1448e86dd09ae 0x98407082a50d92 0x1f9c65f87968fcf 0x20540a182fb036e) (w 0x26c513849f02be 0x20523f3c2d30596 0x3af43f64b27964e 0x13242438835164e)))) (q (q (q (w 0x26c51387e702a6 0x26c76e82d30596 0x13540428ec88fcf 0x1b24111891d0fca) (w 0x3844bf82a500fe 0x34646188324964f 0x3b0439887e5110e 0x1fb43cb895d09aa)) (q (w 0x127c20d8153164e 0x9844ce809b144e 0xb5c0d981ad198e 0x20ca4cec7e7052e) (w 0x1f9c4ce8a899512 0xb143f3c09b1dba 0x5ac1cb8c6a933b 0x6dc13c841b0f56))) (q (q (w 0x135468488cc872f 0x127c1cb844b04be 0xbec0a98279144e 0xb04080809b0286) (w 0x97e3f3899d0502 0x127c12f8dd51045 0x2a244ce809b144e 0x3b3c04d8edd133a)) (q (w 0x22b436e89988137 0xe5e252882884bf 0x129457a47e789aa 0x71c1218220919b) (w 0x9240bf8222933b 0x5fc0d682229513 0x51c2c4807a95eb 0x7d400380c703ba)))))) (q (q (q (q (q (w 0x1ee72e86470512 0x2c9e72e8c8d17a5 0x30c638e841d08f9 0x180c635ca2f02d5) (w 0x32fe5bc8332991b 0xedc3854d19964a 0x3b0671e89629d7b 0x318c1fb8389010e)) (q (w 0xd54350847d08fe 0x259c3268a4112ee 0x4542538a6514e2 0xe240448d6c9d93) (w 0x11fc63183d707ee 0x25dc1aa86a108fa 0x29c44b3864d1482 0x20fc6b6c115094e))) (q (q (w 0x3b7612d816a9d9f 0xcac46f87050771 0x19142f6861f06ae 0x223c24f84ad0962) (w 0x1e2452088b5110e 0x35b43eb48df8c9a 0x2c5445547d790ba 0x5aa76fc64f15ba)) (q (w 0x2992770c2c1056e 0x30c652088a51862 0x108a76ac4a71da9 0x2904532871308ea) (w 0x115476b4475914a 0x135426b811f08a2 0x36434b891d029e 0x222c36e86e501ba)))) (q (q (q (w 0xbe276bc0851332 0x12fc0978b9d00f6 0xbea03dc15f188e 0x38640fa8645090e) (w 0x7d45d04ee38c06 0x7746304ba182d2 0x34443078289000e 0x164470c4ee59742)) (q (w 0x193c04d8ee31dca 0x3b8c2c58e189dc7 0x193c04d841b09a2 0x3b965f280a09dc7) (w 0x256c0f881f3007a 0x386432382fb093e 0x140038131012e 0x3b8c6a08bd30512))) (q (q (w 0x26c20d84d100f6 0x368417b403d8c9e 0x121c5ce8e1680f7 0x36a420d84d105f2) (w 0x368601e864f0136 0x368476dcedb0c8d 0x26c20d84d1007a 0x3b4445a403d8c9e)) (q (w 0x3b8e76889669b43 0x7c43068e9d1715 0x193c56482fb17aa 0x3a742438da49d3b) (w 0x3a74165816a9d3b 0x1994330881f05a6 0x26c01e8eb51d3b 0x157c0ee403d8c9e))))) (q (q (q (q (w 0x1b6c564849b00d2 0x4bc32282f90c8e 0xa9a773cc47097e 0x384225879b1dbe) (w 0x1e6e3f788330f9e 0x277e45e89df1481 0x1e6a76fc5370b8d 0x260475a88151dce)) (q (w 0xf6327809b007a 0x157e034855f1685 0x237a01ec2c50079 0x1f9441987cf0896) (w 0x193c04d80991dce 0x3b9c0af8981102a 0x3ad4327809b007a 0x1e6e22589de807b))) (q (q (w 0x378446fc70b1069 0x209438588189687 0x1fbc76487ce9d6b 0x3ba60a98ec99bc2) (w 0x1b5c14485dd0add 0x3bae32782f718c2 0x135a776c4cf104d 0x24742f686371cca)) (q (w 0x1b944158aa312c2 0x26644aa882f0dbe 0x1e7425282311d7a 0x378441a87ef102a) (w 0xe841e04e659972 0x134275ecb350b8a 0x3bb43f28a271cca 0x4da732c109007a)))) (q (q (q (w 0x3b244134eef80be 0x39940a98a270fca 0x199c3a74e65807a 0x3bce1a4843e9de3) (w 0x20cc3ce84a51dad 0x378441a87ef102a 0x1e7a76bca2709a2 0x3b5c267881704be)) (q (w 0x3640244ed7944e 0x1a5c0a7814d0112 0x1f3c08a8a4f0dba 0x20d43f788151066) (w 0x209c2678ce11bc2 0x3ec7328ed702a6 0x1e72024c7e5007a 0x1f9440a8a4f84be))) (q (q (w 0x2406480820a9ccb 0x399476bc6651029 0x73c77586429ccb 0xeec2634eeb8b16) (w 0x164412a860d0b8a 0xeee3278da517aa 0x5aa77acee9104d 0x207c16982cb0776)) (q (w 0x3bd433286611d3a 0x12b437943bb82a6 0x260477444ad8962 0x12473283bb104e) (w 0x209a024c03d0fca 0xb14024403d807a 0x12c60b6820e8777 0x23745108903036e)))))))) (q (q (q (q (q (q (q (w 0x293c3f249038502 0x240e07689029ccb 0x3a761dd89811cc9 0x2052774cda91dc1) (w 0x2bdc41a4e9d9d3a 0xc5c3694af78f9e 0x2bde4c08af69deb 0x1fc0f883a71399)) (q (w 0x240c46e86470c86 0xa047748ee1020e 0x37843e78d6d1062 0x2bdc26781530fca) (w 0x12401e83bb1302 0xf640a8e9d02a6 0x3b12024c1211861 0xeee3f288270cca))) (q (q (w 0x384481ca2914c9 0xeec33281530fde 0xeee40a803d104e 0x20d24e6c2610831) (w 0x8c43ce4af7860e 0xeee16283ba9863 0x2d0274eca290d3d 0x6f45394b41869e)) (q (w 0x19ec10188ea9dd3 0xc1c4528b1914e6 0x2bdc4a84ef78242 0x3be622588bc95ef) (w 0x12fc32285ed1066 0x209c0af8c3115ee 0x1f941dd880309a2 0xc143e74af7807a)))) (q (q (q (w 0x1e6c3ee4c3192a2 0x29ca3cdc985060a 0x1e6c74e82031452 0x200c57b81531862) (w 0xeec01e88270fca 0x1e6e0d285c28777 0xeee40a86650775 0x15ac7428b3518dd)) (q (w 0x23aa57bc64f0b06 0x37843ce899910ee 0x82a618c6651972 0x30c44014e9d85ce) (w 0x30c61dd803d0fca 0x1b44191820305dd 0xe4c7274efb8dca 0x135c26a8403014a))) (q (q (w 0x247409f81411102 0x129c77d86930cf6 0x37846f387cf060a 0x19942678089010e) (w 0x2943488de8814b 0x133c01e87e51006 0x205461881530776 0x20dc07087f2807b)) (q (w 0x4fe33d8c62814b 0x18dc31d839103d9 0x7b66d4816a8283 0x7b60f68ba102d5) (w 0x1ea1c9c9411c09 0xe4c19243bb84fa 0xe2423f43938cca 0x128c538896712ee))))) (q (q (q (q (w 0xc00281368807 0x20dc76787d08d23 0xbec0e6816a8d27 0x4c40044c319762) (w 0xbe2767c1331c9f 0x112c51f4c05980a 0x3bfe56c8e289dfb 0x4e2780c29b02d5)) (q (w 0x1faa781c003000a 0x130c6554f058242 0x17145648daa9e0f 0xc6414782a29e13) (w 0x3c3632f894e9e17 0xaa2787c27f1b35 0x196477b46b78d6e 0x73c2c381fc9def))) (q (q (w 0xe042b54f1180ea 0x193c78381cf0b16 0x6cc54b4f13899e 0x193c71d4a978c9e) (w 0x315e3278c569c77 0x3b8264dcc9b1611 0x161455b4f15977a 0x15cc4174ab78c9e)) (q (w 0x12fc3234f17905a 0x30b63328c2c9e33 0x3c6e25184a10de5 0x3c7643084a5108d) (w 0x178c2f280c1120d 0x178c73e85e49e3f 0x3c8e13082a89e43 0xf1c24d4f2585ee)))) (q (q (q (w 0xf2e1e586ea9e4f 0x52433984030de5 0x191a794c0870112 0xf242124f2b890a) (w 0x147c31243c98846 0x290433984a10de6 0x22404383c901b6 0x1c44456876d0896)) (q (w 0x128c52043c98f12 0x2a9a1e4c44b0792 0xdcc2404aa7837a 0x5547644f2d823e) (w 0x3cc626386469e5f 0x3cbe2398f2f09a1 0x6bc799c1f102d5 0x3cde1368aa69e6b))) (q (q (w 0x3cbe3f28f2f0079 0x20ba79cc1771af5 0x19744198661165a 0x214279ec03d1e77) (w 0x3cfe40587f71bee 0x19dc0bb8c991005 0x1fd27a0c7ef0f12 0x3cfc7a088091e6e)) (q (w 0x24b43c486771062 0x3847764f3f94e2 0x326415388071ddb 0x22c27a0c7ef02ee) (w 0x20243fa88451dda 0x19dc79f88311e82 0x7b45844eed8f12 0x3cfe6d3816a83db)))))) (q (q (q (q (q (w 0xb1c0f68eed131e 0x1f9401e82d1059a 0x20cc77e883483db 0xb440aa8ec9104e) (w 0x20c401e87e503da 0x200a0f6c1ed1d8e 0x29c4496882d1e6e 0x53a764c7ef0fca)) (q (w 0x3844584eed8226 0x378440187ef104e 0x3b2676487890cee 0xbe464d8ba11269) (w 0x193435082d117c2 0x1f9401e81591972 0x26c4134ba19d92 0x3cbc3278de11937))) (q (q (w 0x2e864188ec91742 0x2e82764cb2d1065 0x2efc4334efd9e7a 0x3bf432b86611aa6) (w 0x7b65d081ed09d6 0x200c5d0cdfd0f39 0x2efe32686a102b2 0x133c6feceb7104d)) (q (w 0x32e432686a11052 0x2efe5df81591dfb 0x214442d8db110bd 0xf45df87e49e5f) (w 0x3cde32e8832977f 0x11cc79ecde91005 0x32e43268efd0d42 0x3d061f4843e9dfb)))) (q (q (q (w 0x248e253892318c5 0x2efa7a1c1691a21 0x2b1279dc03d1e76 0x36921ddc2530776) (w 0xeec49a85911d7a 0x2f8456443bb8c9e 0x1a8424f864717c3 0x3b4465c864d12ce)) (q (w 0x1f940ac83bb126a 0x3af601e8f3b03da 0x263a1ddc1590775 0x3cec75e83bb05a2) (w 0x20d20f6c1ed007a 0x3b1441343bb9462 0x3af62678ebe9463 0x2efe0f68ec7177d))) (q (q (w 0x3b16330865710cd 0x5aa79dc8eb1025 0x2f842e24f45859a 0x19344b386a1075a) (w 0x209c2678ce10c9e 0x5541688d531e8a 0xb1c562864f0136 0x1f9401e81591972)) (q (w 0x209a5f0cbbf03da 0x56404d8ed11d7a 0x2efc5f08ec502aa 0xaf401e864f03da) (w 0x56401e409b807a 0x2efe076882683db 0x2f8641782350f39 0x33c275ecc630f9d))))) (q (q (q (q (w 0x259c33d88291bd2 0x20ba7a2c4cf114a 0x3d145184f478cc2 0x34aa518ced11972) (w 0x5ac57b8e85166a 0x193c2c18159064e 0x3bf257bc2c7059a 0x5640aa82d11aa6)) (q (w 0xf404d8af70fca 0x5544c78a3095ef 0xb4457b87e503da 0x30cc4c541ed807a) (w 0x161c5d186d71463 0x2bde327816b039e 0x161c2488a311745 0x193c0b58b6b039e))) (q (q (w 0xb4416682c715ee 0x1c1c1ed4a3182aa 0x28c4129893487b7 0x1c1e0f6803d0136) (w 0x2d0a518c1550079 0x3bac0ac8af79da2 0x326a5a1c2c709a2 0x2d0c26784871736)) (q (w 0x193c518891716d6 0x1c1c0f6803d0136 0xf415e803d059a 0xbe44b28136807b) (w 0x7b63278a988137 0x11d622680d508e9 0x20ca383c9df1065 0x2d0e3db8a3188b2)))) (q (q (q (w 0xafc0ff803d0e0e 0x30ce22c88108e0f 0x205264dcb4309a9 0x129441a47078e0e) (w 0x1c94775c4d51a57 0x55c4018ba10d2e 0x1f1c22c886c9dfb 0x3d263c18c9a9e8b)) (q (w 0xf477e8f45094a 0x290277ec2bf03fe 0x3d362398f4b99c2 0x2d0a619cc330f65) (w 0x3bf47a681ff007a 0x37844134efd857e 0x3d3e0ab87a09e9b 0x30da7a8c1570f55))) (q (q (w 0x3d343db80d502ae 0x30de77e81ff007a 0x3d4e6ac84cf19cd 0x28de3db8a29146d) (w 0x1f727aac0d514b9 0x30dc1dd4f578966 0x7fc01e8efd1ea6 0x12c41a4c37857e)) (q (w 0x1362025c8030f9e 0x12947a24efd9da2 0x193c7844f599936 0x134409782f91ad2) (w 0x3bf47a6841b0fc6 0x13641d682bf056a 0x3bf67ab886c8fc7 0x1f8c784c1571d95))))))) (q (q (q (q (q (q (w 0x7fc01e8f5309aa 0x3baa3f1c2bf186e 0xf43f18c379eb2 0xaec3c182bf03fe) (w 0x258431d88348fc7 0x3d666708f489eaf 0x20aa7adcf171069 0x20cc3ce882f19d6)) (q (w 0x3c5c31e4f5d8f6e 0x364c31d4f5f906a 0x20527b0c8431082 0x32e2383c7070fc6) (w 0x127c57647e382ae 0x3b444514aed9482 0x2dc57748a39972 0x55c48140f581ea))) (q (q (w 0x11345764f639146 0x11d4414831d0e0e 0x1e2428c8ac6889b 0x29b60428a6c958f) (w 0x362a576c1691b4d 0x326a6c5c59d0b06 0x43424f814d1142 0x532450c49d092a)) (q (w 0x30345594da79452 0xcbc2098a8c9ecb 0x23cc20a84949ecf 0x3da665e85e70ac2) (w 0x2e0c60685610929 0x31dc09a834108e2 0xab46ff8443087a 0xf943288a9d1ed2)))) (q (q (q (w 0x140c60684709ed3 0xab4221843d067e 0x3d9e7b388f29ed7 0x23cc19884151491) (w 0x3da615f8f689edb 0xcfc0338ab908e1 0x37fc221843d0012 0x139c14182ad15e6)) (q (w 0x3da47b685e30bce 0x1c1c15f882707ca 0x2ae622680fb063a 0x2bce40188811051) (w 0x338464d87310d42 0x3cf45ee88289ed3 0x1cc439286a10e2e 0x2f766708f691936))) (q (q (w 0x16747b4c1571eb9 0x136461b8ce69edf 0x3b440a786970e4a 0x51c08681571972) (w 0xf1c7b78bdc9ee3 0x194415f8a9d01f6 0x3dbe55c831d0e0e 0x1d4670804b1935)) (q (w 0x3d7404c82510142 0x7c2388331077e 0x31d4221843d0682 0x179c0b582ad18ee) (w 0xafc7b782b51ece 0x209c07d859d153a 0x1c1c328844d1572 0x1f9c41a401f863a))))) (q (q (q (q (w 0x4340a786970e4a 0x1724004837f0d02 0x11c444a802d065a 0x12e222810b0856) (w 0x30dc4278ce70fcd 0xcb426281468217 0x10ae004834900e6 0xccc2c9807903f9)) (q (w 0x10ac001834103c2 0x1cc4350814f021a 0x24c02584410216 0x94c0ff81571972) (w 0x1fc3508f3c8097 0xda426a80a10e62 0x3ec5ee41e1888a 0x1fc12883a68857))) (q (q (w 0x1a845a181511146 0x326c19687310086 0x1cc7b8849f098a 0xacc06680f10012) (w 0x167c65e8ddf0a0a 0x213a1d3c2b50196 0x2f8410546819e76 0x13141d281fd036e)) (q (w 0x1cc435d8cb91ee2 0x327428847e78216 0x1cc199872317bb 0xc9c3f3472380f2) (w 0xab40b5872302ae 0x32c1d385e10556 0x194407d859f056a 0xf1c21583e107d2)))) (q (q (q (w 0x1c1c2268827057e 0x12a1d3cab9063a 0xab40b580cb19d2 0x139c65e82b50556) (w 0xf8421583a70b52 0x194407d83c707d2 0x1134413801f057e 0x7fc18e87071572)) (q (w 0x1864209843a8097 0x3dac65e85e70a06 0xafc32880fb056a 0xc74383844d104e) (w 0x303454643a78096 0xe9c2738ab3065e 0x209c00f82bf0096 0xaec18e8707089a))) (q (q (w 0x204c090884e803f 0x30cc52e8ce48097 0x10ae2738cbc874f 0x51a391c3a10989) (w 0xcc423847e780e6 0x30de5de8d809573 0x2dc00480f1104d 0x26440b58e1505f2)) (q (w 0x139a63ac281186e 0x288415f8da30a0a 0xaec61b865118ea 0xc7438381ff003e) (w 0xdec51a401f889a 0x2e844144a35940e 0x1cc43508ba19006 0x21b420387dc986f)))))) (q (q (q (q (q (w 0x28fc43144079022 0x3045064c7590ce 0xacc05e8b890566 0x6f44304a0d9712) (w 0x114c3794cbd9026 0x53a70ac3af0766 0x19ec35d820f00a6 0x3cee04388a50c9a)) (q (w 0x1dfc5c4802b1911 0x3dae68188bc9ecf 0x3bf27b7c2bf1066 0x7c7b74efd9ea2) (w 0x264613c8990803f 0x28c263acc7510c9 0x7e00f8a31857e 0x17927a8c2bf1685))) (q (q (w 0x343476482ad16fe 0x2dfe18e87070ca2 0x94c2e488f51a51 0x5ac67488f58b22) (w 0x2f52764cb2d1082 0x2cb40b58e590bda 0x3a8447a816a9cb3 0x167c5968ce91a1a)) (q (w 0x2dfc7648e590ca2 0x19446868ea10b3e 0x23d615d831d0e0e 0xad415d8b2d1e7d) (w 0x3ec226801f11ea 0x23d45968b4291eb 0x28247ac01f01f6 0x18c6538a0b1c02)))) (q (q (q (w 0x179c128807100ce 0x5ac4508a350876 0x31ec1f2850315d6 0x20b2038c0cd0ca2) (w 0x127c32388031cd6 0x1a5c3a5872509aa 0x136c0ab8da70d32 0x48441442519146)) (q (w 0x145c5cb4a359006 0x17b421684370c4e 0x7fc12886450bd6 0x127c34d888f153a) (w 0x2bcc34b872509aa 0x209c4518071019a 0xc7438380cd055a 0x1c615d82bf056a))) (q (q (w 0xd742818b3d08e1 0x1f9a128c43d0886 0x56c65c84d9151e 0x129c3e746279da2) (w 0x55c0f088291147 0x191c19381fb0c4e 0x13540ab8c3683c3 0x5ac0f0849f098e)) (q (w 0x23fc2388895065a 0xaec15981910012 0xad41f080cb07ca 0x194415f825107d2) (w 0x2f720f0c31d0e0e 0x190c1d28333067e 0xaac2f08d5d0c8a 0x209c12883e103c2))))) (q (q (q (q (w 0x3ec15f883300e2 0x1c1c32888f5089a 0x3442038c01f063a 0x158445041e1983e) (w 0x191a128c3e518f6 0x2e7c19945618aaa 0x2b34216843706da 0x127c1d685610bd6)) (q (w 0x3fc26a84d9005e 0x1a6c34b868b0e4a 0x16a4413825115e6 0x14ec06680fb03fe) (w 0x113415f82bb055a 0xc74383865111ea 0x2bca017c071003e 0xd7423842519152))) (q (q (w 0x2e6a216c43d0886 0x110c0b5835d12b6 0x3cc22b0c3e5087a 0xcb40b5858b02ae) (w 0xac7ae8c2908e2 0x15841598a1b0006 0xc7438386510b52 0x357437d456183fe)) (q (w 0x3ec1f0856102d6 0x16a415d82b5005e 0xc74383865103fe 0x1c415f8827003e) (w 0x11c22b0c44d11ea 0x5ac1ae858b144a 0x209c2b0843d0886 0x113407d81ff0b52)))) (q (q (q (w 0xc74383865111ea 0xad40178071003e 0x1e62017c2bb057e 0x2044404880d19d6) (w 0x3ec7a8802e80e3 0x23d40668f62805f 0x165c205864a86bb 0xa2c65083f102d2)) (q (w 0x1942145c0c11aba 0x29ba2b0c31d0e0e 0x2832313c3df0c2a 0x1c1c31384430a12) (w 0x275c5374509863a 0x2a7414582b311fe 0x10b44eb8d0a8517 0x1584284828b087a))) (q (q (w 0x3ec41382b5057e 0x7c01788f5089a 0x28c41ae831d0e0e 0x5ac5318bd08517) (w 0x1c1c15a82bf0576 0x7c1aec1ff063a 0xbe145802f11ea 0xa2e4eb8d950c29)) (q (w 0x64400488c30859 0x5340668a21104e 0x127c26a87310d42 0x376c669864717a6) (w 0xc743838651153a 0xa0417c8065021a 0x3a846ef450991ba 0x23742d48bbd0ac6)))))))))) (q (q (q (q (q (q (w 0x2fdc5c780088ac3 0x14245e984451ab2 0x3ec0ff85611bb6 0x19418e87070ca2) (w 0x113446e828105f2 0x3ee00f802f11ea 0x209c1458a010c89 0xbdc17d82ad1b8a)) (q (w 0x303c584859503ea 0x1c1c54e8991057e 0xa2e1ae81ff063a 0xa2a1aec14316d5) (w 0x7c01788f5089a 0x14b44cd401f81f6 0x3ee0b28259005f 0xa2e3e58115100d))) (q (q (w 0x1eda226c5731a0d 0xc3c7744509857a 0x9d470686c08c4f 0x297444087d284eb) (w 0x1b062b987868c97 0xbea44ac1d90011 0x5643db48a18286 0x7e00f850891eb)) (q (w 0x1eca284c9f51091 0x37ac408407180e2 0x6d60da8d9891ff 0x36e24c8c1fb1c15) (w 0x4ac6804a0d899e 0x24462d38910944b 0x2bb2518c64f15e9 0x2e44424a63965a)))) (q (q (q (w 0x15e632a8578910b 0x3c4a537c65b1a65 0x9547884a8f944a 0x2dae1428ccc95eb) (w 0xbea466c6571199 0x19842dd448b8916 0x2dfe32b8e4c8b77 0x1d6a5cbc65f15b9)) (q (w 0x195c4a1475b8caa 0xf1619783c49287 0x20bc4158d031139 0x102c1988b7a97a3) (w 0x31c25bdccf707de 0x1e4a5eecb1f004a 0x5aa3c9c7a1094e 0x27ac5004c1f83ea))) (q (q (w 0x25dc3b18afe93d7 0x30de2e8855295ff 0x2c2417d82bb183d 0x12541418d3c98e3) (w 0x3622650c5eb092e 0x318a653ca93147e 0xf1c6a44ccd810a 0x5fc2d2896c99a7)) (q (w 0x33a613f800892db 0x33ae0c685a71b0d 0x1afa402c44b1009 0x329c6c746bf8002) (w 0x113c3de4ca79526 0x1db45e84d019072 0x33743f24bd1915a 0x3d543ec4d07803e))))) (q (q (q (q (w 0x14fc4c54d0b8f82 0x34ce61c87e48a7f 0x329c63a4d95803e 0x18943b987ca98eb) (w 0x2024038851902ae 0x1c64088813101a 0x29e445c81570fa9 0x14646c48773916a)) (q (w 0x2902653cd591526 0x17ec2fc81e31c4e 0x329c433885302d6 0x17e66ac8a93117a) (w 0x219452088e71df9 0x356445687250bf2 0x20f4685880c8bf3 0xaf415d85f8994f))) (q (q (w 0x29e43e545f9856a 0x1dcc42c4d0b9026 0x362622588428ee7 0x7c3f2897b0bf1) (w 0x366656388588bf3 0x1f922fccd950bf1 0x6437b4da7803e 0x11643db46f789ee)) (q (w 0x3443354db998ea 0x1ac40a781510152 0x367c02b81c300fe 0x78c0e38a5b0a9e) (w 0x36440b584dd0ae6 0x219442b87c510be 0xaec6dc886910da 0x29c4350874b056a)))) (q (q (q (w 0x369c0ff82e10c9a 0x369c66e84e71b46 0x21ec3b941c3857a 0x1dce0b888ba8d63) (w 0x31d42f784590f85 0x3d14456876d0c42 0x21fc63a82bd0a32 0x20cc15e8c7510f6)) (q (w 0xaf4619807090d3 0xedc3c840718386 0x33926c8c15708b2 0x15cc6c88ce1186a) (w 0x18842f68db70eba 0x22b4563876d0ef6 0x21a427385f900e2 0x2b1a038c519057a))) (q (q (w 0xaf403887bf08b2 0x1c615e86b1106a 0x1ac66db83e51ed9 0x12a408b8e4714e5) (w 0x219c18786b11092 0x25dc456877b10b6 0x21fc6d0411794e2 0x203408b87d902ae)) (q (w 0x139c2fc82bd00e2 0x36ba038c8690386 0xc3c61a86391b7a 0x1ac442641178fba) (w 0x1eac43685f91c72 0x1c943bd811702ae 0x15cc40885f9115a 0x1c4436886510be)))))) (q (q (q (q (w 0x341c0e184e710d2 0x45e4bd8da680e3 0x2d1c199407180e2 0x17e62228b168387) (w 0x201c3e58ccd0f31 0x32845168ab28d63 0x1fc6b2479987ca 0x1c66ca807090d3)) (q (w 0x3774004808f1eb9 0x31c460f8d9f00be 0xaf415d8b0902d6 0x369c0388327056a) (w 0xaec66b8d7c968f 0x2cfc0e38dde986b 0x337414088dd09ce 0x1c46d38c35168e))) (q (q (w 0x2cfe697821e80e3 0x2d1e25680810ce5 0x247456388e70f45 0x22ea61acd59114a) (w 0x239c3d54c718762 0x2c8e591833a999b 0x20f6432844b1079 0x28dc0ab8c351999)) (q (w 0x28de452891d0cf6 0x28de51b81591b41 0x28dc4208ac71071 0x55c0ac8ca69083) (w 0x22d44528ed10cf6 0x201440848419082 0x210415e8d58900b 0x17c445d484180e2)))) (q (q (w 0x22f42918d8f0be6 0xecc0b581e31526 0xad452088b5071e 0x1dda51bc2bb1066) (w 0x2a4c45e89ad0be6 0x1db41c78d7d03c6 0x218c4568a41116a 0xaec51b886510a6)) (q (w 0x28de563882a935b 0xf946504c359066 0x127c768815711c2 0x26b461a8a41116a) (w 0x210466e84e700e2 0x5b44c340719b4e 0x841866a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(15,106115154051119),(20,999917878962176135),(23,623994626362167588360891498665),(30,14966702233),(31,954875282531164297),(36,576511335945920571),(37,1135026965348057115),(54,1135026965750415424),(56,614090803521227673239272030296),(61,1053945129088696492),(73,11678122127),(74,117659959230615),(77,981887535050621074),(82,981902378725490711),(97,4612104892778641981480),(100,9335146994218279608473),(107,38690090808156164995727385),(122,73450139590326015885500550),(123,1657386792527913033),(124,114852565094406983399596124),(125,76171219038350535688724649),(133,12987642871351694524544),(135,224852074258438),(136,1841985993033531402),(139,1040453572666777728),(154,102265051635847),(159,235851351302158),(160,63140926257732844179407098236942032968),(177,222104838832168),(185,13208413748962376736809),(207,891425031574052344718489616454),(218,128103306305670),(225,69823657410009293121011916),(240,1139544862251368625),(246,1121523315976691881),(247,34456525915544701768908806),(266,100067437764751),(296,119859250724886),(303,70373106638865),(314,34456378341592113434738703),(315,8781708637711678005421),(325,981886983817609243),(332,9187577560622870315190),(343,75264524642108318028071063),(364,136352328237208),(366,136351657074840),(373,38690238179429178918953002),(378,6899906541816393212043),(396,37478951172067865624117276),(399,37783101309046965024546833),(405,216059672625224),(419,8781690634858845749382),(430,1058467421017710749),(432,9187564047074940551344),(434,15906709713),(435,1094502817254269129),(443,32039818118579697450835978),(453,1630361895557636173),(457,391848905400516646),(459,14630756445),(467,86447346525261848728248342),(477,138548935131224),(481,16107839632),(482,14295900304),(484,38690090803654766539169807),(485,284752506234715910802440798214),(489,3473536),(493,14352080346988189212690),(513,70374851715098),(515,9298276008122253246514),(524,576493741612089370),(533,9298276039463570030770),(534,74961592138866218084008086),(550,73148645725928042867335277),(562,136903761952921),(565,1085496717980590253),(566,136354006220952),(567,133603213394067),(570,70374851797017),(581,995407130629849244),(583,4722848401019082522671),(585,17531121683048928624328710),(598,224306613780509),(600,1360178899841269774),(612,138553297944732),(613,414379548592275504),(644,940906973449409311594649436220),(653,8966180598543021744346),(668,1121530462063894697),(670,9187577558973267247304),(671,5111781311226268831380319266767016),(683,16980475997),(687,15906463915),(688,5132051341127333068551268915929262),(700,1657393389933232205),(701,37783396483989686670753832),(702,33853944816841031007174696),(703,61147003124512628533347499552801423432),(716,8781442908837834277003),(729,576527280340926529),(733,1445794576190799920),(734,1071953480082710663),(735,136901480054956),(764,999917324843294803),(767,931043344366755122988932988980),(768,921139219441970303187357696050),(776,1139545409590984885),(777,1117027414004564148),(779,1135041812513841332),(787,38690238395604159854518298),(794,8781492452833191387309),(805,1288149350664855574),(806,3539072),(819,213856219643910),(820,13651153631026661179442),(821,218254266155014),(822,213308745809960),(823,34456525915544702910005266),(824,222652312666118),(825,224851335921670),(826,224853617901608),(827,3449143),(828,3023169),(829,3514655),(830,3547451),(831,4722659249834732961818),(832,10552672637127211581454),(833,3186959),(836,3186967),(837,3449113),(838,3514649),(840,119857237680263),(841,73148055830957293189120047),(842,85770296107069),(843,3383583),(847,8590147598),(848,3547423),(849,5111783787106347402141972267663531),(850,8389140509),(851,3187043),(852,3187015),(853,1004405532986228875),(855,3186987),(856,86446239720617425618026543),(858,3383599),(859,16624574905800796888285198),(860,211692274780913678),(861,3547439),(862,3186995),(863,17531416866987303042629638),(864,4722929496602325114972),(865,207996898847108949220239237138),(866,3383607),(867,396364600662237198),(869,3547447),(870,106114953126063),(871,1139544312226996437),(873,563016481593065532),(875,981896331747737756),(877,136355885244595),(883,4722875446807511965744),(884,3219787),(885,3099395317538511470598),(886,218258695880776),(887,3285323),(888,222656742391880),(889,224306009833544),(890,3318099),(891,7261360160768925175141195842125895),(893,139104597401773),(894,1441220604597854256),(896,8389353560),(899,1004403330808021039),(901,8389353552),(903,3383639),(904,3449175),(905,3514711),(907,3383643),(908,1292601818639646749),(910,3514715),(911,37480131907821365445066780),(913,1135028616763703505),(917,13577366650333306880080),(918,3023201),(919,102266595106962),(921,70376865300584),(924,3449191),(925,3481959),(932,3383659),(933,3416427),(934,3481963),(937,33853944816845430664527916),(939,1441222253865295901),(941,563012083009585200),(942,563012083009781840),(943,1099011914909311159),(944,8781442908838840983698),(945,3416435),(946,3449203),(949,1071959527463968938),(951,576527280542285912),(952,8892402621749313249456),(953,255041038339229630809367740455),(955,36573880323514957748928556),(956,1053937981860438171),(958,576529479028670524),(959,1035943925054292115),(961,2891904),(962,309519165923766777377276010522),(963,576529479565672540),(964,3440768),(965,76171219038350535756062928),(966,576509136654090262),(967,981878737481195666),(969,981870490338172944),(970,1135039056150757441),(972,41875712506513727203578876721913847964),(973,8892402629997260775591),(988,117659959230487),(1003,73148645865543478868140079),(1008,819750799357165583),(1009,106113408557071),(1011,8117346601489736564875),(1012,68727597654103),(1016,8486186851289478258711),(1021,235851083079706),(1026,1117010367815032890),(1054,1117024663345430617),(1056,13208765064919227703399),(1076,1071984816164249615),(1079,1094495120471548102),(1080,14832836817),(1081,1612398074985767010),(1082,1360113478899417105),(1083,2629919),(1084,21542158358),(1085,1117019161626460249),(1086,8486186887577791701081),(1087,1117024659184681049),(1088,157236270161942),(1089,10552654622728702066710),(1090,12550594707),(1091,3547457),(1092,238052857880624),(1093,576496489585623057),(1094,157242713587726),(1095,3449209),(1096,4464621029226359300143),(1097,4722911482203211309104),(1098,1058448728246075526),(1099,1094503917638443206),(1100,119311441690777),(1101,544997684231667737),(1102,13872496542763753201752),(1103,1035947773545725979),(1104,121508585619613),(1105,10469744731),(1106,3506304),(1107,2842752),(1108,2351232),(1109,8590114830),(1110,3383424),(1111,3088512),(1112,1396179110363324438),(1113,576509136183967766),(1114,8590655568),(1115,3383611),(1116,1080990364070625361),(1117,3099395317540793450536),(1118,70376865300568),(1119,4722884455657577693222),(1120,544999334170386520),(1121,14161502355),(1122,74962256325246109491986630),(1123,8966117539901095993546),(1124,71334740879533037279838348),(1125,1053928634199130136),(1126,68727262109756),(1127,29058351118),(1128,1058448728514674830),(1129,11142297321521979711530),(1130,12550619179),(1131,11142675620042320863246),(1132,11143121552821555945486),(1133,76473524293741835720483018),(1134,133603213631658),(1135,16912179280),(1137,3948013091778749390865),(1138,8855139778499468304443),(1139,193521630511121),(1140,8523395679932774555783),(1141,157236270161934),(1142,11142315338119512449038),(1143,226507516026928),(1144,1094477525801844870),(1145,138555110105300),(1146,12953198616),(1147,126457864577158),(1148,8892402629997260824749),(1149,1062978716488294539),(1150,1085496714558021771),(1151,1116994972370567226),(1152,216198623455821838),(1153,102265051414550),(1154,157233853964302),(1155,102266796662930),(1156,139104596893867),(1157,2629947),(1158,562985691509047338),(1159,1139543212648366288),(1160,1044962122311065775),(1161,1139547611231568050),(1162,16175161566),(1163,106114416181401),(1164,3121505),(1165,1121530463808848073),(1166,3514721),(1167,2892097),(1168,4612095889978306289712),(1169,576510785451433998),(1170,3121473),(1171,120407060603014),(1172,842272098110210202),(1173,1562782060006162458),(1174,3416379),(1175,1292566082363932698),(1176,707150362641645626),(1177,102814874558598),(1178,12953419929),(1179,8781690611216795689130),(1180,8966117539351138853014),(1181,3481903),(1182,38690090862208706373009430),(1183,544999332492353596),(1184,2629943),(1185,126042102344546816096698427),(1186,2810167),(1187,157783609884694),(1188,7674638245172531814415),(1189,1044962120432017583),(1190,19646963250823611354791942),(1191,70376328011823),(1192,70373106745392),(1193,576486593645559822),(1194,4722830383871055749134),(1195,8781442908839042203787),(1196,1040432131183337622),(1197,139103053766856),(1198,1117010367546597430),(1199,188572150399041),(1200,3416445),(1201,213310893555784),(1202,12550815883),(1203,8590688336),(1204,842269349062525062),(1205,8191340775807120490643),(1206,8670811988390934077609),(1207,1062978718233223343),(1208,1139547611231699122),(1209,12550619187),(1210,1094504467595583658),(1211,3416411),(1212,136352327803005),(1213,15503966383),(1214,1139547611231748312),(1215,47832447205390),(1216,16644571265),(1217,1085494517078286505),(1218,1134992872366907451),(1219,13208413754460270542886),(1220,72846562326922064265871494),(1221,74962293218737005958398120),(1222,1035930179346415643),(1223,16644964481),(1224,138554573168781),(1225,1085498366644265136),(1226,3481969),(1227,1135039063399211180),(1228,1441222253865197585),(1229,76171219038350535755694252),(1230,8781492448434943303822),(1231,1071953479478657070),(1232,8486484158686758821927),(1233,12550840474),(1234,1855551774074085405),(1235,16040878255),(1236,1918659564040838266886),(1237,32340684347767820887670790),(1239,206716307144729),(1240,11142315338119445266446),(1241,71939720181062681064751242),(1242,38688024574646132289126426),(1243,13208332681418425950255),(1244,105561505374267),(1245,9335052420824927109274),(1246,1071985919098314891),(1247,8892402629995381784720),(1248,1071985919098216587),(1249,1589841045326987352),(1250,1139543212648317098),(1251,111834973357709642949214290),(1252,1071952929722843179),(1253,1071952928111419431),(1254,806214706070511642),(1255,16980344949),(1256,1139544862318485724),(1257,9335052420824927125704),(1258,8191340775256492564627),(1259,1117027414004408500),(1260,176475307655190),(1261,139102986346675),(1262,9335174031210683580598),(1263,139096811839576),(1264,11585073225236054728730),(1265,13355960682153647882282),(1266,13356582241024900415530),(1267,1071959527463968941),(1268,1085497268072161446),(1269,73148203436467520950984854),(1270,1085498367650955313),(1271,16106790929),(1272,34457559077345613054541842),(1273,138546586230899),(1274,14020088508102268911676),(1275,1094495120404078731),(1276,13577366650333239574576),(1277,126455515504774),(1278,7084252354570109820987),(1279,999917328870465671),(1280,8191349782456284315798),(1281,8191327264455261339783),(1282,999917328870744214),(1283,999919527894032538),(1284,74962293218737005958660296),(1285,134704738697353),(1286,1094495120471548039),(1287,100615380688935),(1288,136352328163480),(1289,9298280542513911234761),(1290,8634112159971199967296),(1291,874060931337305936670510252112),(1292,864791196027125912),(1293,8486326530506415587462),(1294,17833685210871661313736710),(1295,1042418960044743255793500348454),(1296,1094477526070509718),(1297,8966176068551893532811),(1298,102815948316811),(1299,16913006721),(1300,12483526683),(1301,8191322754810400415879),(1302,133605831188693),(1303,136905573990569),(1304,1004403333962997902),(1305,576511335744094230),(1306,14631256091),(1307,1035898291160490072),(1308,1094498968359362743),(1309,72846562326914918312706221),(1310,4611978784842115661838),(1311,68727597850712),(1312,8590688344),(1313,576511335945879578),(1314,68725584314442),(1315,8195009592078595304595239553302568),(1316,8634076146574324023500),(1317,20871036942),(1318,30239925387278),(1319,79173427666991),(1320,1135043460169924701),(1321,134702725243050),(1322,7505387856700126030729720984199195),(1323,13873055053439984148568),(1324,1085497268072095913),(1325,13356005721448725102666),(1326,157234122432534),(1327,1558314196654440474),(1328,3911052058430999183366),(1329,1139543762806513837),(1330,8590147606),(1331,47832447205402),(1332,194069640986649),(1333,23018520590),(1334,34759975017706603029930001),(1335,13577348635934797389872),(1336,3408000),(1337,576493741612023834),(1338,3121280),(1339,70374851567638),(1340,70377133506589),(1341,69519986937908556828139654),(1342,1414166021082071069),(1343,576529479565672539),(1344,75264524642054433703206972),(1345,1085473625149415596),(1346,8966176068551625236614),(1347,576493191252230170),(1348,8781474434036165386382),(1349,70372435574806),(1350,8486502191785355919560),(1351,76473229064760865743806621),(1352,157236001693722),(1353,70376865202264),(1354,13208413754460270772294),(1355,127008761438377),(1356,1121527164602957993),(1357,1121529913046130869),(1358,15772475614),(1359,170430141227058),(1360,8781695141208057888968),(1361,1121530463808970968),(1362,1139547611231781084),(1363,11585037213481465954351),(1364,972895731106103367),(1365,14563672156),(1366,14832836736),(1367,1558296054712582203),(1368,8670969634721743126733),(1369,9298276039463033012434),(1370,544999333566283856),(1371,8892389112049741201553),(1372,1117012018358452376),(1373,8191340772507713495179),(1374,74962293209729256948105416),(1375,8781713157805590659276),(1376,1121528814205984976),(1377,193519952724033),(1378,132504104632497),(1379,576527280341049432),(1380,130304678666394),(1381,626472622171621152804904214728),(1382,133605831123122),(1383,16175128798),(1384,76171219038350535755956428),(1385,2973824),(1386,224855966539786),(1387,1842129483596013582),(1388,1842040971433844776),(1389,9187573055923462799573),(1390,8590467120),(1391,76171477315273469722001586),(1392,195164521971718),(1393,8458366497383761163934009743867930),(1394,5030639290387257434695406313472150),(1395,76171514199766513923891408),(1396,139102986543307),(1397,118209782145162),(1398,1139547061408899245),(1399,133603213631642),(1400,8966117537150907105427),(1401,157244794028054),(1402,8892389092256384262289),(1403,1135039062459736208),(1404,136902151143596),(1405,16711688364),(1406,8590467132),(1407,8458081755156015649691427482067026),(1408,940873120095320660024565923891),(1409,10134487066),(1410,13577668391508340703279),(1411,1080966175620202523),(1412,1139547061408858292),(1413,1666466560019808338),(1414,544983389170769934),(1415,1666430276203339874),(1416,3763460089243790032902),(1417,1139547609688015048),(1418,130845172359183),(1419,999917878961684563),(1420,68723839295536),(1421,1558314196654506013),(1422,12549775387),(1423,999917328870269063),(1424,8781713157805590683853),(1425,3173164278885084381190),(1426,139103053611165),(1427,9335174031209542615196),(1428,37480832969660159670714408),(1429,74962367014719950362837190),(1430,139104932995265),(1431,1085494518957662409),(1432,9187550532427432255689),(1433,1085498367919333575),(1434,1085498367919333552),(1435,71939831077705953421156518),(1436,1121529913046163637),(1437,842272098110234792),(1438,1139544311555875029),(1439,71939720181063231424790694),(1440,6937420966373134871370592548429897),(1441,16644243545),(1442,1085496717980950733),(1443,28110181767801028426719238),(1444,176480206946392),(1445,544986136809275417),(1446,15973703895),(1447,1071983720075436198),(1448,120409074057373),(1449,1585337445967921181),(1450,1085498367919587409),(1451,1080994218401956011),(1452,8523395679932774531207),(1453,76473450479736795956920521),(1454,576511335207223318),(1455,1139543212648243401),(1456,1139544311555645621),(1457,626471110903657165626373988556),(1458,102816082534539),(1459,129205166907531),(1460,73148203431966121018425546),(1461,134156727574675),(1462,8633913996085943459883),(1463,73148535482366097423524041),(1464,9298244509318174605513),(1465,999917878961135639),(1466,1666447872617250931),(1467,10134487054),(1468,139104395952333),(1469,599233709365912283561411625098),(1470,599233709365916789913845137612),(1471,1711436585662898236),(1472,1139531660594716760),(1473,121510733349021),(1474,71939646596776408078729384),(1475,1139544862318362829),(1476,8929061901822569136274),(1477,75264524673627467636146349),(1478,136903762043084),(1479,8523395679932774801543),(1480,824256600088977543),(1481,1139541013624946888),(1482,1441222257891876923),(1483,8120705072),(1484,574474002033427431583712354478),(1485,139103993299117),(1486,139104932823221),(1487,139103993299149),(1488,1288149352678817839),(1489,1089973926376145066),(1490,1090000867967975594),(1491,17531343052985563827470346),(1492,576524531696156754),(1493,4722888963655520280658),(1494,842273746773524627),(1495,972895730300797011),(1496,102816619602074),(1497,10402922518),(1498,1139547611097555113),(1499,7084346957107501006992),(1500,1121529913046409394),(1501,129205167079597),(1502,1094503914618151085),(1503,100615582834774),(1504,1094498968963309715),(1505,9335174031210750632136),(1506,8892393620597372199057),(1507,157233853972505),(1508,1067475172176052429),(1509,9335174031209609765079),(1510,175930249584693),(1511,1121529911972421813),(1512,76171255940843676426510424),(1513,139104933011692),(1514,139104597450925),(1515,76473745663681218024734920),(1516,76473745663681217957617864),(1517,9187573052624927908041),(1518,599230082440861437500792627335),(1519,819738705199775883),(1520,131951059410991),(1521,9335174029561080512725),(1522,14026801244),(1523,508966137426739217),(1524,103375185313602399407587400),(1525,9335169523761758757043),(1526,995415378108162204),(1527,1842034374364004401),(1528,11437508310083813433366),(1529,157236001693710),(1530,63140926257734053179022696360545189960),(1531,8966117537701804040339),(1532,1121529913046376658),(1533,1121529913046393045),(1534,1139543212648243404),(1535,194072392769584),(1536,1085498367650955433),(1537,1094477525197996179),(1538,8966176068550148702342),(1539,1666430276136091730),(1540,1089990971155439762),(1541,74962256325246109492125894),(1542,133605831155925),(1543,76473708765688922161709228),(1544,12618090910408166268950),(1545,12618090910408166268998),(1546,1094477524124123270),(1547,9335174027911947329752),(1548,30239925411854),(1549,238047958712342),(1550,819746951604134034),(1551,130304208887976),(1552,1630397080600928354),(1553,111611974123661),(1554,12765561280206010277917),(1555,1697181528371671154694),(1556,8191327264457341853834),(1557,102816082509963),(1558,35738087718941),(1559,1058448728716075162),(1560,842273746907775115),(1561,1116994972370542650),(1563,109412029908191688335450154),(1564,16175055023),(1565,8120926233),(1566,224854087524358),(1567,1747432393037717551),(1568,222657211752454),(1569,1441222253865295925),(1570,1819489987075645487),(1571,120409073991837),(1572,8781442908838572466311),(1573,129205167055002),(1574,8892402596458196713614),(1575,981904030141407378),(1576,3911052058430999224326),(1577,8781695141208057569449),(1578,133603213615274),(1579,8670987650769452613770),(1580,3506241),(1581,139102986313901),(1582,1049465169229701263),(1583,1040428282691272873),(1584,12550750355),(1585,157236269916174),(1586,1630433364417462314),(1587,1103514961828012178),(1588,9150670557827942441133),(1589,1121530462130831532),(1590,1135037413930401963),(1591,114912589840528),(1592,25390430908734917042307089),(1593,8966135548799832473746),(1594,623996742129952887596410413144),(1595,8486502191235264069766),(1596,69521425968616430548181126),(1597,1094498968963571890),(1598,1094498968963571893),(1599,6125438744705404038538038238920710),(1600,73450582456316567458594962),(1601,8892402627794479456427),(1602,71939609680754869359984774),(1603,1040449725651321031),(1604,599232499111764944048062873734),(1605,31131758528153741401669642),(1606,9335174031209408135340),(1607,1139544860774793372),(1608,13651113095330943262802),(1609,111829918476942290041921591),(1610,1878064824006098994),(1611,576487143736950822),(1612,1396179110363324454),(1613,1585403418477854812),(1614,1049460773398061206),(1615,1071983720074961031),(1617,1139547611231699154),(1618,4908892835657731691631724427624587),(1620,213858971246598),(1621,139102986543277),(1622,8929205975224974860378),(1623,13651113095330943262770),(1624,9335174031210079281335),(1625,9187564047075276095689),(1626,1071985919098724522),(1627,1139544861110395091),(1628,9664061455),(1629,70372435369998),(1630,9298212957725321977899),(1631,1139543211641569480),(1632,1540279456911474743),(1633,175929444278319),(1634,1085464278964977830),(1635,136352328212647),(1636,8966189605742276296870),(1637,8966189605742343676070),(1639,130853629149353),(1640,995415378779332754),(1641,8191345281054136311891),(1642,71937949244090909535092874),(1643,9335169526511208620205),(1644,1139539913509036205),(1645,102816082665626),(1646,15772401839),(1647,12550840490),(1648,138553096110173),(1649,1099011915781652655),(1650,1116978479696125980),(1651,1117012564556595289),(1652,842273747645841542),(1653,74962256293718160435437736),(1654,1085494518353567920),(1655,594282553597862061690189906060),(1656,837755298839748666),(1657,1139543212648366256),(1658,73450730043779953600913542),(1659,8634076146023963771018),(1660,968374537145409671),(1661,8670987648018593210506),(1662,1089998668676251814),(1663,1089973926375932050),(1664,8486466127797655748697),(1665,138554706436213),(1666,623991297499098549949783703596),(1668,9298248963432396005392),(1669,9297996768450802548794),(1670,16175194339),(1671,8486321992267675230262),(1672,1139544862251368620),(1673,76473561182699992212930731),(1674,1071953480082858126),(1675,8781708649256550097071),(1676,1139543211104600221),(1677,67103352950441142543122578),(1678,8781442908838773792903),(1679,788210208870621318),(1680,96217066512527),(1681,6494042137350181625991),(1682,1004399485672153223),(1683,8120926288),(1684,139104060317896),(1685,16912195675),(1686,1067475718978773158),(1688,1071985366658310313),(1689,16175054894),(1690,111225640025577860217970735),(1691,134705611301043),(1692,139104396075228),(1693,1121528814205984944),(1694,914332989407846546),(1695,74962293209714411527602344),(1696,139104932954293),(1697,6174736449),(1698,9003105602539030462620),(1699,132505379938449),(1700,8191345281055680061597),(1701,16108036313),(1702,13355929156955920621615),(1703,1094503917571219657),(1704,8781690634857973473459),(1705,16913465473),(1706,1139544861982654621),(1707,532528),(1708,136353804386393),(1709,14362542169),(1710,134704335896755),(1711,8597218688323234226386),(1712,1071953480082833547),(1713,792729752825061391),(1715,76171514199768713148104873),(1716,1085473625149415592),(1717,819740898048262171),(1718,576523980329312285),(1719,1441220608355999797),(1720,21475369020),(1721,68727597858920),(1722,9298276039463032750258),(1723,73146875099735434166681735),(1724,999919524135018579),(1725,13208386729564038815782),(1727,119860794843274),(1728,12953510060),(1729,69521425955105635021537414),(1730,74962293209700666021634215),(1731,74962256325246109491724454),(1732,1135024762164027481),(1733,76473450479738993033724076),(1734,76171182144862937689759914),(1735,9150675058121249792105),(1737,9298249001915302977622),(1738,1085489568940482688),(1739,981870491076845706),(1740,76170812714524474545676376),(1741,102816283861139),(1742,102815746875531),(1744,131951060058200),(1745,9298276039463032807607),(1746,139104395952301),(1747,106115154428032),(1748,130304678707373),(1749,842273747646120104),(1750,9298249016208954138736),(1752,13872528070710125273191),(1753,129205167063215),(1754,1094498966211616915),(1755,1099011914909573335),(1756,623996742129952887598021083257),(1757,8191345281055143190685),(1759,8670969634171383144587),(1760,1085463728873414798),(1761,34155253799430815851380785),(1763,8154424767462272884882),(1764,70730720759141332610760839),(1765,76473708779200820958544044),(1766,8670987630975357599883),(1767,76473708765688922161709233),(1768,601692661014597148005957599258),(1769,71939166783244619765596315),(1770,70376865103959),(1771,8389361752),(1772,16711606444),(1774,102816082665619),(1775,106115154477228),(1776,14967038042),(1777,126456051392551),(1778,1139543212849725616),(1779,119857236893723),(1780,1288149350664855566),(1782,75264524642109965081100456),(1783,1089954680828477532),(1784,16175194158),(1785,8120893520),(1786,837755298705260571),(1787,11437499296285878313007),(1788,1630433370859986986),(1789,9150620988537844391975),(1790,157244525559822),(1791,1094495120403939478),(1792,1094495120404390089),(1793,28455182449),(1794,170430141227046),(1795,8781447412438468468878),(1796,11806492730053185994799),(1798,222654258888719),(1799,747786514375139103323181146126),(1800,109412398870107956040917039),(1801,1441222253865148433),(1802,1837530776347484185),(1803,136901278662809),(1804,16711516313),(1805,1099011913835569335),(1806,8191327264458147258515),(1807,8744797145060078903469),(1808,157233317101585),(1809,222659493994568),(1810,1679904787778666545),(1812,224308761436232),(1813,8781708649257690808459),(1814,1058466322579603590),(1815,102816284008587),(1816,842259452384067718),(1817,1094495120135913672),(1818,8781708621766947094667),(1819,1914089222441812010),(1820,1585335795895197713),(1821,8523413698179507732623),(1822,213858702778378),(1823,1085466478122492072),(1824,132503232192687),(1825,74962293218737005958660295),(1826,1035927981732978822),(1828,1071953480082833423),(1829,70377133441053),(1831,986391133134340230),(1832,57491423240200901257642513571950837778),(1833,9335137998015349260457),(1834,9335137999660925690013),(1835,34155253821948813988233265),(1837,1558295504352665629),(1838,139104933011676),(1839,4722884429816101527578),(1840,1139543209359564969),(1841,1693419988130340967),(1842,95667176341569),(1843,563012080190840879),(1844,891425031574052344718489354278),(1846,8892402621749917253808),(1847,238050374803470),(1848,1396146124410445865),(1849,170434436194342),(1850,767614100285683728870908674075),(1851,2547840),(1852,9335174031210683621558),(1853,139104597270728),(1854,950361788171845811),(1855,12765556771654822125579),(1856,4206317070396749398031),(1857,1085497268340654256),(1858,1139543212648169648),(1859,1918673077040220094479),(1860,1121528814004240556),(1861,532540),(1862,73451025250240728497700998),(1863,37782363281649782474809391),(1864,1071985917487882413),(1865,9187564047073665196177),(1866,132503232192657),(1867,1085473075192242328),(1868,16980476085),(1869,13651108587333000773682),(1870,91276150149420264703877134),(1871,1139547611030438069),(1872,1139544311555612853),(1873,13429788193594314154028),(1874,1139545412208001192),(1875,576519582752784426),(1876,1010267275345448851108805279782),(1877,7261399777570449922909246547361830),(1878,1085498367919128745),(1879,2398310943704054120463),(1880,13872496542763753201729),(1881,1020159311159652016200616706113),(1882,1135026965750349888),(1883,157242377297934),(1884,842267148361449518),(1885,16643727447),(1886,157240632500238),(1887,1135026963334824016),(1888,3099395317540994605066),(1889,12214525975),(1890,16913399937),(1891,2064513),(1893,16912711773),(1894,138555109376087),(1895,120409073868934),(1896,16107307089),(1897,623997044324505298112966164652),(1898,576510785988304918),(1899,1572993),(1900,121508585685149),(1901,9335115473419337425074),(1902,1085466478122467473),(1903,8892402614602017669289),(1904,12282331289),(1905,131951060058204),(1906,53198086258413181485449308),(1907,9335169514413695025309),(1908,4722848401019082498074),(1909,1585405615890194520),(1910,157234122432526),(1911,981870491076804751),(1912,200662080110598),(1913,69521204589670402100478086),(1914,4612231017210392879133),(1915,562999985562935343),(1916,70376865300567),(1917,1059715361652860161445872222223),(1919,4612104892779514535976),(1920,134702188298408),(1921,119859250946183),(1922,837769592356388891),(1923,139101979648157),(1924,138551418298461),(1925,6287854004700019424889639549583388),(1926,66528037314607),(1927,102816619405459),(1930,1094503914618151065),(1931,131957099831405),(1932,139104060399773),(1933,224306613936200),(1934,1135035763588415581),(1935,1099011914909302966),(1936,9003105606937009897652),(1937,1396214294466838550),(1938,11437823592292419944470),(1939,990912328102002771),(1940,316940156218830872584342618127),(1941,1139540463063883979),(1942,1558304301049856011),(1943,931005871798913197878790750314),(1945,98967926169768),(1946,128105185681579),(1947,2031745),(1948,108203104088588605979025455),(1949,70371898605579),(1950,1288149352678916110),(1952,8966090515553142882451),(1953,1139544862251368629),(1954,1135043455740772441),(1955,1966209),(1956,136349643440220),(1957,1135026963334824024),(1958,14966014038),(1959,981890832175677456),(1961,1117015313335664729),(1963,15385719534956392972348),(1964,9298276025714439553152),(1965,138554573144173),(1966,1117024664419500176),(1967,114857251103395483231158332),(1968,7707939646129764596837884078243900),(1970,9298276039463033053394),(1971,599232500034174211926862971030),(1972,9150666050927297011864),(1973,1135040155595251800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570664,get4 s2570664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcd42ec8a0f09f5 0x238621e8441078e 0x365403882bd1685 0x5543de4071822e) (w 0x26b626e88e0822f 0x38d261ac17f1ac1 0x104c2164ca1811a 0x2fdc14180ef0bce)) (q (w 0x3bc4b54ca787d2 0x33364d38da292d7 0x288c2738bb11ae9 0x27ec5104d078502) (w 0x194466680f51a5f 0x4a41dd40f59b72 0x35f61838d709acb 0x20544018d91906a))) (q (q (w 0x3d46cac8ad0dba 0x3bc50d40f580e2 0x2ecc683427f84fe 0x329c50d80cd0012) (w 0x36e43288281199a 0x1c46ca40f581ea 0x27ec5d640f581ea 0x31144a849fb81ca)) (q (w 0x29047148e2315b2 0x10f45ba8a1a9b2b 0x205c2f78b7581da 0x23ba6cfc8251042) (w 0x112c2228d9f0466 0x29c43b188ad0fca 0x112c2228d9e9b5f 0x36be0388dae9b3f)))) (q (q (q (w 0x36b44318b751079 0x3d453887631b5e 0x18825bacbd1088a 0x209441085190bde) (w 0x370c5374daf9036 0x17bc226857910aa 0x113622a84510c3a 0x3e2537cd8f1ae5)) (q (w 0xc947978bef1c52 0x11546b7844d14de 0x1dec3b687590dba 0x3b44d6444d915a) (w 0x21ac6c48861135b 0x33746d7844d10b2 0x22b43b6844500e2 0x1e2439c8a710ec6))) (q (q (w 0x216c1e38baa889b 0x20f466e80ed087a 0x11344298dad10c6 0x3d45e8844516ea) (w 0x4ac0998f4a889b 0x2efc22580091a0e 0x19446668d2f13f6 0x23ba41ec0f5089a)) (q (w 0x203a431c233115a 0x27ee2f78321060e 0x29be15980c11711 0x30a5bacac71035) (w 0xecc11e82391ade 0x29046f98b190dba 0x2dd46cc8803115a 0x3b42061c071107a))))) (q (q (q (q (w 0x37cc53c87d902a6 0x30e07a80c310ce 0x258c0bc81230ccd 0x1c742bc898708fa) (w 0x129445289950e76 0x206428c8e03008e 0x206c41288010012 0x115422887e510c6)) (q (w 0x110419a83c717ee 0x209c076843d07ca 0x113406184450896 0x48e03880f5107a) (w 0x15e43798bef0649 0x27d22bccd6f0a32 0x21144288307094a 0x1d643bd85791012))) (q (q (w 0x115422888ad0dba 0x48c66e8815106a 0x209c076843d07ca 0x113406184450896) (w 0x48e03880f5107a 0x1bf40f5838d0ee5 0x18742fd863d09f2 0x233436e877b0e72)) (q (w 0x1f9452288ad0f12 0xc1c429845508a2 0x13d227cc4a5101a 0x1ce430e863d0a8a) (w 0x22b43c488cd0ef6 0x13e466e885b148a 0x20344248307094a 0x48c40f886710a6)))) (q (q (q (w 0x11041e383e5066a 0x112c41380ed087a 0x20f422680c3088a 0x22061c07101ea) (w 0x1f0a07acb651e1e 0x48e3d787bb1ada 0x1f544228d6d10a9 0x13e667482f8889b)) (q (w 0x21122bcc2c11861 0x1e8a31ec80914ee 0x218c3f2477382a6 0x15fa3d7c071102a) (w 0x11f426985b50a8a 0x115422885190902 0x112c21e8826907b 0x2dc004485b888a))) (q (q (w 0x1ebe3d7882e90c7 0xecc250868312c5 0x37cc52088e70116 0x18f2341c8ad0e4a) (w 0x211447586830022 0x37cc1d78ac71012 0xe9a341c8a50cf6 0x339a1d3c0cd01da)) (q (w 0x3340768c331102 0xa5471285fe96eb 0x172c3108321064a 0x14644c3816d1712) (w 0x2fbc18082ec977f 0x1bcc33388ef0156 0x484008840312c6 0x2024422863d11d6)))))) (q (q (q (q (q (w 0x2dd42208335177e 0x112c2288455104e 0x11c0038683088a 0x19ec456876d0dba) (w 0x1ce4326867d114a 0x137452a46838f12 0xf1c1f287bf0f86 0x126424b836f06fa)) (q (w 0xe9c61984bf14ca 0x229433d80cd01da 0x295653887630e96 0x29542208335177d) (w 0x1db436e80070c66 0x11143c48739115a 0x20ac225882708b2 0x20543198683146e))) (q (q (w 0x1a0e61581ff00e2 0x75e2d281d71c55 0x1a0e3d786830185 0x1b743b68739177d) (w 0x211a51bc8ad0f12 0x20f46e68a21195a 0x261c54a816d09b6 0x10f422083c7066a)) (q (w 0x11142258b03104e 0x1d6438e8739158e 0x20ac45688a50f12 0x20f608686330266) (w 0x2c0c2208335146d 0x2b1c222844b104e 0x1c441e88151056 0x1c3d780c30c66)))) (q (q (q (w 0x179a061c683021a 0x3bc5d6468387c2 0x11044208a6e8f5f 0x240778bf710b6) (w 0x2b1c222844b104e 0x20f641587890e72 0x38a420c0c309f2 0x29944b180110d12)) (q (w 0x20dc3e8840318c6 0x10f4071c8a50cf6 0x112c22c845108aa 0x1a2614f8ac7088a) (w 0x10f24c3cdd51071 0x1f5425389871556 0x4c40938689108a 0x2fc05b80a3021a))) (q (q (w 0x20f442080c30012 0x12fc24b40a38186 0x1a2603f8b768187 0x310c54983030eed) (w 0x1dde45686dd1ae2 0x28e41980a3105d 0x11f241ec0ad13e1 0x229438e8a410bf2)) (q (w 0x21062d28ca08bf3 0x261e53280cd0bf1 0x16c51bc417028d 0xbec17c829b0c2a) (w 0x2904775849f0c8a 0x360a5dfc8ad0e4a 0x10261f8832f0812 0x290230aca370c29))))) (q (q (q (q (w 0x28de349844b1146 0x1f925e8c1d905f5 0x28de5778c2b146e 0x135433983371e35) (w 0x304406f80db1826 0x206c41088170896 0x1baa631c91d0e26 0x304c06f80db066e)) (q (w 0x15c42a84ca19822 0xbec3238477036e 0x21ac42e83c9029e 0x1d2c389867b1942) (w 0x128424f870114e2 0x229448e84d50946 0x36c1a786ea90bb 0x21546088c1301be))) (q (q (w 0x12846f9871310ba 0x229448e84d50946 0x21760db8c6490ab 0x210c26e82fb0c8e) (w 0x215441c883f1076 0x247426a8701093e 0x210e538874b114a 0x17541eb83910d85)) (q (w 0x364c1898aff0f0e 0x1d945388f611b12 0x20fc456877b0f12 0x59c42e8b088d87) (w 0x1c2a42acc3105f6 0x21546c484a50d86 0x20e441f883b09ba 0x210c225845108aa)))) (q (q (q (w 0x2294538874b18c6 0x11c170829f0fca 0x2d9c577807101ea 0x1f6a023c829146e) (w 0x116408a8123135a 0x228c5208987088a 0x11343eb87390eca 0x30ac07ac7e50f12)) (q (w 0x2152091c04717a2 0x2074412844d89ba 0x20d23ebc81b1042 0x29c43a584dd10aa) (w 0x59c30a86448fb7 0x1e94037cc3100de 0x1ea20b3c49f1e3a 0x1e8a30ac86b00de))) (q (q (w 0x18543ed885900de 0x127c3eb825f02ce 0x29c43a58a410e02 0x367a037c0710fca) (w 0x11643eb87b50c66 0x23840768b4282cf 0x1e243b2873909ba 0x17bc0a04615888a)) (q (w 0x185478e886112ce 0x1144456877b0b56 0x232c3d2461588aa 0x29c43a58615089a) (w 0x1f0a226c25f08b2 0x21ea30ac7a902a6 0x97c30a844d0ee6 0x1d2c037845902ce))))))) (q (q (q (q (q (q (w 0x1f943c48a710eca 0x48c02380a300e2 0x59e0468dc080df 0x894110817f1c7d) (w 0x168406688ab00fe 0xfc41978348889b 0x1114226843d0882 0x11c00380a3177e)) (q (w 0x48c03781d305ea 0x11646cf87b4808f 0xee01d80a080df 0x2bbc0518915008d) (w 0x338477a40479052 0x1b0a091c84f0fa6 0x115441c883b09ba 0x29044b3844b08a2))) (q (q (w 0x9fc00442f599c2 0x11361e88e9a84ff 0x259a023c04709f1 0x209230ac4a50282) (w 0xc82361c821147e 0x21ac682832503d2 0x2a4c45e86dd0946 0x1dce4568a410e02)) (q (w 0xf2447546c38d86 0x1f5e06682508f4b 0x31da31ec0cd0c79 0x245405144098812) (w 0xf261e486808fb7 0x229433d87a51005 0x1e9641587e5104e 0x279241ccaa710c1)))) (q (q (q (w 0x127c0de8a8708ee 0x12843bb882488ef 0x11dc416483b8946 0x1f5c50d82611087) (w 0x1c0452088031076 0x11c3f28a710e96 0x311419247d780e2 0x29141b8883b8de2)) (q (w 0xdc645686dd1ade 0x20e242ac1210bf1 0x193433e8855094a 0x228c42188549147) (w 0x2dd450d82611006 0x1d2c452867b0f4a 0x1e9602387e514e2 0x216450d826108ed))) (q (q (w 0x1f5c40488510c7a 0x1d2c3d287011482 0x11de02387e514e2 0x3ca231ecacb0665) (w 0x20e43408a770156 0x193433e88a50cf6 0x2e842c88edc8f4b 0x18f464e8b330b8e)) (q (w 0x1104452867b11ee 0x30e423b47d7888a 0x127c69c44778146 0x20e63808a411026) (w 0x29144b383891075 0x22b436e84a51ade 0x390a41dc45508a2 0x23dc41d88130b06))))) (q (q (q (q (w 0x2dd442d8441078e 0x19ec41c8445100a 0x28c2ce8801114a 0x215241cc0710fca) (w 0x1294452867b16ea 0x20e4380844b104e 0x20e641a804708ee 0xeb44e88a57121d)) (q (w 0x29046f9888f093e 0x2ccc1a4483b8f12 0x112c4138b750882 0x229441d867b088a) (w 0x28c2ce88390b06 0x30d2023c04708ee 0x337402348398496 0x2bb46c5404788ee))) (q (q (w 0x22b43bd861488ef 0x92c0bf821e8c2b 0x161c634483b8b42 0x1b4c22a8e8e9087) (w 0xc1c51f8b191ade 0x2d0242ac8ad0dba 0x8b46228d950dea 0x290458c84ab1ade)) (q (w 0x22b436e844b116a 0x3be2451c8a50e26 0x213c465c6450bda 0x201c520849f1146) (w 0x209c699844b0b96 0x1b745ca48e19032 0x11c41448f7915a 0x1a40038ca4808f)))) (q (q (q (w 0x279661584f8935b 0x2ea43e6849f19a5 0x137451bca791482 0x1c4410881b103a) (w 0xf1c277842094af 0x1db43898d490c3e 0x229451b87cd093e 0x205c53c8a41115a)) (q (w 0x16745a688210bde 0x206c02380a314ae 0x28de03888210bde 0x245440d8bab1039) (w 0x1ed4076843d078e 0x11142258459102e 0x208441285ef146e 0xbea51bc0a300e2))) (q (q (w 0x230c0048a5780d2 0x290424f84970932 0x26b417d4aa7808e 0x96c01d44f989f2) (w 0x5ac3d48def0077 0x342401d8f448f53 0x1ea42eb866902d6 0x127c4b383ad04be)) (q (w 0x9e424e8499078e 0x1a402d806104c2 0x28c17d82f9039a 0x28dc55387890eca) (w 0x1f9427c827f008e 0x1efa01dc9e5008e 0x36ac2ec84dd0582 0x1d9417c8aed04c2)))))) (q (q (q (q (q (w 0x15e443d40618f12 0x12741e3883100c2 0x9fc52b891508b2 0xec0238aa709f2) (w 0xee0518c390146 0xdf441383e70011 0x1374277881d0842 0x125c24c83c71752)) (q (w 0x17bc520861f093e 0x229438988ad0eda 0x1d94410882500de 0x3a3a030c81b0f12) (w 0x202442c86fd1ade 0x203c648880a80df 0x27ec31d83071012 0x110430e887289f3))) (q (q (w 0x1f1c26e80ed1752 0x13e442c886b10c2 0x127424c83c7093e 0x22b43bd86dd088a) (w 0x15e63c487650e72 0x174c26e88551015 0x187647b880e8ba7 0x13e430e85d300dd)) (q (w 0x1dec36e845513f6 0x1be3c48765115a 0x21ac65e89e310c1 0xc1c61944f990b2) (w 0x216c24f80ed0da6 0x187403783c7092e 0x1d2c2bc836f09f2 0x112c413845914e2)))) (q (q (q (w 0x25ac716849c89f3 0x15e6222844b104e 0x1dec36e89fb0c6d 0x12642b8849f106a) (w 0xdf4456859d0ace 0x209c4b584f90012 0x13a47b584450896 0x11c01d80610fca)) (q (w 0x28c61c80710146 0x89c58c880280c3 0x168403180690442 0x13e63bf8c8886fb) (w 0x21ea2e9c9df00c1 0x2464480ed14aa 0xe9a30ec44512d6 0x209c24b885b097e))) (q (q (w 0x1874413463b8896 0xec2e9844b08b2 0x28c61c804700c2 0x186089871e8077) (w 0x200a2e9cd070011 0x11cc41a88151146 0x205230ec7e5104e 0x174c004883506fa)) (q (w 0x174c30e80710146 0x125c24c83eb07ca 0x11c01d85cb00e2 0x139c25c8ab286fb) (w 0xf9421e8579074e 0x1114225867b104e 0xec5778a41114a 0xdf61be849f008e))))) (q (q (q (q (w 0x209a1d3c6db0c89 0xdf424b83e51196 0x18ea2bcc0470076 0x19ec225882707ca) (w 0x15e424f88a51482 0x11c01d837d15de 0x14dc01f836c8077 0x1a4c581843c807f)) (q (w 0x1f9452084450896 0x11e086812b19c2 0xdf600481271e95 0x205c41b82f5107d) (w 0x9fc1be844b1266 0xb8401d8071053e 0x2064091884a85eb 0x4ac02383f301ea))) (q (q (w 0xec03882f5000e 0x216c5ba8826808f 0x28fc42740f58896 0x13e2091c6c31096) (w 0x112c07a882716ea 0x11c452867b0246 0x11e0518c3900e2 0x1f32091c7011049)) (q (w 0xeea17ac8250966 0x261419043f3825a 0x342c52086dd05ea 0xfcc0048129115a) (w 0x189c3e641299d9e 0x12ce4008825103a 0x204c65e898514e5 0x57a037c4b300de)))) (q (q (q (w 0xf1c03787e502ce 0x1940868b0310b6 0x25ac004812d00e2 0x4a4222844b104e) (w 0x28c03880471d9e 0x337413f40478076 0x26f41be406f937a 0x364c30a412989d2)) (q (w 0x112c2288455106e 0x16ac03781291b12 0x11c051859d0a86 0x26f4727803b09d2) (w 0x11c2ce84e90076 0x26f401d406f8146 0x28c023859d09d2 0x59e1e88e7e8253))) (q (q (w 0x9fe038877300d9 0x201c2f78307127d 0x9fc40c884b109e 0x22037c06f00e2) (w 0x1bc431885b017e 0x22037c03b0252 0x4a627489bd1aca 0x112c413896b0011)) (q (w 0x1bc4de8129088a 0xec05180470b3a 0x2c0c204404789d2 0x11e4ef804680df) (w 0x299438e80ad08f9 0x1f4445280e3094e 0x4ac03780e3906e 0xec086829f0012)))))))) (q (q (q (q (q (q (q (w 0x115422884590896 0x10f4071406f808e 0x1bc05b80bf024e 0x111401d810d053e) (w 0x115422884590896 0x11e01d8ecf008e 0x3222037c5a11435 0x38e61c810d1606)) (q (w 0xec07180bd14f5 0x11e0518c39008e 0x2372071cb431169 0x2fc004812780ca) (w 0x139c023803b1472 0x2e041e488588253 0x127c32686a10e02 0x112c3f288e11482))) (q (q (w 0x2f46da427f904e 0x1c461c827e86fb 0x9fe09480470146 0x204c42c84a10eed) (w 0x100c3808a410246 0xe9c63b4123821a 0x290424f8b031436 0x4a44148123021a)) (q (w 0x48e13f80710076 0x1ba1e4c7a51025 0x127c07a806f874e 0x17e425283c90146) (w 0x9fc32686a116ea 0x114422a803b021a 0x1f5c09487e51052 0x17e425283c91d42)))) (q (q (q (w 0x1a8407a8b7507c2 0xec08680a30c9a 0x11c414827f09ce 0x115422881290fca) (w 0x3d60518c390246 0x48e22583f30011 0xf1c21180cd00dd 0x127c0048067092a)) (q (w 0x112c3c48a410e22 0x28c01d80f50246 0x1ed2037c8270ca2 0x11646198ce5185a) (w 0x172407682271482 0x18fc50083671c02 0x1e6424f84bb12b6 0x24033812d092a))) (q (q (w 0x1bc1f28db71472 0x3d41be80a300e2 0x1f6c01d804709ce 0x11e51684c48077) (w 0x20ca037c3d50795 0xc1c4a140f58076 0x1b941904123925a 0x8940d68b3a8253)) (q (w 0x145ee412d8446 0xe9e0e982fe84ff 0x5aa1e4c6090d05 0x51a1e5c6cd12ae) (w 0xfa42f543d58196 0x31e2259c28307e7 0xdec24a44f981de 0xcc41ce8b6886f7))))) (q (q (q (q (w 0x245758af08af3 0xdec52445d389d6 0x17e64bd87e486f7 0x179230acc8710dd) (w 0x17a230eca2f1432 0x1b9a2f4c40b082a 0x160c55f46278466 0x1f243c287f88c77)) (q (w 0x219a341c7ff0fee 0xdfa349c65b0ca6 0x1424423437f8736 0x25dc41a847d0a13) (w 0x2cdc2e246c392c2 0x1dce18787ce8db7 0x1dde329865510c9 0x11f23bfc655105d))) (q (q (w 0xf1439147858242 0x1e9609089868f33 0x20b441488e30f39 0x1ed64e68dd08f53) (w 0x34c43c47d18242 0xcbc26247d78642 0x181c55147db865a 0x205e4538784901f)) (q (w 0x127c3e84837878e 0x254a3e8c307144e 0xa0c004483f82ee 0xe94023484b811e) (w 0x2052023c51b09ca 0xe843b847d18fa2 0x21561838e8a8ee3 0x1e123e8c7d11032)))) (q (q (q (w 0x1c8a42dc1211256 0x1e12391cae715b6 0x3641aa845113e2 0x1c2c380840312ee) (w 0x218e0908a7114ee 0x88c262809f0789 0x9340c687710db6 0x218c3f7801f0fca)) (q (w 0x167c2e5841b1066 0x2aca36dc49f05c2 0x1b6c2738a2d106e 0x1ea43f246db893e) (w 0x1ea6113825d049a 0x1ea43b8864f130d 0x28b42628121093e 0x1f4436d872309ce))) (q (q (w 0xe9455e46db8cae 0x100c1bb47a98742 0x2a1c02b870b0e02 0x105455785e704c2) (w 0x13144bb83f50816 0x1f6c24f87a914e2 0x1b6c02381210a86 0xe6c748877080af)) (q (w 0x2fd41fb875286ef 0x258418683550f0a 0x1c2c380840312ee 0x4842e58a710f6a) (w 0x127c02b861b0b56 0x1dc202bc6db0a86 0x15a1fac59d064e 0x2e477940578cae)))))) (q (q (q (q (q (w 0x15c41446db800a 0x26e43da4057906a 0xa1a3a9c49f0242 0x55464d47a987d2) (w 0x1f4605c872e8f6b 0x207a431c1530f6d 0x1d4c435c6550cb2 0x24b44a1475380ae)) (q (w 0x178a43cc69910e7 0x1ea243dc63109fa 0xafc2f185e50592 0x3b4450b8e388f53) (w 0x228e4178f170f3a 0x127c26481571dc5 0x15c3bf875300ae 0x1d4e43d843a80af))) (q (q (w 0x21b202bc0571051 0x15c41a46938d26 0x1dfe0aa847080af 0x15c222849f1bad) (w 0xd045154057906a 0x232e6738a40914f 0x23864148e5b0f9d 0x10f463980b90bd5)) (q (w 0x27c40568a5c91c7 0x100c1aa83f70f9e 0x24743c284d709aa 0x29c445289770cf6) (w 0x172c24f88f78242 0x190a495c41b1302 0x5ac15985dd1c3e 0x3b4160818d19d6)))) (q (q (q (w 0x53249fc03d056e 0x20f43c24943928e 0x2904201897708a2 0x4841a68a7104a2) (w 0x127c20d8833164a 0x260417080570b96 0x2cd2495c8291256 0x1e124a3c5830b3a)) (q (w 0x2cf42634953962e 0x146e28d84e5074a 0x1e124abc32d17d9 0x29dc38e80cd175e) (w 0x1c74470496b914a 0x40422048e1914a 0xb14483897109fa 0x18c43a983e902ba))) (q (q (w 0xb8402b892b0c06 0x26e6162815c935b 0x2a342f283e9120e 0x255c30189ad09ce) (w 0x26b617080571256 0x357c2f283e90e5d 0x2c942978c9d09ce 0x180c31882e1135a)) (q (w 0x2c9a397c0571256 0x199440f49ad8816 0x20a43d289cd8cc2 0x357c4d68b250a66) (w 0x18c424f872f153a 0x1cbe02b892b0c06 0x1e9621a87d11225 0x10fc3e8c40b191d))))) (q (q (q (q (w 0x10fa4d6cf1f09fa 0x26e44d649df90f6 0xb843d286030c62 0x139c59e8c8e935b) (w 0x26b630189ad1373 0x20bc66186791609 0x15c43f289cd0e0e 0x242432181e1043e)) (q (w 0x3c7c155829702d6 0x14cc29784e70bca 0x28bc17089ad164a 0x24ac30186310a2e) (w 0x19e6397864f00ae 0x146c29e858317a5 0x20a2397c60312ae 0x14cc1af89cd12d6))) (q (q (w 0x18c433c872f164a 0x15c24f892b0c06 0x1cbe79b80708cf3 0x24ae02b8acf1371) (w 0x10f42f380e7050d 0x25ac05c80f292d7 0x25ae21e80290bce 0x263c4d6c8171051)) (q (w 0xb844b589b9878e 0x70c273496b9e86 0xcbc19685e30387 0x25ac4c78070939b) (w 0x19e402b849f1256 0x25ae79b89ac9257 0x2c944e683c7093e 0x1722495c92b00ae)))) (q (q (q (w 0x17024d6cd3f0366 0x2a3447184fd0a06 0xf1c4b549cd8876 0x127c69489cd12d7) (w 0xb8402b892b0c7e 0x35a44d649cd92ae 0xaec305863f1a52 0x273402b86791256)) (q (w 0xb8448149cd92ae 0x278e21e80cd131e 0x263c4f183c711c1 0x70c47149cd939a) (w 0x1824170849f12d6 0x24ac02b89cd0986 0x24ae12985c88387 0x70e33c872f0385))) (q (q (w 0x2d3c22080271909 0x1cbe2d184e5067e 0x2a341e3898f11c1 0x70c48a89570a36) (w 0x2d6c19948e180ae 0x25ae2c1859d16c6 0x20cc4178a951055 0xcd426d87890e72)) (q (w 0x263c170843b11c6 0x1304199872f12d6 0x15c66e88e10986 0x13044b589b90386) (w 0x70c24f88e10986 0x24544c7472f80ae 0x19e40e1872f00e2 0x3cdc47b88288387))))))) (q (q (q (q (q (q (w 0x1cbe2e5849f0836 0x1c941e387170f09 0x182c14b8c9b0bce 0x3954730816b02aa) (w 0x70c327849f049a 0xb8402b86790e5e 0x296431f85e691c3 0x9c07981930172)) (q (w 0x14ac19f843f0a26 0x10fa471c03d0c9e 0x17ac31f80b91666 0x238c27385e318e6) (w 0x238441b864f164a 0x70c33c8057093e 0x20a479b82e10e5e 0x23864c78c9a906f))) (q (q (w 0x263c456872502aa 0x1cbc24f883711c7 0x94c75248378cf2 0x160c4a3864304b2) (w 0x127c3c188e091ef 0x238a3c1c155131e 0x1cbc41b8b2511ee 0x20de33c8057093e)) (q (w 0x93415a8e5502d5 0xc7438348e18576 0x193c41b88e10fca 0x15c0e186790e5e) (w 0x1e0c39741c39e6e 0x10fa0e1c1c30cf2 0xccc205843b0f4a 0x139c1d2852f09fa)))) (q (q (q (w 0xb240b586fb17a6 0x180c3188a2f0f52 0x15c17086790386 0x19e66a188148387) (w 0x24aa397c8e5103d 0x2ab40e147838b22 0x104464747a59e6e 0x70c3d280570c06)) (q (w 0x1e9422f8057164a 0x197c41240578386 0x20d20e1c97910da 0x280c69746958d2a) (w 0x2c6c3e747a59442 0x1a4e3bb86928f53 0x1ac23bbc115178d 0x201c40987cb0e32))) (q (q (w 0x1c664928e088d63 0x3c5c41786550c6d 0x238638b877b106f 0x238e3d181770f2d) (w 0xbec472c27d1675 0x200c47bc1431db2 0x167c3cc878b0a5a 0x24ae70e8d1a924b)) (q (w 0xbe2cf8165005d 0x93c01788f711fd 0x23fe24f892502a6 0x23fa4b5cb651829) (w 0x23fe39184c900ae 0x2edc3b88c6d0b89 0x1ac47488f092f3 0x1e2c296897905fa))))) (q (q (q (q (w 0x5840498803007a 0x167c1bf80570f32 0x1ae26481450286 0x127c0a2cb430cf1) (w 0x1324391806b02a6 0x289c24f8aab11fe 0x114422a8c7080d7 0x259c18983150476)) (q (w 0x1e7457e8b970e02 0x239417c423b9066 0x25ac68e837f85f6 0x1e660c78c488e47) (w 0xdc461f811b07b5 0x114422a8313130e 0x29047458b97007a 0x106c419882d028a))) (q (q (w 0x2aa21b8c7e50b96 0x11444f843db878e 0x6440788a2091cb 0x2bbc0328e3091d3) (w 0xe94504406591ba 0x13141d085a10fb6 0x23fe03584e7145a 0x70c41a83711029)) (q (w 0x200a1b8c49f11fe 0x39043b848ff80ae 0x168447f8b39098a 0xdc403584e7145a) (w 0x39d400a81ee92f3 0x15142a484fb107e 0x2f3454683c7148a 0x24ec222835517ea)))) (q (q (q (w 0x258436e86770e72 0xf4c4c38a4112ce 0x3cec53888ad0f12 0x20b441587ef1bc6) (w 0x172c5138835102a 0x20522a2c7e50c36 0x261e11385499aae 0x127c2a2864f0b8a)) (q (w 0xe841c387db00ae 0x28b41b884c5074a 0x15164bc806b09ce 0x193c3d280f100c9) (w 0x1d7c5dc862b0f16 0x13141d085450502 0x13241b8897911fe 0x20a403584e7145a))) (q (q (w 0x139c0ab892480d7 0x16843b884c5145a 0x5aa1b8c057049a 0xb722a2c07b04fa) (w 0xf42a2814315de 0x3ee2cf80fb159e 0x25dc49d88d708f9 0x1f9465c8a7107a6)) (q (w 0xe944d6822704ba 0x1f6c6a984c50742 0x139c5168ab3078e 0xdc424f88ff01f6) (w 0x1eda07dc4c900d6 0x32e412ec7ef1976 0x5543f28ec70a8b 0x1ac264837102ae)))))) (q (q (q (q (q (w 0x20a403580fb057e 0x20cc786882e80d7 0x1921b8c81501f7 0x54c11d478b91d2) (w 0x127c41a8815028a 0x38c44b541c38386 0x70c264423b96ca 0x235e21a8a208387)) (q (w 0xc5411e8373174d 0xc841928a5b0a9e 0x1c944438749179a 0x3c5c41784d50e62) (w 0x289c41a8815105a 0x14c459d8224924b 0x63c21f85130042 0x2f3c11d85a70686))) (q (q (w 0x20b478b854e92d7 0x1c6c3a68979906a 0xbdc08681b708fa 0xf1c2f084db05f2) (w 0x249238dc49f12d6 0x7fc26d871b088a 0x145238dc49f1006 0x24962d38343031e)) (q (w 0x15c401871b0476 0x1c6e26481c300d6 0xbdc17d812b11e1 0x22141698d1a8257) (w 0x25ae21e8bcf02d6 0x26b64788d9b0011 0x194095896b039a 0x15c26488030052)))) (q (q (q (w 0x2d24661412b8386 0x1f944b5c815105e 0x26e62228a27093e 0x4ae035871b0256) (w 0x2736517816905a9 0x200c09585e11db1 0x25aa095c0570992 0x17744ef896b888a)) (q (w 0x11bc17c80f30bc2 0x278e51380651266 0x9c289853105a9 0xd0c3278bcf087e) (w 0xf402b880311d2 0x176c4e6807a93cb 0x23a401e89e50bc2 0x278c4b580571006))) (q (q (w 0x289c095803d0fca 0x13240e1871b1006 0x4ae24f805700d6 0x27d24b5c92b05f1) (w 0x177c30e47198e32 0x5ac1698d1b139b 0xbe417d88f1039a 0x200c59c893308de)) (q (w 0x50c4e682f8839b 0x7340148b5901d6 0x736401878b1006 0x3b62237ca2502d5) (w 0x1874013843f0bbe 0x200c1a188e90a2a 0xf40f6846f135a 0x200c59c81cd0c9e))))) (q (q (q (q (w 0x1e2e1408bb8839b 0x1c6c09589b90399 0x1ac26480570386 0x6cc2a0412b9052) (w 0x8ec1a1818f0a26 0x25e20e6c5a71006 0x26b6349871b95a6 0x1dfa4b5c15512d5)) (q (w 0xbe42f0896b0822 0x39d40ba8c408eff 0x19dc49d873508fa 0x1e241e984e112ee) (w 0x1a4c3f789ad14e2 0x1dfc5168ab3078e 0x6dc27685cb093e 0x24cc17c826105f6))) (q (q (w 0x3d2239ac0650fca 0x200c3498735007a 0x15c03587db039a 0x1cd6264812b093e) (w 0x9f40b2815505b5 0x50c17d82f903ba 0x15c40188e90006 0x4ac26487db039a)) (q (w 0x20a439a805700d6 0x1cd616788f6839b 0x228c5f0844517cd 0x20d478b882f0f3a) (w 0x1cd43f2849f02ae 0x73441488030e6b 0x1ac26480570256 0x22b439287b48257)))) (q (q (q (w 0x1fba349c693039b 0x70a3bfcde31cea 0x1ac264849f0d26 0x1e5441241c39052) (w 0x2fd433c469390d6 0x22b44b0875901ee 0x3c5c417882b14e2 0x14f2349c693106a)) (q (w 0x1a4a3caca8d0bbe 0x70c30d85cb093e 0x139c51684c5070e 0x200c39a806b0256) (w 0x70c03584c900ae 0x24143d9406b9052 0x70e113876a8257 0xe6c4b74693972e))) (q (q (w 0x1a4c40a4735874a 0x1b343b546939066 0x10542f3827d0d26 0x169439a84c50816) (w 0x1a4e47f806b03aa 0x1ed650f86e11985 0x104620584111519 0xbdc1e385631565)) (q (w 0x127c17c810d08fa 0x19dc6f182a290d7 0x21ac3f282610f12 0x1fbc53889770ca2) (w 0x1f6c47f84111aa6 0x21ae349806b008e 0x21ac451c03d0289 0x732349c693093e))))))))) (q (q (q (q (q (q (q (q (w 0x13243498d53093e 0x102c20a8e1a839b 0xa0476c84c88d27 0x1fe20e6c8ff039a) (w 0x14f2435c85302ee 0x3b624b5ca8d0bb6 0x29023cac9150f2a 0x1e544b7c4451d8a)) (q (w 0x132424f88ff122a 0x1ac02387db039a 0x105451788f68f2b 0x23de39a84c5171a) (w 0x1edc32680d31835 0x289c3f78de3135b 0x132447b803d0fca 0x73402387951006))) (q (q (w 0x14f247bc05700d6 0x1f6c2628b8d082a 0x10545e78c6a9373 0xfd61fa84c50816) (w 0x10a47368bcf1505 0x193c1ae83f510e2 0x14f469b8ed886bb 0xe6c2b38a41088a)) (q (w 0xd7476289b9074a 0x1e5432788f711fe 0x1f6c0e684c9093e 0xdda1aec06b008e) (w 0x15b21bbcdd90b3a 0x25ac5fb80f1112a 0x158c46e43f58f4a 0x19441fa878b082b)))) (q (q (q (w 0x1cd41cd83a50fb6 0xd7434984c506ee 0x11e03581cd008e 0x11c32782771bb1) (w 0x23fc34984c50736 0x20a41ae806b039a 0x1ae06987b6808f 0x11444bb80d91ca1)) (q (w 0x29c4532840306aa 0x4540e6cd271482 0xd7641488330f9e 0x127c4c085cb0836) (w 0xfd66b088f086ef 0x1fba1bbc3770fdd 0x378c3da435d86ba 0x20bc41585190fde))) (q (q (w 0xf40ae44c59066 0x70e0e183248993 0x20cc7868acf105d 0xc822b1c97b0fca) (w 0x8a436e86cb1e16 0x2e5c456864d045a 0x30e43f288331bc6 0x260409d863300ae)) (q (w 0x15e023856306ee 0x5143f288a70475 0x127c02b8981098a 0xddc47f8b250986) (w 0x20543f78563008e 0x1c8c29b8ed080af 0xeb4086836d06fe 0x7342308037044e))))) (q (q (q (q (w 0x1fbc0a28b971a4e 0x172c20d88291066 0xde11d83411302 0xda0a2c08f0059) (w 0xddc02b8b250c9e 0x228c24f804711fe 0xde40a8057093e 0x26a02bc2dd1a21)) (q (w 0x3d220e6c3e90bbe 0x55424f83779e6e 0x106c79b835c86ff 0xdc1bf85cb093e) (w 0x160c6948abc806f 0x2d842ae8e9886bb 0x180c2088c8e86ff 0x13164ab8047006e))) (q (q (w 0x118c26287d10ea5 0x11c01b860302ba 0x2f4c0fc876a898b 0xf4517816b038e) (w 0x193c0ae84630596 0xdc30188ff098a 0x1a4407944c5808e 0x323c29e840b13be)) (q (w 0x307c17d8c6112ae 0x2e3451782c905a2 0x13145968643074a 0x11c01b860311fe) (w 0x158e0808c9c898b 0x158c327876b0079 0x7845ab84e70c3a 0x2e34318852f0a66)))) (q (q (q (w 0x50c17e45638c06 0x162c2ae816b04fa 0x130c29c856313ba 0x22822b1cb250c06) (w 0x14e42b182c9183e 0x180c2628bd3164a 0xde02388ff006e 0x12cc577878f11b9)) (q (w 0x158e3288d0d098b 0x20bc64d823317fd 0x2bba2b6c981102a 0x1c8e0048127824e) (w 0xdc47f875391d2 0x16a467c87228f17 0x158c32882810f16 0x31da2b1c03711fe))) (q (q (w 0x39425985d30a06 0x140038ca707d2 0x158e01b86510ac6 0x174e1228e9902d5) (w 0x174c01e8e9905bd 0x1dc431e85c10a5a 0xe941d0864f0d26 0x2b9407781368743)) (q (w 0x24fc74c8127182a 0x1a4c26383a511d2 0x174c27384c48ba7 0x158c4ab84c70742) (w 0xdc47f8693008e 0x284401e88a68743 0x49c67c833303ba 0xe84261806511ba)))))) (q (q (q (q (q (w 0x11c47f82810d26 0x15b43f24127806e 0x127c26387351dc2 0x49c48a8bbd0d26) (w 0x2bba1d0c03711fe 0xdc47f83a10286 0x28840c28d2e8743 0x3a640ec816b15d6)) (q (w 0xe941cd87350ad6 0x2ef4349851b098e 0x130e3278047006e 0x3c540c2837f05bd) (w 0x19446e80f11442 0x49c47f83a10986 0x10fa032c037008e 0xaf4273850708e2))) (q (q (w 0x73407784b3175a 0xa0464789570136 0x11c0328ed90d26 0x49e01b88ff0502) (w 0x194448a8a9d0ac1 0x61614082f703aa 0x49c0c28ed90985 0x11c03288ff0502)) (q (w 0xfa43a94065806e 0x3762093c6031c36 0x32c409384e7177a 0x11c01b806511fe) (w 0x11e6818832806f 0xacc67c80ef0011 0x3be09f88a480cb 0x1ada093c7130849)))) (q (q (q (w 0x378c154413f82ee 0x736407816a830b 0xdb21bfc605145d 0x1fba1d0c0250036) (w 0x1ec2261c82712fe 0xc3c40444c592fe 0x8c0cc44c78faa 0x358404882228a37)) (q (w 0x317411045618332 0x22046fa4563998a 0xb245d1456d829a 0x18f60e38afa8ba7) (w 0x2140a845d38ba6 0x9fe010827e8d27 0x1ade22984570de5 0x13aa39ac29d05a9))) (q (q (w 0x1e6410f83470396 0x53a3a9c5a70486 0x51c0ae477190ee 0x28403a815c8f17) (w 0x135c1ca85b88f1f 0x1e561d787250eb2 0xc923d2c1fb028d 0x33c33945bb8b76)) (q (w 0x13e626784f88f6b 0x1baa3e8c5a11899 0xd823edc3f90162 0x183455143618b3e) (w 0x2b040fc8360901f 0x225633d814c90e3 0x33c07e80a70299 0x52e454814a814f))))) (q (q (q (q (w 0x1662450c3a31749 0x6f45434599800e 0xecc1d786f09147 0x23de32f8b80914f) (w 0x58243ac23510e9 0x2344ce48ff811e 0x4c405d8cf6927f 0x25ae2f788248177)) (q (w 0x290a4bfc18d0a29 0x4c4268498187a2 0x27364998c049373 0x2e8a4eec03d02c1) (w 0x14d460049df9842 0x10924f2c64f13c7 0x98419a82a5128a 0x1c4c60949458a26))) (q (q (w 0x27ee1e8848093e3 0x1602501c24b0fc9 0xe6c1c04a099de2 0x5ac0e587d0942f) (w 0x91464187d09433 0x287e66f8ba29437 0x2a8c512cd5f0c61 0x28ae60b85c8944f)) (q (w 0x167c54c8bb509d5 0x135a51bc53512fa 0x2664372891d0aae 0xeb43ce82450fca) (w 0x16444388e931a76 0x203c76b881502d6 0x2a8c3078a370b3e 0x20244aa87ea8aaf)))) (q (q (q (w 0xf4423e480f9c1e 0x192c2b688069333 0x192e2c18d288adb 0x28de2b38399157d) (w 0xb0c15c8bd502d5 0x11ac7498e6494ab 0x5c464b4a578b3a 0x154c1c68b29045a)) (q (w 0x29c43a581bd1a9a 0x39543ab87ce82e3 0x5c43f285a1048a 0x20b426e85d504ce) (w 0x1e2436e876514ae 0x78c2d58633115a 0x168412289e682e3 0x351c3158a2a83c7))) (q (q (w 0x191c12f879d04aa 0x200c0f187e50b22 0x180c274883102e2 0x20ac52a85ed0c1a) (w 0x205416182b902d6 0x1e220b8ced70aae 0x1eda12ac5d50eca 0x10fc4134a2b858a)) (q (w 0x2a2c19a80cd083e 0x1ce4318851709ea 0x17642f683c70f12 0x1d94415826d0baa) (w 0x155c0b887ef0f12 0x27b456e441f9dae 0x256c2998967075a 0x27b640a8ed7093e))))))) (q (q (q (q (q (q (w 0x127c31f8b5512cd 0x191c2b889de94ab 0x107c4018a710e96 0x20c40b88ed70c1e) (w 0x5ac29a8a5493bf 0x29563078ed703c6 0x22fc19a8e73087d 0x209c52a87e51bc6)) (q (w 0x200c3c486771056 0x17b45d483c7083e 0x5c43f785571dae 0x32ca52ac9df1062) (w 0x20a44ad8a5797ca 0x17b45d48a5507a2 0x18fc24f88311dae 0x1444a649df93be))) (q (q (w 0x154c10488bf002a 0x1f940db8de3107e 0x9944ef85a11746 0x17b430785d504de) (w 0x1d2c3c487651056 0x3b5c1e9893b14e2 0x155c0b888150fde 0x154e418841f1006)) (q (w 0x16840e1885d0c85 0x145c27b8de30fca 0x107c40185530c62 0x1e2439c882b1062) (w 0x22b436e8a710e96 0x3b5c2ab8171102a 0x18745ea8e18883f 0x107a2a9c1710c06)))) (q (q (q (w 0x139c2a9883109ba 0x107e2ab882b0a86 0x1a44e889ed142d 0x27142ce85830ace) (w 0xcca034c41f105a 0x3b5c24f839b14ae 0x159c034860d0c8e 0x107c416859d0b06)) (q (w 0x1a45e984e880d3 0x155c20f882d0b06 0x2a841ad850a80d3 0x154e19b84f4883f) (w 0x155e41488171005 0x2b8a30ec8950d91 0x1b3411144a98952 0x25d478b48178c9e))) (q (q (w 0x71c3f2485d8ae2 0x25d63898426929b 0x27463f780e114c9 0x22924efca750c71) (w 0x193c6a849ed9dae 0x295664a8a70942f 0x171a52bc4a509a9 0x1daa52cc52d0b3e)) (q (w 0x18c252dc1c70482 0x19544ef47358e6a 0x81415349df8ae6 0x88428d821e94eb) (w 0x29ee08a8a648a37 0x135a541c0c10511 0x198c4a74aa1876e 0x5dc73b82a2954f))))) (q (q (q (q (w 0x2aae055866e9553 0xc8415182a7051e 0x8f411c88870d96 0x19ba556cadd0c9a) (w 0x16940e1466f851e 0x2c741544abd83aa 0x19543c48a650cee 0xa6c57c8c0e9597)) (q (w 0x3ac2569c1c71a22 0x294c3214ae38bda 0x2b9e74c8b0895cb 0x170411385171125) (w 0x111445a48938b8a 0x268c2c1877895e3 0x171a3bcce9919be 0xdf46e34afd9a8e))) (q (q (w 0xfb257fc2f90bd6 0xfb62058489017e 0x9f40b4859d00f5 0x2c1603f814e8817) (w 0x2b41fb80510dd5 0x1c742018c25155e 0x229433d814f0022 0x29041aa811314ca)) (q (w 0xe241ba4b1792ce 0x111c22486f29637 0x2c9e0d68f32963b 0x26a2599c6571c95) (w 0x68400681e90526 0x3fc19280a701fa 0xc1c3be400d82a2 0x6862f78786814f)))) (q (q (q (w 0x125a149c4e518ad 0x250a24ac4951a7a 0xc823bec0d302ee 0x1a3433d86dd001a) (w 0x22944568a65009a 0x3640f8ed71156 0x29c2346ced714c9 0x2abc3e54b359dae)) (q (w 0x48440647d38fa6 0x298c4c74aaf9092 0x2a1a59dced71aa6 0x92c62f4b4184da) (w 0x193c12086349693 0x2d565fe80688c6b 0x250645889411729 0x109421383f707b9))) (q (q (w 0x2d5e45488ea87bb 0x38f417683010cd9 0x19f450e8a8b0292 0x2d6e18e8ed70c9a) (w 0x1c09888c319ed 0x230e0698a768263 0x243a5b1c4bf1b75 0x2342487ce85035e)) (q (w 0x7542d28221034a 0x19145298ba291a3 0x2d9e48e84d694a7 0x345a5bac0bd1ddd) (w 0x137412a4b818b4a 0x193c4cb8a3684ab 0x20ac2268826932f 0x11364148831105a)))))) (q (q (q (q (q (w 0x108a5cac60d1cf5 0x1e243888a411af2 0xe661cc88a09743 0xbea450c233105d) (w 0x193c0ec8ba5937a 0x2eb61138adc9757 0x26aa34fc10d0d3d 0x2cec6d34baf8be6)) (q (w 0x2cee1408635057e 0x2cee59d82791bbd 0xaec15a863502d5 0x1cce2f787328c6b) (w 0x7c4c78de51aa5 0xbdc0f881f50c9e 0x1f9415f8b3b1b02 0x2d3401b46358c6a))) (q (q (w 0x19743b74b3b8c9e 0x2cec6ac85ed0edf 0x127c74c8613057a 0x3d4a5a6c6430c8e) (w 0x37cc3268c331cde 0x10140304bb58cba 0x188c475814f06ae 0x2d0c5498a41071e)) (q (w 0x19345da888f0d42 0x1fc401865d0f12 0x9040fa82bd0442 0x18d43278b4d1b02) (w 0x3d22030c8330c66 0x377c15b80611aa6 0x1f940308d2b0fca 0x18d631a88029527)))) (q (q (q (w 0x63415581cb0855 0x5a432788170442 0x3e43df442b8482 0x21fc3bd84a50f86) (w 0x31d44568f4508b2 0x72c15e842b1b0a 0x205c110818d03ea 0x1844198d530c9e)) (q (w 0x2d5a07cc24102d2 0x3e40308d5300fe 0x3e63f28a930c6a 0x1846a98dd51065) (w 0xcc41c1442b9e9a 0x179c05b88f30936 0xe0e1f582830566 0x13641d685c51da1))) (q (q (w 0x145c312888f0e52 0x193c04780251296 0x133c1c187528c4b 0x24048815719c2) (w 0x358470f849f0c4a 0x904327821f0396 0x3d4c0b4818d102e 0x38cc24d4383857a)) (q (w 0x23ec031836d0b1a 0x2441e180410b32 0x127c2368f090c9e 0xaec421853b09d2) (w 0x72c10f818b0696 0x133c120864f09ce 0x354c419842b0706 0x3682020c2bd00c2))))) (q (q (q (q (w 0x103c1f7434b9316 0xaac0ad8d750fce 0x35842cc80630936 0x9040b4864f000e) (w 0x18415e84cf093e 0x62c696834a87df 0xaec32783ef0122 0x10415e8f530482)) (q (w 0x354c419842b0706 0x354c452404180c2 0x354c08542bb80c2 0x8840fa8d848697) (w 0x193c0208ed1102e 0x3d4c26c824102d2 0x24746a982bd0696 0x1840ff80f90576))) (q (q (w 0x1842158f09057e 0x10615f81ff01f2 0x377a030c89b0f65 0x7a020c2b50082) (w 0xafc02087e51e6e 0x3e65968ec68083 0x129402442b59e6e 0x25647178d968577)) (q (w 0x69c4d1816a857b 0xc64f8cd48707 0xd1e0c685a7068e 0xbec4ed81430915) (w 0xafc03843ef85ee 0x5ac0bf8b3e80e3 0x1c67a38070857f 0x11fc3e9830f109d)))) (q (q (q (w 0x1a64496897705da 0x7a207cde71bd2 0x7e03887e5056a 0x10ae3c285cf16fd) (w 0x1040388c39003d 0x2bfc2448036803f 0x28e42c8864715de 0x293a038c281159a)) (q (w 0x7d479985c91a8e 0x20543f28ed711ba 0x17943158acd003e 0x102c68680711aea) (w 0x194461c828102ca 0x1c448a807a80e3 0x1a62038c2811872 0x2064412814f0952))) (q (q (w 0x3b5c3b883210f9a 0x269c2828d2e88db 0x22141598aef06fa 0x139a245c281000a) (w 0xacc3288505082a 0x2ef42d444158502 0x69c328819102d6 0xa042f2829d0566)) (q (w 0x194424580710e46 0x86446e4071882a 0x194414082b300e2 0x33400f868c80e3) (w 0x1c60388aef021a 0x207440d82551041 0x5a45d142199dae 0x105625d8b7884ab)))))))) (q (q (q (q (q (q (w 0x57a245c44b1139 0x63c5a74145828a 0x16842e344a98b4e 0x16661978b948b1b) (w 0x16322e7c44b09a9 0x1a5c477458d8a6a 0x18d625d89ea8c4b 0x20e2020c0411dad)) (q (w 0x133c463468d8b42 0x1a659680688e47 0x102a394c5a31995 0xad476b440b8b42) (w 0x1d4e32b8b52856b 0x382227cc00509f1 0x169c3cc47718cc6 0x1e663308aa08f0b))) (q (q (w 0x1c1a3d9c65714ad 0x169c62947078082 0xee32e803a8f7f 0x1e522bcc3a50af1) (w 0x1c05d47958cc2 0x1f3632f8e128177 0x1c62208c32f0821 0x16842b147198caa)) (q (w 0x30606086da8ac7 0x250236dc1690ef1 0x2cb45aa47798cb2 0x1f9e7628f5e8fa7) (w 0x29e232ac6550d81 0x198c37346c18cae 0xfe197803e8dcf 0x2bfa190c6630641)))) (q (q (q (w 0x121c31a45e98bd2 0x16ce33285b28c6b 0x224a313c6630c4d 0x754569465f8cbe) (w 0x16ee33285ba8cc7 0xc8e18e8ed70645 0x19960ea85a50441 0x2b1a01dc61b0075)) (q (w 0x167431d48218cb6 0x68632981a08c77 0xfa053c659014d 0x118c506403f877a) (w 0x19660a987ac8ca7 0xbe432283ed0bcd 0x1dbe225876e8f5b 0x2f4a1d3c133074d))) (q (q (w 0x14bc1998645074a 0x89c72443a58c06 0x224e2ed843a9073 0x21ea463c01f13b9) (w 0x1dcc439487b8c0a 0x37a434c88351052 0x270446847739006 0x14b43df48d199f6)) (q (w 0x157466748fb82d6 0x35fc2b5492d8b86 0x72c47e82450b8a 0xf2419948fd8b0e) (w 0x2cdc6b0858f11e2 0x170c017833f0686 0x14b412589830306 0x270c3d943c98c9e))))) (q (q (q (q (w 0x1bf443986de9283 0x21e4475494b860e 0x2eac67d4879860e 0x166e2cd8abe9307) (w 0x27044e1cd8d0441 0x171479a85c09383 0x276e65a8585146e 0x133c4148a7f1069)) (q (w 0x17b459e8bfb1aa6 0x2afc2b883e10bc6 0xcc63278331099e 0x27763dd80d30fe5) (w 0x27ae3278ba518ad 0x293e43689af0f8d 0x12943dd89af1099 0x29e60698a8a94af))) (q (q (w 0x10fc012802b0259 0x39143b54a7f81d6 0x2a4e0e9864f0d56 0x193c01e8a7f0012) (w 0x295c5274aa18182 0x293e6a988ad0eda 0x22b43928aa11936 0x17b45fd8d5318e6)) (q (w 0x2cf426783e10bc6 0x30341978acd0182 0x2a867a988bc94af 0x2a842528f451179) (w 0x22b43928c9b14a2 0xc4d94aa19aa6 0x10fc1a480250056 0xa04550803d01da)))) (q (q (q (w 0x3034197864f14ae 0x178c2f68acd17f6 0x2cf4267833107c2 0x358471f8d8694af) (w 0x12cc0c680090582 0xf44928bfb0c9e 0x6cc16b4aa194ae 0x193c5508cc70a1a)) (q (w 0xb5e52b8bfb159a 0x354c527ca4f1e91 0xf842f185ed17f6 0xb5c550cb3d099e) (w 0x2b4e267877285af 0x140460f85c31dc5 0x56404888170442 0x193c01e86cd1aa6))) (q (q (w 0x2bfe0aa8ce102ca 0x2bfc0b581df18bd 0x10fc550803d0d9a 0x31cc00280070172) (w 0x303426782d7003e 0xf845668bfb167a 0x1c2a16bca570662 0x5ac4ce87d11da2)) (q (w 0x1aac3b58183042a 0x23c40e982810c9e 0x133c4928829106a 0x2cf456682d714ae) (w 0x1454013843e842b 0xf452742d78686 0x178c6a985ed042a 0x133c1f08b3d17f6)))))) (q (q (q (q (q (w 0x1c5c3d48834842b 0x33844658c9b0e4a 0x1454642818308de 0x354c47883c70866) (w 0x854267864f1566 0x6bc1fa43318502 0x14320d7c1830f7e 0x163c0b5852d0f36)) (q (w 0x10fa366c64f1b4a 0xccc2ef833f1816 0x1e6e59d864f0c8a 0x20cc3dfc4591179) (w 0x178c2f688cb8f6e 0x1e6c19688c50866 0xa04079864f131e 0x1b3419948c5850a))) (q (q (w 0x85459d88c5165e 0x18a421f43318662 0x296c16a46cd8bc6 0x7b40b5864f190a) (w 0x296c39a48c58502 0x10cc2f1862b170a 0x7b40b588c5085e 0xcc6140864f0662)) (q (w 0x296c237893f02bd 0x23c40b5803d0c9e 0xcc401e81af0662 0x1d40a3415f8c9e) (w 0x53465c87cf021a 0x1b2433d89050eee 0x133c06988291e46 0x193c28a816d1676)))) (q (q (q (w 0x32c3db82810fde 0x6240b58285042a 0x1f9432783430a2a 0x57e0af8925007a) (w 0x20d425288e108f9 0x36a432341899052 0x17942f68188835f 0x133c1e382f9021a)) (q (w 0x17ac219850b0a52 0xcc659d81af0c9e 0x193c4de81cf0525 0xbe40d786190662) (w 0x142c28a81ab02d6 0x57c2f585e50866 0x85459d84cf0c9e 0x142c31585e482bf))) (q (q (w 0xcc632785eb0866 0x1e2444786211065 0x14ae28b852b131e 0x5ac2958cab0665) (w 0x193c28a850b0356 0x17b41988d750866 0x85459d85eb0bca 0x1ac465c840e8663)) (q (w 0x20a44a58802881f 0xa1c15585148a57 0x57c198843307d2 0xac43cd48c58c9e) (w 0x193c2c885951b0e 0x2cec301864702ca 0x2386315850c8563 0x1b3428549258c9e))))) (q (q (q (w 0x178c15589248d9b 0xac454b816a924b 0xcc410a89250c32 0x232a158c8c50bc6) (w 0x24bc6f448cb931e 0x32ac0b549259bce 0x143419981b3125f 0x85459d864f169e)) (q (w 0x252e5978cbe927f 0x26760c1803d1195 0x26740b58cab0f35 0x2cec301893f1296) (w 0x2e42f185ed042a 0x57c46282b118e6 0x193c366479b8662 0x24fe03f8ad28d9b))) (q (q (w 0x24410b809d03f9 0xbc45b386d0813b 0xeb467088031bce 0x6dc0f983ab028e) (w 0x2cec327809d0442 0x27626783851d8a 0x7ec1108147127d 0xb54120809d183e)) (w 0x2760c98b3b0c9e 0x379c40a89850cfd 0x10bcec51006 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,8855301908087596851222),(15,1581239),(20,999917878962176135),(23,9298244509318174343337),(27,133605495619799),(29,1035949972367917177),(30,14966702233),(31,72845750544066088493457553),(32,14966775937),(35,138555110080629),(36,576511335945920571),(37,1135026965348057115),(43,76473708774696121416466584),(48,56220658967276348559196218),(50,7932924208295196278922),(52,139104932995288),(53,10200997911),(54,1135026965750415424),(55,34759827421229969580310534),(56,133605562474679),(61,1053945129088696492),(73,11678122127),(74,117659959230615),(77,981887535050621074),(78,6957779324686928539285926595620754238606359525262392815522973828284203058),(81,74962256289212361784475776),(82,981902378725490711),(83,563009333223759931),(93,8634076146022420242579),(96,8486475169636828995731),(97,9335052420824926757018),(100,9335146994218279608473),(107,38690090808156164995727385),(113,136349643440208),(119,70374851321870),(122,9150621010532305518720),(123,1657386792527913033),(124,136905372475521),(125,136355548504111),(133,12987642871351694524544),(135,224852074258438),(136,1841985993033531402),(139,1035934027704221720),(145,15385679000908801253435),(147,1932092624492609558),(148,235304078811196),(149,10552375363259330912270),(150,8781492451183856763022),(152,1053964373293752467),(154,102265051635847),(159,31131869222130632009891854),(160,63140926257732844179407098236942032968),(162,490282290453460200168900067463),(165,70370489188366),(175,73450766955286901938413748),(177,222104838832168),(179,104576326557677773400432651),(184,9335174030109896605879),(185,13208413748962376736809),(194,93700237342093039540494358),(196,76171182126839185948688410),(207,891425031574052344718489616454),(208,563016481593196636),(215,1139531664554606765),(218,128103306305670),(225,96722847061618768718331969),(230,75264598474125007253766312),(235,1058470171944280203),(240,1139544862251368625),(241,132503701938349),(246,1121523315976691881),(247,34456525915544701768908806),(266,8966135555948604465332),(267,76171182054767302957826098),(268,73148646198845036336513074),(285,1094477525533565062),(296,119859250724886),(298,1089973926376087722),(302,100065759723534),(303,70373106638865),(314,34456378341592113434738703),(315,8781708637711678005421),(319,8929224050653896237191),(325,981886983817609243),(329,73450914551757489952866442),(332,9187577560622870315190),(343,75264524642108318028071063),(344,73450766955286901938380980),(346,1974401),(349,576529477887778875),(350,571994191506921224460878184603),(351,589330187723301519778324537516),(363,71939609680764767179522183),(364,136352328237208),(366,136351657074840),(373,38690238179429178918953002),(378,1135012669683376192),(396,37478951172067865624117276),(399,37783101309046965024546833),(400,175929444278332),(401,175926223011888),(405,216059672625224),(408,73450766955286901938356402),(419,69823804974938738677637293),(421,1585405623944298648),(430,9335169526511544615112),(432,1121528813870252208),(434,15906709713),(435,1094502817254269129),(440,136355549544495),(443,16644243548),(445,8634076146574324023435),(446,133605830647955),(447,1121529912375287977),(449,102815881289882),(453,1630361895557636173),(457,391848905400516646),(459,14630756445),(460,1090000316467355818),(464,8560262142083443318919),(466,9335174031210549403860),(467,986391134678147211),(477,138548935131224),(481,16107839632),(482,14295900304),(484,601711705507443275628719497385),(485,71938207521027039251513483),(489,3473536),(490,544757696995541912651406917772),(493,972895727079022663),(494,846853145309220564801958363154),(502,121510397894811),(503,1139522318705795242),(505,1094498968694833299),(506,601710797078850408706309668998),(513,70374851715098),(515,9298276008122253246514),(516,599232500440088165882096926854),(517,1094507216642728117),(519,41875103893079294094825445178911113263),(520,1035949974918717653),(522,139104395944141),(524,576493741612089370),(527,8781695141208057888977),(533,7708172341677995272725498113253427),(534,74961592138866218084008086),(550,111834567592453645356679218),(562,136903761952921),(565,1085496717980590253),(566,5111768924872855162096402393415694),(567,842272097640358027),(570,70374851797017),(571,626472622208528154501192302766),(581,13872496542763753201751),(583,4722848401019082522671),(585,17531121683048928624328710),(586,67103500542408130997485714),(596,1040455772226838663),(598,224306613780509),(600,1360178899841269774),(601,1094498968694874259),(609,117659958394894),(610,6715299437805748551694),(611,8486340029207381065789),(612,122608432824476),(613,414379548592275504),(636,1035948325248360595),(644,940906974040123966614305194044),(653,71939572589096243238879400),(661,8966099506804579377200),(668,1121530462063894697),(670,9187577558973267247304),(671,5111781311226268831380319266767016),(674,819738704729866287),(676,1572912),(681,13208337187768711700553),(683,981886981938839634),(687,15906463915),(688,589328978649876424612765630598),(689,72846377850447738093035690),(694,1288149352678916118),(700,8929291606847599067341),(701,37783396483989686670753832),(702,33853944816841031007174696),(703,61147003124512628533347499552801423432),(710,9187564030578574876841),(716,139104932815061),(717,623994324130717185557264957612),(729,66528037503041),(733,1139472833500946480),(734,1071953480082710663),(735,136901480054956),(743,1585337445699518551),(745,9187568525932603293871),(756,8966135554849025515698),(764,15503966254),(767,931043344366755122988932988980),(768,921139219441970303187357696050),(776,1139545409590984885),(777,1117027414004564148),(778,73450766923757856256327884),(779,1135041812513841332),(782,20871069718),(786,157788039290928),(787,508963937866752047),(794,76473487310172899324944534),(797,9335137998015014060236),(798,1121502422638125227),(805,1139543212648177864),(806,3539072),(809,9187573043827760636039),(810,563013732679901276),(812,1134993428028817424),(815,72846562344924362912464961),(817,626470808745795557089044979883),(818,1058448728581857422),(819,213856219643910),(820,13651153631026661179442),(821,218254266155014),(822,213308745809960),(823,34456636623030742931537938),(824,222652312666118),(825,224851335921670),(826,224853617901608),(827,3449143),(828,12885655640),(829,3514655),(830,3547451),(832,10552672637127211581454),(833,41875550224940676663520618621694238746),(836,10134610048),(837,3449113),(838,1085468127255666827),(840,119857237680263),(841,157233317068817),(842,138548934615101),(843,3383583),(847,10402922510),(848,3547423),(849,5111783787106347402141972267663531),(850,8389140509),(851,3187043),(852,3187015),(853,1004405532986228875),(855,3186987),(856,623987673119892091971343695919),(858,3383599),(859,224306345377817),(860,211692274780913678),(861,3547439),(862,3186995),(863,17531416866987303042629638),(864,8389328925),(865,8458388799046729633384101302468634),(866,3383607),(867,396364600662237198),(869,3547447),(870,5050921699992163645863546599293078),(871,1139544312226996437),(873,563016481593065532),(875,981896331747737756),(877,1139543209426722990),(883,508963937866752048),(884,3219787),(885,3099395317538511470598),(886,218258695880776),(887,3285323),(888,222656742391880),(889,224306009833544),(890,3318099),(891,7261360160768925175141195842125895),(893,139104597401773),(894,1441220604597854256),(896,8389353560),(899,122607827943471),(901,8389353552),(903,3383639),(904,3449175),(905,3514711),(907,3383643),(908,37783101309053562094321711),(909,9298240005711634120746),(910,3514715),(911,37480131907821365445066780),(913,1094495670428688586),(916,1094503917638443174),(917,13577366650333306880080),(918,3023201),(919,8855301932278463569979),(921,576529479901274216),(922,75264192533143952200892568),(924,3449191),(925,3481959),(932,3383659),(933,3416427),(934,3481963),(937,193522435817501),(939,1441222253865295901),(941,563012083009585200),(942,563012083009781840),(943,1099011914909311159),(944,8781442908838840983698),(945,3416435),(946,3449203),(949,1071959527463968938),(951,66528238862423),(952,1441214007528095791),(953,9298253507718315999246),(955,1288079524898250777),(956,4612203968122623287318),(958,463901001343254553),(959,767614106742638631469667663899),(961,9335137996364538454189),(962,1040428282691068039),(963,576529479565672540),(964,3440768),(965,8117432168233254944908),(966,576509136654090262),(967,515041091276092816812334497928),(969,981870490338172944),(970,226506979254320),(972,193521630543889),(973,76473524248700891845812404),(978,8744747577974642131092),(980,1558331241366511698),(982,9335151513211137122482),(983,968376736504135827),(985,193522435842136),(986,1841985993033465862),(988,117659959230487),(991,70376865300505),(998,1441218405574451217),(1000,1085463729074946190),(1001,1139547611097555148),(1003,4722659249834464329753),(1005,28110587807869520008265734),(1008,819750799357165583),(1009,106113408557071),(1011,14020660535082456154172),(1012,68727597654103),(1016,8486186851289478258711),(1021,235851083079706),(1026,1117010367815032890),(1031,6125867125761287662362824324538382),(1035,8228117150570334437518),(1040,66528037625944),(1051,14020606488581078155356),(1052,1071952929722081295),(1053,1085468127255675049),(1054,34457559077345613054541847),(1055,4722830383870988599310),(1056,1058442681200550027),(1057,9150670557278186627245),(1061,73448995856160250357997706),(1066,8389140539),(1069,3394610782212651966506),(1070,8966198610738413543533),(1073,10537279512),(1076,1071984816164249615),(1077,8855473083357954695207),(1079,1094495120471548102),(1080,1121528813870252205),(1081,15385679000908801212475),(1082,1360149213027319825),(1083,2629919),(1084,8965680619808405020686),(1085,75264598429080764441837767),(1086,8486186887577791701081),(1087,1117024659184681049),(1088,157236270161942),(1089,10552654622728702066710),(1090,12550594707),(1091,3547457),(1092,238052857880624),(1093,576496489585623057),(1094,157242713587726),(1095,3449209),(1096,4464621029226359300143),(1097,74055672591455035493900486),(1098,28789915670),(1099,1094503917638443206),(1100,119311441690777),(1101,544997684231667737),(1102,13872496542763753201752),(1103,1035947773545725979),(1104,131945757810735),(1105,4722848400468722704410),(1106,3506304),(1107,222658688614481),(1108,2351232),(1109,8590114830),(1110,3383424),(1111,3088512),(1112,1396179110363324438),(1113,576509136183967766),(1114,8590655568),(1115,3383611),(1116,1080990364070625361),(1117,3099395317540793450536),(1118,70376865300568),(1119,4722884455657577693222),(1120,544999334170386520),(1121,576510784042360857),(1122,73450766955286901938610356),(1123,122607828844688),(1124,71334740879533037279838348),(1125,136355549216884),(1126,68727262109756),(1127,29058351118),(1128,71939757254718454488228009),(1129,11142297321521979711530),(1130,12550619179),(1131,73450471757835527735664806),(1132,11143121552821555945486),(1133,76473524293741835720483018),(1134,133603213631658),(1135,16912179280),(1136,9187582061473450180774),(1137,8486322008206566809616),(1138,299615947176828843780154654738),(1139,193521630511121),(1140,8966158069546815512711),(1141,157236270161934),(1142,11142315338119512449038),(1143,226507516026928),(1144,1094477525801844870),(1145,138555110105300),(1146,12953198616),(1147,1139531660124684353),(1148,8892402629997260824749),(1149,8892371099298821431468),(1150,8892402629446565486765),(1151,864787345924284551),(1152,216198623455821838),(1153,102265051414550),(1154,157233853964302),(1155,102266796662930),(1156,139104596893867),(1157,2629947),(1158,562985691509047338),(1159,1139543212648169641),(1160,1044962122311065775),(1161,1139547611231568050),(1162,16175161566),(1163,106114416181401),(1164,3121505),(1165,1121530463808848073),(1166,3514721),(1167,2892097),(1168,4612095889978306289712),(1169,576510785451433998),(1170,8043483010668542902286),(1171,120407060603014),(1172,842272098110210202),(1173,67103352950441142543343768),(1174,596759038692835037500694454441),(1175,1139531665762582696),(1176,707150362641645626),(1177,102814874558598),(1178,12953419929),(1179,8781690611216795689130),(1180,8966117539351138853014),(1181,3481903),(1182,38690090862208706373009430),(1183,76171292757762387735707791),(1184,4722929499350500073560),(1185,30239120113686),(1186,4827787959669396742116144352518166),(1187,1139543212648112304),(1188,7674638245172531814415),(1190,102815948431406),(1191,70376328011823),(1192,70373106745392),(1193,856721610538433558381347954747),(1194,4722830383871055749134),(1195,121510666248348),(1196,1040432131183337622),(1197,139103053766856),(1198,1117010367546597430),(1199,188572150399041),(1200,3416445),(1201,213310893555784),(1202,12550815883),(1203,8590688336),(1204,842269349062525062),(1205,9298023770806375309376),(1206,8670811988390934077609),(1207,138554573004892),(1208,1139547611231699122),(1209,12550619187),(1210,1932092074401251350),(1211,3416411),(1212,13356577748428912345130),(1213,15503966383),(1214,1139547611231748312),(1215,8781690634857772146863),(1216,4722884447410435317786),(1217,8670987650769452753071),(1218,1134992872366907451),(1219,1573041),(1220,72846562326922064265871494),(1221,74962293218737005958398120),(1222,1035930179346415643),(1223,16644964481),(1224,138554573168781),(1225,1085498366644265136),(1226,3481969),(1227,623994324019996187069093912748),(1228,12765664863547799822362),(1229,76171219038350535755694252),(1231,1071953479478657070),(1232,8486484158686758821927),(1233,12550840474),(1234,1855551774074085405),(1235,16040878255),(1236,1918659564040838266886),(1237,32340684347767820887670790),(1238,83571474096166),(1239,206716307144729),(1240,11142315338119445266446),(1241,71939720181062681064751242),(1242,38688024574646132289126426),(1243,13208332681418425950255),(1244,1004420377198420115),(1245,9335052420824927109274),(1246,1071985919098314891),(1247,8892402629995381784720),(1248,623994324130717185554378997899),(1249,623994324130717185554378997902),(1250,1139543212648317098),(1251,111834973357709642949214290),(1252,1071952929722843179),(1253,1071952928111419431),(1254,1094503914617938054),(1255,16980344949),(1256,100064148774938),(1257,9335052420824927125704),(1258,8191340775256492564627),(1259,1117027414004408500),(1260,176475307655190),(1261,72846562340430665400033460),(1262,981884784526180375),(1263,563013732679901244),(1264,11585073225236054728730),(1265,1121528814340014249),(1266,1121528813333381289),(1267,1071959527463968941),(1268,1085497268072161446),(1269,8670987650769452753066),(1270,3506368),(1271,16106790929),(1272,15827824379233628250182),(1273,138546586230899),(1274,14020088508102268911676),(1275,1094495120404078731),(1276,13577366650333239574576),(1277,12765664862997775466522),(1278,7084252354570109820987),(1279,999917328870465671),(1280,8191349782456284315798),(1281,132503030800430),(1282,999917328870744214),(1283,999919527894032538),(1284,307042983687456023622700843014),(1285,134704738697353),(1286,1094495120471548039),(1287,100615380688935),(1288,136352328163480),(1289,9298280542513911234761),(1290,8634112159971199967296),(1291,8523413698178635456691),(1292,8892389088408227872910),(1293,8892402627794412347534),(1294,17833685210871661313736710),(1295,133053457809578),(1296,1094477526070509718),(1297,8966176068551893532811),(1298,75264635318068610969821394),(1299,75264635367608206870896850),(1300,12483526683),(1301,16711606296),(1302,133605831188693),(1303,136905573990569),(1304,1004403333962997902),(1305,576511335744094230),(1306,14631256091),(1307,8781713157805590659281),(1308,1094498968359362743),(1309,72846562326914918312706221),(1310,4611978784842115661838),(1311,68727597850712),(1312,8590688344),(1313,576511335945879578),(1314,68725584314442),(1315,8195009592078595304595239553302568),(1316,8634076146574324023500),(1317,20871036942),(1318,30239925387278),(1320,1135043460169924701),(1321,9335142493365686681770),(1322,576524531696025650),(1324,1085494517749383337),(1325,1071962826737049773),(1326,157234122432534),(1327,1558314196654440474),(1328,3911052058430999183366),(1329,1139543762806513837),(1330,8590147606),(1331,47832447205402),(1332,194069640986649),(1333,23018520590),(1334,34759975017706603029930001),(1335,8929174493463661822102),(1336,3408000),(1337,576493741612023834),(1338,11437229050620616556559),(1339,70374851567638),(1340,70372435574809),(1341,70374851321878),(1342,1414166021082071069),(1343,4827748340753580124247576489959559),(1344,75264524642054433703206972),(1345,1089987120515678387),(1346,8966176068551625236614),(1347,576493191252230170),(1348,8781474434036165386382),(1349,70372435574806),(1350,8486502191785355919560),(1351,76473229064760865743806621),(1352,157236001693722),(1353,69521462717971249627226246),(1354,13208413754460270772294),(1356,1121527164602957993),(1357,1121529913046130869),(1358,15772475614),(1359,170430141227058),(1361,1121530463808970968),(1362,1139547611231781084),(1363,7583834159),(1364,576517380843651119),(1365,34456525915544702910005271),(1366,38689832594259435281899558),(1367,1080983769819512859),(1368,8670969634721743126733),(1369,9298276039463033012434),(1370,544999333566283856),(1371,8892389112049741201553),(1372,1117012018358452376),(1373,8191340772507713495179),(1374,11806974655902627397697),(1375,8781713157805590659276),(1376,1121528814205984976),(1377,193519952724033),(1378,132504104632497),(1379,576527280341049432),(1380,130304678666394),(1381,6899645295646891884566),(1383,16175128798),(1384,76171219038350535755956428),(1385,76171292757762387735707662),(1386,224855966539786),(1387,1842129483596013582),(1388,1842040971433844776),(1389,9187573055923462799573),(1390,8590467120),(1391,76171477315273469722001586),(1392,195164521971718),(1393,13873054991866326212673),(1394,1139540460647653546),(1395,139104865894636),(1396,139102986543307),(1397,118209782145162),(1398,1139547061408899245),(1399,133603213631642),(1400,14563672144),(1401,157244794028054),(1402,8892389092256384262289),(1403,1135039062459736208),(1404,136902151143596),(1405,16711688364),(1406,8892402627796895400081),(1408,940873120095320660024565923891),(1409,10134487066),(1410,19194306586),(1411,1080966175620202523),(1412,1139547061408858292),(1413,1666466560019808338),(1414,544983389170769934),(1415,1666430276203339874),(1416,3763460089243790032902),(1417,1139547609688015048),(1418,130845172359183),(1419,576511335945691165),(1420,68723839295536),(1421,1486237360491945994),(1422,224306345467980),(1423,999917328870269063),(1424,8781713157805590683853),(1425,3173164278885084381190),(1426,139103053611165),(1427,12081045675),(1428,37480832969660159670714408),(1429,74962367014719950362837190),(1430,139104932995265),(1431,1085494518957662409),(1432,9187550532427432255689),(1433,8389263389),(1434,3408064),(1435,71939831077705953421156518),(1436,1121529913046163637),(1437,133605629862103),(1438,1139544311555875029),(1439,71939720181063231424790694),(1440,4722884429266077171738),(1441,16644243545),(1442,1085496717980950733),(1443,28110181767801028426719238),(1444,1085494515534741673),(1445,544986136809275417),(1447,1071983720075436198),(1448,120409074057373),(1451,70374851567630),(1452,8523395679932774531207),(1453,160950038792278780000107315206),(1454,576511335207223318),(1455,1139543212648243401),(1456,1139544311555645621),(1457,9335052420824390131869),(1458,102816082534539),(1460,73148203431966121018425546),(1461,134156727574675),(1462,8633913996085943459883),(1463,73148535482366097423524041),(1464,9298244509318174605513),(1465,999917878961135639),(1466,981883135527706767),(1467,10134487054),(1469,599233709365912283561411625098),(1470,599233709365916789913845137612),(1472,1058470170803527855),(1473,121510733349021),(1474,71939646596776408078729384),(1475,1139544862318362829),(1476,8929061901822569136274),(1477,75264524673627467636146349),(1478,136903762043084),(1479,8523395679932774801543),(1480,824256600088977543),(1481,1139541013624946888),(1483,8120705072),(1484,574474002033427431583712354478),(1485,139103993299117),(1486,139104932823221),(1487,139103993299149),(1488,67103463356140921245327382),(1489,1089973926376145066),(1491,17531343052985563827470346),(1492,576524531696156754),(1493,1058470172212813963),(1494,11879317569),(1495,2454461274771610029127131088437254),(1496,102816619602074),(1497,10402922518),(1501,129205167079597),(1504,1094498968963309715),(1505,9335174031210750632136),(1506,8892393620597372199057),(1507,157233853972505),(1508,1067475172176052429),(1509,9335174031209609765079),(1511,1121529911972421813),(1513,139104933011692),(1514,139104597450925),(1515,76473745663681218024734920),(1516,76473745663681217957617864),(1517,9187573052624927908041),(1519,819738705199775883),(1521,9335174029561080512725),(1524,103375185313602399407587400),(1525,9335169523761758757043),(1527,1842034374364004401),(1528,11437508310083813433366),(1529,157236001693710),(1530,63140926257734053179022696360545189960),(1532,1121529913046376658),(1536,1085498367650955433),(1537,1094477525197996179),(1539,1666430276136091730),(1540,1089990971155439762),(1543,76473708765688922161709228),(1544,12618090910408166268950),(1545,12618090910408166268998),(1548,30239925411854),(1549,238047958712342),(1550,819746951604134034),(1551,130304208887976),(1553,111611974123661),(1555,1697181528371671154694),(1556,8191327264457341853834),(1557,102816082509963),(1559,1058448728716075162),(1561,1116994972370542650),(1563,109412029908191688335450154),(1564,16175055023),(1565,8120926233),(1566,224854087524358),(1567,1747432393037717551),(1568,222657211752454),(1569,1441222253865295925),(1570,1819489987075645487),(1571,120409073991837),(1573,129205167055002),(1575,981904030141407378),(1576,3911052058430999224326),(1578,133603213615274),(1579,8670987650769452613770),(1580,3506241),(1581,139102986313901),(1584,12550750355),(1587,1103514961828012178),(1588,9150670557827942441133),(1591,114912589840528),(1593,8966135548799832473746),(1595,8486502191235264069766),(1597,1094498968963571890),(1598,1094498968963571893),(1599,6125438744705404038538038238920710),(1600,73450582456316567458594962),(1602,71939609680754869359984774),(1605,31131758528153741401669642),(1606,9335174031209408135340),(1609,111829918476942290041921591),(1611,576487143736950822),(1612,1396179110363324454),(1617,1139547611231699154),(1620,213858971246598),(1623,13651113095330943262770),(1626,1071985919098724522),(1627,1139544861110395091),(1628,9664061455),(1630,9298212957725321977899),(1632,1540279456911474743),(1633,175929444278319),(1634,1085464278964977830),(1636,8966189605742276296870),(1640,995415378779332754),(1643,9335169526511208620205),(1644,1139539913509036205),(1645,102816082665626),(1646,15772401839),(1647,12550840490),(1648,138553096110173),(1649,1099011915781652655),(1652,842273747645841542),(1654,1085494518353567920),(1655,594282553597862061690189906060),(1656,837755298839748666),(1657,1139543212648366256),(1658,73450730043779953600913542),(1659,8634076146023963771018),(1660,968374537145409671),(1661,8670987648018593210506),(1662,1089998668676251814),(1663,1089973926375932050),(1664,8486466127797655748697),(1670,16175194339),(1671,8486321992267675230262),(1672,1139544862251368620),(1673,76473561182699992212930731),(1674,1071953480082858126),(1676,1139543211104600221),(1677,67103352950441142543122578),(1678,8781442908838773792903),(1679,788210208870621318),(1680,96217066512527),(1681,6494042137350181625991),(1682,1004399485672153223),(1683,8120926288),(1686,1067475718978773158),(1688,1071985366658310313),(1689,16175054894),(1690,111225640025577860217970735),(1692,139104396075228),(1693,1121528814205984944),(1696,139104932954293),(1698,9003105602539030462620),(1699,132505379938449),(1700,8191345281055680061597),(1701,16108036313),(1702,13355929156955920621615),(1703,1094503917571219657),(1705,16913465473),(1706,1139544861982654621),(1707,532528),(1708,136353804386393),(1709,14362542169),(1710,134704335896755),(1712,1071953480082833547),(1713,792729752825061391),(1715,76171514199768713148104873),(1717,819740898048262171),(1719,1441220608355999797),(1720,21475369020),(1721,68727597858920),(1722,9298276039463032750258),(1723,73146875099735434166681735),(1725,13208386729564038815782),(1726,175930249584699),(1727,119860794843274),(1733,76473450479738993033724076),(1734,76171182144862937689759914),(1736,175938772410427),(1739,981870491076845706),(1742,102815746875531),(1744,131951060058200),(1745,9298276039463032807607),(1746,139104395952301),(1749,842273747646120104),(1752,13872528070710125273191),(1753,129205167063215),(1755,1099011914909573335),(1759,8670969634171383144587),(1764,70730720759141332610760839),(1765,76473708779200820958544044),(1767,76473708765688922161709233),(1769,71939166783244619765596315),(1771,8389361752),(1772,16711606444),(1774,102816082665619),(1776,14967038042),(1777,126456051392551),(1779,119857236893723),(1782,75264524642109965081100456),(1784,16175194158),(1785,8120893520),(1787,11437499296285878313007),(1788,1630433370859986986),(1789,9150620988537844391975),(1790,157244525559822),(1791,1094495120403939478),(1792,1094495120404390089),(1794,170430141227046),(1795,8781447412438468468878),(1798,222654258888719),(1800,109412398870107956040917039),(1802,1837530776347484185),(1803,136901278662809),(1804,16711516313),(1807,8744797145060078903469),(1808,157233317101585),(1809,222659493994568),(1812,224308761436232),(1814,1058466322579603590),(1819,1914089222441812010),(1820,1585335795895197713),(1821,8523413698179507732623),(1822,213858702778378),(1833,9335137998015349260457),(1834,9335137999660925690013),(1835,34155253821948813988233265),(1837,1558295504352665629),(1838,139104933011676),(1839,4722884429816101527578),(1841,1693419988130340967),(1843,563012080190840879),(1844,891425031574052344718489354278),(1848,1396146124410445865),(1850,767614100285683728870908674075),(1852,9335174031210683621558),(1854,950361788171845811),(1856,4206317070396749398031),(1857,1085497268340654256),(1858,1139543212648169648),(1859,1918673077040220094479),(1860,1121528814004240556),(1861,532540),(1862,73451025250240728497700998),(1864,1071985917487882413),(1865,9187564047073665196177),(1866,132503232192657),(1867,1085473075192242328),(1870,91276150149420264703877134),(1871,1139547611030438069),(1873,13429788193594314154028),(1875,576519582752784426),(1876,1010267275345448851108805279782),(1877,7261399777570449922909246547361830),(1878,1085498367919128745),(1879,2398310943704054120463),(1881,1020159311159652016200616706113),(1882,1135026965750349888),(1883,157242377297934),(1884,842267148361449518),(1885,16643727447),(1886,157240632500238),(1887,1135026963334824016),(1888,3099395317540994605066),(1889,12214525975),(1890,16913399937),(1891,2064513),(1893,16912711773),(1894,138555109376087),(1896,16107307089),(1897,623997044324505298112966164652),(1898,576510785988304918),(1899,1572993),(1901,9335115473419337425074),(1903,8892402614602017669289),(1904,12282331289),(1906,53198086258413181485449308),(1907,9335169514413695025309),(1908,4722848401019082498074),(1910,157234122432526),(1915,562999985562935343),(1917,1059715361652860161445872222223),(1919,4612104892779514535976),(1920,134702188298408),(1921,119859250946183),(1922,837769592356388891),(1923,139101979648157),(1932,139104060399773),(1934,1135035763588415581),(1935,1099011914909302966),(1936,9003105606937009897652),(1938,11437823592292419944470),(1939,990912328102002771),(1941,1139540463063883979),(1942,1558304301049856011),(1945,98967926169768),(1947,2031745),(1948,108203104088588605979025455),(1950,1288149352678916110),(1952,8966090515553142882451),(1953,1139544862251368629),(1954,1135043455740772441),(1955,1966209),(1956,136349643440220),(1958,14966014038),(1959,981890832175677456),(1961,1117015313335664729),(1963,15385719534956392972348),(1964,9298276025714439553152),(1965,138554573144173),(1966,1117024664419500176),(1970,9298276039463033053394),(1971,599232500034174211926862971030),(1972,9150666050927297011864)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4410b8079028d 0x27659d84cf013a 0x23e2149c1cb0525 0x1404149809d0b26) (w 0x2384267864f0326 0x2cc40b583330d9a 0x2e43cd8ab303da 0x14003837d016a)) (q (w 0x23142f182b118e6 0x193c0af833104c2 0x3b1412e409d842a 0x1dc4c88abe82bf) (w 0x64e0e5851a80ef 0x20a20f6c64f02d6 0xac6768829391be 0x193c1d4839f0acd))) (q (q (w 0x193c5938d8c8663 0x140468a81ec8a03 0x17aa2c9c07f0c9e 0x97233fc3e90182) (w 0x164c28081ed05a6 0x57a2c9cec5013a 0x265c0d885011292 0x133c0b2859b0662)) (q (w 0x164c3f2803d0c9e 0xf1c670855682bf 0x14060658c73028e 0x2cec26780051e06) (w 0x1b3601e8ec5042a 0x28433f8ed115e1 0x1b3404b80430012 0x7d451b8abf065a)))) (q (q (q (w 0x73c0f881d103e6 0xf4762809d0c9e 0x140204bc4cf02d6 0x1c5d589bd00ba) (w 0x57c04b8c570ade 0x85459d8593007a 0x25e762864f099e 0x166c19881471eb1)) (q (w 0xf40e782f30196 0xfa45d5898318ae 0x35d430c8ab31e42 0x2cec267864f012e) (w 0x16fa04bcec5042a 0x1d7c62b88f3039e 0x26f43c5415f9756 0x193c2cd81db0662))) (q (q (w 0xf4065801f1676 0x85404b84b302be 0x4e43c54331899e 0x2cec19881d103e6) (w 0x57c01e80cb003e 0x133c10a80970966 0x26f402e878a82bf 0x32c0af8c570ade)) (q (w 0x2cec267864f007a 0x25c00f84b3042a 0x74676288a882bf 0x28c40b581cb1385) (w 0x193c0e88f3d00fe 0x133c0af8983012e 0xcc64de813883a3 0x7440b08077028d))))) (q (q (q (q (w 0xcc410a8b3b0196 0x133c4c1864f0966 0x1de04b801f02be 0x5ac0e589c118ad) (w 0x25c0af80770582 0x58203bc4cf0c9e 0x2e341a08097807e 0x85401e82cf0666)) (q (w 0x276c55f858702d6 0x57e26780770c9e 0x7461f482850bd5 0x1cc401686bb0961) (w 0xfc08580931972 0xe41a08429086a 0x57c1998ab31aa6 0x76c0db81d10012))) (q (q (w 0x161c0b5821518ae 0x133c32789db157e 0xe603b87e5007a 0x25a0afc9851249) (w 0x18642148433059e 0x161c0b58f2118e6 0x1dc4ed8333157e 0xf410a80070c9e)) (q (w 0x76e267803903b2 0xfc65c815f0d61 0x133c1e384290866 0xcc41618ab28663) (w 0x16c0ed8707028e 0x1f9459d81b703b2 0xf400380cb137a 0x5ac10a80390666)))) (q (q (q (w 0x193c4ed8abf0b0e 0x103a02dc077099e 0xf1c2148433007e 0xb0c6ba8ab304c2) (w 0x2cec511814719c2 0x1c06589bd0fca 0x5ac10a8333007a 0x133c4ed8abf0b0e)) (q (w 0x15bc02e836f00ee 0x16e01c864f00b6 0x17665c8d5304b9 0xfc02e82cf02c1) (w 0xf43f284290866 0x161c0b582150666 0x1dc26789db157e 0x262201fc05b0c9e))) (q (q (w 0x2acc5c6843f035a 0x14dc02d80f3007e 0xe400180070666 0x5ac04e8215007a) (w 0x193c4ed8abf0b0e 0x58201cc4cf00ee 0xb4c167858d1a8e 0x92c10a8f210c32)) (q (w 0x161c0b5803911a2 0x133c03b89db157e 0xb0447f403f8c9e 0x7c34684b30012) (w 0x92c01f817f0446 0x2afc2c3816b0072 0x193c03b84cf13b6 0x20a477b88348073)))))) (q (q (q (q (q (w 0xafc3f287071006 0x59432782c31b46 0x20d4733882e807f 0x176383805b9006) (w 0x235c51c40778fca 0x10d415685ea83b7 0x133c0d6803e8663 0x94004403f8072)) (q (w 0x1743f28d610446 0x178c559862d087e 0x76c25982150c9e 0x88c47f800880bb) (w 0x1dc00f864f1ac2 0x103e0ed84b3058a 0xf0c258c36d1191 0x77c0f9801b0a03))) (q (q (w 0x2cdc1c28009011e 0xf46b08223043e 0x10cc20782df0a76 0x133c327805d0852) (w 0xe404e82151676 0x76c01f84b3003e 0x262c59b803c8037 0x58202ec64f05be)) (q (w 0x5ac02e82c51d26 0x27410a864f0036 0x76c01f801f0072 0xf400f8e968037) (w 0x90c0b0405d848a 0x1de02e801f00ee 0x205216fc05f0271 0x101e2038f3d0c4a)))) (q (q (q (w 0x101c081c103028d 0xb14112807f05be 0x7dc0f88077007a 0x98400d822702d6) (w 0x133c59d864f0566 0x76c01f84b3003e 0x1de03a81608037 0x89200dc3310035)) (q (w 0x5720edc9b30392 0xb1430c4331803e 0x1792207c215080f 0x6c198840f0556) (w 0x20a425285568663 0x133c2f183c7106a 0x101e10a84070082 0x8840a381c90271))) (q (q (w 0x58468f80770486 0x51a09cc01f0316 0x1dc09c81971e06 0x32c0b5801f0c9e) (w 0x85459d8331080e 0xfc25984cf013a 0x170c0c4401b8036 0x193c46e81f503e2)) (q (w 0xf1c086862b02d6 0x28e457785ed0c32 0x133c01f801b0ebe 0x279a00dc039042a) (w 0xfe3278a5b130e 0x7dc0fc82430a01 0x135c361872680ef 0x200c6f38815130a))))) (q (q (q (q (w 0xeb41e1815319c2 0x146c0fa81f30962 0x4e676b816500ee 0x1cd20cbc64f1435) (w 0x3afa09cc1650272 0xeb41e1813902ae 0x146c0fa81f30962 0x193c0cb8ec500ee)) (q (w 0x18ac0b284cf1676 0x31cc30c83c70852 0xac1c2803f1e42 0xc002801d0046) (w 0x27410a81950332 0x59400d84cf0072 0xfe32781da803b 0x1fc65c80778fca))) (q (q (w 0x6664ee88aa8273 0x10cc048800718e5 0x54c1e1836d0742 0xdf416f4107820e) (w 0x76e03183848393 0x19fc1d58d210785 0x1e659d832d00f2 0x27403c81070665)) (q (w 0xfc0ed8d2d08c6 0x133c01c801d007a 0x6c79086190c56 0x26142364079842a) (w 0x200c40a82611bce 0x133c1688079042e 0x85400d8f210c32 0x7401e803f00fe)))) (q (q (q (w 0x3d5c34c40798072 0x1fc02d8076820f 0x20544c281071e7a 0x1de76b8ce11006) (w 0x41e74981390ee5 0xe4267864f00ee 0x3c8430c85ed003a 0x41a03bc2150036)) (q (w 0x230c3db41078c9e 0x1f94341882903b7 0x200c6f3807f102e 0x41c76282d115a6) (w 0xe42678ce100ee 0x6c7908619003a 0x12c3be4077842a 0x195c42c87ff0f8e))) (q (q (w 0x4e4267809d04ba 0xb4403b81570072 0x85400d8f210c32 0x141ea4107803a) (w 0x87c2b081c903e6 0x41c3f2803f0482 0x133c32782d102ae 0x59401c809d1676)) (q (w 0x6c7908619003a 0x242083c077042a 0x17aa09cc005000e 0x347c1f48147016a) (w 0x72459d8075011e 0x91403c41f7899e 0x7401f81f702c2 0x1e603b81070072))))))) (q (q (q (q (q (q (w 0x1e410f81f30205 0xfc0e481f702c2 0xe459d84cf0c9e 0x760838077003a) (w 0x1e606580b507e5 0x7401e810702c1 0x31cc1e381888197 0x133c01c810d06fa)) (q (w 0x3c8430c8e930bda 0x32c00d864f042a 0x1e40658075028e 0x2cec03b801d007a) (w 0x34c565401d842a 0x1fbc6f188350f6e 0x51c0ad8e93105e 0x71c0f982db0fca))) (q (q (w 0x27459d864f05f6 0x1e400e81650036 0x71c1124075842a 0x1de03f8cb90fca) (w 0x1fe403cc0d314c9 0x1e43db40cb8f82 0x43476380798fde 0x152203ac01b00ea)) (q (w 0x71c28d82270482 0x59400e8075007a 0x7600d809d0c9e 0x3b0203ac70b1051) (w 0x53c0a88451023e 0x359c33d807f1066 0xed41d887010446 0x1e741258075114a)))) (q (q (q (w 0x1fbc0b588351d8e 0x2bdc03ac64f1052 0x7400d84cf0072 0x23c0044103807a) (w 0x41e12482231ac2 0x40c0b5803d0c9e 0x26b2081c1d1003a 0x354a0c4c1770cae)) (q (w 0x20aa0e4ced7059e 0x1fbc0c4c8350312 0x5ac0e881070fca 0x27400d801d0206) (w 0x1d415841078c9e 0x41c3f781890fca 0x6c2678039013a 0x20d203ac103003a))) (q (q (w 0x69c0b54103872e 0x195203ac01d00ea 0x3dc4224107894a 0x201c186830b1176) (w 0x12ac257857313be 0x1d6441b8f1d094a 0x20d453888ad12c2 0x133c0b5882f0336)) (q (w 0x32e440741899d8a 0x92c12d86bb0fca 0x7246b3864d044e 0x18640c4816b0c9e) (w 0x7403a8f210bda 0x27410a80390036 0x158c57e81388037 0xf200ec24b0442))))) (q (q (q (q (w 0x26bc3db80399a62 0x3cdc4198789111e 0x3c84301816b0c9e 0x6c59d8da50036) (w 0x174552898a80eb 0x2cec32781650b22 0x262a02ec01b013a 0x62632785c30366)) (q (w 0x193c1998d471dbd 0x163c0b588c703ef 0x85432782bf0312 0x1d402e801b013a) (w 0x6240d6816a8313 0x5aa0c4c07500ba 0x6243018bd70a72 0x85459d807500ba))) (q (q (w 0x6c59d89cf0036 0x1c1c4508adc80bb 0x193c0d682bf0fca 0x1d602e81650082) (w 0x1040c4cb571051 0x22a479e4041899e 0x1fc0208802842f 0x88401e8a108083)) (q (w 0x307c00f864f0082 0x39740b5864703f2 0x10600d80751676 0x223c45e887d0c41) (w 0x36c441940758f12 0x223c2f6882f1056 0x9764c7809d0f12 0x6c0208f210c06)))) (q (q (q (w 0x129c58b404180ba 0x97612e8f2080bb 0x20ba185c9db0c75 0x28c43f287071a6a) (w 0x2d5c456807f0eb2 0x20346198ac6861b 0x20ac4c78829061a 0x162c0b582c11066)) (q (w 0x133c1858abf0ae2 0x2cec12e8b9f0c9e 0x6c020830b013a 0x2cec72e864f099e) (w 0x2cec72e40418036 0x3a2c40a425d8036 0x6c59d8644861b 0x17c70387608663))) (q (q (w 0x51202fc2ff026e 0x240a2c181006a 0x133c327805f03a6 0x10cc21a804103a2) (w 0x17e01e83310bbe 0xd40868b050059 0x17c11d82f90302 0x10d476b88a50cf6)) (q (w 0x177c020803d0866 0x55404d405f8662 0x1040e884cf00be 0x26a02fc3310bbe) (w 0x26e02081d1099e 0x3b5c06580751065 0x163c04b833280eb 0xbe4086864700ea)))))) (q (q (q (q (q (w 0x19ec15a88a480eb 0x1fc7ae8097829e 0x55c0d381b1005a 0x2594086800900ea) (w 0x2cec02f809b05f2 0x74400d809d042a 0x10cc21a825d0082 0x17e19885df0bda)) (q (w 0x10d402f81a71441 0xd6c1e0405f8082 0x170c2e3858f1a8e 0xccc1d1864680eb) (w 0x29fc1fa409b86b6 0x17ac020864f007a 0x165c0ec89ea8197 0xad60018349065a))) (q (q (w 0x26c06580a11eb9 0x97404e82151676 0x9419983a90036 0x1d415a88f10682) (w 0x133c04e82150c9e 0x1d600d80410bd6 0x1eda04dcf691b2d 0x20ac41788331136)) (q (w 0x1624199836d075a 0x85404d82fb03ba 0x27402084cf0036 0x25a04dc25d05b2) (w 0x351c17d8cb9021a 0x26c18585c703ba 0x193c07585bd0fca 0x10451c84cf042a)))) (q (q (q (w 0x2403a843f0036 0x3ca04dc04103a2 0x26c00186ab007a 0x6c43238075087e) (w 0x2cec0d681a70366 0x28e40b281d10036 0x10202fc04100be 0x1ec203ac5eb11e2)) (q (w 0x1ff204dc7bd1552 0x3b5c04d8a790f7e 0x32e34f82fa8137 0xad609b86911525) (w 0x51403ac42900e9 0xbec0e9842f0862 0x17c2148a39056a 0x104267809d03a2))) (q (q (w 0x3b5c10980ca828b 0x4140a340cb80fe 0xea4065876b05e6 0xd40c0802d1132) (w 0xb340a28b6500ea 0x10a42f5842f0862 0x2cec00d864700be 0x264a01ac64f0082)) (q (w 0x11c419685970496 0x133c32788d1006a 0x59412e8041042a 0x2cec00d864700be) (w 0x1b2c3bf814e806b 0x188c3ba86bb0d42 0x1f14069813e80eb 0x1fc03a87fd10ae))))) (q (q (q (q (w 0x6dc54281a7005a 0x264c4c7859713d6 0x11140b284cf0c9e 0x17b4130842f0862) (w 0x2740208a390bc6 0x1f9459d801b0c8e 0xda419684290bd6 0x85401a803d08e2)) (q (w 0x205203ac05f04ba 0x95c35a86dd064a 0xb403f80930416 0x165c4f581b7150a) (w 0x89c3f28165131e 0x96404d40cb834a 0xcb41b480750196 0xd401e87e508e2))) (q (q (w 0x28e413085ed0c8e 0x10c421785eb0bc6 0x85459d805f0852 0x104267801b013a) (w 0x6bc0b5403584ba 0x17c14082da80bf 0x7e428d405f807a 0x6bc0e382810c8e)) (q (w 0x97401a805f02d6 0x193c04e801b0082 0x354c6d0401b9676 0xd42228a7e806b) (w 0xad412189cd02c2 0x193c47e89e714b6 0xa142f0816b099e 0x139c59d85dd0c8a)))) (q (q (q (w 0xb6a01ac2810036 0xbec1408035007a 0x22b4392810a806b 0x17e6a9803d0083) (w 0x53c11d818f00ed 0x22944b3867b19c2 0x78c1218d531da2 0x193c01a805f13ce)) (q (w 0x1774322816b099e 0xbec0868b3b0036 0x5ac12182b0806b 0x133c32789e703c6) (w 0x6c2ee864502d6 0x1646bf405f9676 0x161c0fe85c50ad6 0xe7c1c0407584a6))) (q (q (w 0x1660fd80590ad6 0x114218842f0059 0xcb40ab853d0126 0x19c1c086d70012) (w 0x11601e82fb099e 0x3cc01080a10a89 0xdac1b2835f087e 0x15ac5c686310a7a)) (q (w 0x16402282771d22 0x65416a80751d8a 0x5ac267864f09ca 0x191414082850bc2) (w 0x1f9401e803505f6 0x2cec00d85dd00be 0x1c945fa87b28043 0xebc34c869712c2)))))))) (q (q (q (q (q (q (q (w 0x34c5ae814d0766 0x217441787b7094a 0x172c41487ef106a 0x1162678ec50c36) (w 0x116c16a82531475 0x139c0228aa30a52 0xd402f803d0042 0x5ac32782fb021a)) (q (w 0x6c2ee86450502 0x1c2c7a940219676 0x34ec16d4035916a 0x1663a58978808b) (w 0xf40228ec50e35 0x71c0fa8f3309ce 0x136c01081b7039e 0x1774322828102d6))) (q (q (w 0x2eec010cb3b0036 0x71c17b404582d6 0x1c943a4897880bf 0x71c01e82d480cf) (w 0x1d60b5802105ee 0x1de31684290bcd 0xf84297815719dd 0x2dac2f38631026e)) (q (w 0xe1427382f91676 0x7cc0fa84cf12ca 0x3072049c07705ee 0x193c21f8513110a) (w 0xeb403384d68137 0xccc49983ab19c2 0x18ac04d833f0686 0x1dc04985db0c0a)))) (q (q (q (w 0x7cc7998d3b1d8a 0xbdc1c281b703ea 0x1d452d803d12ca 0x133c17c84db0c9e) (w 0x2cec0b58021035e 0x19e00d804509ce 0x354c02f803d00f1 0x6bc17c810d00ce)) (q (w 0x17e59d816b0042 0x1c644198a81105d 0x20d43db86951696 0xf43f28707105a) (w 0x23a44998ce1057a 0x6bc26782f900be 0x139c59d816b0042 0x1a62010c01b008a))) (q (q (w 0x10fc066856d00b2 0x240db819707d2 0xf2c3c284ff0a0e 0x1dc0ad88170442) (w 0x193c569807f05b6 0x904010801f09b6 0x133c00d84e702d6 0x240808f40808b)) (q (w 0x85a02cc64f0796 0x63c02c805f80fe 0x354c26780210a0e 0x16600d84e705a2) (w 0x17e6a9805f0445 0x19e214845d15bd 0x84327805900bd 0x5ac16884cf0482))))) (q (q (q (q (w 0x11602282d100ce 0x2d741d6887113dd 0x1edc3ce84a501a6 0x20a43f78835146a) (w 0x55c0aa82db1d8e 0x8426784e7008a 0x11600d816b003e 0x11402cc4e503d9)) (q (w 0x7c00d816b0482 0x1fbc76381da808b 0x17e4148803003e 0x2d5c33d812b0fd5) (w 0x76c4014067914a 0x1de01e805e80eb 0x11601084cf008a 0x141c0cb896f087d))) (q (q (w 0x139c49f881709fe 0x17840b5824100b2 0x8414380b90036 0x133c6708045003e) (w 0x11601084cf00ee 0x133c022815500bd 0x40421f40458042 0xccc16d8109067e)) (q (w 0x16542ed860909ce 0x191c3228e5d0b16 0x5ac59d801f008a 0x1a2421f40458036) (w 0x176c44c82210a0e 0x19142ca8c1f1a5a 0x11476b864f0c8e 0x6c0b584e7007a)))) (q (q (q (w 0x5ac59d8c5b1676 0x20d4295881480bf 0x205203cc22700ef 0x20d459a88030246) (w 0x11402f80939052 0x1da02fc4cf0042 0x16411381f90c8e 0x2cec267803d00be)) (q (w 0x114010801b02d6 0x1edc18387d680b3 0x1fbc51a8803102a 0x1fba02fc8351dae) (w 0x3b5c03ac82900ea 0x84022805900ef 0x39745084059899e 0x26e26780931676))) (q (q (w 0x51c40a815f1005 0x7cc1a1843f020a 0x358410f8009036e 0x1fc16f864100f2) (w 0xfc2ee85e10506 0x139470f818d12b2 0xf459d84cf0c9e 0x1fc0c4409d81da)) (q (w 0x72c3278ed70442 0x26c01e809d09ce 0x6c0b5804500b2 0x11403c8021099e) (w 0x8440184cf0042 0x26c04e84e71736 0x5ac010804500b2 0xaca010c01b1676)))))) (q (q (q (q (q (w 0x5fc5448aeb1096 0x3472022c0210c9e 0x191a02cc2490c9e 0x2cec327821f0aba) (w 0x69c01082490036 0x36cc10b40798042 0x24cc601409b9dae 0x2d5c0cc409d83aa)) (q (w 0x19c40340cb9dae 0x54c2678ed70196 0x114267809b013a 0x92442080590012) (w 0x54c03b40678042 0x111433c4077899e 0x33841968349087e 0xd6c1df409b899e))) (q (q (w 0x1f444c80a1087e 0x1dc0ae80e70136 0x1fc33282230352 0x13940b2864f00ce) (w 0x16400483e9008a 0x8412488410036 0x15742b1406780f2 0x1de3278e830b8e)) (q (w 0x11140258b03087d 0x206204dc8b50e16 0x27642788071afa 0x22b436e83e90136) (w 0xcbc1a48ed7099e 0x8402c824903ee 0x32e22d837e8137 0x10fc05b8c2f0135)))) (q (q (q (w 0x1e400483e90182 0xeb402c832f0692 0x19c55b81f700ee 0x2104022801b09ca) (w 0xeb457880210492 0x139476b806700ee 0x924420801b008a 0x146437340458042)) (q (w 0x32c29c8b9280cf 0x8459d8603154a 0x203411f85ba80f3 0x2045ad87ee8137) (w 0x3061288b570022 0x2124426823f00cd 0x26c18180c1108a 0x36c2033c8151dae))) (q (q (w 0x1eac3d187a7115e 0xbdc40a8e8b00ce 0x17b42728ed70aba 0x1e432286470bba) (w 0x840cd8b3b099e 0x133c14980450036 0x26e0d6896c80cf 0x248441a807901c5)) (q (w 0x3762060c23f1dae 0x226c42640ed82ca 0x1e42079c8450f76 0x3043d587a31136) (w 0x6c27284cf01e6 0x219443f8df28183 0x2032060ced10182 0x304408880900c2))))) (q (q (q (q (w 0xb0404d80ed102a 0x13940108ed100ce 0x3ab2030c0450036 0x92c327883b0aba) (w 0x1c2c6be880680cf 0x111421f88db0d02 0x229445a86dd0cf6 0x3b5c59d84cf115a)) (q (w 0x349401281d50137 0x1594048807f102a 0x193c6628d610446 0x33452582a8804b) (w 0x30613085e1087e 0x30bc2f384350135 0x1fc1b187ef0182 0x7411083c10ec2))) (q (q (w 0x18642ae855b0b0a 0x33cc2e189891d6a 0x940b681ab0302 0x1dc1e284cf0c9e) (w 0x84030824b00ce 0x76022801b09ca 0x6c32785351259 0x72012c0210496)) (q (w 0x19c03b8025075a 0x139401080610496 0xd47a2401d8036 0x9601e8ed7116a) (w 0xd74012403599e6 0x139401080350a6e 0x840d6801d0036 0x8412d8544804b)))) (q (q (q (w 0x176c5bb843e806b 0x2e341998a2f06b6 0x170c6a385851972 0x3b5c32780350b8e) (w 0x7401e87e50036 0x9401080cb0a6a 0x9601080250586 0x20a441a8b430e01)) (q (w 0x14d4022c4cf006b 0xeb4487801d007a 0xeb46008021004a 0x96010864f004a) (w 0x1fbc4178de31559 0x17c17088151dae 0x224202fc4cf0b96 0x20ac41788331686))) (q (q (w 0x21fc069800c80c3 0x20544a787c10ff2 0x139476b805f00f2 0x7401e87e50036) (w 0x3b4010400d804a 0xf4030870680bf 0x3402f801d0fca 0x3600d84e5004a)) (q (w 0xba00ec64500b5 0x1f94383801d0c8a 0xacc51085dd057e 0x59459d864f035a) (w 0x6c00684e7030e 0x6cc289401d8042 0x193c0c3801d0872 0x6c00684e70042))))))) (q (q (q (q (q (q (w 0x3b5c2678074803b 0x843278039003a 0x19ec4464025801a 0x372403f88f1114a) (w 0x6b40d9812d1ac2 0x60c0128ed70c9e 0x6c00684e70042 0xbe5538814804b)) (q (w 0x943f28039905e 0x351c06580e2804b 0x1e7412d85c7075a 0x20543db80d31116) (w 0xf2401e87e50fde 0x139c00e80250a5a 0x6c3278ed7001a 0x3cdc071400d8042))) (q (q (w 0xf2452c803d075a 0x84167825909ce 0x192a00dc00d0036 0x964487801d928e) (w 0xb3c2678040804b 0x9401081c9001a 0xb3400d800d0042 0x8200dc00d0042)) (q (w 0x232a012c00d059a 0x2cec32285ed0c06 0x3d2200dc0250036 0x3401284a5059e) (w 0x20d4010801b0392 0x3600d84cf1052 0x6e164864510d9 0x6c303860b10d9)))) (q (q (q (w 0x3459d86570cba 0x2cec32288348037 0x8430588348043 0xa740064021801a) (w 0xb243198040804b 0x8400d800d099e 0x16e13e8d448083 0x100c23e83f71079)) (q (w 0x19ec2b68f3d0292 0x259c1aa88a50e3a 0x172c20d8de10e02 0x55402d863319c2) (w 0x8400d84cf001a 0x191200dc0250082 0xc5c40940218c16 0x24a012c9850f96))) (q (q (w 0x2cec010801b099e 0x2392020c00d04fa 0x20cc2018a4301b2 0xd5453288290fde) (w 0x106c02fca4112ce 0x6c76b85cb0206 0x2cec010810d099e 0x186020800d05f2)) (q (w 0x2774033c10308f9 0xb2c59a8a6512ee 0x4340308bcf078e 0x840208ed705f2) (w 0x133c006801b1676 0x34010810280c3 0x27203ac4cf1676 0x3400d8b3b0042))))) (q (q (q (q (w 0x155a03bc061099e 0x17a03cc5e7078e 0x172c30388030242 0x1dc03a80791dae) (w 0x3b5c20d88ad0dba 0x133c006801b0082 0xadc022401b80c2 0x6c14e86450572)) (q (w 0x16da006cb3b001a 0x1aa43a0401b9eb6 0x159c60f856e8083 0x17e19a8126808b) (w 0x3843fa40618d92 0x139454c804480eb 0x1e6125858c80ef 0x24e05f80bd1225))) (q (q (w 0x11142258a0d104d 0x276192881c8137 0x20c205ec4dd1055 0x15cc39540c197a6) (w 0x38e6f3828a8197 0x3b63e783051029 0x3ce3b189cf1925 0xbea080cf050fe5)) (q (w 0x2a443f741058d22 0x1a4a085c8270213 0x1aa434341238cf6 0xa4401880c5067a) (w 0x1a2c07e80ff07fa 0x544586869b0166 0x1a2c07f4031889e 0x544018869b001e)))) (q (q (q (w 0x3e22780d31832 0x13d2018c4450f65 0xa7432240c58dee 0x140068cf481fb) (w 0x49e2e58a1281ff 0x4ae1c483910a99 0x4b669d83a306c1 0xcfc6a78c29169d)) (q (w 0x4de2d184e5001a 0x276a09fc00d0ca1 0x195c3c34145968a 0x202c26e880882bb) (w 0x58668787f682bf 0x209c533895d1169 0x1ff44ae88c08303 0x60445c8a670ff2))) (q (q (w 0xbec086898f104e 0xf20c0c261120e 0x234a0c3c64f0a36 0x1d1c2934189837a) (w 0x6662d18cc8832b 0x2c7a0d2c6b30389 0x18ea0d4c4cf07ca 0x6ae2ce85831642)) (q (w 0x12020d6c44b1be5 0x1f520d7c3d10242 0x1e420e4c859062e 0x48c3cf87a108ea) (w 0x146bb4123914a 0x71c1228cc483b7 0x16c405341ed8316 0xa2053cb1912ce)))))) (q (q (q (q (q (w 0x112c2d940299eca 0x7de225882083e7 0x1c5438788871d65 0x3a607481da83fb) (w 0x6f447688d31d01 0x383441f84e08427 0x8bc33681630d4e 0x6f470882130456)) (q (w 0xd6c4498b2e8427 0x167c0068ad10666 0x2a8c4be833317b6 0x14a40968b8d15b6) (w 0x116c1f08a8c842b 0x10ea10bc00d065e 0x345c6833310f6 0x94e2d3897e8477))) (q (q (w 0x96e2d081e31335 0x1f440118d9d0121 0x3af2011c1c7198a 0x245c32686a110d2) (w 0x8c12d85a102aa 0x8c48b85351aa6 0x24ca011c63304b6 0x53c03f8223031e)) (q (w 0x14fc6a988a9021a 0xbe42d081b305ba 0x7c01182db052e 0x976319825b0366) (w 0x56a13bc4591281 0x146a011c02304ba 0x8c6b385290c7a 0x18cc12d85a1003e)))) (q (q (q (w 0x9dc39987c28047 0x1f740698a7a84bb 0x16c12e87c50ffa 0x2bec0b58d53053a) (w 0x5640ab8517003e 0x11cc12d81b30046 0x14a42b1405b8c66 0x7c02d81c705ba)) (q (w 0x18cc12d802302b2 0x16c42bd8ab48047 0x36346d9405b8b5e 0x1d4a12dc1d50b4a) (w 0x8b456e425d8896 0x2e041f78ba284ef 0xa92145c01f03aa 0x1b2c0698a6505ca))) (q (q (w 0x93401142918c9a 0x2b0410883988047 0x23da108c585025a 0x14a420f4293893e) (w 0xa5c4ac42b590e2 0xafe0db821c857b 0x1a8a164c7b50d6d 0x105c3d242cd8a52)) (q (w 0x1bc42288a4085ab 0xed41d881631c46 0x1b746b787cd046e 0x63401d4237915a) (w 0x7474242d98316 0xb7e00f8814803b 0xc1627e8d4b087d 0x77c00480e51421))))) (q (q (q (q (w 0x17c45240e5803e 0xc2e2d18e8c80bf 0xc5e2b988d50a9d 0x1bb413483cf0bb1) (w 0x2ca43a787510cce 0x7ac0d185af0b02 0x325c1a98051002a 0x193435d8d7b041e)) (q (w 0x29c43b183d30e76 0x9a626e8ea7071a 0x277a02bc01f00ad 0x66441843318bde) (w 0x128425189628333 0xbae0de82ea867b 0x9b4131826b0425 0xf4c17586bb0e9a))) (q (q (w 0x31ec41842138c9a 0xd26439883084d7 0x25a1adcdcb1a21 0x52a04bc10d00fe) (w 0x25c086807f131e 0x7c3dc8a5b15f6 0x9842614097827e 0x1fc04b82f90297)) (q (w 0x1eb204bc13f003e 0x69c179816b0c16 0x25c111435d8706 0x296c3b5813f06ba) (w 0x86c0a582f6812f 0xcb41a2414b80fe 0x24323802d0b2e 0x86e179837d0bd2)))) (q (q (q (w 0x20bc32d8db11a01 0x1c4c3b684251066 0x1fbc54f86c90d8a 0xcd400f87b9104e) (w 0xbe413088f1005a 0x24d400f80950436 0x69c68886030bda 0x74c5b0816b0362)) (q (w 0x5ac0d3814b043a 0x269c5b085a11b66 0x328a0a5c01f0b4e 0x19120d8ce5d07da) (w 0x60210dc3ed0bbe 0x56410d85e30bda 0xbec17b81b105ba 0x269c0a581c71bba))) (q (q (w 0x52e00f85a70b42 0x52c52d8935012d 0x31543058d12812f 0x934123824102d6) (w 0x134466e4097812e 0x2a720a5cc4b0266 0x52c0048105090e 0x50c630828b09d2)) (q (w 0x19146888c4b03aa 0x2742082c24d012e 0x183c00f8827131e 0x93414d82f9021a) (w 0x416123816b020a 0x268c07e848709a1 0x4e40978cfe8297 0x88c04f84d102b6))))))))) (q (q (q (q (q (q (q (q (w 0x5ac0d981a70b8e 0xd6c2d08c390296 0x174c50f893503aa 0x27e04b801f020a) (w 0x25c04f81c704a9 0x3d1c5204097803e 0x1fe204fc49f1ab6 0x298c04f41058cc2)) (q (w 0x7d458482d10c8e 0x27e00f825502d2 0xb72082ca670209 0x52e00f89090c06) (w 0x299c35087e1029d 0x112c31187750303 0x127c3b741b18cba 0xbdc120c1f50c8e))) (q (q (w 0x25c41381b104c2 0xbea0d8c01f02b2 0x209c0d8810d0482 0x173c0c087308363) (w 0x263c13082fb021a 0x2f543d68909093e 0x209c0d885ed0c8a 0x56404b801f013e)) (q (w 0x2b3c432418185a2 0x38140db8dfb10ea 0x98433b893b05ee 0x544526869b0d3a) (w 0x1ff43d580e1010a 0xf441382d10302 0x56404b801f0fca 0x2dd40218ee48303)))) (q (q (q (w 0x127c19389570d22 0x50c0ad8bd303f6 0xb6c5968e5d020a 0xbec086816502d2) (w 0x6040a582f704c2 0x10e00f8827013e 0x1fc26a8a690989 0xcc318802d088a)) (q (w 0x241d285030a0a 0x12dc243865112b6 0x127c63080430266 0x4140a1815b012a) (w 0x328c30186fb09ce 0xb6c5968e5d0436 0xbec086816502d2 0x6040a582f704c2))) (q (q (w 0xb600f8827013e 0x7c3f7403395f6 0x6dc33b8f248087 0x5dc0a886b90d36) (w 0x182c13e87ac812b 0x41600f87b8813f 0x43c48e84ad09a9 0x147c15389430d92)) (q (w 0x55c06b80890f9e 0x3cdc4158833012a 0x35643f28de30f3a 0x25c00f88270066) (w 0x21404a4143820a 0x21400786c6812b 0x4ec04a8857001f 0x1f940a1809902b6))))) (q (q (q (q (w 0x25c41380331ab2 0x7c3f787b7020a 0x303c14d8d10812b 0x197426c409980f6) (w 0x394c4a2807a820b 0x18428841438b3e 0xd6c13085dd054a 0x143a030c07b1a22)) (q (w 0x287c573855d00be 0x263c03085a30e52 0x95c0d381b30286 0x35c419405f803e) (w 0x15745a7816d0f6e 0x121c52940618b46 0x2a74268806105f6 0x5ac04f8099131e))) (q (q (w 0x1ee402f85410a2e 0xcc04a80431ab2 0x7c4138097005a 0xa6c76d8a9c80c3) (w 0x184323864312ae 0x27c04c81570a82 0x35643dc805f02d6 0xcc00f88270086)) (q (w 0x18604a8097005a 0xa6c17c810d1465 0x35e3238643093e 0x7c17d855d1709) (w 0x35c5d985a3012e 0x27c04c898f1ab2 0x25c016803302d6 0x1ee402f8061012a)))) (q (q (q (w 0xcc04a80431ab2 0xb400f8827012e 0x1ee402f816b0db6 0xb404b88271ab2) (w 0x10c04a801f0066 0x11d400787a080bf 0x1eac536884c801f 0x29aa007c00f00c3)) (q (w 0x1eec3c88c11010a 0x3c32e80608133 0x1f9409d8ee70132 0x13b404b882702b6) (w 0x356402f8043012a 0x3e04f88310066 0x96429681a70285 0x25c413800f02d6))) (q (q (w 0x356404a8043005a 0x3e00f87b90066 0x1f943dc898f0245 0x25c00f8033001e) (w 0x17c0ad8ee700be 0xb449a8033012e 0x9bc13289aa801f 0xce2f58830805b)) (q (w 0xca02fc5cb1611 0x1861e384db0ba2 0x82c471823510d5 0x7fc2d44095841e) (w 0x2663058f42812f 0x27e184826705d9 0x245206bc0f91dad 0x35c7a340f9899e)))))) (q (q (q (q (q (w 0x225436840d79e6e 0x3c84418412385de 0x52e78f88308287 0x60654880d71151) (w 0x20c20d8c0d70c99 0x35c45540ff81fe 0x290c3bd8b008367 0x7ee06b88ad0832)) (q (w 0x24da0e6c8710399 0xc1c176420b8c9e 0x55c3e7421b8242 0x91e1f288308483) (w 0x20c2126c27b1061 0x179c41842578c16 0x9ee272883084b3 0x13aa13ec8f11061))) (q (q (w 0x1784418428b8b96 0xbb62ed883085b7 0xa22184c0d70649 0x172c1f842898b96) (w 0xc9e06b84d8864b 0x20c21a2c0d709a9 0x1824418435d8c06 0xd8e06b862286bf)) (q (w 0x18821b2c0d70c3d 0xf84418436981ae 0xdb61f1883086d7 0x20c21bfc3eb1061) (w 0x35c2dc43818bbe 0xe1606b85b48707 0x16da1cbc0d70c6d 0x35c31c439981ae)))) (q (q (q (w 0xe8606b84d6873f 0x20c2140c2811061 0xa1441843a38c0a 0xa0e1418830850b) (w 0x275a1d2c5cb09d1 0x35c52043a98b96 0xec606b8a8a8757 0x20c21dfc0d71165)) (q (w 0x225c41843c1967a 0xf2606b88ac8787 0x20c21e5c0d71179 0x35c3c440c98192) (w 0xf8606b8a70879f 0xf4a1f1c0d71149 0x35c54343d381ae 0xfa6516883087cb))) (q (q (w 0x29921f5c6cf1061 0x172c5b743ef81ae 0xfce06b8bf487e3 0x2df21fac86f1061) (w 0x2f2c41843f78b96 0x101e2e58b6887fb 0x20c2207cbd91061 0x35c62144179656)) (q (w 0x107e64088308833 0x2e22214cc7d1061 0xa6441844318b96 0x10ce06b88b48533) (w 0x184a21acb391061 0x35c45f44398b96 0x113e06b8ba88877 0x20c222cc9711061))))) (q (q (q (q (w 0x2834418445b99c6 0x11b66db883088bb 0x2d72238c0d712cd 0x172c576447d81ae) (w 0x121e2e58c0e8903 0x20c2256c5cb1b9d 0x27dc41844b198e6 0x12de5e188308967)) (q (w 0x20c2261ce011061 0xd9c41844c59bfe 0x123e06b848e86cf 0x20c226ac0d712a1) (w 0x397441844d79536 0x138673c883089b3 0x325a272c0d70bfd 0x35c02444e981ae))) (q (q (w 0x13ae06b8efa8093 0x255227ec0d71da9 0x35c0a044ff81ae 0x100e06b84028283) (w 0x11d2280c0d714e5 0x172c5d1447581ae 0x141e06b89228a0b 0x3d9a287c0d71cbd)) (q (w 0x172c53145118b96 0x149e06b89028a37 0x20c2051c0d70145 0x35c094452b9782) (w 0x11de2e584768253 0x15e2296c0d714ed 0x172c13f45358b96 0x14de2e58a6e84ff)))) (q (q (q (w 0x3d2204c5cb0811 0xdf441840f581ae 0xde01b883086fb 0x20c229cc0d7107d) (w 0x35c0e1453b8e46 0x14f630a88308387 0x94229fc0d71485 0x172c023425181ae)) (q (w 0x150606b8888808f 0x33f22a2c0d71301 0x172c5bd45578b96 0x15862e58a1e8abb) (w 0x20c22b1cca31061 0x172c633456592fa 0x15be2e586168acf 0x2d022bcc0d70ead))) (q (q (w 0x35c461457b81ae 0x3be06b80ee8b03 0x3a9a2c2c0d71279 0x102c418458781ae) (w 0x17606b805c8817 0x173a2c4c5cb0cc5 0x35c5d0458d81ae 0x165606b878c8b27)) (q (w 0x20c215dc0d70575 0x172c226407180e2 0x8662e58218889b 0x30222cdcaef1061) (w 0x194c41845a58b96 0xeee06b83ba8b53 0x18d22dac0d714a9 0x172c12a45b78b96))))))) (q (q (q (q (q (q (w 0x16e65fc883084ab 0x2af2049c0931061 0x35c4e845bb81ae 0x173e64688308b7b) (w 0x20c203bc0771061 0x35c45140218042 0x174e06b8b568ba3 0x20c2006c00d1061)) (q (w 0x744418409b8136 0x6e06b801a83a3 0x2722edc8791061 0x4fc418409d81ae) (w 0x177606b8bac827f 0x97a13bc0d704ed 0x4dc418425f81ae 0x177e06b8ee8826f))) (q (q (w 0x20c2053c0d7014d 0x172c0ed423b8476 0x3a62e580e883b7 0x2a0a2f0c9391061) (w 0x85441845e38b96 0xa60148830842b 0x7f210bc2171061 0x172c10841fd81ae)) (q (w 0xa4606b82908423 0x26d20d4c1a91061 0x35c11b45e581ae 0xc2e1858830846f) (w 0xbaa134c0d704d1 0x35c10942eb81ae 0x84e2e5835a81af 0x20c204cc0991061)))) (q (q (q (w 0x1cbc40641cd839a 0x172e11f8d5686b7 0x1dea2f3c1b70af5 0x91c67b45e98792) (w 0x19142c786108bd7 0x137471b45ff8c8e 0x20ac416860387a6 0x181e225884c8c0b)) (q (w 0x1f72304c307073d 0x14646bd460b9cb6 0x184e1d98e568c23 0x127c1d546158942) (w 0xeac18086148c2f 0x18566ab8e8b0866 0x206c40e8f390fd9 0x188613685d08c3f))) (q (q (w 0x2ae2311c4450755 0x1c441e74625865a 0x59c0a746359822 0xd3c19e8667023e) (w 0x36c06f8df30756 0xf8c38e867b0c6a 0x18de1bc853a82cf 0x17061b384c30b81)) (q (w 0x1b7231cc76f1065 0x18e4413463b8792 0x343432185ed0b82 0x17064ad849f0b22) (w 0xf4a31cc44b0755 0x18e4419463d8e76 0xc2231cc49f104e 0x89c40a864193b2))))) (q (q (q (q (w 0x3343c185c904c2 0x28041b384c304d6 0x170431c800d048e 0x191c25d859112b6) (w 0x3062c880c10b22 0x127c03484450689 0x2f121b3c3c90e4a 0x43479343bd877a)) (q (w 0x16441b386468987 0x304240c48106cf 0xef629983bc8183 0x16441de8b251b49) (w 0x14ce3118068877b 0x209a042c08509fd 0xf24392858d006e 0x16442408647093e))) (q (q (w 0xd9e1b388330182 0x3aaa240c60b1099 0x127c23845c1845a 0x1fac2e987f28c17) (w 0x18e629785648c47 0x9ac1be80b90989 0x3341f7437d883e 0xd745af891a883f)) (q (w 0x154a25bc583096e 0xf445f4435786ae 0xea631683a88aa7 0x87c71d81cb0515) (w 0x6340b5864f0446 0x338407987c8843f 0x151424f8cf1094e 0x4b419940f387c2)))) (q (q (q (w 0x33b41b083c508d2 0x2a8c14e816a878b 0xf8a234c24b048a 0x27f4412454592ea) (w 0x17a44fa462d804a 0x35c448f858c8bd3 0x19362b986028c97 0x11c2329c0f103b5)) (q (w 0x8d404246578c26 0x20345538800810b 0x18b401288008cb7 0x18b64af8422804b) (w 0x19764fc872d1c71 0x1972240c4811021 0x16740a243b7876e 0x19765a4816a828b))) (q (q (w 0x198618482270039 0x542331c24b0445 0x221c35083091072 0x96012830c82a3) (w 0x1a3a088c0cf0221 0x15409283750dde 0x4963018587071a 0x198e2d381830cc5)) (q (w 0x1712332c03709b1 0x130432446799a8e 0x3426844c18826 0x53443b8d708cff) (w 0x1a0e1218d228d03 0xf6e27a83db0bb1 0x1a1e0a788770611 0xf7e1ef8411092d)))))) (q (q (q (q (q (w 0x64a208c8f50f39 0x1f6c211419382ca 0x1a2e3658e048d13 0xe5a091c1210245) (w 0x9ec54c43979232 0x20742f781068d1b 0x41e4118819104a 0x17bc32a863b0139)) (q (w 0x574189805a813b 0x211c04e823d119a 0x16e2f781070caa 0x35cc22a85231175) (w 0xcc451f83150626 0x16c25584af1e3a 0xc2202dc1070bde 0x229c3ad409d847a))) (q (q (w 0x221c04e81630cae 0xc5418981b10bea 0x294442f85e90caa 0x16e41a810700b6) (w 0xa62083cacf082d 0x6640c881070c52 0x2d641a181370786 0x41e13d800d0006)) (q (w 0x1a2a09bcaa7105d 0x6cc0d88d57040a 0x54588419181c2 0x1514224804d0236) (w 0xf4431a81b307de 0x13d41a88364862b 0x6ac69c43318a3e 0xd461228b8a8357)))) (q (q (q (w 0x9143e88c1f0b89 0x36340c943c38c9e 0x193c4c38192882f 0x336c6be88028327) (w 0x1fbc41a8a91021a 0x6c43508887102a 0x360068827007a 0x3426c84830ac5)) (q (w 0xf433f819309ce 0x1e94012400d9c32 0x240e580b50ad2 0xcc2548f0104fa) (w 0x123424883a30666 0xa640eb8379090a 0x193c270827b00ee 0x2d6225810480ef))) (q (q (w 0x16320c9c1ad1065 0x19ec48e8eed168e 0x7c40a80ed0252 0x38406f80db0fde) (w 0x1f3c40184cf104e 0x1e7451483b507de 0x3b409442999066 0x3843f7801f102a)) (q (w 0xa6419383bf123a 0x200c51488330896 0x1fba094c4cf104e 0x6c43508a91058a) (w 0x4a426788271452 0xa9214cc15b0253 0xd0c0cc43278c3a 0xa62013c107004e))))) (q (q (q (q (w 0x2dc07f410782b2 0x26c475784e8816f 0x10f20ccc3d31276 0xee2018c91d0062) (w 0x39c21e40818102 0x21ac60d81b08747 0xea21dac7f90fca 0x133c2f043a9853a)) (q (w 0x5c600f81708773 0xb32241c4cf13a9 0x167c15a42cd8b3e 0x12a626785ea856b) (w 0x23f21efc4cf07bd 0xb8412844e18b42 0xe8425186b684a3 0x3a7419144f59586))) (q (q (w 0x221c35d814f0647 0x147e4f681b10cf6 0x1fac3ff831f0f2d 0x17863fc87f70fda) (w 0x1fac3ff830f0a01 0xc3e3f28b6d0f92 0xdf22f4c247092d 0x18f46bd45eb83a2)) (q (w 0x18a65f883628c3b 0x20b231accb90365 0x334507463b8c3a 0x2a41808c8a8c7b) (w 0x18f631e85d1091e 0x202347c6b70f65 0xcf419586670e0a 0x180a040c4a10946)))) (q (q (q (w 0x11e4603432b84d2 0x4b45c68aa288f3 0xa2a251c29d025b 0x2e342ab850b0422) (w 0x19fc3278469085e 0xbc2108c529099e 0x1fbc13682a31396 0x1b1445b814f00fe)) (q (w 0x1b7418442f18d2e 0x242c6b842f185e2 0x5543e7442f93c2 0x70e0e1881488d3) (w 0x5aa285c1c714b6 0x155e12580fd81fa 0x133c081849f1b4a 0x2cbc2ff88fa8d23))) (q (q (w 0x18163b581b70c0a 0x369432385710d22 0xa2c327849f0206 0x1812348c4cf0cfe) (w 0x133c33f828b0c9e 0x155c32385711b4a 0xdcc33945579b4a 0x11fc00883d70de6)) (q (w 0x3bc1f7853f0806 0x3be1f1871d022a 0x171c11381550a91 0x137409580c50a2e) (w 0x1f3c5928b2f1056 0x1ce43a683ad01de 0x11c45a1845508a2 0x20cc1d583cf07a6)))))))) (q (q (q (q (q (q (w 0x3d34267867f0c9e 0x155c29980ef8836 0x20b4267867f0516 0x84476945338d22) (w 0x312108c64f03c6 0x15c428b815d0bea 0xf3c39c85c50b8e 0xd543a6812b0bba)) (q (w 0x1c2c1d583d3075a 0x193c108882b09ba 0x1a4441684cf0cfe 0x14cc41a8023102a) (w 0x197a095c41b1e9a 0x1c2c0d083ad0ae2 0x20540958833008e 0x1a4429988350046))) (q (q (w 0x3d34267867f0c9e 0x43429f40238836 0x150c0a083cd1896 0x5aa095c3c90ef6) (w 0x4ac02389e519be 0x1c2c38083ad06aa 0x7542d588350206 0x2b9432e412b89c2)) (q (w 0x7544e28583074a 0x19fc011812b09c2 0x8e20d8f4d099e 0x88440a822705e1) (w 0x15ec3db81b702aa 0x193c15e87ef0b02 0x1743e78a350cfe 0x14b406685d300fe)))) (q (q (q (w 0x200c20d8f4d099e 0xf5c530412b8046 0x40c52f853f00a2 0x8461f1871d106a) (w 0xe94331812b02d5 0x1fc00882110356 0x13842e9852d0806 0x106c7a6867f0a86)) (q (w 0x133c0118a351006 0xbc659285fe8257 0x127c077845f00d1 0xa2c0b582f101fa) (w 0x4ac41684cf0cfe 0x106c7a6805d0f9e 0x1fba077c0231006 0x92c51882210bce))) (q (q (w 0xf5c37542f18c9e 0x14fc1aa8373079a 0x40c385870114be 0xf8c38e8403106a) (w 0x3bc1228e5486e7 0x1fc00882f106e6 0x1742e9852d0f9e 0x106c7a6867f0c9e)) (q (w 0x133c0118a351006 0x10e2011c12b105a 0x7d448487b7058a 0x1fc5f782210d6e) (w 0x23ac1808403106a 0x200c51a86151afa 0x355c745822713ce 0x3d34267867f0c9e))))) (q (q (q (q (w 0xf2436e882f0836 0x205401183e30cf6 0x200a077c169003e 0x23c0328ce90ba6) (w 0x193c1118d6100fe 0x172c3ce841b1e9a 0x8c6ab8227105e 0x16ca032c01f102a)) (q (w 0xadc15c88331686 0x3bc032817f02d6 0x8c417801f102a 0x754688805a80cb) (w 0x5ac14e8cdf058e 0x16e0d3882f0a16 0x386416881c70385 0x200c06987b700b6))) (q (q (w 0x1fbc3278c99054e 0x144613405b82da 0x4543cc847f01df 0x4ae3e78ebd094e) (w 0x1b74267805b0cfd 0x8c0d886cb0792 0xa54657405b80ca 0x3104356816302fa)) (q (w 0x8f411c882d029e 0x355c74585bb162a 0x19fc32782610546 0x6c436586dd099e) (w 0x55440a83cf0eca 0x1fbc06e80d90256 0xf8c33d871d00ca 0x8c41783c90e4a)))) (q (q (q (w 0x5f620d8f4d03fe 0x88c17c808f1265 0x172c6ab879d044e 0x4ac0aa881502fa) (w 0x3d3432780dd01b2 0x1c9441781ff0836 0xf8c38e867b0792 0x16c03287ef0046)) (q (w 0x5540a88814811f 0x23c1f781150f9e 0x6c420d8f4d0c9e 0x1624158408f80b6) (w 0x355c40a815705f2 0x4341118225044e 0x1ddc1f7807f0f9e 0x23c3db80d3120a))) (q (q (w 0x3d34267867f0c9e 0x8c1f1867b0836 0x8e02d80650fde 0x23ac2bd807f1391) (w 0x16c0118803146a 0xf8c33d80650fde 0x3d34267867f0c9e 0x9dc0b140238836)) (q (w 0x1c1c74584190606 0x21c06787ef0ce2 0x14b42c086dd0112 0x20ba02dc3c90ba6) (w 0x196113823306c2 0x19433a83ad09e9 0x200a047c22d0452 0x1f9420d8f4d00b6)))))) (q (q (q (q (q (w 0x16e011803d0f6e 0x8c3f283090e0d 0xbec1a1893282fb 0xb0c60f87cf087e) (w 0x4b4283840d0826 0x351c15784a31a76 0x1943ce882f075a 0x3d3411382310466)) (q (w 0x23620bfc7070836 0x5f436e86970d6a 0x8c01e87e502fe 0xf1c033417d80b6) (w 0xa2c2948305151e 0xaac1a185150a26 0xbec17b810d1266 0x3d34267867f0c9e))) (q (q (w 0xb0c0b5846f15d6 0x22033c41b0572 0x5b428a87af0686 0x6dc0e782090516) (w 0x19fc327846f00ce 0x1c5c35a87e5099e 0x5fe15c82c302d6 0x11fc0a683890591)) (q (w 0x129c08a83450742 0x247436e87170d2e 0x307c03341c38dca 0x20bc1468d3b0586) (w 0x5fc1138233011e 0x1c5c48e81c30f9e 0x106c7a686dd0dca 0x1c1c02d803d0f6e)))) (q (q (q (w 0x1f940be80870112 0xb5c49940678046 0xa2c2b784131592 0xef46a38d3b025a) (w 0x89c032882f15ea 0xae41848cc302d6 0x133c33f864f0586 0x5f465c870700b6)) (q (w 0x19603380230fca 0x19400f80230991 0xfbc20182c880cb 0x45404480870756) (w 0x19ec3e78ebd094e 0x3464417406787c6 0x19141a683b30c1a 0x20d424f808f867a))) (q (q (w 0x199c34784f50756 0x100c06781110592 0x23c081411187de 0x50441a408f893e) (w 0x11ec03485cd09ba 0xebc1c4882f033e 0x114c22b86b70676 0x13d404783ab088a)) (q (w 0x199c33987450df2 0x21c088811b1882 0x1dec392861b0112 0x1ce41f1871d0792) (w 0x2b24744408f879e 0x13d41d685c50b8e 0x47c339882f1762 0x33c1138233021a))))) (q (w 0x6cc2a0814f01a2 0x1c9433d8067011e 0x20ac1e483e30362 0x133c33f864f00ca) (w 0xf43db841b1e9a 0x8c3f2870700b6 0xcb 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(6,75264118777692854754156658),(7,139102583791803),(13,111230473644551594700505136),(14,139104396075184),(15,1581239),(16,139102986346610),(17,14967038127),(18,138551351525532),(19,1058472920454586482),(20,623996741539576004203577925746),(22,284758549830683712087677796358),(23,12885827631),(24,129665485476427084701081691),(25,124258908258418),(26,138555109884056),(27,121510666362994),(28,16107700271),(29,1035949972367917177),(30,14966702233),(31,70730388533078430749868174),(32,2957639),(33,1581110),(34,8781708649256550039720),(35,138555109056627),(36,50583642497083),(37,1135026965348057115),(43,76473708774696121416556696),(44,1004398935513636999),(45,14967038138),(46,6107389981),(47,1139547061005746291),(48,97863179329587),(50,136904164696247),(52,139104932995288),(53,10200997911),(54,1135026965750415424),(55,34759827421229969580310534),(56,122058341539954),(58,1035927976699158551),(59,338960288211419697410117799248208686547058),(60,1121528812326477993),(61,1053945129088696492),(64,277326679682903474274297831430),(66,508963386433069073),(73,1139547605325471858),(74,747788327763868571996120236046),(75,1080995317913796655),(76,1139542662825025650),(77,986362543550120025),(78,175929444278313),(79,11585073224685896048666),(81,9150666050929243381894),(82,981902378725490711),(83,563012082002829371),(90,193522167373904),(91,1035946122198278258),(93,8634076146022420242579),(94,126451555590243),(96,1139543211574140983),(97,9335052420824926757018),(98,886396504000112936418603008072),(100,9335020892325443477618),(101,13577366650333239771216),(107,4612194984013112729647),(113,119859250954267),(114,614088988509009120326826672262),(116,6863013050369298194547),(118,105563585749051),(119,2767218786535970299910),(121,539798078894355347712814800922),(122,1117019166324744326),(123,1657386792527913033),(124,132506923524311),(125,136355548504111),(126,139102986272936),(127,1035946121862733938),(128,981886985562406939),(129,16913219677),(130,193522167382096),(131,8228234251308209766553),(132,157242377297946),(133,157244525559834),(135,224852074258438),(139,1035934027704221720),(145,409860555399315478),(146,19109822912281026497771649029147680786),(147,9298280541962477576307),(148,8228234247457905778832),(149,7140264921436525467933434777321478),(152,1053964373293752467),(154,102265051635847),(155,16106659887),(156,9866182799),(159,15973671026),(161,9003029023752843591794),(162,1085496717980836020),(165,1099002566376079474),(168,15975952320762193911830),(174,68727262249052),(175,8634112156672665083962),(176,8634112154473641828406),(177,222104838832168),(179,4464630029828544454727),(184,1139547611097399479),(185,13208413748962376736809),(192,5838921754),(194,93700237342093039540494358),(195,69521462695449952620183705),(196,91277847448039477437923375),(200,47833118335023),(201,16643711056),(202,15053083657681976754216),(203,8892375601248845799566),(204,264938815628590130272194052114),(207,891425031574052344718489616454),(208,563016481593196636),(210,14905446625006609326090),(212,986406525491798130),(213,1139543212648317146),(214,8120885328),(215,12765664862997775466555),(216,432),(217,180238),(218,128103306305670),(228,9298194926832661831741),(230,75264524642104469267742834),(232,1017931725836279922),(235,1058470171944280203),(237,6863013050369096867955),(240,1139544862251368625),(241,132503701938349),(246,8892172917275381571719),(247,34456525915544701768908806),(249,66528037494849),(251,66528037625943),(253,37783175028475312430604314),(254,12655029451044869046337),(261,8523400165387843002538),(264,5111706996737877806168127817506822),(265,9335169525961721217139),(266,9187564043225575850098),(267,1121522765482598514),(268,70730646814484620961644594),(269,11585118278275161350194),(271,4685788804385340815992760294506611),(283,4612230998516883136529),(285,75264155635162102235725938),(288,12953198620),(291,120410953375858),(294,100617462112370),(296,14630215702),(297,1040455772025577647),(298,842273197487636595),(299,139104664068210),(300,134154512908402),(301,9298240006267967332527),(302,1585335796432035869),(303,4362461201),(308,2515303550009019421672902249234470),(309,1017933926738837618),(314,34456378341592113434738703),(315,4362461225),(317,129208120270962),(318,842271545871089778),(319,8191336271652905345139),(320,102816619585650),(321,100617327632498),(322,102816350888050),(324,819754100241612915),(325,15705333875),(328,33539064520729),(329,1139477232420061249),(332,1004423125910388880),(346,9187564043226314358957),(349,68725584355387),(350,1040432131384664214),(351,792729752825872427),(356,3283862732437419278342),(358,76171514199766513923522731),(362,74055451198996002899206298),(364,999899734335611001),(365,124808731189362),(366,136351657074840),(367,1499200),(373,4612167936026800963631),(374,134705409843314),(378,1135012669683376192),(388,21475369008),(389,8671010163816297185394),(390,1572924),(391,623992508823287660575994593306),(394,517970038348242966),(395,109414686451030577359183970),(396,37478951172067865624117276),(399,37783101309046965024546833),(400,175929444278332),(401,792372901440366748789819793422),(402,981901281160478835),(403,30239925420054),(405,307043890308155370335036063782),(408,113652235457531251960594505),(414,213311497658440),(418,23623073880),(419,69823804974938738677637293),(420,15385147570105457541179),(421,1585405623944298648),(424,75264524673627467636138157),(427,13208332681419567013961),(429,8855301948774091194429),(430,139104933027954),(431,139104664330354),(432,1121528813870252208),(433,206716307144792),(434,1693419988130267224),(435,139104395567159),(436,206716307144808),(437,118211795902578),(438,120410819158130),(440,136355549544495),(443,16644243548),(445,8634076146574324023435),(446,8338914727845095194738),(447,120410684416114),(448,134704335839346),(449,1657386792527724592),(450,1657386792527921232),(453,1630361895557636173),(457,391848905400516646),(459,1589839395724034140),(460,1657386792527921200),(463,1711436585663037500),(464,23623073872),(465,8191327264458147045523),(466,15436898419),(467,986391134678147211),(468,16443449459),(469,753752),(472,3691397142),(474,8855473083362115977238),(475,4612194984015260155921),(476,986407080079573106),(477,16912711768),(478,9335174030107010637969),(479,48383880544278),(480,1139534964968824946),(481,596754504224653086892846547086),(482,75264524642105019426275472),(484,413),(485,8121122904),(487,420),(489,424),(490,544757696995541912651406917772),(493,61484056442545548688442607980019204146),(494,846853145309220564801958363154),(495,1035948325248606362),(496,416),(497,428),(498,32438948806682),(500,124259646742642),(501,1139540462795399282),(502,121510397894811),(503,213014),(504,69823657419017042332819571),(505,7707625170669437038695704552898632),(506,986407080079966322),(507,579423041886100378984556101747),(510,9335174018015335997554),(513,6107537434),(515,67103500542410331765948531),(516,569519521498012310903213572211),(517,1085498914386649202),(519,76473745654661923538010226),(520,12952207376),(522,139104395944141),(523,41875550234860217975635227544619688106),(524,175926223003701),(527,1237018),(532,1017933926738862194),(533,7708172341677995272725498113253427),(534,74961592138866218084008086),(535,4243043903918284660762),(536,6863013045421294633075),(537,720976),(538,1121520564580032626),(541,517972787932479526),(550,111834272426527470155358258),(551,63779392733266),(556,1139547610090455154),(557,1099009712664731762),(558,986407080079450226),(562,136903761952921),(564,12953264156),(565,1085496717980590253),(566,1099002568590942322),(568,753744),(570,6107619353),(571,626472622171607639805522198643),(572,111832242766699426004688923),(574,50582903799830),(576,104581233963612967367802962),(577,986406529451647123),(579,76473708756678420748140659),(581,13872496542763753201751),(583,481918149437308975),(585,17531121683048928624328710),(586,67103500542408130997485714),(596,8634062633022300176498),(598,76473708756678420748181619),(600,8338874179505261527154),(601,986406527370879090),(603,9335174030111171895410),(608,1139540462661181597),(609,990912328101421083),(610,986406526230118514),(611,8486340029207381065789),(613,414379548592275504),(618,4362567728),(619,1121520564311597170),(620,139104932823154),(626,113652751979878864227467316),(628,26391433527334),(629,129357461045743320324849679),(636,1035948325248360595),(638,50033684881430),(639,463901001410535438),(640,32989308600346),(642,842273197957398643),(644,940906974040123966614305194044),(647,517946946456313882),(648,569516196250901509626647462003),(653,1139543209829310579),(655,7083842490719061532686),(659,12483526678),(661,1017933924591100018),(662,6107389974),(666,8744756610466489933939),(667,7785363769252576936051),(668,463901001343385614),(669,990912328974811250),(670,69823546729544850863652978),(671,50583642456090),(672,29058670640),(674,47834259308566),(681,846849518568709254457613541448),(686,579423041849184339849221587059),(687,15906463915),(688,102816552403059),(689,1139547610090717298),(690,1139547610493419634),(691,1103481976277581939),(694,1288149352678916118),(700,175926223003677),(701,517946396431958042),(702,33853944816841031007174696),(703,61147003124512628533347499552801423432),(704,50031738937369),(706,4464634540572782411798),(707,58830449360938),(710,193522167414871),(713,8191340741713736687638),(714,48384350666774),(716,139104932815061),(717,102816619380850),(722,981904029939548275),(724,9187464955233519591538),(729,66528037503041),(730,63779392602162),(731,76472712537912401219207283),(732,1121520566325100658),(734,12214525978),(735,136901480054956),(736,487304290122605574295806762269036482232358),(741,7583834129),(743,9335174016363585175666),(744,481917599077490714),(745,6107389966),(749,4612199478817049763854),(750,1450049),(751,481918149437284378),(752,5111761502068322764316366005207094),(753,950359589014364275),(754,2398346977998698528794),(756,8191345281056015335538),(757,8338914727844826472562),(764,15503966254),(768,921139219441970303187357696050),(769,517973337956999210),(771,1117012560395837527),(772,14020088509751603241019),(773,1810512),(776,108203325485551235583762470),(777,4169342507561641214001),(779,1810520),(782,517972787999858726),(783,7261682063566002567025611843829807),(784,4243233054552609906714),(785,981886985562406926),(786,136354006147224),(787,508963937866752047),(788,931024605758256128664122351638),(790,3247018815225808298006),(794,9664061462),(795,8670960626972464095346),(796,9335174024612338540658),(797,1053905541703458854),(798,30408260876442836635694517285195800586),(800,292764215704682518),(805,544986138285711420),(806,4612203994514123972650),(809,7932937721842857205875),(810,563013732679901276),(811,4169378538007927619633),(812,1134993428028817424),(813,1080969476167909423),(816,1441290985154633793),(818,1139547609553887346),(819,213856219643910),(820,13651153631026661179442),(821,218254266155014),(822,213308745809960),(823,34456636623030742931537938),(824,222652312666118),(825,224851335921670),(826,224853617901608),(827,3449143),(828,8892402629995918655633),(829,3514655),(830,3547451),(832,35738154647574),(833,6457139642003507781767),(835,35737349341198),(836,56826383301802037027020098710056026118),(837,238050106335270),(838,9187550534626790678642),(843,3383583),(848,3547423),(850,8389140509),(852,3187015),(855,3186987),(861,3547439),(862,3186995),(863,17531416866987303042629638),(864,8389328925),(866,3383607),(869,3547447),(873,563016481593065532),(884,3219787),(885,3099395317538511470598),(886,218258695880776),(889,224306009833544),(890,3318099),(894,1441220604597854256),(896,8389353560),(899,122607827943471),(901,8389353552),(904,3449175),(905,3514711),(907,3383643),(910,3514715),(911,37480131907821365445066780),(924,3449191),(925,3481959),(933,3416427),(934,3481963),(937,193522435817501),(942,563012083009781840),(944,8781442908838840983698),(945,3416435),(946,3449203),(952,1441214007528095791),(955,1288079524898250777),(956,4612203968122623287318),(962,1040428282691068039),(967,515041091276092816812334497928),(969,981870490338172944),(970,226506979254320),(972,193521630543889),(980,1558331241366511698),(985,193522435842136),(1001,1139547611097555148),(1005,28110587807869520008265734),(1009,106113408557071),(1011,14020660535082456154172),(1012,68727597654103),(1016,8486186851289478258711),(1021,235851083079706),(1026,1117010367815032890),(1040,66528037625944),(1053,1085468127255675049),(1057,9150670557278186627245),(1066,8389140539),(1069,3394610782212651966506),(1073,10537279512),(1082,1360149213027319825),(1088,157236270161942),(1089,10552654622728702066710),(1091,3547457),(1095,3449209),(1100,119311441690777),(1102,13872496542763753201752),(1103,1035947773545725979),(1112,1396179110363324438),(1115,3383611),(1127,29058351118),(1129,11142297321521979711530),(1130,12550619179),(1139,193521630511121),(1143,226507516026928),(1146,12953198616),(1152,216198623455821838),(1158,562985691509047338),(1160,1044962122311065775),(1162,16175161566),(1163,106114416181401),(1166,3514721),(1171,120407060603014),(1172,842272098110210202),(1173,67103352950441142543343768),(1175,1139531665762582696),(1176,707150362641645626),(1178,12953419929),(1181,3481903),(1190,102815948431406),(1193,856721610538433558381347954747),(1196,1040432131183337622),(1197,139103053766856),(1198,1117010367546597430),(1200,3416445),(1204,842269349062525062),(1205,9298023770806375309376),(1209,12550619187),(1212,13356577748428912345130),(1213,15503966383),(1222,1035930179346415643),(1226,3481969),(1228,12765664863547799822362),(1231,1071953479478657070),(1232,8486484158686758821927),(1233,12550840474),(1234,1855551774074085405),(1235,16040878255),(1236,1918659564040838266886),(1237,32340684347767820887670790),(1239,206716307144729),(1240,11142315338119445266446),(1243,13208332681418425950255),(1244,1004420377198420115),(1245,9335052420824927109274),(1247,8892402629995381784720),(1250,1139543212648317098),(1251,111834973357709642949214290),(1255,16980344949),(1257,9335052420824927125704),(1262,981884784526180375),(1263,563013732679901244),(1264,11585073225236054728730),(1265,1121528814340014249),(1268,1085497268072161446),(1271,16106790929),(1272,15827824379233628250182),(1273,138546586230899),(1274,14020088508102268911676),(1277,12765664862997775466522),(1279,999917328870465671),(1281,132503030800430),(1282,999917328870744214),(1283,999919527894032538),(1284,307042983687456023622700843014),(1285,134704738697353),(1290,8634112159971199967296),(1291,8523413698178635456691),(1292,8892389088408227872910),(1294,17833685210871661313736710),(1298,75264635318068610969821394),(1299,75264635367608206870896850),(1300,12483526683),(1301,16711606296),(1306,14631256091),(1310,4611978784842115661838),(1314,68725584314442),(1315,8195009592078595304595239553302568),(1316,8634076146574324023500),(1318,30239925387278),(1326,157234122432534),(1338,11437229050620616556559),(1342,1414166021082071069),(1352,157236001693722),(1354,13208413754460270772294),(1358,15772475614),(1359,170430141227058),(1361,1121530463808970968),(1363,7583834159),(1365,34456525915544702910005271),(1367,1080983769819512859),(1368,8670969634721743126733),(1373,8191340772507713495179),(1377,193519952724033),(1378,132504104632497),(1383,16175128798),(1386,224855966539786),(1387,1842129483596013582),(1388,1842040971433844776),(1392,195164521971718),(1393,13873054991866326212673),(1396,139102986543307),(1397,118209782145162),(1401,157244794028054),(1404,136902151143596),(1405,16711688364),(1410,19194306586),(1411,1080966175620202523),(1413,1666466560019808338),(1415,1666430276203339874),(1417,1139547609688015048),(1418,130845172359183),(1420,68723839295536),(1421,1486237360491945994),(1422,224306345467980),(1425,3173164278885084381190),(1426,139103053611165),(1427,12081045675),(1430,139104932995265),(1433,8389263389),(1434,3408064),(1439,71939720181063231424790694),(1441,16644243545),(1442,1085496717980950733),(1448,120409074057373),(1453,160950038792278780000107315206),(1457,9335052420824390131869),(1464,9298244509318174605513),(1465,999917878961135639),(1472,1058470170803527855),(1473,121510733349021),(1475,1139544862318362829),(1478,136903762043084),(1479,8523395679932774801543),(1480,824256600088977543),(1483,8120705072),(1484,574474002033427431583712354478),(1485,139103993299117),(1486,139104932823221),(1491,17531343052985563827470346),(1495,2454461274771610029127131088437254),(1507,157233853972505),(1508,1067475172176052429),(1519,819738705199775883),(1521,9335174029561080512725),(1525,9335169523761758757043),(1529,157236001693710),(1545,12618090910408166268998),(1553,111611974123661),(1555,1697181528371671154694),(1556,8191327264457341853834),(1557,102816082509963),(1563,109412029908191688335450154),(1564,16175055023),(1565,8120926233),(1566,224854087524358),(1567,1747432393037717551),(1568,222657211752454),(1570,1819489987075645487),(1571,120409073991837),(1573,129205167055002),(1575,981904030141407378),(1576,3911052058430999224326),(1580,3506241),(1584,12550750355),(1588,9150670557827942441133),(1591,114912589840528),(1595,8486502191235264069766),(1599,6125438744705404038538038238920710),(1602,71939609680754869359984774),(1605,31131758528153741401669642),(1612,1396179110363324454),(1620,213858971246598),(1623,13651113095330943262770),(1626,1071985919098724522),(1627,1139544861110395091),(1628,9664061455),(1630,9298212957725321977899),(1632,1540279456911474743),(1633,175929444278319),(1640,995415378779332754),(1643,9335169526511208620205),(1644,1139539913509036205),(1646,15772401839),(1648,138553096110173),(1652,842273747645841542),(1659,8634076146023963771018),(1660,968374537145409671),(1661,8670987648018593210506),(1672,1139544862251368620),(1677,67103352950441142543122578),(1680,96217066512527),(1683,8120926288),(1686,1067475718978773158),(1689,16175054894),(1692,139104396075228),(1696,139104932954293),(1699,132505379938449),(1700,8191345281055680061597),(1702,13355929156955920621615),(1706,1139544861982654621),(1707,532528),(1709,14362542169),(1710,134704335896755),(1712,1071953480082833547),(1713,792729752825061391),(1717,819740898048262171),(1719,1441220608355999797),(1720,21475369020),(1725,13208386729564038815782),(1726,175930249584699),(1733,76473450479738993033724076),(1736,175938772410427),(1746,139104395952301),(1749,842273747646120104),(1759,8670969634171383144587),(1769,71939166783244619765596315),(1771,8389361752),(1772,16711606444),(1774,102816082665619),(1777,126456051392551),(1782,75264524642109965081100456),(1784,16175194158),(1787,11437499296285878313007),(1788,1630433370859986986),(1789,9150620988537844391975),(1790,157244525559822),(1798,222654258888719),(1802,1837530776347484185),(1803,136901278662809),(1804,16711516313),(1807,8744797145060078903469),(1808,157233317101585),(1809,222659493994568),(1812,224308761436232),(1814,1058466322579603590),(1822,213858702778378),(1834,9335137999660925690013),(1841,1693419988130340967),(1843,563012080190840879),(1844,891425031574052344718489354278),(1848,1396146124410445865),(1850,767614100285683728870908674075),(1854,950361788171845811),(1859,1918673077040220094479),(1861,532540),(1866,132503232192657),(1871,1139547611030438069),(1873,13429788193594314154028),(1876,1010267275345448851108805279782),(1883,157242377297934),(1884,842267148361449518),(1885,16643727447),(1889,12214525975),(1893,16912711773),(1894,138555109376087),(1896,16107307089),(1904,12282331289),(1919,4612104892779514535976),(1923,139101979648157),(1932,139104060399773),(1941,1139540463063883979),(1942,1558304301049856011),(1948,108203104088588605979025455),(1953,1139544862251368629),(1954,1135043455740772441),(1958,14966014038),(1959,981890832175677456),(1965,138554573144173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570664 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd45a182931875 0x133c38380651066 0x8c01e87b70fca 0x4344b983b0806b) (w 0xd43f780d307de 0x8c01e87b700b6 0xd6333833c8047 0x226202dcb830c6d)) (q (w 0x8c1dc82471792 0x88c593822480cb 0x8c502833280cf 0x2fe05f8324811f) (w 0x3fa068c21d0fc9 0x8c32840e781ce 0xfbc5b9853e81ff 0x1c943a941118046))) (q (q (w 0x5421d412d8d2e 0x235440140138026 0x11242124141821a 0x19ac37680df0672) (w 0xdd424e86ff1e9a 0x180c2c3838d06de 0x1c4c414810d0282 0x17541fd83c707c6)) (q (w 0x1d8c26e85d90162 0x1542c3414187c2 0x2b5c413417d80a6 0x2c00989690906) (w 0xdd437f87030cd6 0x161c092838d06de 0x2bc17f81b70c06 0x19ec0be814104c2)))) (q (q (q (w 0x1f9408684dd07c6 0xaa2009c8031052 0x8c413412584da 0x5fe6208c448283) (w 0x1f920e1c0231ab5 0x8c26841ed83da 0x1594297895a8413 0x193c346421d89b2)) (q (w 0x18613080608443 0x108a112c2930755 0x223c33b87110c52 0x31640b389f08463) (w 0x1341c7868882cf 0xeac389834f002a 0xf8c2ca83ef0366 0x50406a828d8866))) (q (q (w 0x285c19941c38386 0xaae1b685b8853b 0xabe0a8816d054d 0x1da00ac015184d) (w 0x12342dc8033053a 0x88413d804506f2 0x1aa419e40778c9e 0x1c4c609834f0aa6)) (q (w 0x8861f183ab0866 0xa761d6822706c1 0x199a0e1c1c30f6d 0x193c0a842b19e5a) (w 0x3aec0a04151831a 0xaf42ee821e858f 0xb7c0a880cd0582 0x6c40e1803d0046))))) (q (q (q (q (w 0x87e761828c82a3 0xaf60a082c702a2 0x1b2c3f788b11005 0x54c3e442c78362) (w 0xbc64d1892885af 0xb4c1f7810d058e 0x8c4138ec30386 0x70c15e8151007a)) (q (w 0x27ec628814e82a3 0xf8c38e867b0806 0xefc261862c857b 0x1b843308834858f) (w 0x312a118c2310ef2 0xe944018b810922 0xadc1608a1885ff 0x70c07480910386))) (q (q (w 0x112c14640e983ae 0x16f475b81491066 0x3a40ebc3e30cf6 0x13440a082ff05c2) (w 0xf40a883a50046 0x64c41340e98386 0x8c07482ff9da2 0x7546e98c4a81d3)) (q (w 0x70a182c24f0c9e 0x38409243259dc2 0x112c0708230824b 0x50440a88330fde) (w 0x210c18283251006 0x54401184d101d2 0x11a074c1c3007a 0x122c24f85ed0c8a)))) (q (q (q (w 0x20bc41588330b1a 0x209c1e487250eda 0x3a6011815101d2 0x3a42358e190385) (w 0x5441d281c3007a 0xc1616281c28463 0xd860e18e1901d1 0xd840e58cd9082d)) (q (w 0xf4074864f060a 0x54411883a50386 0x8c616081c281d3 0x200c40a80470c11) (w 0x335c63488350ae2 0xc940a883c90ef6 0x70c16281c3007a 0x100c56a8b1c86c3))) (q (q (w 0x3cb218ac221062a 0xc561f183150e3a 0x70c01e81e30649 0x386441941e386c2) (w 0x8c41381c30896 0xd860eb8826864b 0xa340118ec3104d 0x8c0f18827064a)) (q (w 0xdb676181b2864b 0x18ec0b6822300fe 0x170c28b88271056 0x594122818703ea) (w 0x193c0e1803d064a 0x78c011815101d2 0x53408682f0830f 0x20ba0f1c3e30cf6)))))) (q (q (q (q (q (w 0x20ca111c82b03ee 0x61c0a08223058a 0xac20a0c1c302a2 0x12419e80db01be) (w 0x181c441885f07a2 0x209c224844b100a 0x1343ca806e8447 0x4940bd85d9162a)) (q (w 0x13741368bf31522 0x20bc41687ef1006 0x193c415821f0892 0x1d8c1f1867b0792) (w 0x61c0d886cb07c2 0x50441380e902a2 0xecc219404d8046 0x1fbc0098a9080df))) (q (q (w 0x824239882b105a 0x19ec0e1803d03fe 0x209c074815107c6 0x13417080230282) (w 0x38416981e28027 0x41c0e1404d8386 0x70a083c01301d3 0x71c2b0412582aa)) (q (w 0x2920a0c013003e 0x7c41383ef01e6 0x55407180230026 0x41a052c1c30026) (w 0x70c00980a502aa 0x245c16781d6814b 0xf40a0801f104e 0x8c00980a50386)))) (q (q (q (w 0x29615b81c28027 0xaba079ce1f0c8d 0x643ed41078d96 0x33041538105069e) (w 0x474362891d084a 0x1b7437281fd095e 0xc1c6be864b0d02 0x41e3278106820b)) (q (w 0x3c1c59284650c71 0x50600981c309b2 0x546327824f0cf1 0x1fbc0c0ca290301) (w 0x61e0118827014a 0x24072828312b1 0x90c6b0820b0f0a 0x4c327818d02d6))) (q (q (w 0x5461f5815081cb 0x70c01e80130b22 0x20ca0e3c16b0412 0x2054186835b03e6) (w 0x71c0ebc023104e 0x8240e18129004a 0x6044134187830e 0x61c16287ef0046)) (q (w 0xc2c59f41818386 0x5940c1824900b2 0xf400980230c9e 0x70c09481810386) (w 0x8c1b040598412 0x70c16580a50253 0x121416a861882cb 0x50c66c85690922))))) (q (q (q (q (w 0x9ec02281cb068e 0xf400980230c9e 0x116104816b0386 0x4340d68a3d1021) (w 0x2e4413082db0936 0xeb463788350122 0x27a472a8d61097a 0x4c12289bf0b8a)) (q (w 0x8c1a382df104e 0x1fc3278e1f0412 0x70c01e818d007e 0xf425f80f2807f) (w 0x1eaa079c2090386 0x2044432885f063e 0x3b440798835035a 0xf416f80e5007e))) (q (q (w 0x5ac01188270386 0xfe02c8165008a 0x2e0c1d083ad16e1 0xfc0944045893e) (w 0x127c1cb8044807f 0xbb404880630936 0x2a8c3b0818f0bda 0xb3409c85711a5a)) (q (w 0x9140cb85c3078a 0x8c32782b50a52 0x82441a81c3007a 0x41a022c1410026) (w 0x6c40e1803d01c2 0x11476885e1102a 0xf403b8023104e 0x4c18281410386)))) (q (q (q (w 0x8240b2816b00b2 0x1640e18153007e 0x1167688192807f 0xfc011823106c1) (w 0xfe0e1803f05a6 0x93412b8cb704b1 0x15aa02cc2090026 0x5ac0e5858b1e56)) (q (w 0x70c01e864f00b2 0x3aec16340598412 0x162031c8151da2 0x9601281c30582) (w 0x2940b588430089 0x8c41381c3007a 0x70c0128153007e 0x72012c1c30582))) (q (q (w 0x5ac0e1803d0496 0xa6425f80211736 0x51a010c2090026 0x12447168c23018e) (w 0x209c0e18ec300c6 0x82414c80250046 0x12c42ad8646808b 0x1140318005091a)) (q (w 0x9401188271d86 0x4c14c84bf1736 0x542010c2090042 0x70c01e80130b06) (w 0x11601081d70412 0x11202cc58d1065 0x860e1802102a6 0x200c419844b0209))))))) (q (q (q (q (q (q (w 0x205441a8023104e 0x8c4138ec30fde 0xc14010c021004a 0x3600681c2804b) (w 0x4c012803f0042 0x20d411b8b188043 0x20cc3ce816b19ae 0x64c76888151006)) (q (w 0x8c41381c3007a 0x70c16082b7007e 0x11669083c2804b 0xeb402285b3105d) (w 0x205441981930896 0x14ac011882702d6 0xb04012820909ce 0xfc01082b7007a))) (q (q (w 0x8609480130386 0x32012c1c3058a 0x8401f80250026 0x244dc859a801b) (w 0x8c14083a71722 0x8240e1803d0026 0x8600681290027 0x209c0e1804d0079)) (q (w 0x8400987ef0046 0x3a4104400d801a 0x3c7664013801a 0x8c41381250026) (w 0x340e182d1001a 0x4e57084e2801b 0x3372010c00d159d 0x3461c4023801a)))) (q (q (q (w 0x245201ec7e5004b 0x3454e403f801a 0x6740e08b5a808b 0x15ec64c80dd0606) (w 0x14b42e9842f172e 0x28d4419882d0fde 0x6c436588151006 0xa3c0558274809b)) (q (w 0x1de55387e480c7 0x20d2048c1370fc9 0x23ba052c103014e 0x8c3f240a7847e) (w 0x3960068650818f 0x1742074c4370a6d 0x274c086836f186e 0x341e381bd1376))) (q (q (w 0x416006897a81e7 0x41e1e486dd0af1 0xfbc24f810d0bd1 0x22092c00d0756) (w 0x414048412986f6 0x4143f240918042 0x50626288268273 0x341f7810d0b25)) (q (w 0x20520a3c44b0287 0x32a461f40918122 0x5960a7832302a3 0xea0c0c0ed0bbd) (w 0x3407a41838ca6 0x3d40ed851081eb 0x61e0068441087a 0x142d289ff0861))))) (q (q (q (q (w 0x3340c3800d01ea 0x61e1f1867b15e6 0x19ec14688810c0d 0xd3c01a418f87c6) (w 0x1c4c2e98c13010e 0x20a421983ab07c6 0x20ec07e40358fca 0x3d400181df006a)) (q (w 0x88c1d5849f1b4a 0x37c1f1871d0cf6 0x6ac413818f01b6 0x2440c38091074a) (w 0x11da01ac8030fde 0x3404883a519ba 0x20b4514818081eb 0x3d44018d3301fb))) (q (q (w 0x271c3014181801a 0x20b441581bd09ba 0x29241e383cf0eca 0x12fc01287e5001a) (w 0x105407a88030302 0x7201ac091006a 0x13441440f58bba 0x273c2eb404d853e)) (q (w 0xf3c3b28a49078e 0x12fc3e74181801a 0x200c13681070302 0xd407a804d082a) (w 0x112c0b38828806b 0x340c1404d904e 0x1f9402687ef01eb 0x24401a8833026e)))) (q (q (q (w 0x53c6b1857a809b 0xa8c113816d146a 0x3ec3f28833172e 0x19ec01a804d04da) (w 0x200c1e7867707c6 0x195c309857e809b 0x16cc180845108aa 0x20bc4158b971ae2)) (q (w 0xd441985430c66 0x200c1e487590dba 0x17c438f41818122 0xecc415889d0276) (w 0x6b42258135071e 0x3d4413855d00b2 0x20cc4178aa70fca 0x18cc0518003000a))) (q (q (w 0x6041e4876d0e4a 0x13423980350122 0x13741ed404d801a 0x209c0668445105a) (w 0x9b40f982a50b66 0x20bc41585190fde 0x19dc02688031066 0x6041e787650e72)) (q (w 0xafa01ac091006a 0x1b746c8404d844e 0x4d640180f58792 0x10ac10d4035806a) (w 0x1b7c45b871712c2 0x6620c0c3070dba 0x3a8c2c341839916 0x1da430082e30a9e)))))) (q (q (q (q (q (w 0xc0418186750eaa 0x18720c3c3cf0eca 0x355c0c381a3033a 0x19c20c3c4dd1d16) (w 0x53c2c3801100a2 0x9c417282e307de 0x19d40b187690c02 0xf8c33d83010606)) (q (w 0x20520c7c3cf0eca 0x2b8c3224035806a 0xec04d82248327 0x139a0cbc00d0137) (w 0x8920ccc37d0cc2 0x65c0cc88270896 0xd404883c90dba 0x65e51a8833106a))) (q (q (w 0x3412380c30f9d 0x1c7c20283ca8387 0x125c1e38421069e 0x6b42c6849f071e) (w 0x11cc0e188270896 0x1c4c1e487250226 0x434401883307c6 0x6b60068035146a)) (q (w 0x208405386591e89 0x6b43ef886710b2 0x44c41983c9032e 0xea0cbc0911006) (w 0x502078c00d01e2 0x34e20a0c0cd01c2 0x2ac0c141ad806e 0x174404383010606)))) (q (q (q (w 0x20b40a781bd0bbe 0xf8c1f7867b1056 0x2d41ab80808307 0x20ac414814f0092) (w 0x19ec39c80df01b6 0xf8c1e783ef0e4a 0x6b426d88270792 0x1f942d581830356)) (q (w 0x209a040c00d1872 0xd404040b58b7a 0x330c41740818122 0x70e09b80c6835b) (w 0x9846ab804d07c9 0x3401d82d919f2 0xf8c33d814f00fe 0x2440e181830fca))) (q (q (w 0x65c40188330102 0x112c1498058809b 0x13441383c90e4a 0x64c415404d9066) (w 0xf243b68037105e 0x1341f1867b0216 0x20cc04080350122 0x13641a81971006)) (q (w 0x206006809b1065 0x28a04dc00d0251 0x20441a40a3801a 0x20602680350122) (w 0xee440684451041 0x1fac07088270332 0xd404888111012 0xde4273410b819a))))) (q (q (q (q (w 0x91c1be853b011e 0x209c3e284bf0192 0x41c07080d30fba 0x892064c0cd0ffa) (w 0x6644138a9112ba 0x42c06483e30cf6 0x65c1f783c90dba 0x24401a804d0102)) (q (w 0x156c260808e8253 0x256c4e9849506f2 0xee450280b709ce 0x34123837d098a) (w 0x1d40fb87f8816f 0x4a405b88271522 0xd4026810b0192 0x19ec06683c90dba))) (q (q (w 0x24404083ef07c6 0x16c44c4075832e 0xdf41dc8a0509ce 0x1f7c41387c7048e) (w 0x1ffc08380e101a6 0xfbc06680751026 0x65c01a80910102 0x200a01ac00d009a)) (q (w 0x44201ac03510aa 0x1362528701088a 0x35bc7068c451aad 0x1b7a02dc3c90dba) (w 0xd440a40758692 0x15d41c78384806b 0x167c4f181cc8103 0xae40c680668123)))) (q (q (q (w 0x172c3ce40b78b4e 0x10f2064c021105e 0x236074808d15d6 0x6341458253016e) (w 0x1f3a05bc00d19ba 0x200c083858110c6 0x18ac6aa40e99052 0x1fc076878f03f2)) (q (w 0x20b40de89010bca 0x8cc4018a3502d6 0x1143f2852f075a 0x14c405b8b8f036a) (w 0x3a43f782b9058a 0x20bc00680350192 0x134c110410b8042 0x13b441488030092))) (q (q (w 0x18bc0858129904e 0xcf41a2410b806a 0x220406782c90cce 0x21c0448697123a) (w 0x1edc34386dd0dca 0x8cc6618803146a 0x1f9441781838766 0xd41628829016e)) (q (w 0xccc1c380c90042 0x42c318860d07e2 0x1fba05bc00d006a 0x32405b80e981d2) (w 0x20bc1d78182816f 0x8408287e51052 0x2de01a80b708c6 0x4a2085c445043d)))))))) (q (q (q (q (q (q (q (w 0x23428a40b7816e 0x33740c6828b00ce 0x20ba033c00d0b4e 0xb24561408d8c4e) (w 0x22434b891d15e6 0x1a1c36e86e5010e 0x28d43db82331986 0x18341998387105e)) (q (w 0xfc404685170c62 0x19c3f2800d058a 0x221c0d640678572 0x1f942228ac30e62) (w 0xaf2033c067020a 0x10744148a35062a 0x2bcc06d80df0866 0x19c41383e30cf6))) (q (q (w 0x32405b80e909da 0xc82033c0350042 0x20d408183070302 0x19c414882f1006) (w 0x127c26c40678042 0x200c33288270092 0x20ba05bc829011b 0x19c05b8803014a)) (q (w 0x61a033c0350042 0x20ac4168b350e96 0x200c052c0350c36 0xe942d586330356) (w 0xc1c25281fa816f 0x2dc4018121106a 0x2360468834816f 0x1c74066844512a5)))) (q (q (q (w 0x1c9c27588810f66 0x176c1a487e50d32 0x1294183812119ba 0xd440b540c9801a) (w 0xc203cc5a100f2 0x48c36883c7019a 0x1f940de82ef10b6 0xc1c090882d00f2)) (q (w 0x209c06482b9094a 0xd243934031801a 0x85c01883ad0742 0xc1c15d84a5104e) (w 0x19c05b8803011a 0x4646454031806a 0xc44144079823a 0x9dc1818e868063))) (q (q (w 0x1edc3b88419019e 0x1b7401182c50fca 0x20bc1e4852d0ba6 0x8f46ab408d9006) (w 0x13474584dd031e 0x186c415882f105a 0x2de01a88030242 0x2da064c4dd031d)) (q (w 0xc401a8067011a 0x20ac19b8c12811b 0x36c33986f3163a 0x100c25080510022) (w 0x1240d7852d0ba6 0x1c4c38e88030242 0x19c046882707c6 0x1d437e408d9052))))) (q (q (q (q (w 0x8cc26c8835060e 0xdc01187e5105e 0x127c26c883480eb 0x12641382bb0092) (w 0xc401a880300ea 0x221c6be4075811a 0xc1c4fa8781016f 0x20b441788350206)) (q (w 0x124401803709b2 0xc401a80751006 0x842018c829011a 0x174c09080110806) (w 0x6ac40188290a5a 0x26a2024c3a50a86 0x3641808303009e 0x1fbc04e89e10af6))) (q (q (w 0x174c0908011105e 0x19f41e486dd0a5a 0x200c41480490362 0x20d2024c03100ce) (w 0x48403ac665009a 0x209c761852c811b 0x2364148803011a 0x12601880350092)) (q (w 0x424413804d0149 0x16ac1f1867b0242 0x2782067c8291006 0x1fbc416809d0192) (w 0x209c026882b105e 0x1b7430d81210212 0x19f41f1867b0792 0x33c40188290362)))) (q (q (q (w 0x1240188067006a 0xc60188035011a 0x126006845f1731 0x2c4c033ce9f125d) (w 0x122046c2c312b6 0xa2c4bd808d0a5e 0x17dc3094049801a 0xe7c065801b0956)) (q (w 0x25844ca85170fce 0x1f9436f86e31222 0xc1c73385730642 0xa2c4168049106a) (w 0x16fa024c82f008a 0x183c29a83f71736 0x12fc2cc86450c8e 0xc8418380ed106a))) (q (q (w 0x20bc02483c90dba 0x200c01880350042 0xff410e4049801a 0xcbc22f853c811b) (w 0x3b426540c9865a 0x8cc26c849f097e 0x87408284450fca 0x124010882f01ea)) (q (w 0x12601880351006 0xf7c5c681270665 0x72065c3a5168a 0x33e4e28d8b03e2) (w 0x33c416863d1361 0x1f940d886bb1006 0x26c4133807881b7 0x32c183882d091e)))))) (q (q (q (q (q (w 0x43408e80db106a 0x6cc28f814f0452 0xf8c33d8803074a 0x943f281b10d76) (w 0x2c2a03cc0351056 0x256c5c384dd01e6 0x33c22f8b8d105a 0x32e3f2880300d2)) (q (w 0x2434280826702a1 0x20d41838b190406 0x1e404480cb01b7 0x20ac1d280250fca) (w 0x1d2c1e787651006 0x28a203cc035166a 0x6cc0a780d510c6 0x97c3ce83e30cf6))) (q (q (w 0x18cc06780a481bf 0x36c2d58803074a 0x943f280df0112 0x200c0188079104e) (w 0x12fc03983d480f3 0x3a2c0768599124e 0x200c15c816b058a 0x194c00480350586)) (q (w 0x1dc40180f509f2 0x1ce03c882f0062 0x2960d980d51455 0x166425f806707ed) (w 0x200c0118e8b01da 0x12403c80730586 0x3d400680350062 0x1e441780771006)))) (q (q (q (w 0xff451340678092 0x1ce006824706ba 0x91c1ae83fd1449 0xef42df4079801a) (w 0x12dc27380fd09ae 0xd401287e51006 0x33c05b8834819f 0x943f2825f0f3a)) (q (w 0xc403381b11006 0x12fc26c40498092 0x116c1308a7d0f9e 0x1dc006835d0ca2) (w 0x36444178803006a 0x6c436e867d0092 0xc403388030792 0x94065882a8093))) (q (q (w 0x19e1d283cf0eca 0x19c413810b00d1 0x1240108b350e96 0x19e09a80350062) (w 0x19c4178aa70bf1 0xa443db4067801a 0x2e740b582d31d16 0x41c3e784bf1736)) (q (w 0x13744e785d480d3 0x1f3c25f8069105a 0x200c083826d1056 0xc41e787650fde) (w 0x4d401a80670092 0x19e3d988288063 0x1a64408f4f0ad9 0x20a43db805d08d1))))) (q (q (q (q (w 0x10c401825101a6 0x2de0068ab080ef 0x18840dc8e0d148d 0xf8c33d857b029e) (w 0xf3c33b8e710eca 0x55451440cb84da 0x1edc08287e50196 0x20cc27680d901a6)) (q (w 0x200c13683b11006 0x127c3238eca8197 0x1edc49383ab00ca 0xee422184450686) (w 0x34c4138247098a 0x1dc06580cd01c2 0x12e429e4065801a 0x4942f48a07088a))) (q (q (w 0x28a40a38827048e 0x20cc00683ef021a 0x19603b80cb00ca 0x22c406982d10f6d) (w 0x1941e786771006 0x1edc23183b88197 0x33407080d3104e 0x6cc3f18526819f)) (q (w 0x32c4bd87e5019e 0x1fbc006807700ca 0x5543db4065803e 0x18846f18e7480ef) (w 0x19dc0de804304da 0x20b40d886bb079e 0xc3a065c01f00ca 0x21d43cb81571ad6)))) (q (q (q (w 0x1f9441681bd0ff2 0x33e00f81b10d76 0x158c22c837f050d 0x33c04c81f70ffa) (w 0xdf441387f50ff2 0x139c3f280cb003e 0x35c42c409980ca 0x8ac50e82a8819f)) (q (w 0x33c0c48177045e 0x20b400f83b5023a 0x6c435d83cf0cee 0x2fcc0448a9101c2) (w 0x33e3f283e30cf6 0x12fc78c8df90931 0x8ac50e40d5801a 0xaa458380db845e))) (q (q (w 0x3543ea818902ee 0x43408e8089019e 0x3845488bf314ba 0x209c41681bd0132) (w 0x19ec3f280cb06fa 0x1aec1e7867707c6 0x139c1f0874b0362 0x177a04cc065003e)) (q (w 0x188c29685d100c6 0x20b400f81010fe6 0x18e04c87e50196 0x33e55780d70095) (w 0x35e0de80db09d1 0x37e433804d1091 0x374150808701ae 0xfbc2e8814f104e))))))) (q (q (q (q (q (q (w 0xf8c33d80cf1522 0x39d404480da819f 0x2abc0c481770a72 0x19dc0de889f023a) (w 0x35e0d886bb079e 0x120427281a31439 0xf1c0f4831b0276 0xcc27486d90ece)) (q (w 0xa840438e0d08b2 0x36406e826104c6 0xfbc2e885df029e 0x1c74067863301ae) (w 0xf241f1876d0cf6 0x194273831d00c6 0x1f94065882d037a 0x45c4c640338132))) (q (q (w 0xfec1ec406380ca 0x137404cc5d90baa 0x34c61e870d00c6 0xf3c3b280e101ba) (w 0x22c413681190242 0xfca031c3cf0cee 0x127c23880cb875e 0x1dec2a8836f0932)) (q (w 0x15cc1f0874b0792 0xba454f40cf801a 0x51c1e78677019e 0x43407085930892) (w 0x20bc4168835001a 0x7c031837d104e 0x194021882d09ce 0xb9c58d855080c7)))) (q (q (q (w 0x1c0c714850908e2 0xf843a583c90ef6 0x20c03440cf8ae6 0x33c61e80dd0366) (w 0x2abc025857301ee 0x48408e8063113e 0x19ec1e48759105a 0x12e032804307c6)) (q (w 0x131a031c2d110ad 0x26426e8859022e 0x15ec0e080010e12 0x11cc1be850f04da) (w 0x209c1e78765003e 0x2114026885880d3 0x38a43cc808a8107 0x22e33586730d0a))) (q (q (w 0x22c028804f0aa1 0x1d64392857301ee 0x53c1f0874b0792 0x1f7a028c3e30cf6) (w 0x213c3e3805d02aa 0x3640ff882d00a2 0x37c1f780d301ba 0x37406980690106)) (q (w 0x2a441f7882701b2 0xcc41684e70096 0x19402183e30cf6 0x11640aa82dc8097) (w 0x17b46ae85970b6a 0xf1c24c8645073a 0x30c25f8f1905d2 0x7c4c6806981aa))))) (q (q (q (q (w 0x1941f0874b09ce 0x312045c00d021a 0x11c41c885ad153e 0xd341b7849f0a9a) (w 0xfec4dd849d092e 0x13742ec85d5078e 0x1d9439c867704da 0x341f0874b079e)) (q (w 0xe2c2778080819f 0x1c843cc83dd096a 0x1c9461e8c270e1a 0xf8c38983c90eb2) (w 0x47408983e10e96 0x1512040c1210232 0xce415484fb00c2 0xf3c39c867702f6))) (q (q (w 0x184223808080c3 0x209c0708bf30b26 0x19ec00f80cf06fa 0x34086863307c6) (w 0x1840348b0680c3 0x7fc273801f0116 0x43403283e10e96 0x137426c4061801a)) (q (w 0x398c38f884d0716 0x191c2f6857101ee 0x239c24f83ff0c8a 0x38c0ab87a10f32) (w 0x484030889f155e 0x1db43ac87250226 0x1941f0874b0792 0x6741cc40618c66)))) (q (q (q (w 0x27c33685231932 0x1ef403181550faa 0x26426e854710a6 0x70433380010e12) (w 0x143c136857b03ce 0x1d6400f847306fa 0xf3c3b286770792 0x641381b10cfa)) (q (w 0x7fc41480770255 0x1c7433d83c90e4a 0x34c000882f07c6 0x2a441f780d901ba) (w 0xf8c33d804b00c2 0x20b403284e70086 0x8e01180018066 0x1c3404c8df709bd))) (q (q (w 0x150c08c8c3d0e6e 0x38406e84730eca 0x19dc1368001030a 0x19401187e5079e) (w 0x38842084033803e 0x7c0c280d30066 0x19dc1f1867b0fca 0x9b40328023079e)) (q (w 0x1e840ac89dc8067 0x2abc4d080850552 0x1f9400f8121113e 0x9b403283cf0cee) (w 0x15ec1038c988097 0x1f94019804b029e 0xf3c33b83e30cf6 0x36c46940338046)))))) (q (q (q (q (q (w 0x20ac417804b85d2 0x5040d98089030a 0xf3c33b810d023a 0x1eda030c1b10d76) (w 0xeac24f80b71132 0x209c1dc8247088a 0xfbc54880cd01a6 0x1861f1867b00c2)) (q (w 0x52429c82e90545 0x268444f83cf0cee 0x18e090801f00ca 0x6cc15480890095) (w 0x227c55789a100c6 0x19dc00f8121023a 0x1940d886bb079e 0x18e03a88288097))) (q (q (w 0x18c27b85191065 0x1ce4415882f1bc6 0x21c4138013079e 0x53c54880d901ba) (w 0xcc030804b07de 0x1f940008543003e 0x19401183e30cf6 0x4e22a806e8003)) (q (w 0x94000c0010085 0xbac06a88588047 0x39d44d08177131a 0x1884136810d0242) (w 0xf3c33b81bd003e 0xf843a581b10d76 0x14e4422402580ca 0xce08681490282)))) (q (q (q (w 0x19dc00f8de3054d 0x940908033079e 0xc6a019c065037a 0x7a4414805d009a) (w 0x38f4274837d0daa 0x98c1508827010e 0x177c1f78a91029e 0x19ec01280330ba2)) (q (w 0x139c00f831d07c6 0x10c3f281bd00ca 0x448a882d0046 0x2c8a000c803001a) (w 0x8e07080dd01b2 0x6cc15480890059 0xa9a012c3cf0cee 0x19c40d2402d82ee))) (q (q (w 0x14e427f805303ca 0xce06c80dd0292 0x26da016c6cb0059 0x8d41db404384d2) (w 0x25741d680908097 0x1761d58471088a 0xe8a02cc10300b1 0x32ba030c00d07ce)) (q (w 0x196415883313e6 0x158a021c0431a99 0xfd2034c4591cfa 0x34220406f8a06) (w 0x1de006844280eb 0x27fa040c00d0879 0x345034085801a 0x24600684068117))))) (q (q (q (q (w 0x274a04cc00d1575 0x34614409f801a 0x3560068d1a819f 0x352206bc00d18ed) (w 0x3467b40db801a 0x38e0068dbe81bf 0xea074c00d0859 0x3413f403b801a)) (q (w 0x3ce006840881db 0xdea061c00d0185 0x3449540f5801a 0x406006855c81fb) (w 0x4c205dc00d0175 0x340384105801a 0xa6006802880e3 0x2812083c00d16c5))) (q (q (w 0x342f4410b801a 0x44e0ea87e4801b 0x77208bc18b0fc9 0x74c3f2411983fe) (w 0x4864d387e4823b 0x3212091cc2b0fc9 0x33ec3f2412583fe 0x4a667c87e4824f)) (q (w 0x37b2095cddd0fc9 0x7fc03d413183fe 0x4d612d87e480f7 0xd209dc6830fc9) (w 0x1e401b40358002 0x440a415189b2 0x6064178aa702f7 0x432d4183818e)))) (q (q (q (w 0x21c0448b5a830b 0x60e01f8182830f 0xc2030c46300c1 0xc600088150002) (w 0x60c14f8e9f00d1 0x48407240698062 0x17f2034c03500d2 0x48632a83ab0802)) (q (w 0xecc21983590eb9 0x2b643b481211dfe 0xd430d8e8b0626 0x1b7404e80011002) (w 0x204c00088010792 0xc40c1880b101a 0x1a2018c18500d2 0xc46be88350302))) (q (q (w 0xc61e486dd02f6 0x99418c4069807a 0x355c15181e9045a 0x4860d886cb1d16) (w 0x6060dd822911a5 0x355c09083110b81 0xc42d5815f1d16 0x1ce40bb861b0c66)) (q (w 0x6c435d8181079e 0x44008809006a 0x52a090c1831016 0x139c090814b86ba) (w 0x48601a8183053e 0x167c28681a70261 0xa746ab41318a52 0x1cc332415f8866))))))))) (q (q (q (q (q (q (q (q (w 0x1594222815e80e7 0x48429481310516 0xa7c000880100d2 0x48601a80310306) (w 0x28540de81770085 0x1d2c39c881d1036 0x592021c3cf07c2 0x355c0ba8301040a)) (q (w 0xf2436e8c991d16 0x6c436586a10d76 0x18cc09080690086 0x139c0a580010306) (w 0x10e01a8183053e 0x159422286170c89 0x14a4098828b06ba 0x60c14f80690086))) (q (q (w 0x86201ac0350062 0x2aaa021c82312d6 0xa8c1538313045a 0xf2436e8d711aae) (w 0x61a090c1b10d96 0x234c29c8181045a 0x1aec4308cbd10b2 0x200c0c180350362)) (q (w 0x1b746be817b00d2 0xd60bd88030792 0xc601a80210061 0x136201ac0f70195) (w 0xc43f7406999a2 0xc4024817a8063 0xc617080018002 0x126000813f001d)))) (q (q (q (w 0x4fe000894d0425 0xbdc63085671a21 0x4fe000813f04aa 0x12fc061855f17d5) (w 0x4097810716a2 0x41e063813e8187 0xf4c3a684dd12f1 0x57e416814b9056)) (q (w 0x311c0004165836e 0x2a40be849282f7 0x34403f814f0366 0x5b400c822703ca) (w 0x14643088a950036 0x1a841e4875909ba 0xc41e9873b0362 0x20cc417814b1056))) (q (q (w 0x41c0b28019905a 0x1934415401b818e 0x253457d407f906a 0x2bea083c0010036) (w 0x20a5c00104aa 0x41c0a5418185f6 0x9e400041078036 0x60e0e780008297)) (q (w 0x20c2c1d90001 0x9f400041138226 0x4ce0998000830f 0x2097c12f0001) (w 0xbdc000418985e6 0x63617e80008317 0x7120c7c2f90001 0xc413941938062))))) (q (q (q (q (w 0x6664a68000832f 0x208ec11d0001 0xc4498419d850a 0x69e4d18000834b) (w 0x204cc0990001 0x48c00041ab886a 0x6b601884928247 0x2093c1270001)) (q (w 0x36ac00040db81b6 0x38e0718000835f 0x20dac031174d 0xc40f7412b8256) (w 0x6f628280008373 0x205dc0bb0001 0x414000407b80f6 0x7062058000820b))) (q (q (w 0x2038c0710001 0xc435f41c383a2 0x4d609a8000838b 0x20e3c1ed0001) (w 0xc5c000400f801e 0x73675c80008397 0x20e7cce90001 0xc401940018906)) (q (w 0x746018866e8067 0x20b2018c0310241 0x3342db4121818e 0x63c08683ef0c8e) (w 0x66a080010512 0x11c440a85b11aad 0xdbc0008091093e 0x137430185870ae2)))) (q (q (q (w 0x484083882b036e 0x6417801b0b32 0x484000807f105d 0x35040de4001836e) (w 0x24641586030ae2 0x7940f384d51029 0x2b40b085d88243 0x6b20b0c0d90156)) (q (w 0x244090c04f0242 0x1a840a78011105a 0x4341f781610362 0x2461e787650302) (w 0x1fa027c04f0359 0x44048882d0242 0x5840d886a1029e 0x1d940c0810d07de))) (q (q (w 0x1a943ec407f879e 0x4bc03f881f10ce 0x41c00080910302 0x1f22000c0c70036) (w 0x1fe3fe87ff04ba 0x24613581890951 0x1fbc07081471065 0x4740488107904e)) (q (w 0x486063800109ce 0x20aa0d6c35d1a21 0x1a2c41681cb09e6 0xf1c2a2882f106a) (w 0x384548810d01be 0xf4c3a681b10d42 0x47404888270fde 0x4842738199035a)))))) (q (q (q (q (q (w 0x22048c001018e 0x48612385eb0052 0x1db44158e631065 0x1e40d6c5ed0792) (w 0x1e6273882f08da 0x158c26c83ed0301 0x31c2738079020e 0x27a03cc0910002)) (q (w 0x42c047895b15d2 0x42e24484d8820f 0x48430c83e901e9 0x72e214846d048e) (w 0x61c22e84450775 0x9ac0c0812f0266 0x24400080c709ce 0x43405a400180f2))) (q (q (w 0x604880010302 0xf1c13080bd0bb1 0x47408080df0252 0xf3c3b280a3000a) (w 0x62420f82b280f3 0x45c4168079021a 0x406380710146 0x24625680d080f3)) (q (w 0x2d60d886a11609 0x24411383090085 0xf2436e80b501a2 0x9840a58181021a) (w 0x7c05181170316 0x31c000807900e2 0x1e60cc8dd88087 0x62c048c0010086)))) (q (q (q (w 0xc2432382f4817b 0x34424f822703f2 0x4ec76880b508e2 0x43409981cf022e) (w 0x7c1e486dd0302 0x2f40d7809102f6 0xf400080430586 0x33c2d280848003)) (q (w 0x14076899f0056 0xe94093813e8057 0xd2a021c0010246 0x4d40b2408582aa) (w 0x62048c3a50086 0x10c04883a5026a 0x10e0d6882e8033 0x6040cc81131a22))) (q (q (w 0x24d467083768123 0xf243928199010a 0x3cb41c386ea810b 0xd044148333105a) (w 0x114406680d900ea 0x1c742d983b1088a 0x20cc009800b07c6 0x20540c782610fde)) (q (w 0xa41e3836b010a 0x209c41781c3039a 0x1c94273801900b2 0x404881130792) (w 0x127c324400b8302 0x16c41b48d270bda 0x15c41e4876d0b5e 0x10c3224013972e))))) (q (q (q (q (w 0x6c000800f006e 0x36407785508033 0x29c1e9874d0026 0x13a009c0110792) (w 0x2e5c06c80130472 0xfbc0a787ef0022 0x20b440a81b10d42 0x31c00c8833105e)) (q (w 0x20d2009c00b021a 0xfbc06e80d900a2 0x1644138083105a 0x1c9441780130fde) (w 0x43400080c70792 0x11e42c3400b8016 0x1d9441684dd031e 0x60441581b7079e))) (q (q (w 0x6606380139052 0xb2c04085e3031d 0x53406687b708c6 0x1fba00dc1b10d42) (w 0x53400d802981a6 0x660d886a10032 0x6441380130211 0x4e06381b10d42)) (q (w 0x67400cc66500d1 0x4c00dc4590ac6 0x400580c709ce 0x2045f180be8027) (w 0x13e23187b68087 0x33441380290086 0x1a84086814d0212 0x24c00c40298362)))) (q (q (q (w 0x139c00980290ac6 0x4e0058001018e 0x38f40118741033d 0x6d428e80c48033) (w 0x13740f382950bea 0x3d6c41687e702ba 0xe9409a83af1056 0xf4c39d83c90ef6)) (q (w 0xa608f84a50e16 0x14620d804d105e 0x46c08f8015084d 0x4241e880e117e6) (w 0xd540af8051104e 0x19c414870b13de 0x1a843928713106a 0x6c41e483e30fde))) (q (q (w 0xfca00ac3a5026a 0x12941aa83af1eb6 0x20a441a87b30e16 0x1dec392861b105e) (w 0x4c00a80c70792 0x2e01e800b0002 0x3c403a85a500ed 0x209c75d81668027)) (q (w 0x2a5419a8013102a 0xf4c39d801f09ba 0x20ac0518005105e 0x4e41688291066) (w 0x2054413844b02cd 0x280c0d740159052 0xc6f881290056 0x7c01d8015038e))))))) (q (q (q (q (q (q (w 0x2c00080131066 0xe0058071018e 0x6dc009c10d0319 0xab400983ee802b) (w 0xea40f04013819a 0x3b40c080d10086 0x1e400980f3022e 0x4ac0b54013818e)) (q (w 0x4e16182b90026 0x1d940c582610899 0x4c0638079079e 0x13407b80288027) (w 0x106c41a8f5b02be 0x20ac41483c90eb2 0x98400a89988053 0x209c226810302be))) (q (q (w 0xa4414871d0eca 0x20bc00983e3079e 0x2c00180c70002 0x209c23a8a2a8003) (w 0x1c401e80008007 0xa5c14440018016 0x4e1b688268017 0xfba00ac10b0ac5)) (q (w 0xf8c33d814f0022 0x609c80008023 0x209c1f187fb00b9 0x111408a81108053) (w 0x24ec65c80948057 0x1406b403b87a6 0x3c14485e30172 0x3b2c1bb4005831e)))) (q (q (q (w 0x55c01d403d82b2 0xf401d4043836e 0x40028043036e 0xec0c18af88077) (w 0x6f40db800502be 0xa8c3f883b0800b 0x201dc3cf0cee 0x7d4243403d86e2)) (q (w 0xcc0a7404380be 0x1440a404d8366 0x164178001154e 0x462028c2650545) (w 0x2b14144801d000e 0x1e0c0818f0a36 0x86200ec03f0009 0x3744d582650be6))) (q (q (w 0x10ec195802502c2 0x207430f81770a42 0x1cec40d88230fda 0x1661e7876507a6) (w 0x1d042f9852506d1 0x89471e89a908aa 0x15c40b0855100aa 0x80402f81b3029e)) (q (w 0x2e5c4288229040a 0x37ec0bb817502de 0xf243b683e30cf6 0xf3c3b283d30e9a) (w 0x9bc70640558002 0x10ea02ecc450546 0x174469405f8656 0x1441e9893b0a72))))) (q (q (q (q (w 0x26aa02ec3cf0cee 0x1340b080dd045a 0xf8c33d81b309fe 0xf3c33b80510eca) (w 0x19c1018d5680cf 0x83a02ec05d00cf 0x311406e89ab1c1a 0x2e5c0cd82a704de)) (q (w 0x215c428816b0546 0xd9c02a805100ba 0x19dc1e9893b0b56 0x1643f78001079e) (w 0x140038633003a 0x5143e940558002 0x39a471e874080b3 0xcac0cd8025037e))) (q (q (w 0x5dc1b389b702d6 0x206c3f6881d142a 0xf4c39d86330b56 0x5dc02f882c804b) (w 0x18cc415817700ce 0x5e41c68a0880bb 0x24ec10786030b0e 0x1743f7406787a6)) (q (w 0x15430d8059004a 0x141d28001000e 0xf8c33d804c800f 0x30fc71e82a6804b) (w 0x19dc40a8051172e 0x58a026c087079e 0x6ec26e867102e6 0x940b080dd037e)))) (q (q (q (w 0xf4c39d81b30a72 0x19dc0bb80510eca 0x7ac7434055879e 0x5cc4d5860309d2) (w 0x20b403284dd04de 0x1cec02880550112 0xf3c3b2867707a6 0x3aa202ac00102ee)) (q (w 0x3740d181bf0ce6 0x6cc27f853902c2 0x5dc27b83cf0eca 0x20ca02cc3d30e76) (w 0x1f6a02ac82b00aa 0xa3c369839f072a 0x10ea02ec0b3038a 0x5f402e8179002e))) (q (q (w 0xf8c33d81b3029e 0xf3c3b285d50ef6 0x1db41e9873b0662 0x1543f7405d8792) (w 0x63a003c007003a 0x209c07082a904c2 0xf3c33b817701fe 0x1441580010b3a)) (q (w 0x9426e8058803b 0xd4c00c82a6804b 0x20b426e8f390876 0x16ac0bb8025010e) (w 0x19dc1e9873b0c36 0x744158001079e 0x652002c005000e 0x5c1a981a30ce6)))))) (q (q (q (q (q (w 0x1e21d861d041a 0x160d380050fdd 0x5a403d829b1e85 0x761a980228033) (w 0x38841f780d30821 0x1408683e30cf6 0x214a011c7ef0002 0x15640d8025954e)) (q (w 0x1dc4119809d18fd 0x5dc40a882f00a2 0xfbc00880d900aa 0x1b740118005021a) (w 0x19dc1e9893b0792 0x1fbc000803f079e 0x3ce400e843a8023 0x21c4158177105a))) (q (q (w 0x1a8408683ef029e 0x41e787390362 0x163f78011000a 0x2e5a008c0390001) (w 0x2054419804d040a 0x40088131003b 0x63a011c28b000a 0xa940a68261021a)) (q (w 0x1b2c0ac87b701a6 0x8c0d88cb90d42 0x13c04040238002 0x6040c780430bc6) (w 0x53c413810d0032 0x1a8406680d301c2 0x8400081b10366 0x1143f780050046)))) (q (q (q (w 0x1140024019800a 0x2a9c16888248047 0x63a01cc8670f8e 0x20a2005c1050016) (w 0x55400583c70f52 0x2a9c23188150102 0x43401c882f0f6e 0x53c06680d3104e)) (q (w 0x19ec00c81b317e6 0x8c00083e30e3a 0x43c70a8b328017 0x1edc3e783bb178e) (w 0x2a9c40a815902ae 0x32e4044882f106a 0xf8c33d80190016 0x4f4234400b8002))) (q (q (w 0x20543db81a1073e 0x20d47ad80471066 0x19ec0d9814f01a6 0x3ec1e4877b07c6) (w 0x4f412040398002 0x23d2021c0011972 0x32e402183ef01a6 0x1dec023839f003a)) (q (w 0x20cc7ad81a10792 0x640058039106a 0x1401080010046 0x30c0bd40058fde) (w 0x666b7817e8017 0x4002801f005d 0xb7c002401d905e 0xbe02e844e8047))))) (q (q (q (q (w 0x16fa01cc0210039 0xeac24f8da5173a 0x740028171088a 0xd4c020833a8087) (w 0x81421d8d7b1cd2 0x2c3a020c4dd0112 0x5b464582b30bee 0x334054817d000e)) (q (w 0x8b402081b3029e 0xf8c33d84dd0452 0x1d9439c81b10d76 0x1ba43a14007879e) (w 0x161c734857706ea 0x21c10182050c06 0x1c20d8003014a 0x137439c8d57045a))) (q (q (w 0x20ac4168835079e 0xfc30d85ab05be 0x1400080390086 0x64c1074003803a) (w 0x10601f801c800f 0x16c05880af0cd1 0xf3c3b283ef0366 0x2ac05685b48087)) (q (w 0x5c5d785d4809b 0x8040c6843b04c2 0x8a41168067036e 0x150408680a902fa) (w 0x19ec0d881b3029e 0x13741e7876507c6 0x80c102805e802f 0x20cc41680171aae)))) (q (q (q (w 0x742d580411056 0x8c00180390002 0xfe42be81a0802f 0x65c33483d90652) (w 0x311461f86f50d7a 0x35bc2a08229045a 0x1abc0034041910e 0x15041148c3f1916)) (q (w 0x13c41b240078d76 0x65c33485d5083a 0x14c35e8041041e 0x15040038c3f023e) (w 0x1aec1f1867b029e 0xf3c3b283c90eda 0x1340d888871ade 0x137401740078086))) (q (q (w 0x16a003c5ef000e 0x11c0038043009a 0x5c319882b1066 0x400180390046) (w 0x742d58005053e 0x9ec19f81248007 0x1600180010b46 0x6c2003c00300e1)) (q (w 0x20ac0698017805a 0x1fba00ec7b70fde 0x8a401840238322 0x894419402f9aae) (w 0x2a9c41780731686 0x209a01cc0010006 0x205400080390046 0xe6001808c8047)))))))) (q (q (q (q (q (w 0x34c01882050365 0x8a43db87ef106a 0xc600080031aae 0x131425480bb17bd) (w 0x8c01888148083 0x7600e80008047 0x8a018c0171055 0x3340474023800e)) (q (w 0x163c13083810762 0xf04323864500f6 0x10e001800106ce 0x1b425280350e15) (w 0xf243bd87590006 0x209440e85731032 0x37ec017886c806b 0x11b2017c0030002))) (q (q (w 0x3c02486430aaa 0x3a4066802c808f 0x1fbc023882b06be 0x5440d88001048e) (w 0x12400f85a3001e 0x20ca016c0230006 0x3f4222882b113a 0x15642f6818b0702)) (q (w 0xb401b86470c8a 0x20bc0a883c90eda 0x3c00f803f0b46 0xb601180030092) (w 0xc26c8039006d 0x20cc4d787b68073 0x15c2f683c90eda 0xc024859f0072)))) (q (q (q (w 0xe60168023001e 0x282c03e81a90141 0x3a540c38d470c4a 0x4cc0ad80d506ce) (w 0x91c3f7846d04d6 0x70c00f80410016 0x704596800f0782 0x2e00180230092)) (q (w 0x111401d83630ff9 0x1ec130838101fa 0x19146d2876d0bda 0x2cb400580370792) (w 0x401c809709ce 0xc024800f003e 0x2005c02d0046 0xc6022802d8062))) (q (q (w 0x7c3f787b701a6 0x34c01640398046 0x1f3c222812c8077 0x43409780d5029a) (w 0xc0208105048e 0x20d401c8023003e 0x258406540418016 0x45434c845708fa)) (q (w 0x55c3e7877709fa 0x20a4081804b0f3a 0x34c30d80030002 0x356c0a14047906a) (w 0x8c0238041104e 0xe4005882d01a6 0xe40058f5b105e 0x1fbc3db80e50b3e))))) (q (q (q (q (w 0x1eda020c023003e 0x7c3f780410076 0xa3c4ef403b8046 0x22404381b90bf6) (w 0x20bc1d881b307de 0x1ac419882d106a 0xec00080390016 0x7c3f780030042)) (q (w 0x8c00f801d0046 0x5e00b80008017 0x324123808b0475 0x38c004401d8006) (w 0x2c2d4824700c2 0x378c1c940238006 0x209c07080308073 0x2a011c7ef0046))) (q (q (w 0x22011c023058a 0xc12380e308ba 0x1cf448e83448063 0x3ac03b8335136e) (w 0x127c090800909b6 0x11841bc80b7013e 0x20ac01884451132 0xc12380e701c6)) (q (w 0x11400080230016 0x205411980388077 0xec41788270002 0xb201cc7ef008a) (w 0x106413803b81c2 0x1fbc022803901f2 0x2da01cc00300e2 0x39c01888990976)))) (q (q (q (w 0x11e0058003048e 0x20ac016803300c5 0xce3f780030002 0x150c01980410fdd) (w 0x32d2019c0450072 0x140048333030a 0x9ec01381c30782 0xf2002c5a30006)) (q (w 0xa8a013c0070066 0x2162019c17703a2 0x5c42b88450fd2 0xfc013403981c2) (w 0x740998008804f 0xc00585a900c2 0x173c233840e803b 0x6ac00580c10ac6))) (w 0x3f8006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,115),(2,1139539913844908214),(3,183),(5,152),(6,990912328974418034),(7,16980295873),(8,1966272),(9,14362787854),(10,9335174021863760420978),(11,6912663574),(12,6490680594751719524256709834137606),(13,1139547610090782834),(14,136904701599959),(15,1581239),(16,1974503),(17,16712032475),(18,1080990361251749935),(19,1925312),(20,72846303991413845055471642),(21,968324503527170077),(22,15435489302),(23,76171477256710175851028535),(24,1058466323452584082),(25,6287829258593065503703839694716946),(26,623992510003924287599980372032),(27,121510666362994),(28,9298276032315669536823),(29,15435751479),(30,16644964544),(31,9335174030110567915575),(32,15436791863),(33,76473450475235395688390711),(34,1925351),(35,1139539913777832151),(36,139104194404466),(48,1121516718168154259),(49,1121516168412020762),(55,72241841140173673435160690),(58,118761685827734),(59,118211594469526),(63,106394770402093290603864118),(64,118761685926038),(65,9298194960925105897498),(69,120410617782426),(75,1080995317913796655),(76,120410617757835),(77,8634067138824708964486),(109,120960977617053),(113,129207314825355),(114,238),(115,1035946122064060530),(122,1053963273782313099),(125,136355548504111),(130,15705268371),(131,9335038907827156041878),(144,623996741539562493402816790642),(151,14698127515),(153,14698111115),(155,16106659887),(160,986372988440338455),(163,120404644126742),(192,1392794),(195,98415552807026),(200,47833118335023),(206,12013690994),(210,86322065752154),(213,136904365744242),(216,432),(217,180238),(228,9298194926832661831741),(229,623996741834741925980799418482),(266,9187564043225575850098),(291,120410953375858),(303,4362461201),(309,1017933926738837618),(341,1121520566727778418),(363,819739254552182812),(383,136355549724816),(403,30239925420054),(435,139104395567159),(449,1657386792527724592),(477,16912711768),(480,1139534964968824946),(484,413),(487,420),(489,424),(497,428),(556,1139547610090455154),(566,1099002568590942322),(568,753744),(601,986406527370879090),(672,29058670640),(689,1139547610090717298),(706,4464634540572782411798),(724,9187464955233519591538),(743,9335174016363585175666),(750,1450049),(773,1810512),(794,9664061462),(800,292764215704682518),(827,3449143),(829,3514655),(864,8389328925),(905,3514711),(924,3449191),(952,1441214007528095791),(969,981870490338172944),(1100,119311441690777),(1127,29058351118),(1178,12953419929),(1181,3481903),(1198,1117010367546597430),(1226,3481969),(1234,1855551774074085405),(1243,13208332681418425950255),(1314,68725584314442),(1318,30239925387278),(1338,11437229050620616556559),(1483,8120705072),(1485,139103993299117),(1529,157236001693710),(1570,1819489987075645487),(1575,981904030141407378),(1628,9664061455),(1648,138553096110173),(1699,132505379938449),(1719,1441220608355999797),(1720,21475369020),(1771,8389361752),(1777,126456051392551),(1790,157244525559822),(1803,136901278662809),(1809,222659493994568),(1896,16107307089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570664 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x7441381910001 0x540a0802c803b 0x133200ac4e70006 0x61c04d80990736) (w 0x16a4123806104d6 0x12e00182ab0016 0x1b7442981c90ee1 0x209c07083c9002e)) (q (w 0x5400084e70096 0x5c0124015803a 0x400a812f0282 0x60200ac01d0006) (w 0x6940c380258966 0x2c2d4826b0096 0x10400184e708e6 0x742738015007e))) (q (q (w 0x2a00ac027102a 0x543f7401d82a6 0xfe09b8000802b 0x2c16583671c2d) (w 0xc2ee8214809b 0x20a408a8028809f 0x13c67080030f9e 0x54008804d102a)) (q (w 0xa400e86348053 0x2054027882701c2 0x6a008c0010022 0xd440d401b8006) (w 0x139c00d803f103e 0x9c00a80110c36 0x6742318c4e8037 0xd9c22c85630b9e)))) (q (q (q (w 0x7600181ab0016 0x29140a4854b041d 0x20b40318de309f6 0xf1c41a882b1052) (w 0x33403a8081066a 0x2c2318003005a 0xf4c49d83cf0e72 0x6c273801d0002)) (q (w 0x10400a8011004e 0xf4008c7ef0022 0x51c41140158042 0x7606681068037) (w 0x351c006863f0b91 0x32e408682270a2e 0x293419386410b0a 0xf040008de31066))) (q (q (w 0x9ac130846d0bda 0x7401384e70006 0x139c00183c1048e 0x4440a80fb004e) (w 0x215a006c0150002 0x209c0708147002e 0x1fbc0088015001a 0x3840c8801a801b)) (q (w 0xcdc71140178002 0x15041e38c450842 0x127c3e48d6f01b6 0x375c36087130dba) (w 0x25741f183c90362 0x1fb43fe87ff0fea 0x340e58827002e 0x9c00084e70006))))) (q (q (q (q (w 0x10a006c011002a 0x407d8003006e 0x644413401789ce 0x9c0008815002e) (w 0x1fbc0068011002a 0x6e53a81b2802f 0x2114041801910b1 0x200cc3c90dba)) (q (w 0x6433b80030066 0x8b400d80d901ba 0xbc5cb8d710452 0x1b7440a8039104e) (w 0x5c1e786770792 0x4400a8001001a 0x1e5c4d282d6801b 0x1fb43fe87ff04be))) (q (q (w 0x400b83c9001a 0x1e00380110016 0x3c00181330049 0xd0c03b400d800e) (w 0x34004801181d6 0x140058105048e 0x1c007801f0006 0x8d43c98470800b)) (q (w 0x5541e989950706 0x1401b86470ae2 0x40108ed1105e 0x3c001800b02b2) (w 0x2e6c49a4005800e 0x3c0018047006e 0x56002800b000e 0x9ac08380eb030d)))) (q (q (q (w 0xf040058247001a 0x36003800f0006 0x3401b80430fdd 0x1400a84e7012e) (w 0x124007801f0002 0x2a002c0070006 0x12a006c00702b2 0x554072846300de)) (q (w 0x14003800b0006 0x32e4022801f0026 0x3e003800d0002 0x44004860b01e9) (w 0x114082800b048e 0xc010800d1da2 0x84006800f05fe 0x233c39f89b6801f))) (q (q (w 0x22c03b810d066a 0x2444c84db01d6 0x38c41580310242 0xc3f7824701ce) (w 0x3465c80050016 0x7c00780230002 0x3c01d4009800e 0x7c00488270fde)) (q (w 0x5540054009800e 0x12c0094011800e 0x1400f800b02aa 0x139c000800d1972) (w 0x4e0038009001e 0x4433d8bf300fd 0x32e41e483e30e4a 0x72c4138001001a)))))) (q (w 0xc00784e70026 0x1c00f80050012 0xeec01588288007 0xc0aa87cf19c2) (w 0x37f4003800b000a 0x1c00f83e30cf6 0x800d1972 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h31 h39 h55 h59 h61 h79 h80 h92 h94 h95 h103 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2570664 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4050,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1130,(R u34 Z2131 34),(R Z2991 u50 50)⟩,⟨(R u15 Z302 15),Z1274,(R (R Z2302 u47 47) u61 61),Z3375⟩,⟨(R u92 (R u80 Z597 80) 92),Z1501,Z2630,Z3666⟩,⟨Z949,(R (R Z1900 u97 97) u103 103),(R Z2779 u50 50),Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4076,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1179 u95 95),(R (R Z2191 u47 47) u59 59),(R (R Z3093 u28 28) u59 59)⟩,⟨Z402,Z1355,(R u48 Z2330 48),Z3467⟩,⟨(R u15 Z634 15),(R (R (R Z1629 u16 16) u28 28) u31 31),Z2656,Z3749⟩,⟨(R u18 Z982 18),(R u98 Z1942 98),(R u127 Z2841 127),Z3908⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4122,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1210,(R Z2221 u123 123),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z452 65),(R u92 Z1428 92),Z2374,Z3560⟩,⟨(R Z695 u16 16),Z1781,(R Z2699 u114 114),Z3793⟩,⟨Z1043,(R (R Z2059 u103 103) u112 112),(R Z2906 u128 128),Z3936⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4161,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1235,Z2258,(R u63 (R u48 Z3272 48) 63)⟩,⟨(R u15 Z531 15),Z1447,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3616⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),(R u98 Z1829 98),Z2738,Z3832⟩,⟨(R Z1075 u81 81),Z2093,Z2958,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4059,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2145 98),Z2997⟩,⟨(R u15 Z317 15),(R Z1285 u81 81),Z2309,Z3422⟩,⟨(R u92 (R u80 Z610 80) 92),Z1506,Z2639,Z3703⟩,⟨Z953,(R u34 Z1906 34),Z2787,Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4104 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1184,Z2197,Z3111⟩,⟨(R u1 Z417 1),(R (R Z1367 u31 31) u59 59),Z2339,Z3495⟩,⟨Z651,(R u34 Z1723 34),Z2678,Z3760⟩,⟨(R u82 Z999 82),(R u98 Z1950 98),(R Z2855 u103 103),Z3915⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4129,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1214,(R u48 Z2228 48),(R (R Z3228 u94 94) u125 125)⟩,⟨Z498,(R u92 Z1433 92),(R Z2378 u112 112),Z3578⟩,⟨(R u15 Z735 15),(R (R Z1795 u97 97) u103 103),Z2710,Z3801⟩,⟨Z1052,Z2065,(R Z2911 u128 128),Z3944⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4165,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1245,(R Z2270 u112 112),Z3318⟩,⟨Z546,Z1464,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3620⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),(R Z2748 u125 125),Z3849⟩,⟨(R u18 Z1087 18),Z2106,(R Z2962 u123 123),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4063,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1156,(R u98 Z2154 98),Z3010⟩,⟨(R (R Z348 u79 79) u103 103),(R u18 Z1296 18),Z2317,Z3452⟩,⟨(R u15 Z620 15),Z1512,(R Z2644 u123 123),Z3719⟩,⟨Z963,(R u34 Z1917 34),Z2794,Z3895⟩⟩,⟨⟨⟨Z159,(R (R Z4111 u39 39) u103 103),Z159,Z159⟩,Z1190,Z2203,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z424 1),Z1381,(R u48 Z2344 48),Z3521⟩,⟨Z663,(R u98 Z1739 98),Z2682,Z3764⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u48 Z2026 48),Z2875,Z3923⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4153,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1222,(R u48 Z2235 48),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u15 Z517 15),(R u92 Z1439 92),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3595⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u34 Z1801 34),(R (R Z2724 u55 55) u61 61),Z3813⟩,⟨Z1059,Z2076,Z2932,Z3950⟩⟩,⟨⟨Z276,Z1254,(R Z2275 u112 112),Z3325⟩,⟨Z558,(R (R Z1473 u31 31) u61 61),Z2598,Z3639⟩,⟨Z924,Z1860,Z2753,Z3861⟩,⟨(R u82 Z1103 82),(R Z2115 u97 97),Z2968,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4069,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1168,Z2166,(R Z3017 u114 114)⟩,⟨Z353,(R u82 Z1322 82),(R Z2326 u125 125),Z3462⟩,⟨(R u15 Z630 15),Z1525,Z2652,Z3735⟩,⟨(R Z967 u81 81),(R u98 Z1932 98),(R Z2804 u114 114),Z3902⟩⟩,⟨⟨⟨Z177,Z4118,Z177,Z177⟩,Z1197,Z2214,(R Z3199 u61 61)⟩,⟨(R u65 Z446 65),(R u92 Z1424 92),Z2362,Z3540⟩,⟨(R Z670 u79 79),Z1766,Z2693,Z3787⟩,⟨Z1025,(R Z2034 u39 39),(R Z2883 u55 55),Z3929⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4157,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1226,(R u48 Z2242 48),(R u63 Z3268 63)⟩,⟨(R u15 Z524 15),(R u92 Z1443 92),(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3603⟩,⟨(R u80 Z820 80),(R u34 Z1813 34),Z2730,Z3826⟩,⟨Z1069,(R Z2086 u33 33),(R (R Z2938 u59 59) u61 61),Z3957⟩⟩,⟨⟨Z293,Z1262,Z2294,Z3335⟩,⟨(R Z563 u79 79),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3651⟩,⟨Z936,Z1886,Z2767,Z3868⟩,⟨(R u82 Z1115 82),(R u34 Z2122 34),Z2977,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4053 u39 39) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1132,(R u34 Z2132 34),Z2992⟩,⟨(R u15 Z305 15),Z1277,Z2303,Z3382⟩,⟨(R u92 (R u80 Z603 80) 92),Z1502,Z2632,Z3670⟩,⟨Z950,(R (R Z1901 u97 97) u103 103),Z2781,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4077,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1180 u95 95),(R (R Z2193 u47 47) u59 59),(R (R Z3094 u28 28) u59 59)⟩,⟨Z406,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u48 Z2331 48),Z3488⟩,⟨Z637,(R (R Z1630 u16 16) u31 31),Z2665,Z3756⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),(R u127 Z2843 127),Z3912⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4123,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1211,(R Z2222 u123 123),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R Z483 u2 2),(R u92 Z1429 92),Z2375,Z3561⟩,⟨(R u80 Z701 80),Z1792,Z2700,Z3794⟩,⟨(R Z1044 u17 17),(R (R Z2061 u103 103) u112 112),(R Z2907 u128 128),Z3937⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4162,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1236,Z2259,(R u63 Z3273 63)⟩,⟨Z536,Z1452,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3617⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1836 98),Z2739,Z3835⟩,⟨Z1076,Z2096,(R (R Z2959 u123 123) u125 125),Z4019⟩⟩⟩,⟨⟨⟨⟨Z88,Z4060,Z88,Z88⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z2998⟩,⟨(R Z323 u39 39),(R Z1286 u81 81),Z2311,Z3434⟩,⟨(R u92 Z611 92),Z1507,(R Z2641 u123 123),Z3704⟩,⟨Z960,(R u34 Z1910 34),Z2788,Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4108 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1186,Z2198,(R u92 Z3112 92)⟩,⟨(R u1 Z420 1),(R u92 Z1369 92),(R u48 Z2341 48),Z3496⟩,⟨Z652,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2679,Z3761⟩,⟨(R u82 Z1000 82),Z1955,Z2859,Z3916⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4130,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1215,(R u48 Z2229 48),(R (R Z3229 u94 94) u128 128)⟩,⟨(R Z509 u66 66),(R u92 Z1436 92),(R Z2379 u112 112),Z3579⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R (R Z1798 u97 97) u103 103),Z2719,Z3803⟩,⟨Z1053,Z2067,Z2912,Z3945⟩⟩,⟨⟨⟨Z244,Z4166,Z244,Z244⟩,Z1247,(R Z2271 u112 112),Z3321⟩,⟨Z547,(R (R Z1469 u31 31) u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3632⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1841 98),(R Z2750 u125 125),Z3854⟩,⟨(R u18 Z1089 18),Z2109,(R (R Z2964 u123 123) u125 125),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4064,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1158,(R u98 Z2157 98),(R Z3013 u114 114)⟩,⟨(R (R Z350 u79 79) u103 103),(R u18 Z1305 18),Z2320,Z3456⟩,⟨(R u15 Z621 15),Z1513,(R Z2645 u123 123),Z3722⟩,⟨(R Z964 u81 81),(R u34 Z1918 34),Z2795,Z3896⟩⟩,⟨⟨⟨Z174,(R (R Z4112 u39 39) u103 103),Z174,Z174⟩,Z1191,Z2207,Z3177⟩,⟨(R u1 Z426 1),(R (R Z1393 u95 95) u123 123),(R u48 Z2345 48),Z3524⟩,⟨Z664,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2690,Z3765⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u48 Z2028 48),Z2878,Z3924⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4154,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1223,(R u48 Z2236 48),(R u63 Z3265 63)⟩,⟨(R u15 Z518 15),(R u92 Z1440 92),(R u48 Z2446 48),Z3596⟩,⟨(R u80 Z814 80),(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61),Z3816⟩,⟨Z1063,Z2077,(R (R Z2933 u59 59) u61 61),Z3951⟩⟩,⟨⟨Z281,(R Z1256 u17 17),Z2276,Z3327⟩,⟨(R Z559 u79 79),Z1490,Z2610,Z3641⟩,⟨Z926,Z1872,Z2755,Z3863⟩,⟨(R u82 Z1108 82),(R Z2116 u97 97),Z2969,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4073,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1171,Z2170,Z3071⟩,⟨Z363,(R u82 Z1323 82),(R Z2327 u125 125),Z3463⟩,⟨(R u15 Z631 15),Z1526,Z2653,Z3738⟩,⟨Z970,(R u98 Z1936 98),(R Z2805 u114 114),Z3903⟩⟩,⟨⟨⟨Z184,Z4119,Z184,Z184⟩,Z1199,(R Z2217 u123 123),(R Z3200 u61 61)⟩,⟨(R u65 Z447 65),(R u92 Z1425 92),Z2363,Z3543⟩,⟨Z671,(R (R Z1768 u33 33) u39 39),(R Z2695 u114 114),Z3789⟩,⟨Z1027,Z2053,(R Z2884 u55 55),Z3930⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4158,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1227,Z2252,(R u63 Z3269 63)⟩,⟨(R u15 Z525 15),(R u92 Z1444 92),Z2488,Z3613⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),(R u98 Z1826 98),Z2732,Z3829⟩,⟨(R Z1070 u81 81),(R Z2088 u33 33),Z2946,Z3958⟩⟩,⟨⟨(R Z296 u66 66),Z1265,(R (R Z2297 u47 47) u61 61),Z3337⟩,⟨Z565,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3661⟩,⟨Z937,Z1887,Z2768,Z3873⟩,⟨(R u82 Z1121 82),(R u34 Z2125 34),Z2978,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1135,(R u34 Z2134 34),Z2994⟩,⟨(R u15 Z308 15),Z1280,Z2304,Z3385⟩,⟨(R u92 Z607 92),Z1503,Z2633,Z3690⟩,⟨Z951,(R (R Z1904 u97 97) u103 103),Z2782,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4078,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1181 u95 95),(R (R Z2195 u47 47) u59 59),(R (R Z3096 u28 28) u59 59)⟩,⟨(R u1 Z408 1),(R (R (R Z1364 u28 28) u31 31) u59 59),(R u48 Z2332 48),Z3491⟩,⟨Z643,(R (R (R Z1631 u16 16) u28 28) u31 31),(R Z2670 u50 50),Z3758⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),(R u127 Z2847 127),Z3913⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4127,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1212,Z2223,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R Z484 u2 2),(R u92 Z1430 92),(R Z2376 u112 112),Z3572⟩,⟨(R u80 Z712 80),(R (R Z1793 u97 97) u103 103),Z2706,Z3799⟩,⟨(R Z1048 u17 17),(R (R Z2062 u103 103) u112 112),(R Z2909 u128 128),Z3938⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4163,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1239,Z2265,(R u63 (R u48 Z3274 48) 63)⟩,⟨Z541,Z1453,Z2525,Z3618⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z2745,Z3837⟩,⟨(R u18 Z1077 18),Z2102,(R (R Z2960 u123 123) u125 125),(R (R Z4022 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4061,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3003⟩,⟨Z329,Z1288,Z2313,Z3437⟩,⟨Z618,Z1509,(R Z2642 u123 123),Z3706⟩,⟨Z961,(R u34 Z1911 34),Z2789,Z3885⟩⟩,⟨⟨⟨Z139,(R (R Z4109 u39 39) u103 103),Z139,Z139⟩,Z1187,Z2200,(R u92 Z3113 92)⟩,⟨(R u1 Z421 1),(R u92 Z1370 92),(R u48 Z2342 48),Z3505⟩,⟨Z653,(R u98 Z1735 98),Z2680,Z3762⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2011,Z2871,Z3917⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4131,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1217,(R u48 Z2230 48),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z512,(R u92 Z1437 92),(R Z2381 u112 112),Z3589⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1799,(R (R Z2721 u55 55) u61 61),Z3806⟩,⟨Z1057,Z2070,Z2920,Z3946⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4167,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1248,(R Z2272 u112 112),Z3323⟩,⟨Z548,(R (R Z1470 u31 31) u61 61),Z2594,Z3633⟩,⟨Z917,Z1850,(R Z2751 u125 125),Z3858⟩,⟨(R u18 Z1094 18),(R Z2112 u97 97),Z2965,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4067 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1161,(R u98 Z2160 98),(R Z3015 u114 114)⟩,⟨(R (R Z351 u79 79) u103 103),(R u18 Z1306 18),(R Z2323 u125 125),Z3458⟩,⟨(R u15 Z622 15),Z1515,(R Z2646 u123 123),Z3724⟩,⟨(R Z965 u81 81),(R u34 Z1922 34),Z2799,Z3900⟩⟩,⟨⟨⟨Z175,(R (R Z4113 u39 39) u103 103),Z175,Z175⟩,Z1192,Z2209,Z3196⟩,⟨(R u65 Z440 65),(R u92 Z1421 92),Z2354,Z3536⟩,⟨(R Z665 u79 79),Z1746,Z2691,Z3773⟩,⟨(R u82 Z1012 82),(R u48 Z2029 48),(R Z2880 u55 55),Z3925⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4155,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1224,(R u48 Z2240 48),(R u63 Z3266 63)⟩,⟨(R u15 Z519 15),(R u92 Z1441 92),(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3598⟩,⟨(R u80 Z815 80),(R u34 Z1810 34),Z2727,Z3817⟩,⟨Z1064,Z2080,(R (R Z2934 u59 59) u61 61),Z3955⟩⟩,⟨⟨Z287,(R Z1259 u17 17),Z2283,Z3328⟩,⟨(R Z560 u79 79),(R (R Z1494 u94 94) u95 95),(R (R Z2615 u55 55) u59 59),Z3642⟩,⟨Z934,(R (R Z1874 u33 33) u39 39),Z2756,Z3864⟩,⟨(R u82 Z1109 82),Z2117,Z2971,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4074,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1176 u95 95),Z2174,Z3085⟩,⟨(R u80 Z381 80),(R u92 (R u82 Z1329 82) 92),(R Z2328 u125 125),Z3464⟩,⟨(R u15 Z632 15),Z1606,Z2654,Z3739⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),(R u127 Z2834 127),(R (R Z3906 u39 39) u103 103)⟩⟩,⟨⟨⟨Z185,Z4120,Z185,Z185⟩,Z1200,(R Z2219 u123 123),(R Z3201 u61 61)⟩,⟨(R u65 Z449 65),(R u92 Z1426 92),Z2364,Z3553⟩,⟨Z681,(R (R Z1769 u33 33) u39 39),(R Z2696 u114 114),Z3791⟩,⟨Z1038,Z2056,Z2897,Z3934⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4159,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1228,Z2253,(R u63 (R u48 Z3270 48) 63)⟩,⟨(R u15 Z529 15),(R u92 Z1445 92),Z2499,Z3614⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),(R u98 Z1827 98),Z2733,Z3830⟩,⟨(R Z1072 u81 81),(R Z2089 u33 33),Z2947,Z3959⟩⟩,⟨⟨(R Z298 u66 66),Z1268,(R (R Z2299 u47 47) u61 61),Z3339⟩,⟨(R (R Z588 u16 16) u28 28),(R (R Z1498 u94 94) u125 125),Z2623,Z3663⟩,⟨(R Z940 u17 17),Z1898,(R Z2776 u50 50),Z3874⟩,⟨(R Z1126 u94 94),(R u34 Z2126 34),(R Z2989 u50 50),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4055,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1141,(R u34 Z2137 34),Z2995⟩,⟨(R u15 Z314 15),(R Z1282 u81 81),Z2306,Z3412⟩,⟨(R u92 (R u80 Z608 80) 92),Z1504,Z2636,Z3697⟩,⟨Z952,Z1905,Z2783,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4103 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R (R Z2196 u47 47) u59 59),(R Z3097 u28 28)⟩,⟨(R u1 Z411 1),(R (R (R Z1366 u28 28) u31 31) u59 59),(R u48 Z2333 48),Z3493⟩,⟨Z650,(R u92 (R u80 Z1649 80) 92),(R Z2673 u50 50),Z3759⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z1949 98),(R u127 Z2850 127),Z3914⟩⟩,⟨⟨⟨Z194,Z4128,Z194,Z194⟩,Z1213,(R u48 Z2224 48),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z486,(R u92 Z1432 92),(R Z2377 u112 112),Z3575⟩,⟨(R Z722 u94 94),(R (R Z1794 u97 97) u103 103),Z2707,Z3800⟩,⟨Z1051,Z2064,(R Z2910 u128 128),Z3939⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4164,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1242,Z2269,Z3317⟩,⟨Z542,Z1455,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3619⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),(R Z2747 u125 125),Z3848⟩,⟨(R u18 Z1081 18),Z2103,(R (R Z2961 u123 123) u125 125),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4062,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2152 98),Z3004⟩,⟨Z332,(R u18 Z1293 18),Z2315,Z3446⟩,⟨(R u15 Z619 15),Z1510,Z2643,Z3716⟩,⟨Z962,(R u34 Z1916 34),Z2793,Z3886⟩⟩,⟨⟨⟨Z141,(R (R Z4110 u39 39) u103 103),Z141,Z141⟩,Z1189,Z2201,(R u92 Z3117 92)⟩,⟨(R u1 Z423 1),(R u92 Z1375 92),(R u48 Z2343 48),Z3517⟩,⟨Z654,(R u98 Z1736 98),Z2681,Z3763⟩,⟨(R u82 Z1009 82),(R u48 Z2025 48),Z2872,Z3918⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4132,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1218,Z2233,(R u127 Z3260 127)⟩,⟨(R u15 Z513 15),(R u92 Z1438 92),(R u127 Z2420 127),Z3591⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u34 Z1800 34),(R (R Z2722 u55 55) u61 61),Z3810⟩,⟨Z1058,Z2074,Z2922,(R (R Z3949 u39 39) u103 103)⟩⟩,⟨⟨Z275,Z1251,(R Z2274 u112 112),Z3324⟩,⟨Z554,(R (R Z1471 u31 31) u61 61),Z2597,Z3635⟩,⟨Z922,Z1852,(R Z2752 u125 125),Z3860⟩,⟨(R u18 Z1095 18),(R Z2114 u97 97),Z2966,(R (R Z4038 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4068,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1167,(R u98 Z2163 98),(R Z3016 u114 114)⟩,⟨(R (R Z352 u79 79) u103 103),(R u92 (R u82 Z1316 82) 92),(R Z2325 u125 125),Z3460⟩,⟨Z628,Z1516,Z2647,Z3733⟩,⟨(R Z966 u81 81),(R u34 Z1924 34),(R Z2802 u114 114),Z3901⟩⟩,⟨⟨⟨Z176,Z4114,Z176,Z176⟩,Z1196,Z2211,(R Z3198 u61 61)⟩,⟨(R u65 Z443 65),(R u92 Z1423 92),Z2361,Z3539⟩,⟨(R Z666 u79 79),Z1754,Z2692,Z3774⟩,⟨Z1023,(R u48 Z2031 48),(R Z2881 u55 55),(R (R Z3928 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4156,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1225,(R u48 Z2241 48),(R u63 (R u48 Z3267 48) 63)⟩,⟨Z522,(R u92 Z1442 92),(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3602⟩,⟨(R u80 Z817 80),(R u34 Z1811 34),Z2729,Z3823⟩,⟨Z1065,Z2083,(R (R Z2935 u59 59) u61 61),Z3956⟩⟩,⟨⟨Z288,(R Z1260 u17 17),Z2285,Z3333⟩,⟨(R Z561 u79 79),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3644⟩,⟨Z935,(R (R Z1875 u33 33) u39 39),Z2761,Z3866⟩,⟨(R u82 Z1114 82),(R u34 Z2119 34),Z2972,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4075,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1177 u95 95),Z2185,(R Z3092 u59 59)⟩,⟨(R u80 Z388 80),Z1341,Z2329,Z3465⟩,⟨(R u15 Z633 15),(R (R Z1628 u28 28) u31 31),Z2655,Z3745⟩,⟨(R u18 Z974 18),(R u98 Z1938 98),(R u127 Z2837 127),Z3907⟩⟩,⟨⟨⟨Z186,Z4121,Z186,Z186⟩,Z1202,(R Z2220 u123 123),Z3220⟩,⟨(R u65 Z450 65),(R u92 Z1427 92),Z2365,Z3559⟩,⟨(R Z694 u16 16),Z1780,(R Z2697 u114 114),Z3792⟩,⟨Z1039,(R (R Z2058 u103 103) u112 112),Z2901,Z3935⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4160,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1229,Z2257,(R u63 Z3271 63)⟩,⟨(R u15 Z530 15),(R u92 Z1446 92),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3615⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),(R u98 Z1828 98),Z2736,Z3831⟩,⟨(R Z1074 u81 81),Z2091,Z2948,Z3960⟩⟩,⟨⟨Z300,Z1273,(R (R Z2300 u47 47) u61 61),Z3341⟩,⟨(R (R Z590 u16 16) u28 28),(R (R Z1499 u95 95) u125 125),Z2624,Z3665⟩,⟨Z948,(R (R Z1899 u97 97) u103 103),(R Z2778 u50 50),Z3875⟩,⟨Z1129,(R u34 Z2128 34),(R Z2990 u50 50),Z4049⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
