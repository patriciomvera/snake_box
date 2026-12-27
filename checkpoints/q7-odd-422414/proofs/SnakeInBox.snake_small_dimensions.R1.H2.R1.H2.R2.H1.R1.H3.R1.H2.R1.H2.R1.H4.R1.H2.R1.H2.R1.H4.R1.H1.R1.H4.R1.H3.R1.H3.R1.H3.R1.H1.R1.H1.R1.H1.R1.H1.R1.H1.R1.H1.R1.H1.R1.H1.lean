import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2501526 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12685025453) (lf 941365585509941392) (lf 105562780467216)) (node (lf 113811198713999) (lf 102816485367955) (lf 136903761928345) (lf 113811198713999)) (node (lf 963853893275631750) (lf 106115557187757) (lf 130307900137643) (lf 963853893275631750)) (node (lf 1482921) (lf 8560262142083443769480) (lf 136905574121688) (lf 1482921))) (node (node (lf 13355835527) (lf 97318524477583) (lf 5973385299) (lf 131951596797976)) (node (lf 97317584773257) (lf 30790016974886) (lf 5906235424) (lf 97317584773257)) (node (lf 972861642219094152) (lf 35738154827808) (lf 132507057873101) (lf 972861642219094152)) (node (lf 127005875364007) (lf 7315497035) (lf 3293443) (lf 127005875364007))) (node (node (lf 5033385995) (lf 62126769446953) (lf 48384350765078) (lf 131953073193006)) (node (lf 12013707411) (lf 66524279136281) (lf 127558852591782) (lf 12013707411)) (node (lf 88521223397525) (lf 56630151012359) (lf 132507057660081) (lf 88521223397525)) (node (lf 15637749897) (lf 43985767317518) (lf 3309867) (lf 15637749897))) (node (node (lf 95118293049483) (lf 132504104607913) (lf 5973401685) (lf 136352327729216)) (node (lf 954862087250813074) (lf 138001260109995) (lf 128108608430249) (lf 954862087250813074)) (node (lf 4362346525) (lf 5436416071) (lf 8121131093) (lf 4362346525)) (node (lf 129205167055019) (lf 5436465225) (lf 3162467) (lf 129205167055019)))) (node (node (node (lf 9799024774) (lf 15906349229) (lf 1728595) (lf 128652524994576)) (node (lf 927820697673220230) (lf 1482805) (lf 671770) (lf 927820697673220230)) (node (lf 1253401) (lf 106115557138589) (lf 1126029664987136202) (lf 1253401)) (node (lf 30239724216359) (lf 7181295691) (lf 7852630077) (lf 30239724216359))) (node (node (lf 7305658333200028598407) (lf 96768768688270) (lf 16443416787) (lf 136349911810076)) (node (lf 7674566190327676371080) (lf 100617327796375) (lf 1884387) (lf 7674566190327676371080)) (node (lf 3959660571) (lf 12953551024) (lf 131957302050988) (lf 3959660571)) (node (lf 1035923583082487942) (lf 15906480331) (lf 3244303) (lf 1035923583082487942))) (node (node (lf 11476770955) (lf 97318524526737) (lf 119311441748119) (lf 128655075131446)) (node (lf 12013756563) (lf 94300641405253634983526424) (lf 62129454243913) (lf 12013756563)) (node (lf 103914386137229) (lf 118211393167559) (lf 132506990543024) (lf 103914386137229)) (node (lf 32438747488267) (lf 122609573945543) (lf 3350935) (lf 32438747488267))) (node (node (lf 112711552868493) (lf 8855234388183685070992) (lf 8120901717) (lf 131955220676686)) (node (lf 47832447000599) (lf 1126003273486450858) (lf 1080992019110232232) (lf 47832447000599)) (node (lf 4362346513) (lf 7047094345) (lf 16443408564) (lf 4362346513)) (node (lf 1053944579064430763) (lf 5436448785) (lf 3309929) (lf 1053944579064430763)))) (node (node (node (lf 2617434119) (lf 26941189349391) (lf 5839151123) (lf 1245208)) (node (lf 1187857) (lf 12148170901) (lf 14832795804) (lf 1187857)) (node (lf 119307280507029) (lf 864795044384964764) (lf 1126029114627145898) (lf 119307280507029)) (node (lf 56628540203047) (lf 129206509478091) (lf 884796) (lf 56628540203047))) (node (node (lf 110511187435657) (lf 35737416622125) (lf 14564368533) (lf 1572928)) (node (lf 7674638256168252833928) (lf 100617260679318) (lf 57181517660198) (lf 7674638256168252833928)) (node (lf 102814874558611) (lf 178126521466952) (lf 62129722695761) (lf 102814874558611)) (node (lf 3825606697) (lf 14027432077) (lf 3244321) (lf 3825606697))) (node (node (lf 13624270987) (lf 132503030849705) (lf 122609976533143) (lf 126456320278586)) (node (lf 1220629) (lf 32989308665898) (lf 13282160193960348811304) (lf 1220629)) (node (lf 8117414157133615939732) (lf 127008023109831) (lf 7785431122) (lf 8117414157133615939732)) (node (lf 10994736874783114616842) (lf 999913480378728646) (lf 3293509) (lf 10994736874783114616842))) (node (node (lf 43433863553039) (lf 1466419) (lf 8120901657) (lf 136353804124246)) (node (lf 100615582834835) (lf 1548349) (lf 59930565173323) (lf 100615582834835)) (node (lf 106113677893777) (lf 15638012103) (lf 66527500640313) (lf 106113677893777)) (node (lf 3288703019) (lf 132505178595533) (lf 3285391) (lf 3288703019)))) (node (node (node (lf 11208302727) (lf 26391433494542) (lf 14363033811) (lf 113259898847256)) (node (lf 114908697059465) (lf 16443154581) (lf 5973352481) (lf 114908697059465)) (node (lf 119307817394325) (lf 35738221944865) (lf 7315742765) (lf 119307817394325)) (node (lf 127005338443943) (lf 113263389532298) (lf 3187075) (lf 127005338443943))) (node (node (lf 1812062219) (lf 62125695688721) (lf 1761367) (lf 1917034)) (node (lf 5570224147) (lf 66524279136309) (lf 128108608413863) (lf 5570224147)) (node (lf 102265051635850) (lf 14228750536) (lf 62129655578672) (lf 102265051635850)) (node (lf 11342766217) (lf 1695823) (lf 3309861) (lf 11342766217))) (node (node (lf 7453250302387237781643) (lf 106114751766673) (lf 972895731106496662) (lf 113262583201856)) (node (lf 99516339626131) (lf 103916399648939) (lf 132506789404873) (lf 99516339626131)) (node (lf 1318945) (lf 963883583378350214) (lf 2007157) (lf 1318945)) (node (lf 129204361732267) (lf 999913480378695822) (lf 3342663) (lf 129204361732267))) (node (node (lf 96216999387275) (lf 3691405331) (lf 136903762043081) (lf 131957099724906)) (node (lf 118209782161559) (lf 4362575925) (lf 58830449360938) (lf 118209782161559)) (node (lf 105563922071696) (lf 14027399305) (lf 66527433523256) (lf 105563922071696)) (node (lf 11879686315) (lf 132505178595473) (lf 83572547584016) (lf 11879686315))))) (node (node (node (node (lf 1138823) (lf 11879686285) (lf 1080978823360118928) (lf 113259361976336)) (node (lf 113811198697611) (lf 102816619585683) (lf 1117012018962530504) (lf 113811198697611)) (node (lf 963870386017198226) (lf 106115557187741) (lf 138004481728683) (lf 963870386017198226)) (node (lf 1482925) (lf 1663051) (lf 16712007896) (lf 1482925))) (node (node (lf 11208417415) (lf 96218744414351) (lf 7852466261) (lf 136349643374616)) (node (lf 114909770817673) (lf 30790016974870) (lf 1859683) (lf 114909770817673)) (node (lf 972865490711134344) (lf 35737886392352) (lf 132507057873069) (lf 972865490711134344)) (node (lf 127005338427527) (lf 7315529805) (lf 3326211) (lf 127005338427527))) (node (node (lf 5033517067) (lf 62125695639569) (lf 48384350666774) (lf 102266795671606)) (node (lf 10403111059) (lf 66524816023605) (lf 127008761233574) (lf 10403111059)) (node (lf 121506840682651) (lf 12027664488512367419398) (lf 132506789224625) (lf 121506840682651)) (node (lf 1400875) (lf 43985767284750) (lf 3326259) (lf 1400875))) (node (node (lf 112710479093899) (lf 132503030800529) (lf 5973401673) (lf 117661569302606)) (node (lf 954862087519248530) (lf 138001260109979) (lf 136905372803273) (lf 954862087519248530)) (node (lf 35736342700049) (lf 5973286983) (lf 8121131061) (lf 35736342700049)) (node (lf 129204361715851) (lf 7583965263) (lf 3309923) (lf 129204361715851)))) (node (node (node (lf 1543626759) (lf 15906218125) (lf 5839167571) (lf 131951059927056)) (node (lf 927837190414786698) (lf 4094107701) (lf 606234) (lf 927837190414786698)) (node (lf 31338296188951) (lf 106115557073053) (lf 1126029664987136170) (lf 31338296188951)) (node (lf 56628003282983) (lf 5302214667) (lf 950380) (lf 56628003282983))) (node (node (lf 84122371432583) (lf 96768768655502) (lf 14295916693) (lf 1425454)) (node (lf 7674638247921714299016) (lf 100617260679318) (lf 1917155) (lf 7674638247921714299016)) (node (lf 3959644179) (lf 12953551008) (lf 130307833036972) (lf 3959644179)) (node (lf 1035927981128999046) (lf 13758980237) (lf 3277079) (lf 1035927981128999046))) (node (node (lf 13624254603) (lf 132503030849709) (lf 122610110881943) (lf 131953610063926)) (node (lf 14161240211) (lf 94300641436780481642561560) (lf 62129454243881) (lf 14161240211)) (node (lf 121508719730837) (lf 127007486189767) (lf 132506722107568) (lf 121508719730837)) (node (lf 58827831894059) (lf 114912858267791) (lf 3178821) (lf 58827831894059))) (node (node (lf 918828892453707914) (lf 8855301943827497320592) (lf 5973385241) (lf 136353267253326)) (node (lf 47832446984211) (lf 1126003273486450842) (lf 1117020816129196200) (lf 47832446984211)) (node (lf 10625612834976674545680) (lf 7047159881) (lf 2039929) (lf 10625612834976674545680)) (node (lf 1053937981860438154) (lf 7583965257) (lf 3342697) (lf 1053937981860438154)))) (node (node (node (lf 4764917767) (lf 26941189316623) (lf 5839151123) (lf 100065759117336)) (node (lf 44532435656719) (lf 16443154611) (lf 14832730268) (lf 44532435656719)) (node (lf 88520954929289) (lf 1581121) (lf 1941613) (lf 88520954929289)) (node (lf 56628003266567) (lf 113813212455051) (lf 2056415) (lf 56628003266567))) (node (node (lf 900812294115631238) (lf 35737416622121) (lf 16443482325) (lf 1687630)) (node (lf 1204243) (lf 12282282134) (lf 57181517430822) (lf 1204243)) (node (lf 102814874558603) (lf 1679561) (lf 62129722499121) (lf 102814874558603)) (node (lf 7046832169) (lf 15906611405) (lf 3178789) (lf 7046832169))) (node (node (lf 11476885643) (lf 106114751783057) (lf 999917878962176198) (lf 128655343566906)) (node (lf 86321931657363) (lf 32989308665882) (lf 13282196222757367775272) (lf 86321931657363)) (node (lf 8117414157133615939724) (lf 118211393151111) (lf 7785431090) (lf 8117414157133615939724)) (node (lf 10994736881380184383498) (lf 8191291231262545068174) (lf 3342661) (lf 10994736881380184383498))) (node (node (lf 43433863536651) (lf 3691421747) (lf 103972048106303450790821912) (lf 128658296356966)) (node (lf 118207768879251) (lf 35738222026781) (lf 59380809351242) (lf 118207768879251)) (node (lf 106113677861009) (lf 13490512009) (lf 66528238960728) (lf 106113677861009)) (node (lf 4094009387) (lf 114912858316945) (lf 3252619) (lf 4094009387)))) (node (node (node (lf 13355786375) (lf 25841342136334) (lf 14228807826) (lf 117657945423896)) (node (lf 97317584773263) (lf 1098981675319574676) (lf 720976) (lf 97317584773263)) (node (lf 720660063086346376) (lf 35737953509409) (lf 7584194637) (lf 720660063086346376)) (node (lf 100616656707719) (lf 128656552321162) (lf 3195139) (lf 100616656707719))) (node (node (lf 2885804043) (lf 35737416605713) (lf 48934106587159) (lf 1966192)) (node (lf 3422773267) (lf 35737953558569) (lf 127558852821190) (lf 3422773267)) (node (lf 102264984453258) (lf 1630279) (lf 62129655382064) (lf 102264984453258)) (node (lf 15637749927) (lf 44535523106831) (lf 3326245) (lf 15637749927))) (node (node (lf 86321394720907) (lf 132504104607917) (lf 999917878962077846) (lf 126456722931776)) (node (lf 99516339658901) (lf 138001394393267) (lf 132506789404841) (lf 99516339658901)) (node (lf 2214830105) (lf 1035941177416278150) (lf 991349) (lf 2214830105)) (node (lf 102815948431499) (lf 999912930287337614) (lf 3162443) (lf 102815948431499))) (node (node (lf 113809185431691) (lf 11289668611578937106450) (lf 119311441666201) (lf 136355146301546)) (node (lf 118209782145171) (lf 4362575917) (lf 130307900334251) (lf 118209782145171)) (node (lf 105563922038928) (lf 15638143177) (lf 136905574121688) (lf 105563922038928)) (node (lf 12684992683) (lf 132505178579089) (lf 1179664) (lf 12684992683))))) (node (node (node (node (lf 1204359) (lf 15906250925) (lf 1080978823360086160) (lf 117657408552976)) (node (lf 113811198697607) (lf 100067639189650) (lf 977398781112287384) (lf 113811198697607)) (node (lf 963870386017198214) (lf 103916399665309) (lf 129207851638955) (lf 963870386017198214)) (node (lf 12081004712) (lf 5302231115) (lf 16846250171) (lf 12081004712))) (node (node (lf 13355901063) (lf 792729753094504590) (lf 14564368595) (lf 1277980)) (node (lf 114910844690577) (lf 30790016876566) (lf 7181492323) (lf 114910844690577)) (node (lf 972865490711117960) (lf 106115557105825) (lf 132507057627309) (lf 972865490711117960)) (node (lf 127005875298439) (lf 14027432139) (lf 3350935) (lf 127005875298439))) (node (node (lf 9597722763) (lf 62126769446929) (lf 47834259308566) (lf 105565330604086)) (node (lf 12013723795) (lf 66524816023593) (lf 1908841) (lf 12013723795)) (node (lf 103914386186389) (lf 12027736546106405347334) (lf 132506990739664) (lf 103914386186389)) (node (lf 32438747504683) (lf 43435675926542) (lf 3211577) (lf 32438747504683))) (node (node (lf 95118293082253) (lf 132504104607889) (lf 8120901719) (lf 126457662455886)) (node (lf 1237015) (lf 138001260044443) (lf 136905372803241) (lf 1237015)) (node (lf 2214797329) (lf 7047028807) (lf 136905641074869) (lf 2214797329)) (node (lf 129205167022219) (lf 5436465169) (lf 3342691) (lf 129205167022219)))) (node (node (node (lf 2617368583) (lf 8707709976289488486540) (lf 696403) (lf 136349106503696)) (node (lf 927837190414786694) (lf 7852204085) (lf 5503533082) (lf 927837190414786694)) (node (lf 48932092846103) (lf 864795044787683500) (lf 1062978719843958954) (lf 48932092846103)) (node (lf 56628540153895) (lf 7181262859) (lf 7785513020) (lf 56628540153895))) (node (node (lf 92919001325703) (lf 96218677297294) (lf 14832836821) (lf 1490998)) (node (lf 7674638256168252850316) (lf 12282380454) (lf 1892455) (lf 7674638256168252850316)) (node (lf 3959644171) (lf 106115489988768) (lf 131957301805228) (lf 3959644171)) (node (lf 1384489) (lf 14832771277) (lf 3244315) (lf 1384489))) (node (node (lf 10403045515) (lf 106114751783081) (lf 119311441649815) (lf 136351656640566)) (node (lf 14161436819) (lf 1531963) (lf 66527500755017) (lf 14161436819)) (node (lf 6936696433977169445004) (lf 113812943986823) (lf 7852548179) (lf 6936696433977169445004)) (node (lf 58827026554891) (lf 122609573945487) (lf 3195205) (lf 58827026554891))) (node (node (lf 1171471) (lf 8855301943827497287824) (lf 8120901705) (lf 128657222615126)) (node (lf 47832446984199) (lf 1126003273486385306) (lf 1117024664621220008) (lf 47832446984199)) (node (lf 88521223381137) (lf 14027399367) (lf 66528306077753) (lf 88521223381137)) (node (lf 1053944578930204810) (lf 5436416017) (lf 3244397) (lf 1053944578930204810)))) (node (node (node (lf 4765048839) (lf 26391433527334) (lf 679955) (lf 102264782405656)) (node (lf 44533509529617) (lf 12685058197) (lf 14967038159) (lf 44533509529617)) (node (lf 119307817394327) (lf 35738222010417) (lf 7584194667) (lf 119307817394327)) (node (lf 100617059377319) (lf 129206375243915) (lf 2048222) (lf 100617059377319))) (node (node (lf 900812294652502150) (lf 35737416622097) (lf 14832803989) (lf 1753174)) (node (lf 1812127763) (lf 100617260679318) (lf 56631426072614) (lf 1812127763)) (node (lf 85772310036618) (lf 1745097) (lf 62129454063665) (lf 85772310036618)) (node (lf 7046897705) (lf 15906480269) (lf 3195173) (lf 7046897705))) (node (node (lf 13624369291) (lf 132504104607919) (lf 8191327264458147414166) (lf 131953878499386)) (node (lf 99516071190675) (lf 32989308600346) (lf 13282196226605859799080) (lf 99516071190675)) (node (lf 8117414155484147122316) (lf 127007486173319) (lf 7785300018) (lf 8117414155484147122316)) (node (lf 102816082665643) (lf 936862535504150670) (lf 3162439) (lf 102816082665643))) (node (node (lf 43433863536647) (lf 32439284424723) (lf 136903762043093) (lf 131956831289446)) (node (lf 100615582834823) (lf 4362575931) (lf 59380809351210) (lf 100615582834823)) (node (lf 88521156264080) (lf 14564335817) (lf 66528238960696) (lf 88521156264080)) (node (lf 7315234859) (lf 132505178595529) (lf 3187075) (lf 7315234859)))) (node (node (node (lf 10134610055) (lf 97318524510375) (lf 14363025554) (lf 126454038577176)) (node (lf 114909770817679) (lf 1499191) (lf 720928) (lf 114909770817679)) (node (lf 7969714099905612644488) (lf 35738154893360) (lf 7584194605) (lf 7969714099905612644488)) (node (lf 127005875314855) (lf 1679437) (lf 3227907) (lf 127005875314855))) (node (node (lf 5033287691) (lf 62126769446957) (lf 48934106488855) (lf 2031736)) (node (lf 5570256915) (lf 35737953558553) (lf 127558852821158) (lf 5570256915)) (node (lf 1286173) (lf 47834058006599) (lf 62129386946608) (lf 1286173)) (node (lf 11879653513) (lf 43435743043599) (lf 3162411) (lf 11879653513))) (node (node (lf 95117487743115) (lf 132503030833297) (lf 999917328870719638) (lf 128655746220096)) (node (lf 117108525703317) (lf 138001394393259) (lf 136904835915977) (lf 117108525703317)) (node (lf 35736342732817) (lf 1035945575462789254) (lf 958549) (lf 35736342732817)) (node (lf 129205167038635) (lf 1712209) (lf 3211609) (lf 129205167038635))) (node (node (lf 96216999387271) (lf 102816619602099) (lf 136903762043033) (lf 136355548954736)) (node (lf 118209782145159) (lf 4362575901) (lf 138004616011979) (lf 118209782145159)) (node (lf 160532187676712) (lf 14564270217) (lf 16712106216) (lf 160532187676712)) (node (lf 11611234445) (lf 132505178546321) (lf 95667175669776) (lf 11611234445))))) (node (node (node (node (lf 1204363) (lf 12684992653) (lf 1080978823225868432) (lf 126453501706256)) (node (lf 783705509597364358) (lf 102266662445202) (lf 671818) (lf 783705509597364358)) (node (lf 963870385950048390) (lf 103916399599773) (lf 138004481532075) (lf 963870385950048390)) (node (lf 1368103) (lf 7181279307) (lf 16846241978) (lf 1368103))) (node (node (lf 13356032135) (lf 96768768688294) (lf 14832804051) (lf 113260167282716)) (node (lf 6493974569610265067656) (lf 30239925518358) (lf 194620672491619) (lf 6493974569610265067656)) (node (lf 1269787) (lf 106115489988768) (lf 131957302051020) (lf 1269787)) (node (lf 819750800968704134) (lf 14832738507) (lf 3211535) (lf 819750800968704134))) (node (node (lf 10403029131) (lf 106114751783085) (lf 119311441748167) (lf 126456051843126)) (node (lf 14161207443) (lf 66524816023577) (lf 66528037642343) (lf 14161207443)) (node (lf 121508719763613) (lf 12027736550504451858438) (lf 132506990739632) (lf 121508719763613)) (node (lf 58827026571307) (lf 114912858300559) (lf 3309881) (lf 58827026571307))) (node (node (lf 112710479126669) (lf 8855301943827497320616) (lf 5973401625) (lf 128656685744206)) (node (lf 30238247673875) (lf 846779546229620890) (lf 136904835670185) (lf 30238247673875)) (node (lf 4362346521) (lf 5973352521) (lf 16645005524) (lf 4362346521)) (node (lf 837765199746654346) (lf 7583965261) (lf 3211625) (lf 837765199746654346)))) (node (node (node (lf 4764852231) (lf 1433647) (lf 712787) (lf 85772107743256)) (node (lf 927837190347636870) (lf 12685058227) (lf 14832795852) (lf 927837190347636870)) (node (lf 84122774184073) (lf 851282596235411612) (lf 1126029664986939562) (lf 84122774184073)) (node (lf 30239724199943) (lf 12175328513094859710474) (lf 950332) (lf 30239724199943))) (node (node (lf 92919001391241) (lf 1450033) (lf 16443449557) (lf 1523770)) (node (lf 7674638256168252850312) (lf 12282380438) (lf 57181517660230) (lf 7674638256168252850312)) (node (lf 10404224881745549475850) (lf 12953452704) (lf 1974385) (lf 10404224881745549475850)) (node (lf 3825541159) (lf 15906513101) (lf 3178785) (lf 3825541159))) (node (node (lf 11476787339) (lf 97318524493969) (lf 118211661586583) (lf 117660227125306)) (node (lf 7748434236364146507923) (lf 32439015923739) (lf 66527500754985) (lf 7748434236364146507923)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 7852417075) (lf 8117288054694580748428)) (node (lf 10994520702001000833034) (lf 122609439694991) (lf 3227973) (lf 10994520702001000833034))) (node (node (lf 25839664226311) (lf 8855301943827363070096) (lf 5973286937) (lf 131955757547606)) (node (lf 10256777027746147745798) (lf 1126002723126591642) (lf 1925227) (lf 10256777027746147745798)) (node (lf 106113677893785) (lf 14564270279) (lf 66528305946681) (lf 106113677893785)) (node (lf 1417261) (lf 7583965201) (lf 3309933) (lf 1417261)))) (node (node (node (lf 9597689991) (lf 26391433527310) (lf 118211795902611) (lf 105563317338136)) (node (lf 114908697059469) (lf 16443220149) (lf 14967029966) (lf 114908697059469)) (node (lf 119307280507017) (lf 35738222010401) (lf 7315742797) (lf 119307280507017)) (node (lf 96218610196615) (lf 129206509461643) (lf 3162371) (lf 96218610196615))) (node (node (lf 1138699) (lf 62126769446959) (lf 16443416725) (lf 1884262)) (node (lf 3422740499) (lf 35737953558581) (lf 128108608643271) (lf 3422740499)) (node (lf 102265051635858) (lf 1745101) (lf 62129655578704) (lf 102265051635858)) (node (lf 11879653543) (lf 8707854109071898132620) (lf 3227941) (lf 11879653543))) (node (node (lf 13624500363) (lf 132503030849681) (lf 999917878962176150) (lf 136351925076026)) (node (lf 117108257235091) (lf 32438948806682) (lf 136905372803303) (lf 117108257235091)) (node (lf 8117414157133615890572) (lf 127008023044231) (lf 6577340466) (lf 8117414157133615890572)) (node (lf 96218878664843) (lf 999913480378728590) (lf 3211591) (lf 96218878664843))) (node (node (lf 9961593089371192508422) (lf 3959873587) (lf 119311441764505) (lf 136354877866086)) (node (lf 118207768879239) (lf 4094124061) (lf 59380809154602) (lf 118207768879239)) (node (lf 105563922071704) (lf 15638077641) (lf 66528238829624) (lf 105563922071704)) (node (lf 7315365933) (lf 114912858284177) (lf 3219847) (lf 7315365933)))) (node (node (node (lf 11208351879) (lf 97318524510351) (lf 1744981) (lf 128653061865496)) (node (lf 114910844559501) (lf 31339772796967) (lf 655392) (lf 114910844559501)) (node (lf 972865490711134356) (lf 35738154893344) (lf 13429734148749316948012) (lf 972865490711134356)) (node (lf 100617059360903) (lf 5436448843) (lf 3260675) (lf 100617059360903))) (node (node (lf 2885902347) (lf 35737416572945) (lf 48384350765126) (lf 105564793733166)) (node (lf 10403094675) (lf 66524816023607) (lf 1044962122311188646) (lf 10403094675)) (node (lf 270233571774644244) (lf 56630687948871) (lf 132507057856721) (lf 270233571774644244)) (node (lf 15637815465) (lf 43985767317574) (lf 3244331) (lf 15637815465))) (node (node (lf 112709673787531) (lf 106114751733905) (lf 1777753) (lf 131954281152576)) (node (lf 117110136348821) (lf 138001394393243) (lf 136904835915945) (lf 117110136348821)) (node (lf 2214830097) (lf 1646665) (lf 958517) (lf 2214830097)) (node (lf 102816082649227) (lf 5436465229) (lf 3318163) (lf 102816082649227))) (node (node (lf 113809185431687) (lf 100617462112403) (lf 136903762026649) (lf 113809185431687)) (node (lf 819738705199775878) (lf 106115557187765) (lf 138004616011947) (lf 819738705199775878)) (node (lf 1417385) (lf 15638012041) (lf 16712106200) (lf 1417385)) (node (lf 15906218155) (lf 1080978823360118984) (lf 100065222246416) (lf 15906218155))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18fe11c82450c7d 0x18fc2fe82370c01 0x18061f183be8bfb 0xf5a31fc3750671) (w 0x187233fc3db06da 0x11c4310468188e2 0xfcc1eb46838cfa 0x19de34086768d0b)) (q (w 0x15ca340c47b0671 0xfbc3034687898e 0xfbc2fd46078cea 0x13b2345c63b0d13) (w 0x741ec468d8376 0x1a461d2863e8d1f 0xfdc19c469387b2 0x78411643f787e6))) (q (q (w 0x1a5e0c882148d2b 0x1a6607a819f0565 0x18ba34dc2370645 0xaba34ec62b03c2) (w 0x3dc22d469f81ca 0x1a4e34983da8d43 0x18bc351c1cb042d 0xafc15046a58c56)) (q (w 0xdc425c84ea8d4f 0x1aae17a831c8d53 0x1ab62a583af0a8d 0x1abe1b6837508b5) (w 0x12f2348c4250d21 0x11f42c146b18342 0x1ad6130832e8d67 0x16ec19885a50ba5)))) (q (q (q (w 0x1ae61a883d08d6f 0x18b2340c4770d01 0x1c09b46bb84ee 0x75c11441378272) (w 0x1af6123832c8273 0xa9a35fc4650c79 0x11f42bf46c184ee 0x1b160df857c8d87)) (q (w 0x612363c24d0309 0x172c19846c9848e 0x5f42d285ba8d97 0x16ee12686c88b4b) (w 0xc0419481f905d1 0xbac02982e88d93 0x1b3e0ef80088d9b 0x1b462c281e10a1d))) (q (q (w 0xb4a369c2550651 0x103c24446d584ee 0x1b6604183d88daf 0x21a36dc25b0659) (w 0x1b761ec83d100a2 0x16ec36fc28f0559 0x68426046e18342 0x1b960d0822c8dc7)) (q (w 0xf641eb835d00ae 0xbf419046e78106 0x1bae26384b28dd3 0x38a376c4a50c71) (w 0x77c11446ef8522 0x105c22b46f18106 0x13aa37ac4770de7 0x1bde2a4854706ee))))) (q (q (q (q (w 0x8aa37cc293050d 0xba237dc195049a 0xaba37ec2ff04fa 0x152a37fc0f10506) (w 0x101a380c37506f6 0xf641ed8375074a 0x7ec104850e8e07 0xcd419b84068e0b)) (q (w 0x1c261aa83d88e0f 0x1c2e17b81cb05a9 0xe6a386c2350645 0xf641ed870f874a) (w 0x12402780a68e23 0x151c1d7852a8e27 0x156c2c747158a96 0x70c13882e88e2f))) (q (q (w 0x1c6e2fa85968e33 0x1c760be80010b66 0x15da38fc1c7039a 0x156c31e472188e2) (w 0x1c960e5821a8e47 0x165e2cc85970001 0xf622ccc36d06b9 0x156c2aa4727804a)) (q (w 0x16641eb472984ee 0x7e40f6459987b6 0x1cb613b82a28e57 0x1cbe15e82bf0c45) (w 0x604130830f0651 0x8b4315473182fe 0x1cd61fa83388e67 0x1c8239bc5130b21)))) (q (q (q (w 0x64425a47218582 0x1cee289858c8e73 0x1cf602780510a21 0x14f239fc1e10451) (w 0xafc318474187de 0x1d1626283808e87 0x1d1e0fd82010451 0xf623a4c1b70451)) (q (w 0x1314257474b87ea 0x176e2fa85da8e9b 0x8dc32082350c15 0x14542c84641841e) (w 0x115c1b7835a8e9f 0x145429d475188ba 0x1d561a883da8ea7 0x1d5e011802708b9))) (q (q (w 0x115c3acc42d0671 0x9ba357c3ad0d5e 0x1a4422d475b8306 0x15240df84ea8d23) (w 0x10bc19c475d8a8a 0x1d8602a839a8ebf 0xad23b1c35308b9 0x5fc135476584e2)) (q (w 0x13142c1426b84da 0x1d9e0f1822c84db 0xcc4000871b0b95 0x1c6e065841a8b97) (w 0x116c3b4c4250835 0x1db6010876b88ba 0xcaa35bc6b702f9 0xd623b7c32f0402)))))) (q (q (q (q (q (w 0xcdc249477186de 0xfbc25044918922 0x1a8634086a08927 0x15da3b9c27f055d) (w 0xe2c2e547758ab6 0xbf418f4385870a 0x1dde1d9852a8717 0xb3e27c82cf0aad)) (q (w 0x13ca3bcc2610a8d 0x135c2a5477b8a2a 0x1dfe0b7832a8efb 0x102e208840b0b95) (w 0xba23c0c4c50a95 0x11723c1c293052e 0x8b23c2c49506a2 0x7c36e47498e92))) (q (q (w 0x1341eb46dd87b2 0xc642c8478780aa 0x67426d84bc8f13 0x1e361f084a08f17) (w 0x6a23c7c25f065d 0x66c1594791836e 0x1e56181877e8f27 0x46a2e9c5d30661)) (q (w 0x9422b47978056 0x841e8479988a6 0xbdc169479b87ae 0x1e641ad84528f3b) (w 0xf443cd835c8f33 0x1e861f1853a8f3f 0xab415780230351 0x1e9626384ae8f47)))) (q (q (q (w 0xcc23d3c4df0b05 0x9c1ac45cf8b9e 0x130a3d4c4bb097a 0x1a3426147ab86aa) (w 0x135c2bd468d8976 0x1ebe00f83d88f5b 0x13a23d8c3910f3d 0x174419847b38376)) (q (w 0x1ed61fd85488ba3 0x142c28480570731 0x1ee609384888f6f 0x15123ddc35108a5) (w 0x8c15647bd89ae 0x30437747bf855e 0x1ae624a86b88ddf 0x1d8a37ac0f30de9))) (q (q (w 0x3d43c94763892a 0x16862d080008f27 0x22d1c5a30001 0x1674000459b8b36) (w 0x62cf80008b3b 0x5f22cfc5b302f9 0x16dc0be45b38b6a 0x5f62dc817c8b6b)) (q (w 0x1782198c5cd0661 0x17d42ea45b78bea 0x16f62fa85bc8b73 0x16ca2cdc5f70b35) (w 0x17dc19845b38bee 0x16762f9859c8663 0x173a2dac5f30b69 0x17c400045cd8be6))))) (q (q (q (q (w 0x16862ef85a08003 0x170a2e7c5df0ba1 0x17242d145c38b92 0x17260dd86a88b47) (w 0x1e722e8c0030dcd 0x640d445d58252 0x17861d985488bbf 0x7aa2f8c05303d5)) (q (w 0x32c17782eb03f6 0x1441cd45f3800e 0x14aa2fac3d907a2 0x17de2a2854b040a) (w 0xcb2354c2fb0b49 0x168c2f246e78616 0x1f0602781ea8f3b 0x223e1c25b0309))) (q (q (w 0x115a3e2c0fb01fa 0x6dc15647c781f2 0x1f2e20a83848f93 0x162a3e6c5150b15) (w 0x13c6243855109e2 0x12223e7c1290911 0xbdc2c785d50a9e 0xbf42c7454f8252)) (q (w 0xca23e8c55b0bab 0x3a422047d3845e 0x1f5e00f80088fab 0x17a23ecc5590aa1) (w 0x173c2f745e98b9e 0x7de0fb85ef8a3e 0x1f6e2d985e709a1 0x1a1a3cec79d094d)))) (q (q (q (w 0x146c35b47dd8ab6 0x804134451d8a3a 0xcaa35bc32f0656 0xc0419647df85e2) (w 0x135c3d447e184b6 0x1f962ac857e8fc7 0xbd419047e78b1e 0x1fae1c484868fd3)) (q (w 0x126a1a3c00f068d 0x31c20d47ed87c6 0x147a3f7c45b08a6 0x136425d451f8bda) (w 0x1fc62c285948bdb 0x1fce1b8836d0a89 0x1fd62a483770a8d 0xd1e1e08347077d))) (q (q (w 0x116a3fbc2650a95 0x67415947f981f2 0x1ff618481848ff7 0x5c43ffc265065d) (w 0x200e1d580a89003 0x1f32402c5a50bd5 0x1bbc09048078ab6 0x130c1b884bc9013)) (q (w 0x20361ab845a9017 0xbb4407c28f0509 0x4cc176481185de 0x2240ac1e51027) (w 0x10fa40bc0f701e6 0x15bc2c74819867e 0x17ce06685f29037 0x147416282410639))))))) (q (q (q (q (q (q (w 0x16442c785630ac2 0xc040ee82ec903b 0xcd41a787ee903f 0xccc26c85f69043) (w 0x208e204855489b3 0x7462da85bf03a1 0x134a412c3e3093d 0xc6c15045e98bd2)) (q (w 0x12ec01381a6904f 0x117c2bf4829897a 0x1422416c49d1057 0x138c19c482f8a42) (w 0x11e423a83389063 0x20d602981e69067 0x126a41bc4dd0975 0xdbc3d4483988c2))) (q (q (w 0x11fc19c483b8976 0xa4c2b4483d8902 0x210622f849c907f 0x18fa421c4d70b05) (w 0x160a31fc42d075a 0x15a42bf484589c6 0x212617a831e908f 0x212e22d84b90565)) (q (w 0xa12426c0f90b06 0x213e17482ed0192 0xacc21484b908b1 0x214607c85830afe) (w 0x214e182827d05d5 0x160a42ac2970ad1 0xbc091485789ca 0x13a40c0856890b3)))) (q (q (q (w 0x2176251850a90b7 0x20623e5c40d0f95 0xdd426c4819881e 0x217e03280a689b3) (w 0xce2430c3010651 0xd4425d48638a42 0x219e2b2857e90cb 0x1a3e1a9868f08b5)) (q (w 0x22434c07b07b5 0x21b603f886b80f6 0xe3e36585db071d 0x176e27284d70351) (w 0x1b2e291825d0a91 0xbaa3eac4670fa9 0x154a437c293052e 0xd12438c55f04e6))) (q (q (w 0x21ce220843f0026 0xd2619a83490fdd 0x20ba43ac04f07ad 0x35c067482f8722) (w 0x8f412085a490ef 0x133c0c684b0847b 0x133e19d84ae831b 0x14e243cc01f034d)) (q (w 0x15f419484c5045e 0x21f61d3875890f7 0x1a1243fc0fb08ad 0xea42a246858722) (w 0xfc426b86b91103 0x22161c883d09107 0x17da39ac3f10e69 0x221e19c83f509c6))))) (q (q (q (q (w 0x120a3d8c3330f61 0x17da444c333066e 0x136c3bc45f79102 0x22061b484ae8ef3) (w 0x1302445c1a50f55 0x1e12446c1a506aa 0x31c3dd488f8ed2 0x22461a8849508b6)) (q (w 0x224e06580c30f09 0x225625d837b0d19 0x69a41bc34b106d 0x14d41914897836e) (w 0x110244cc4a10af2 0x103c21f489b881e 0x227e2078486913b 0x1512450c2710559))) (q (q (w 0x12ea451c3390766 0x10cc42a48a589ae 0x229e2bf832b10ab 0x15f4454c42f0ad1) (w 0xdec0df84ec9157 0x8c0638008915b 0x22c61a9845a915f 0xbba459c2c70c99)) (q (w 0xfcc1cd48b583c2 0x109434948b787b6 0x22e63b1835308b6 0x22ee16182f9063d) (w 0xbe418f828d0b1d 0x8c4119859e917b 0x8c4119817c917f 0xbb414782ee9183)))) (q (q (q (w 0x7c11088969187 0x231603e822a912f 0x8a2463c2570451 0x92c11445418a82) (w 0x232e04183da9193 0x23363a481ab0459 0x1cae115872b0459 0x12f2467c2570455)) (q (w 0xea41cc48d18332 0xcaa1ccc5110a16 0x4c40a848d38612 0x235e040822a91ab) (w 0x235246cc30b0ff9 0x2fc0ab48d581b2 0x6ec0d548db82a6 0x237e0cc822691bb))) (q (q (w 0xc04470c2ff0309 0xbb406482e891c7 0x239e100854891cb 0x130a474c1870459) (w 0x57c31248eb8956 0xd4c03f83d291db 0x23be17e862487a7 0x216e2c1885b0afd)) (q (w 0x116a478c2930509 0x1002457c453115e 0x31400448f3874a 0x6ac0bf81ec91eb) (w 0x2334029872b119a 0x1c3e38783d891ef 0x1fba348c69107b1 0x7cc38e48f98e0e)))))) (q (q (q (q (q (w 0x23f60d082b291f7 0x12ec26181bb034d 0x240613b82a091ff 0x116a481c0d3023d) (w 0x24161a98763084a 0x472483c3510985 0xd4447f490986e6 0x60414382ae9217)) (q (w 0x1c72486c2b30352 0x1552487c1930316 0x131429c491184ee 0x12a428649138b06) (w 0x16f62de859e922b 0x1e1248bc3ad080d 0x1a461a887550d22 0x14b23c2c25b10c1))) (q (q (w 0x8426149198412 0x156c2ba4021803e 0x247611a87e89237 0xb44450c1871141) (w 0xd343a5491f842a 0x248626b84bc8e97 0x23aa3c0c3dd0f01 0x1c04431492386aa)) (q (w 0x1d960c3876490c7 0x15ea492c4b90351 0xdc41ae457b8e9a 0x249e14782868e9b) (w 0x154a494c36f06b9 0x138c2a2492b894a 0x142c1d485108a8b 0x18cc03885fa925b)))) (q (q (q (w 0x24c619f83c2925f 0x1802499c5230a15 0x18ec31b8633067e 0xf8c1e046018c6a) (w 0x142c48c82ec926b 0xbd41684919925a 0x17062d085c0926f 0x1343eb4939839e)) (q (w 0xb9a3ebc229044e 0x23943eb493b850a 0x24fe0ea893d85da 0xa24a0c7230ae9) (w 0x202c1ac494386aa 0xd6c19a841a928b 0xfbc334494788b6 0x1da44a3494987ca))) (q (q (w 0x18a4238860e928f 0xcdc20085488c1f 0x253606682869297 0xefa4a7c4ab0979) (w 0x67c15a49518712 0xe662c2839892a7 0x24ea4aac58503d5 0x191a4abc2e7018a)) (q (w 0xbfc1954959894a 0xe660f0839892b7 0x12fa4aec1e10a21 0x145431c495f8956) (w 0x65e0cb88c492c3 0x7540ef8009030a 0x1f403c8008918b 0x2316462822912c7))))) (q (q (q (q (w 0x8aa4a7c585129d 0x23d44b2c01d0046 0x25a615982ad12cf 0x24ca4b5c24b0309) (w 0xdec3d9496d83b2 0x160a4b7c57d0afe 0x15a421783350f66 0xccc20247b392de)) (q (w 0x106c22c44038806 0x100619b8400880b 0xa5c3c1805305d5 0x14e24b8c5930526) (w 0x98c0c24973898e 0xc408e497584ba 0x16e62dc859e92ef 0x154a4bcc4d70a8d))) (q (q (w 0x103c2ab497b8dda 0x25fe376863692fb 0xce24c0c3890915 0x141ad43fd87fa) (w 0x14da4c1c41b0fde 0x14de31d86390a2a 0x12f24c2c1cb09e9 0x2041eb498789be)) (q (w 0x11942c1863c9313 0xaf4191498b88be 0x129425a498d82ce 0x2646094848a931f) (w 0x188a4c9c37709d9 0x186a311c46508ce 0x11c4308461b88e2 0x265e126832e932b)))) (q (q (q (w 0x8a24a6c2931299 0x26661bb84e90a86 0x186e311861b0ce1 0x2aa311c2930559) (w 0x1bb4258499b86fe 0x267e07d8008933b 0x268622983710f31 0x252e2b484e31295)) (q (w 0x89a4d1c4670c3d 0x10a420d49a5809e 0xab40628286934f 0x119431a49a98566) (w 0x26964d2822a9357 0x218a3e1c2610f85 0x160c38a857d085e 0x26a416d82ac90c7))) (q (q (w 0x6fc0dd822a935b 0x1d344cc83d8935f 0xccc1cd867e8e9b 0x26c627287149333) (w 0x26ce22983710b05 0x17a24dac33f0885 0xc0c195433d867a 0x26de0b485fa8bd3)) (q (w 0x12742bb83170b1d 0x26ee025806a9373 0x6124dec5650671 0x270612c89bf84be) (w 0xa6a4e1c0db0249 0x163c06882710ab2 0x34617b813f05a6 0x207a09fc83d1385)))))))) (q (q (q (q (q (q (q (w 0x12543aa481f8b0a 0x27164db86308eab 0x1e3a4e3c16f11a5 0x12543dd49c982e6) (w 0x20562c288148f77 0xf4a46ac30511a9 0xfd42a243d3892a 0x151624a890487eb)) (q (w 0x254a482c1d91191 0x1254347495381fa 0xd2624a83488d1f 0x26ca3b5c5930ed5) (w 0x125434849b388f2 0x272e0b0849c8d23 0xcf24d8c17f1361 0x11d4428433d867e))) (q (q (w 0x22c001808c90a3 0x40c00281048117 0x40e23c8348811b 0x1d32082c4951171) (w 0x1c41e143498e92 0x12c2038c33f07ca 0x12e446e4749894a 0x7fc0f6474d804e)) (q (w 0x14aa0f6c50100ae 0xcfc25948b98666 0x2736262871491bb 0x273e14380050351) (w 0x130a4e8c28f055d 0x22e427549d38796 0x22e60d0896e89d7 0x249a4eac0570b31)))) (q (q (q (w 0x249e15982ad018a 0x1f5a4ebc8b90565 0x202c27649d980a6 0x6744d449db897a) (w 0x142402b81e693bb 0x201426941e78a16 0x14260db89a889a7 0x15f24efc5870b29)) (q (w 0x20c00449e1852e 0xaba4f2c08513c7 0x14b24f3c57d0526 0x130a296c50b125a) (w 0xe5c2cc4945928a 0xe2427c49e98006 0x16140f0893c93d7 0x27be061813493db))) (q (q (w 0x1aa4f8c3f902e9 0x20405543b5876a 0x22ae455858293e7 0x30c173895505d5) (w 0x17c41754955800e 0x17c617f81830dfa 0x6124fac0f9055d 0x91c43049f784fa)) (q (w 0x27ee214856893f3 0xca24fec19511c5 0x15409a49ff849a 0x1e92500c8e505da) (w 0x10cc42d47a5894a 0x28160d184a89407 0xcbc18082ff137d 0x57c2fd89bf8656))))) (q (q (q (q (w 0x57e0b0863102b2 0x27da503c6e50951 0x282617782ed060e 0x282e182827d05cd) (w 0x27da506c07d0459 0xaca507c25904be 0x27dc1574a11804a 0x174a509c0230336)) (q (w 0x1b44255423d847a 0x285e1c48638942b 0x2250cc44d0201 0x25940044a1b80fa) (w 0x11741b78758943b 0x4cc0044a1f88ae 0x254c4cf4a218262 0x288e4bf8552933f))) (q (q (w 0x289600f801d0565 0xdd61bb83750b05 0x15a21bbc34d07a9 0x67c1164a2784fa) (w 0x282e0998a0a9453 0xa0c17380c3055d 0x1cf639e86949457 0x142a516c0f90c21)) (q (w 0x17ea517c52d040a 0x13ac38a42398472 0x28c607d82ae89d7 0x27da519c1a10559) (w 0x28d615782b3033a 0x26fa51bc2d90651 0x131c25849bf82e6 0x1cec2854a398dda)))) (q (q (q (w 0x1394455497b92f6 0x28f612688de9477 0x57e181815f0c49 0x18f251fc33f0c65) (w 0x117c3f34a418e2e 0x2904522c49d1487 0x160a0afc2f102be 0x7544724a479152)) (q (w 0x292e13f82ac9493 0x1922526c4d71051 0x1892527c6430396 0xfe42a541298252) (w 0x85401d88fa94a3 0x8dc19048fb8432 0x295650982b294a7 0x2d452bc275054d))) (q (q (w 0x296e07b800894b3 0x60c4b889550011 0xab41578023052e 0x19c2474a5d8526) (w 0x244252fc151029a 0x15644154911881e 0xde404c803294c3 0x19042fe865e8133)) (q (w 0x2a40de826686f3 0xafc19145fd815a 0x298e129832c8c83 0x2b2532c2590659) (w 0x1632533c20b040a 0xbe4354458d8ab6 0x29a6104893c8d53 0x612535c03b03a5)))))) (q (q (q (q (q (w 0x862536c249049e 0x1e32535c21514d6 0x3d4159478d88da 0x1632538c1a514df) (w 0x68c3d5458d8a2a 0x12f44d789da8f57 0x29d6098800894e7 0x154a53bc05b0299)) (q (w 0x1fc3844a798b12 0x29f60f1822894f7 0x8a253fca4b1351 0x206c24e4a818106) (w 0x135c2be481b863e 0x261e0cc89869507 0x1c5228fc5b50a3d 0x143a2dac97903fe))) (q (q (w 0xf9424f4a858722 0x2a261858184950f 0x16ea545c16f065d 0x127a545ca8b138e) (w 0xdb42a54a8d87de 0x2a4614786d2951f 0x160a11ec3e70479 0x2a562728a93907a)) (q (w 0x1272411c5591045 0x245c1eb4a978c36 0x8dc3f4467f8cfe 0x12d41b284d4922f) (w 0x29641694a998962 0xa7c10a427584ea 0xce214fc9370d56 0x1c062a487010766)))) (q (q (q (w 0xb4252cc46d0935 0x4ac2d04a9b8396 0x10b438045a1825a 0xcc42ee84728e03) (w 0x7e4102850e8663 0x152c292883088e7 0xfec1fe45258a92 0x177603280ac87fb)) (q (w 0x23f415689a512cd 0xa4c3d948318342 0x26944b4496792de 0x2a76252855692d3) (w 0x48254fc0f10011 0xe0c1ea4aa18062 0x2a96263853c9547 0x2a9e26e84810b05))) (q (q (w 0x26a2554c4a509f1 0x17ac54c4aab832a 0x218c2a34aad8b4a 0x135c12a87a290c7) (w 0x2ac600c8120955f 0x2ace18283070309 0x5f255ac1d50e29 0xc8415b82bb0476)) (q (w 0x103c2aa423b863e 0x2ae60cf8968956f 0x164c409c1df1025 0x2af60998a089577) (w 0x56455fc6bf0939 0x28240fe81549583 0x1272561c3070b26 0x136c5284ac588ca))))) (q (q (q (q (w 0xbbc0fd8310958f 0x125a564c59305d6 0xe8c2c84acb8102 0x2b3615b88c10b9e) (w 0x2b3e10481ff05d9 0x84c568c22b0c55 0x84e117806d030e 0xc8a569c33b07a9)) (q (w 0x8ea11fc2bb047e 0x8fc2e985cf0d52 0x127c231846107d2 0x17ec0ac823b893a) (w 0x27da11fc62d02da 0x46415981bb1586 0x4662bf857d022a 0x2b0e3c98ac30309))) (q (q (w 0x164c176804902a9 0x2b5e09386d695ab 0x137c31b84a912f5 0xbc418382d9030a) (w 0x160c561800915aa 0x156451388a901ba 0x164c138827d0232 0x6ec2c141198dfe)) (q (w 0xc141838115030a 0x46417582af055a 0x2b0411f859315ae 0x8fe17e8a448233) (w 0x18924bdc1e11419 0x2b040ac823f847e 0x8044bc41198232 0x4643184a0d8412)))) (q (q (q (w 0x2b0e042822c8233 0x29862208a610aa9 0x280428783ef0a6d 0x1f0c0fc82050c76) (w 0x13140df8293030a 0x164c22f898b0afe 0x17ec0af849d0652 0x2afc0b9816f02b2)) (q (w 0xdfc0194ad582b2 0x2fc0df812115b3 0x117c4c580050186 0xca4029849d026a) (w 0x5640af82eb05d2 0x2b540b9816f0b26 0x180c1f1860a95ab 0x25c40c246039292))) (q (q (w 0x25c6546863a9293 0x19f208ccad50231 0x127c24e83ef08ca 0x1b362c986cc95ab) (w 0x20fa56dc4df0981 0x564420857f0866 0x8ec2fd483f8232 0x51c0a182ea8477)) (q (w 0x289a0a1c4910b26 0x20fc56041478866 0x152a08cc1190286 0x50e1fc84e504c6) (w 0x75441fc2490451 0x266e1ba899a95bb 0x184e39788b30c25 0x24ca074c0e90c21))))))) (q (q (q (q (q (q (w 0x654115472f83ba 0x156455b48b3849e 0x1b340044adf8afe 0x64410c4ae18f7e) (w 0x2b9608c863495c7 0xe5c2874ae7892a 0x2bae19d889c95d3 0x2ba62c981e515d1)) (q (w 0x263a576c2fd1035 0x262a577c191067e 0x8d4320498b898a 0xc7e15f831e95e3) (w 0x29523d0c2370f41 0x27ec22c4a5581ea 0x4841bf80330036 0x15fc359817f0306))) (q (q (w 0x125c52d849708fa 0x5e409981310282 0x5062c9884e8037 0x266c1ad4af38306) (w 0x142f9808f08b2 0x14c0fc81fd026a 0x11f40b6859315e6 0x8dc48941fd8d66)) (q (w 0x18c22f9c6590cd2 0x209431d4913846e 0x135c4cdc633104b 0x7f6359815903fa) (w 0xc409080bf01c5 0x10dc0714af3866a 0x14542f940bf817e 0x152441286670cd2)))) (q (q (q (w 0x80410481210146 0x2fc315815903fa 0x60c0b6847d0afe 0x7f60c1828481c7) (w 0x2ac2f9c3dd093d 0x1340fe86cd0402 0x3cc089813500ba 0x38e0b6815901c6)) (q (w 0x44e32c85d50c4d 0x152427484b708b1 0x2bcc09080a30142 0x3cc0b6817f0306) (w 0x15428581350196 0x7740a087050412 0x60c0b680bf0b26 0x11f4359857f01c6))) (q (q (w 0x6e573801b092e 0x252c3158379042d 0x15fc31581c3125e 0x7fc24b847d0d66) (w 0x164c18382ed03f2 0x5e400d818315ce 0x2fe21b86ee8143 0x7f2071c593159d)) (q (w 0x1524051812101e6 0x564089882504ba 0x11f42bf80bf0ab2 0x2b24071849702da) (w 0x2b9c00d80a102da 0x2a1c2fd401b8306 0x564051c6330143 0x44a0a0cae701c7))))) (q (q (q (q (w 0x44e23e857f0ab2 0x3cc065835b08b1 0x61209ac135000a 0x135c4a4813510de) (w 0x15fc41284e509c6 0x44c23e85930d66 0x6c0a0816d092e 0x17ea00dcae702b2)) (q (w 0x18c4316863d15e2 0x2bb4312411382b2 0x5b431881358c7a 0x18ac0ac801b0226) (w 0x44e18f863c8037 0x2ac40d441fd8c5a 0x6ec23e885101ba 0x12de35980f90566))) (q (q (w 0x11f40bc857f144e 0x6c573849713ea 0x214425c840482f3 0x2fc090802b0352) (w 0x1acc2bf82b30376 0x2b944fa847d01f2 0x6c37f817902da 0x5e616286a88037)) (q (w 0x5b400d81590269 0x18bc00dc6310282 0x5062e282c8826b 0x2912164c27105a5) (w 0x4d40ac840585ea 0x4d45608634826b 0x9c44fa41358c62 0x18bc48e862a8b8b)))) (q (q (q (w 0x189e00d81590bf6 0x8fc0fe82c913e9 0x5b4312812905e6 0x6c0ac862f0c4e) (w 0x7da00dc631026a 0x4d62c5858f0746 0x122a0fbc25d0bb9 0x250a11fc49f073e)) (q (w 0xac07a807f034a 0xbce4fb87a28593 0x142a2eec59310a5 0x11943ba462783ba) (w 0x1bbe14981848cd3 0x21463fa88f30a91 0x15fa0fbc3f903ed 0x20f40188853937a))) (q (q (w 0x19c0a7413f827e 0x252e41e81249287 0x1162558c0db0235 0x25340dd8019124a) (w 0x27d42bf82b30246 0x249607c847d0d66 0x1902560c0db023d 0x98c5634ac9846e)) (q (w 0x2b3e02d80a8958f 0x2a6c450c8a10435 0x22841684ae78396 0x774291820c9143) (w 0x289c4fa4aed80ca 0x12de23e84b70afe 0x19a2578c1610dd1 0x2bd631e8af3857e)))))) (q (q (q (q (q (w 0x169a11dc9c50475 0x3ac2d3c0770b36 0xba413882a701da 0x164c10a81c30076) (w 0x16740758a6095ef 0x1dc17585a904e2 0x121c244803d024e 0x24457b800d081e)) (q (w 0x18b431585930476 0x18b424b8af50772 0x4ba03bc6350c5e 0x2f4048c59d0b5a) (w 0xe2457887eb0916 0x103c3dc82ec825f 0x18ac2c982170386 0x12222d4c0770c6a))) (q (q (w 0x4ba2d6c48b0f96 0x298432b41cd839a 0x3ac05d844108ca 0x1b5c01f80910822) (w 0x2bc410b8219031e 0x1dc2d486350c86 0xf8c29e40778c56 0x5340888ade8177)) (q (w 0x3d400480490823 0x70c10a81870566 0x2bc43128ad705da 0x164c31a8ae104e2) (w 0x1c8c4dc45a98dfe 0x190e31a863d08ca 0x16a600d862b0b52 0x8540e680750431)))) (q (q (q (w 0x2bde01c82168f73 0x1de03b85a90c5d 0x7340978af70915 0x18cc1c487b9031e) (w 0x4be31c862d092a 0x85425881c310b9 0x18ea0e6c5930322 0x73431b84d70176)) (q (w 0x13142ac858b0a26 0x125431986b30afe 0x85205dc62d08fa 0x16a62c986a70e32) (w 0x11b424c87cb068d 0x129c2ad87750aa2 0x62435485e50bb2 0xc742d4818f0322))) (q (q (w 0x2ec31e82bf0c82 0x18b424a86330872 0xf8452c40bb89de 0x18bc05d812e8313) (w 0x47c05f89f48177 0x3e423e84b70afe 0xbb409385ac825f 0x85410c81c300ea)) (q (w 0x26e423682b3030e 0x164c09787230c7a 0x2ec07c84950c66 0x6c31580770c5e) (w 0x18dc0c8899c80ef 0xfe4528877d098a 0x8dc31d822f0c66 0x18da05dc2350bf6))))) (q (q (q (q (w 0x2ec2558aef149a 0x8dc31d822f1362 0x125a0c7c62d0c72 0x11942bc84c514a2) (w 0x8bc0c7863d057e 0x8d42fd82370c76 0x219a0c7c62d0c6a 0x6142908339107a)) (q (w 0x50c365854909c6 0x1ed21a3c3f914a2 0x1e2424f44b78a42 0x152c2a383dd0a26) (w 0x64446e45a9845e 0xafc23285788b5b 0x17964168abe8bb3 0x162c2ac85910632))) (q (q (w 0x125c1fc85490a26 0x8dc31d8635045e 0x206a38cc2350bf6 0x1da3c4c31b062a) (w 0x209a3dac62b0e32 0xf741e0849f0426 0x70c27b85130a92 0x49c17582ed04e2)) (q (w 0xe2411785930916 0x18b424a86330c72 0x144c3f2858a8427 0x12c425187b70f73) (w 0x164c26b86370322 0xafc4a047b7898a 0x16a426287b70c7a 0x8bc10984b70d02)))) (q (q (q (w 0x8d42fd82370c76 0x2502109c62d092a 0x18f42d48789098a 0x18bc31d8213025e) (w 0x18ac03b82370f6a 0x73431b40778036 0x6142be84df098a 0x164418383050a26)) (q (w 0x163c57885590c4a 0x18f4178874f0c72 0x736315863b15e6 0x6144ba89b10c79) (w 0xc741838305057e 0xc8457889b70c4a 0xd1c11d421385e2 0x61211dc635092e))) (q (q (w 0xc1c182883d10ae 0x2bc44db8625096e 0x84e10982f10642 0x26dc312830512e9) (w 0x84c178832115e2 0x73631a862d039a 0x73431e82bf0639 0x29120e6c62d05e2)) (q (w 0x2acc109c62502c2 0x12dc178883d10ae 0x18ec0c782350bf6 0x734117862b046e) (w 0x18d4317862d15ea 0x18fc0a7418f80ee 0xd1e06e8124839b 0x1ed62c785590d85))))))))) (q (q (q (q (q (q (q (q (w 0x1a041a347cb85e2 0x1fd41ce802f0672 0x8bc2e7863b1566 0xc74460881d0c4a) (w 0x15840c48161136e 0x18f40fe82bf0ac6 0x163c2c885130f96 0x1254319862d05e2)) (q (w 0x63c317801b0c56 0xc1c109418f80ee 0x289c156421385e2 0x218c2be847f036e) (w 0x2ba21a3c4e510ae 0x1d3c31c84970e6e 0xbc455983470c76 0x1dc1098a550012))) (q (q (w 0x20aa1a3c18f0dfe 0x189418889cb14ba 0x1dc0c78213068e 0x2902109c62f0c86) (w 0x84c31782f1025e 0x1de0c780770036 0x3c259898b0885 0xadc2cf859701da)) (q (w 0x85435581c90576 0xbd40c8827515c6 0x63e06e811e825f 0x9dc4be421388fe) (w 0x167c2db84a704eb 0x4bc0e582bb056e 0x4be316829f0d56 0x125c11d83b90175)))) (q (q (q (w 0x1aac11782370c76 0x4bc18d8a448477 0x18b431a81ef0476 0x714097423b85ea) (w 0x2ea097c62d053e 0x6142d6813f096e 0x131426b84e50c6e 0x8d431d85fb10c6)) (q (w 0x18b4097822f046e 0x18d457a86350476 0x29140fe40bb8c5a 0xbd405d862502c2) (w 0x2ee03b801b0c56 0x18e2097c4a304e9 0x164c0e181cb150a 0x8bc03680ac827f))) (q (q (w 0x4fc48f88a10477 0x144c41e806707e6 0x18942ac85910afe 0x5844db82f50b1e) (w 0x1dc05d8497080a 0x147a09fc01b0c56 0x15841d185cf07d6 0x5f42c7849b0b22)) (q (w 0x16441ef851e82fb 0x7140be429f8936 0xb0c162891f0396 0x1c6417a84650d56) (w 0x18d4315813f0c7a 0x177a05dc0bb00ee 0x81c0a7413f8372 0xfe42a4417d861a))))) (q (q (q (q (w 0xb0e02d8008840f 0x153427c4311814e 0xd1e0e583890fd6 0x125449287b70c59) (w 0x15241fd87230d02 0x8d431d85fb0b52 0x144c166822f046e 0x163c1a386390b22)) (q (w 0x12de24a863305ea 0xa7c31681c5123d 0x15bc15f82c5103a 0xa34361863d0312) (w 0x15641a384b70d56 0x125431982f50b1e 0x1dc00d862b0176 0x20f402f80a68037))) (q (q (w 0x1b41ea4077822e 0x6260fc81848177 0x151a00dc01b0c61 0x6443a4428d8412) (w 0xd1e25289ea853f 0x5cc117892f0d45 0x2a6c178832b0652 0x6c317862b04ee)) (q (w 0x17ea25bc6390c5a 0x18e41c483c107ca 0x57c195451f925e 0x5cc28f454d8036) (w 0x6c31584b70a9a 0x2a1c30244b78c66 0x153636d81848a3f 0xcb211cc2390c75)))) (q (q (q (w 0x147c331456182e6 0x18ac573862e8a3f 0x3e440489f48ac7 0x6040c182688b3f) (w 0x16b60b987fe8b53 0xbc431c892f0ac5 0x6c25b85ad0652 0x23b42fd45638c56)) (q (w 0x24bc35286388b6f 0x16b42b1822f0c56 0x72c48f45638036 0xbc411786390c5e) (w 0x18ac0b9832b065e 0x18ea2efc01b096e 0x180c11c86438ea6 0x18ac2b185df0c72))) (q (q (w 0xacc07c851e8ac7 0x1c5417f81850376 0xcbc43083290232 0x4662d687950b6e) (w 0x9844fb85f10309 0x12dc2c9811904b6 0x127a08cc5630036 0x26fc2db84b78c06)) (q (w 0x6c2b181190f2a 0x147e13088d88233 0x16b428f85b70141 0x18cc00d832b065e) (w 0xe0c39b850e8a3f 0x4a416a848b0386 0x271c2b1c62f0b26 0x19d22efc32b05e2)))))) (q (q (q (q (q (w 0x144c29d864b15c6 0xcec0e184c10a1e 0xf041e182170706 0x180c49786a38b26) (w 0x6143c781bf036e 0xcac10081190bbe 0x6c315832f045e 0x1c1228fc6330a3e)) (q (w 0x177e2c9852310a2 0x6c28f817301c5 0x256c3f081848a3f 0xca2352c1730f1e) (w 0x38c195471982be 0x1c64130825b11c2 0x38e00d851f0d4a 0x9a40ee8a0108e5))) (q (q (w 0x238c195832902e6 0x6c08c85930f2a 0x6a239c0e30a3e 0x18ca28fc51f02be) (w 0x8bc49786030d46 0x2a3430246a38652 0x6dc35146058cde 0x272428f8329037e)) (q (w 0x6c31580e308e6 0x177c0c240e38232 0x147e100818488e7 0x125a239c28f08e6) (w 0x38c2d6847313ea 0x612239c01b0232 0x80424b89f5051e 0xf0431945df81c6)))) (q (q (q (w 0x1a960b986030d47 0x1a923a4c1870981 0x1c141c18173125e 0x125c4fa828f030a) (w 0x164c23985df065e 0x6c08c80e30c56 0x61c497821888e7 0x18ac24b80f90566)) (q (w 0xca4117832b02e6 0x11ce00d80e308e6 0x6dc197816f061d 0x60424b80f90566) (w 0x6c071847302fe 0x142628483288bbf 0x38c23981810bbe 0xcd42cf45df8036))) (q (q (w 0x24b42a5868111e6 0xca416c852d0a22 0x6dc0dd81b90952 0x3e44fa82b30ff6) (w 0x1e544e4817f0b26 0x38c23985df092e 0x20b2071c01b0232 0x2afc187829702b2)) (q (w 0x5bc0ac84950c6a 0x152208cc0e30036 0x46410484738be6 0x46600d832f02b2) (w 0x16dc18782970bc9 0x38c24a863511b2 0x6c08c82650402 0x177e344849e8233))))) (q (q (q (q (w 0x1c2a2f2c15902e6 0x18e431786250252 0x6c31588d90d13 0x271c0b7854c8d4b) (w 0x189409480d08a9b 0x96c2db862f030a 0x1a22068c32904ca 0x6c31586a50efe)) (q (w 0x4642a6801a8d13 0x464068801a8a9b 0xfbc24d40d18a9a 0x18f42fd84650233) (w 0x2a243bf454d8c76 0x1c1600d86a5938e 0xbc438285630d11 0x18ec2f2832a8ac7))) (q (q (w 0x34600d80d10ac6 0x3440af8ae50655 0x34600d80e3092a 0x256c197851f0655) (w 0x158e1808a648a3f 0x5bc2f2c15f061d 0x604130832f0652 0xbc42c7468982fe)) (q (w 0x6fc2be85590e0b 0x1c2e0b7877f065e 0x16dc2efc5df0c75 0x1c2e4e486890e16) (w 0x1a24385854d0c69 0x3444e480e3092a 0x2afc31a401b8036 0x38e08a832a81a3)))) (q (q (q (w 0x18422a6c1bf1155 0x564195468982ce 0x1b344f782ae8e17 0xcac0ba8a0f05d6) (w 0x1892366c5930652 0x5d20adc61102b6 0x1ede195832904ca 0x186630c84710cd5)) (q (w 0x195a335c17114c9 0x11c42fc47cb88e2 0x127c30c83e50c1a 0x11c424947e1893a) (w 0xacc22585830c7a 0x1f2e3e586148927 0x108c0e285ef0b21 0xb541b383e30712))) (q (q (w 0x127c4c8823f0b1e 0x18643e5812905ee 0x6c30d860f092a 0x1f820e2c49d041e) (w 0x6c24e861b092a 0x119c24e42d5841e 0x183e31a85ef8c22 0x160c12d86ef155d)) (q (w 0x117c25b86198afe 0x2a342fc47f5893a 0x117c23386190c42 0x1fd424a8635093a) (w 0x5c4107801b05aa 0x1866194832b02b2 0x1fee31a84670c21 0x6c24e899b092a))))))) (q (q (q (q (q (q (w 0x56430c87b7041e 0x1866107801b0656 0x142630c81810a11 0x83c00d87f50fc1) (w 0x1b360b886cc8c33 0x1424107801b0c32 0x2b8230cc3290656 0x6144fb85dd0262)) (q (w 0x18d22eec32904b6 0x9c42bf8559156e 0x1274364845f0c36 0x164c0ba85dd04d2) (w 0x186424a83290656 0x1b34107801b0a12 0x1424107801b0656 0x17ec249863a84d3))) (q (q (w 0x83c00d84970c22 0x124c24a8a968927 0x9840db81bf1156 0x9a40c0832904be) (w 0x9a6385820f0036 0xabc2bf844b092d 0x266a249c28f052e 0x142624f83dd0a92)) (q (w 0x124c0c282010412 0xc240e2449384d2 0xc2c0e245dd84d2 0x9a424985dd030a) (w 0x83c00d860e838b 0x238c0e28493892a 0x23640ad41c584d2 0x9a4107801b038a)))) (q (q (q (w 0x17760b8832e838b 0x139425b461984be 0x186424e845f0b06 0x71430c82d5038a) (w 0x6042a642d58926 0x1b3651a89668927 0x5fc0c082d50bc9 0x1842134c269038a)) (q (w 0x17962fd82d582ca 0x714134815b0c32 0x716318820f0036 0x5340a9843501c1) (w 0x162c298857281c3 0x12141a586dc84d3 0xa4c2b282ad0e6a 0x135c40088ab0b06))) (q (q (w 0x22ac14b87b71506 0x5d21a5ca8309ae 0xc3c195832904be 0x16221ac17f0302) (w 0xc2c33543a7874e 0x97c2ee84348a63 0x17763fe832a886b 0x135c44188330b05)) (q (w 0x1b764f388aa8cd7 0x1a323dbc39710d1 0x1f861a888951042 0xbca3fac18113b9) (w 0x9f42f842f38f0a 0xcd41bd88468be3 0x1ffe13e88ab09d2 0x1f7430548098f46))))) (q (q (q (q (w 0x165240dc60d0c0e 0x60451d4827935a 0x1eec21487ee9057 0xd4422d484786a2) (w 0x2176263857890a3 0x1866195861911b1 0x5640ad82d50bf6 0x21a6084849d10cf)) (q (w 0x135c3d1894d0f31 0x15fc41284e509c6 0x18d4238863d0b06 0x714434845f08ce) (w 0x219c319820f0626 0x19ac1a548698212 0x253443f86f88697 0x160c1a584e50f46))) (q (q (w 0x211c2bf434b8afe 0x8e43a085fa908f 0xd2c31d8583098a 0x127422f84670c6a) (w 0x714084886910ce 0x26ca43fc20f0626 0x10d43d184e9129a 0x18d41a5884710fe)) (q (w 0x117c23385830afe 0x7141078867093a 0xd2e43481090626 0x98421ac4db0e29) (w 0x11c424e484782fe 0x17ea434c34b0c7a 0x21a40ad82d51002 0x9a424d42d58212)))) (q (q (q (w 0x18ec31e84710e46 0x162a134c34b05aa 0x18ec16ac5150ab2 0x21a62bf84d70697) (w 0x117c238863d0b06 0x7143f88639093a 0x56a43fc2690626 0x21fc2f4c1590bd2)) (q (w 0xbca43fc2690212 0x6fc38c42f39056 0x160c17988091107 0x225622f84710c7a) (w 0x21fc44a85e90939 0x9a61348109041e 0x17a618981c50b29 0x21fe012844d0ee1))) (q (q (w 0x22560b788d9064d 0x38a450c30f064d 0x160c45586dd052e 0x1dca071c4d71506) (w 0x6fc19746dd81e2 0x271c455816f0d4a 0x23063d989a88ee7 0xacc01380cd1219)) (q (w 0x3e44fa845b08ae 0x238601381a891bb 0x6040bf825f1141 0x1e8c4e789a89143) (w 0x182c28a897291db 0x237431a460b8c12 0x24aa46ec45f08ca 0x19e633c88f38ab6)))))) (q (q (q (q (q (w 0x247e33a858d0ce5 0x1fd413486a50c21 0x24ae2a78624924b 0xcba492c62f124a) (w 0x5bc4e3892d8f86 0x18ec46e86869283 0x1dcc31e87231282 0x184418981c5041e)) (q (w 0x1dce492863704d2 0x16dc2d688a109d1 0x117c240849d02b2 0x18f42ac857f0afa) (w 0x189417b87170b1e 0x184431789250ee6 0x6fc25e45ad84d2 0x11943024773833a))) (q (q (w 0x181c3a94605893a 0x228656286348c0f 0x28d407180f901a1 0x1f1c31a40e38f0a) (w 0x154422f84650812 0x1bb431e8723093a 0x1614071863705e6 0xc4c0e2820f0bd2)) (q (w 0x25c42d682690c22 0x9a430887950b6e 0x18444df85fb0b5a 0x1212071c5ad04d2) (w 0x19ba134c42f089a 0x19b2179c62108ce 0x119c327442f9346 0xebc53345ad8c2a)))) (q (q (q (w 0xcb2293c5290a4e 0x1b6a12dc25b051a 0x82c1da428d8616 0x5e00b80988417) (w 0x1cf204cc20f06f1 0x3144aa43798b0a 0x17a612e8aec876b 0x1f8230ac5851231)) (q (w 0xc1c2f4464f892a 0x1de08a80768bd3 0x19d2200c3350801 0x206a337c67d0cf2) (w 0x28fc31b467587de 0x1b6e138897c8cf3 0x1f3a39ec95b0309 0x18a63148657081e))) (q (q (w 0x80417f84930309 0x1f86104852c8f8f 0x209a40dc24d0c55 0xca40c0862b032a) (w 0x2240dc0e31036 0x2b5430648278506 0x94c0ac86050ce2 0x1836071862b0652)) (q (w 0x127246ec1a113b5 0x249630d891982b2 0x253631d87dd0c6d 0x18124aac8dd0c55) (w 0x25c60ac8a9702e6 0x25c433e874f0cf5 0x784296467b85e2 0x19c233ec5850602))))) (q (q (q (q (w 0x25c446c86298c52 0x19c6254867b0cfa 0x6842ca86df1359 0x38c31586710cf7) (w 0x18aa306c60d1036 0x1b4c31546719062 0x206e071860d0cfb 0x13ac37b497182be)) (q (w 0x1cc439b86f689d7 0x18ac33d892502de 0x206c178832512e2 0x147a192c60d01c6) (w 0xc94315832f049a 0x1b84195451f81c6 0x18a42db86048c1b 0x9342ee832f04a6))) (q (q (w 0x18ac28f832f048e 0x27a228fc32501c6 0x95419745dd8106 0x147c314c62b0c0b) (w 0x1af2192c0e3064a 0x38c315451f8616 0x1af6471832c8cf7 0x61c31d8a390c6d)) (q (w 0x1cc62dd827d055a 0xab413888f30c71 0x61239bc2f1123e 0xbfc39b881b832a) (w 0x18f44fc87310652 0x23b2398c7f10cf6 0x246239bc9a9036e 0xfbc2fc48f38cee)))) (q (q (q (w 0x87c1eb491988e2 0x1cc4317491f922a 0x60455549259256 0xc2c12383289257) (w 0x14f448c867492e3 0x6141848329045e 0x38c315892b12e2 0x5c40b788f3098e)) (q (w 0xc2436387368ceb 0x19d4195832f0616 0x61233ac731124a 0x19d431d46c78a3e) (w 0x93441846758c7a 0x1f1404180a28e63 0x1834129815911fa 0x12ac28186e5044e))) (q (q (w 0x68439888dd0b2a 0xc9633d8675064a 0xca4306c2f11481 0xc96192867b04aa) (w 0x12d233ac7c90f45 0x102419d85570eca 0x12ba398c45708b6 0xa0c51847378dda)) (q (w 0xab410e82e88ecb 0x1d0430547c993ee 0x181c339460b898e 0x1e453e46078c16) (w 0x1a0c263891a8c17 0x18c233bc7750cee 0x16c0bb46898d12 0x6a2479c0af0156)))))))) (q (q (q (q (q (q (q (w 0x244c10a49198372 0x196c3ee865e9227 0x18843ee861c8cb7 0x187633b865b058e) (w 0x11c434187cd0c3d 0x1fc433b861d0ade 0xbd438b456f864a 0x11c43e586170c3f)) (q (w 0x15bc192861d0c2f 0x15562e285548adf 0x15522e2c2f50b1d 0x117c22b84090ab6) (w 0x15bc232863501f2 0x1ec4f44555929a 0x187641382ea8adf 0x188603d839707ad))) (q (q (w 0x196e069816d0235 0x19de3c889190155 0x117c23284570c69 0x1f2e0b6814c8d07) (w 0x24660f0828305dd 0x249631881610c49 0xa3c148815914ee 0x29d4492494d850e)) (q (w 0x15562aa863c92e7 0x1cc24bec43702a9 0x127422f8471145a 0x228431b87f10dda) (w 0x21d602b88748e63 0x2a724c5c079118d 0x2464004499d881e 0x206431949198b0a)))) (q (q (q (w 0x226c072890c9033 0x1cc431a8465000e 0x11c4516890c9347 0x1cc400389a3093a) (w 0x251e4a387509347 0x263c40c833b0db1 0x21d411646d98c72 0x1b6440c81870106)) (q (w 0x1194250863707ba 0x1bb425a46d98c6a 0xcec0c38637135b 0x11c4516845b0566) (w 0x268c36c849d08be 0xf5c2a0850c8db3 0x15060f183970106 0x251c07c86170939))) (q (q (w 0x268c36c88a10a82 0x1cc42aa83250952 0xea43ae4541800e 0x17d62fa83d10666) (w 0x127434180cd1461 0x1504450800901f6 0x185e0ca82268a83 0xdcc09046d984a2)) (q (w 0x1cd41e8473186de 0x15402685989347 0x1cc6398835c80ab 0x26ce31c89810c65) (w 0x17d4054837306b9 0x18da1b9c3f900f6 0x16c1b988199032 0x15540ac89c5124a))))) (q (q (q (q (w 0xc9431a84650a82 0x1c8c2a843738012 0xd741b789089373 0x119440c83f90bea) (w 0x249431a80f101a6 0xc941b98689138a 0xdbe2a081590aaa 0x10941b9c8590309)) (q (w 0x187406783050832 0x3c42c285e90506 0x1c8c2e245e981a6 0x17d6318862f0b8b) (w 0x20642b780090bd2 0x15541b7863508ca 0x24944e2868902b2 0x27121b7c3250a82))) (q (q (w 0x253415845e992ea 0x2b433b85e91416 0x16c1fc887500f6 0x27140ac8009128e) (w 0xac634480f9124a 0xdbc15887650be9 0xac62a08555064a 0xdbe492813312e5)) (q (w 0x150419282b10bea 0x1bb44f586328563 0x70c05683f90c72 0x262c02d80790c16) (w 0x95c31b892502b2 0x26e22f4c325138a 0xa0c06784090dda 0x34c07886371232)))) (q (q (q (w 0x17d449286890012 0x15542a082b10bd2 0x276400445e9864a 0x2bc018835c8c17) (w 0x206404083f907b2 0x95c34481590c6a 0x32c3418a31138a 0x95c30580c90186)) (q (w 0x150419285e9138a 0x18f42a0c5550562 0x182e0d289228bd3 0x19de0cf80850e55) (w 0x1514002841b0ec5 0x1d96002876c8d07 0x4e62dd81390309 0x1c722c3c9150b0d))) (q (q (w 0x62e0c9818b082a 0x220c9c37106b5 0x8dc29c43719122 0x22462bf863c8edb) (w 0x18d2484c33b08a5 0x78431540e981d2 0x248e501857e9233 0x26c241dc4d71075)) (q (w 0x135c25e8947836e 0x77c466494d949a 0x262e17e874e92e7 0x26e631987eb0c71) (w 0x123a0b1c1630c21 0x86a4dfc333066a 0x148c0c2421b8322 0x272e2a5854909ca)))))) (q (q (q (q (q (w 0x1d722f0c3ad0bc1 0x18ea4e7c3ad0766 0x9742fd496192c2 0x34c079811c84bb) (w 0x18cc1f1863a93bb 0x27a611b831c87c7 0x10d2309c6130645 0x3dc406443582fe)) (q (w 0x27be0cc8ada901b 0xd5e1ab81a30985 0x2806213842d0f31 0x576312815d0bf5) (w 0x291a15ac99f0569 0x15fa501ca8309ae 0x6fc4d249499292 0x25264a481950b06))) (q (q (w 0xaa4004801d0459 0x745144a0b8506 0x28d6114862a9453 0x2842074c0e90c59) (w 0x7c0d54a11804e 0x28e620784448357 0x28fe20d84290afd 0x28e2522c1871531)) (q (w 0x743b24a39867e 0x291e02d814e8ecb 0x11be235846f0ba5 0x135c2c28947129d) (w 0x2936311857e928f 0x282c0288a151289 0x7e410286e51452 0x23f441882ad1352)))) (q (q (q (w 0x1ec1ec41f98342 0x9fe13f8a309417 0x5da07dc0fb0de5 0x22c20bbc0ab00ca) (w 0x127a379c49501fa 0x11342c143df87be 0x188e3118a829163 0xf5426185050955)) (q (w 0xc0038100942b 0x5de0bb80ae94a3 0x29563de82050ef9 0x2142291c52312f1) (w 0x6d42694851892a 0x2966232849a89a7 0x53c52ec63f0249 0x299e31f80b094cb))) (q (q (w 0x27c0ab4a75823a 0x29de2c18324813f 0x2b3a40ec2f51039 0x1c4ec4a7d80f6) (w 0xd61be803493b3 0x2852542c1cb05ad 0x1a5250ac21f043a 0x2b0c4f14a87833e)) (q (w 0x2a5e51481009513 0x209a1e0c3890781 0x2a6615982af033e 0x123245ac5851169) (w 0x944315448d881e 0x24164828184953b 0x7ac3e0800313a9 0xce43de87b08f83))))) (q (q (q (q (w 0x18aa3d8c3f50e6a 0x2aae0c389d5844e 0x1062551c06d1545 0x1cdc31b49839306) (w 0x24fe125893e8e6f 0x7e647e80f903f1 0x25a2557c3230c61 0xdb425d4969832a)) (q (w 0x103c4394acf8f52 0x20fe0ec883e90e7 0x2b560c384a30979 0x164c4ff87c90651) (w 0x269404447c993f2 0x1f2256dc6fb032a 0x23f43154ae185fe 0x25ee502897a95cb))) (q (q (w 0x281603e802b015d 0xb601680f50235 0x152a0e6c0970399 0xfec0584ae789b6) (w 0x34c0a743fb80ce 0x6040c1826695d3 0xc04123893c95db 0x6c242430183aa)) (q (w 0x8a40d5822695e3 0x33606682848357 0x12fa561c1a31585 0x12fe115854b0796) (w 0x13da544ca890459 0xf242a54af38712 0x6cc3ed43c98b92 0x151c53487148b93)))) (q (q (q (w 0x1de63bc81848a8f 0x151a3edc89707b1 0x118c2e94547956a 0xbdc38b489788c2) (w 0x2ad617a859094d3 0x9ba57ac55b0b15 0x9be4d2822d00f2 0x9b42574af783be)) (q (w 0xcfc25289b508be 0x1e9c43f89ee84db 0x18c4477832093df 0x2be6125862a91df) (w 0x85216bc27705ad 0x8e410b4afb846e 0xcac3e3832e95fb 0x2bfe12888de8f8f))) (q (q (w 0x1ec2274c37b09d1 0x78c28847b18a42 0xe944014b01872e 0x25de0b689769007) (w 0x78411481b70d29 0x2a7e07a8a9e8d2b 0x1d621c0c4e10701 0xdf608d811f06fa)) (q (w 0x27a270c1310299 0x14041ea409f814a 0x2c0e0b980b08eb3 0x160a380c63f0e01) (w 0x27e433d48839106 0x9f44418185160b 0x113447588089107 0x4540268101103e))))))) (q (q (q (q (q (q (w 0x1e1450786b7010e 0xa0c0c2886113f2 0x220c00e82a904fa 0x21c2498718810f) (w 0x124e15489a4810f 0x18e431983890c01 0x22ac2bf89fb1342 0x20c0ef86d904fa)) (q (w 0x252415484a906f2 0x1b14249437982fe 0x27bc13e83791152 0x262c31c43798106) (w 0x5ec07086310c4a 0x81431d81f90da2 0x20c45018af70402 0x20c022804d00a2))) (q (q (w 0x25ac11340e180f2 0xde407087ff02f7 0x77c154827d0506 0x1b640bd40e1810e) (w 0x15340c4417b84fa 0x209c13e8ab91452 0x9f41bd88aa83f3 0xde4513857e86f3)) (q (w 0x9b431c4379866a 0x198a136c6350c6e 0x124e3338665133a 0x17943448a0f065d) (w 0x1564511454d82b2 0xcdc24286018afe 0x12841ee83d50736 0xde40128a2504e2)))) (q (q (q (w 0x3f424b80f50a9a 0x117c3004663904e 0x612331c2710cc6 0x1db2332c4e50e5e) (w 0x22f417983670a3a 0x7160e2849d093e 0x71422f841f10b5 0x19943ff81ad093a)) (q (w 0x9f433188ab098a 0x3d42a683790b26 0x18ac41380fd0952 0x226c31a41c583f2) (w 0x49c38282ec83f3 0xbce1c1848a85db 0xbb424f83dd07aa 0x7e422f857f0ab2))) (q (q (w 0x3f451280e5092e 0x3d42a68593004a 0x137c255818503ba 0x9f40e284c30982) (w 0x71641380250552 0x124a176c2370ea5 0x12ac261826d0e22 0x3f401281c50fe2)) (q (w 0x3941548827144a 0x28dc11241c584e2 0x14e2136c67b0b76 0x26ea1bcc63b12c2) (w 0x157c0c543ab8756 0x1bb42a985570962 0x112c31a418b8fe2 0x157c487857f0826))))) (q (q (q (q (w 0x154c2ab84b10ab2 0x7bc2c989330dda 0x76c0bd862b0316 0x12a431b818503de) (w 0x22ac50184c509ca 0xdc154827d04e2 0x1614499418b838a 0x20cc41e810083df)) (q (w 0x51c4be8a268827 0x1ffa030c30700c2 0x3843728225037e 0x62c154827d1156) (w 0x18ac070c1c503be 0x18d402d8410828f 0x24944e280f90266 0x9c40ac832b0a9a))) (q (q (w 0x62c4cd8411838a 0x124e3b48a3e883f 0x1652287c3950a1d 0xb6c4cd854d0036) (w 0x62c0a3820f083e 0x18ec5298630828f 0xbf6318862505fa 0x24944e28133148d)) (q (w 0x6fc053441f82b2 0x4cc504805b0382 0x14760ac8925138a 0x15360ac80a71389) (w 0x22ac4e2807b0a39 0xb640a381c504fa 0x5643e3841105b6 0xaa4043826c8823)))) (q (q (q (w 0x1254080408784fa 0x11341ae426d8036 0x26604c83788a3b 0x22ac26281c500f6) (w 0x1fc4043862b04fa 0x198e0c580e1028e 0x199607c85f311e5 0x199408080770c01)) (q (w 0x6fc0e080990006 0x71414182710ffe 0x9f445584c50822 0x3843f880870c56) (w 0xbf203bc6630316 0xe4c209857f00c2 0xb8c04c805d00b2 0x137c2ca818505c2))) (q (q (w 0xa0c3f8866300ee 0x51c0c581c50006 0x9f445584c50822 0x9b404380e10c56) (w 0x714001814701c2 0x186159805d8506 0x9f40c28a3b0d9a 0x1f24315405d80ba)) (q (w 0x93430b407781c6 0xb6433d827d030a 0x206a03bcb0500ee 0xed4004408795c2) (w 0x1bf417f85f103ca 0x2660438593030a 0x164c36480870cf5 0x25a203bc077055a)))))) (q (q (q (q (q (w 0x612043c185049a 0x94c2db40e19256 0x62e0ac8147865e 0x265c0c588d30d8d) (w 0x12da0e2c62b02b2 0x2a44147832904a6 0x18d2141c9f5092a 0xa0c09482e18dae)) (q (w 0x265424e4283938e 0x38414182e38c7a 0x18bc03b862b038a 0x12541f1428380ee) (w 0x127424f84650c6a 0x1524104832885fb 0x18f417e849f07ba 0x18ac0e28283048e))) (q (q (w 0x56428f818a8507 0xf342a487b28317 0xf742a483e285fb 0x8241238508876b) (w 0x62c11381a105fa 0xca40fd82090e8e 0x83c14182470306 0x4544f884968317)) (q (w 0x18a412a85490896 0xbf6107896f0afe 0x29343b384ab11b9 0x181c33743cd8342) (w 0x8bc129821d0a5a 0x275c19484a90c7a 0x9c45488293051e 0x164c15982af11fa)))) (q (q (q (w 0x83c14144118316 0x94c12a85de8827 0x14fc4f944df82b2 0x1ac4b782fd092e) (w 0x12140ba8a51066e 0x15fc2718115006a 0x62c20989e112de 0xc2455c84110302)) (q (w 0x137c19482970dbe 0x112c2bf8282806b 0x137c1948297006a 0x125a01ac411041e) (w 0x45400483cd0106 0x10440c0869901f2 0x68441882551496 0x180c250406b806a))) (q (q (w 0x13b44c983770507 0x285414142fd8c36 0x137422f84850e0e 0x130c28282fd0afe) (w 0x2894012872b0dc6 0x1dc0808a51152e 0xa4c12a8a4b0302 0x564208806b1466)) (q (w 0xd40d0883104a6 0x26fc02281548203 0x2427683cd009a 0x112c07e86e3149a) (w 0x1ac0ba810108a2 0x292c12a82530522 0x6844188a330dc2 0xd60c08411006a))))) (q (q (q (q (w 0xa5c370896f0825 0x18a4197832b0dbe 0x21a01ac20f006a 0xcba01ac0350316) (w 0x21e0ac806b84b2 0x134a080c0350cf5 0x94c197418b86d2 0xa0e471832884b3)) (q (w 0x15217ec0270e21 0x1c0a02ac0530dca 0xd221b4c1151432 0xda453b885b0206) (w 0x8c0d0822104a6 0x6544fb4377864a 0xf3615982af13f2 0xacc15788fd12cd))) (q (q (w 0x267c31a4411864a 0x112e14b88c08827 0x20c419489271172 0x24a43494451864a) (w 0xdda269c34914ee 0x159419584d31462 0x87411088c1052e 0x8c15481a11172)) (q (w 0x941b442a9864a 0x744f143698e06 0x3141958a4d06d2 0xaa415689271352) (w 0x18cc2288253064a 0xe941ec42a98822 0x112c4b7436987b6 0x112e493832a8823)))) (q (q (q (w 0x114619781b70d6d 0x53a154c2a90cf5 0x23843d744d3824e 0x20ac19244dd8352) (w 0x5d404083d889bf 0x15fc08a851d13e2 0xc240cf82af09c6 0x1b7c54889e1052e)) (q (w 0x954418832f0da6 0xf1c2c344ed864a 0x7ec3a382090a92 0x1b4c2ca84ed030a) (w 0x18cc26f82551062 0x7ee08082a90cf6 0x28ac1bb87cd0ccd 0xbfc1948565043a))) (q (q (w 0x65445c8559030a 0x27e41e6805d055a 0x1f1c33d863b0fe2 0xaa60fd8077064a) (w 0x9a2030c0610559 0x2a0c45284d9022a 0x1b4c33a84ab1086 0x26417f83290fe2)) (q (w 0x284c157882b030a 0x1f1c030878500ba 0x1dc19282a903f6 0x13942a5405d83f6) (w 0x2660cd806080ef 0xc9a0fdc19b09b9 0x16144ae426984be 0x7be0ee81ee8553)))))))))) (q (q (q (q (q (w 0x189a1bbc17304d1 0x1f1c22543c78b0a 0x112e23e859e879b 0x273a26cc3351401) (w 0x13402a44df8666 0xc5618a8acc80ab 0xac2272c56b0a81 0xc02a42b18ad6)) (q (w 0x13b61268ada80ab 0x218a282c34d0671 0x10bc4da450989ae 0x15da217c6670ce6) (w 0x1d0c316451d88ca 0x14b611885c88a3f 0xc92080c1010b29 0x18aa080c1010b26))) (q (q (w 0x65431543259192 0x130c281872a8a7f 0x6043d945039452 0x289401285028a83) (w 0x23f4030859511ea 0x140e08081a11466 0xa4c52684e90af9 0xd428188c11256)) (q (w 0x40403082ad0cf6 0x1d4c217866c8527 0x1b7431d83b90c06 0x8bc12980091462) (w 0xa5c157832901ca 0x25bc02e87b312ce 0x67c08080350a06 0x127a217c67b0526)))) (q (q (q (w 0x94c195860302b2 0x1fc446082970652 0x140c149896f085e 0xee433d8101006a) (w 0xee425b403580ba 0x15040d4429380ba 0x40403080350006 0x6541298282885f)) (q (w 0xa4c0808061085e 0x94c1948411032b 0xc3a141c2930202 0xa0c36f822503ae) (w 0x1e4194832f02e2 0x654149803504a6 0xa5c09c41958cf6 0x25bc3c88221036e))) (q (q (w 0xcac19783cd0006 0xd4080819502b2 0x4e60ac8824806b 0x19ec41886e10656) (w 0x1b4a01ac03500ba 0x404030803513fa 0x283428441958cf6 0x18dc49886348443)) (q (w 0x5c20081750896 0x1b42a483dd013a 0x5fc4b887470412 0xcbc369805d0772) (w 0x38c31582551062 0x18aa112c0350202 0x226c15780e30826 0x117c08a817500f2))))) (w 0xa5c157857f01ca 0xcbc369830f1522 0x654071862b04aa 0x45611280350202)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(11,114910240563337),(13,14966702233),(16,127008760782983),(22,6752269527285920596103),(26,16107708599),(42,67103279127421206809239691),(46,12953509966),(48,136901748514982),(53,106114483224721),(56,463918595676954641),(59,1121528812326486185),(67,106114483101729),(69,113261375783055),(70,117659959230615),(72,2139948428184489377798),(76,1121499123834757255),(79,66498631664601462463430801),(80,9664323616),(81,13825605664),(93,936862535504150543),(95,134702188167317),(102,116010692018355),(104,16644751392),(112,837770148085883052),(113,12953509935),(116,117659959230487),(125,8191327264458348617875),(128,16644579511),(129,136903627759817),(130,968387729405624455),(137,1116928445742768160),(138,106115154280591),(140,7584022545),(148,10469466139),(151,124800408707127),(154,4280149086538635550792),(155,12483526811),(156,16107446351),(159,126455515504777),(160,118479157797546218477649944),(161,1121528812259319953),(163,869290946088632353),(173,10470228001),(174,85771571175457),(175,12953559227),(177,83567246057489),(187,515041091276092816812334497928),(188,1842038772410589241),(189,72844680538322124993282214),(190,4462605538907061055616509398958228),(196,98967926169768),(197,36271648864106050285371436),(198,544992186337779753),(199,7969952794534623781014),(201,1049465170840576134),(203,792729753027223687),(213,8486322025807343861928),(226,12952387617),(230,537329149327595157081480634511),(232,32038452888361113923944458),(243,75566571647587284057178284),(246,130305752514731),(247,1085496717980688557),(251,72845418363038630533013646),(252,14362017814),(253,569519521129041418775824752775),(254,1116992767508578336),(259,1085497266461343889),(261,130302598029450),(265,9187437903399454187670),(269,463901001343385614),(272,1121528813870096560),(274,12953510061),(284,131951059410991),(285,7674566190327541407759),(286,34155253821948813988233265),(287,5167644698),(300,106114617442449),(301,1085495066498539680),(302,132503030833168),(308,869298093518225553),(309,1080969475564880016),(310,8228180197664971964550),(311,594269253753459172555980325003),(314,53881908715575),(319,118209782390931),(326,1085473624679514269),(335,481942341645951023),(340,1058470170803527855),(344,8486502173640661975161),(346,7932924208295196278922),(353,707145415577936006),(356,8523328107792261324935),(359,3948044629622269632539),(362,16442597483),(363,32439284351002),(368,1753114),(369,16644243488),(374,508965587134193711),(377,1663002),(382,70730351734161475378430087),(384,1126006022265495725),(392,435803256654173686345998860422),(394,207998410004414994353567965231),(399,544971293066715168),(402,1085462629361762350),(408,36271058496239748084465688),(414,297137346941367964621597106216),(419,58830784946218),(420,4726370957172189611122971573862534),(421,16443637867),(427,1040455773166362759),(436,999912930488664206),(439,864793943195303969),(440,8523368657784717525126),(441,65288635861763617979547793),(442,16711819465),(443,869298093518168209),(444,131957099659312),(446,8154379702874804502676),(448,69823436013043914066174088),(450,3099408829990284967942),(453,35737886261277),(455,32039633624114613744893962),(460,8670987641421523443850),(467,66800715464475091397607563),(469,111611974221965),(474,129756197945425),(480,58829241442318),(483,1062978719843836077),(484,74962293151167066548863143),(489,7933036814230610911367),(495,5302231072),(497,16107814993),(506,1121528814205788361),(507,116562259992721),(509,72845344589573134576918664),(510,132505379938449),(513,131955422773392),(514,136893560217632),(517,3210107309380807507974),(527,8117432186374928293921),(538,1085496168560328873),(552,8855306445777387389072),(567,224306345377817),(569,132506990280736),(582,5839077402),(584,1810588),(585,16711835794),(603,131955220938784),(607,596757225156504630374375481510),(615,109408387129442),(617,8117288054694178029595),(620,8486502194534135013582),(622,69521425919072438211379367),(623,1117025214175879373),(624,56826413324833400558870668),(626,1035949972367917177),(629,74962293200719305290121384),(630,62266800977620804803100806),(632,7785504850),(642,954876934147858567),(647,9224435015573210218635),(654,66528238821432),(655,105565331071033),(657,9187564045425672847533),(658,9187564032779745624237),(659,8855504637145870639246),(662,277330306866150151540777033775),(664,106114483200145),(667,131957099659344),(671,100616656707630),(674,968391031765778567),(675,75566756110527720127332527),(678,7084342435913606955041),(679,483357),(682,1117024664420073655),(688,869298093987930257),(689,869297544030847121),(695,71032878404550149320876171),(701,9187577545770603921478),(710,66528037658684),(715,213856219643910),(716,69521425946094037854437510),(717,216055242899462),(718,218254266155014),(720,222655064268806),(721,224851335921670),(722,224853617901608),(723,2877773149089082458118),(724,1080963428250927248),(726,963872585039945786),(729,216057524879400),(730,75264524655624065786445995),(731,10470162465),(732,179773641162792),(733,106114953126063),(734,164380478373928),(736,164378196393990),(737,3350835),(738,16643530811),(741,3099395317538511470598),(742,218258695880776),(743,222656742391880),(744,549710062648836114465542234251),(745,224306009833544),(746,7785160733),(748,544992735355478071),(749,9187564044322335940742),(750,71032878404550149321121931),(751,16107307040),(752,132505983885488),(754,10201727009),(756,1117019166324744326),(758,1085494518957547718),(759,10201260064),(761,1712160),(762,16644571322),(763,1085496168627699915),(766,4868293345967603203088656224075916),(769,131955220938833),(770,132504104591520),(773,1053969320290738311),(774,2031805),(775,14362542112),(777,9150404799259365212192),(778,8855495625550381531290),(780,106113610784913),(781,136353804386393),(782,75564800543959784178663558),(783,8120705083),(784,8670969628123867521163),(785,9187564043223428407462),(788,132504104468526),(799,14832836817),(800,544971292731113504),(801,131948576636976),(807,9150666051479267893455),(813,5792966772361025167496),(820,8120885304),(821,1121528813870309583),(824,127005875372078),(826,1035928531555983534),(827,70729798237272470224715911),(828,126457662332999),(830,132504104697902),(831,72543740526655808182812814),(832,119311441690777),(833,118211392749703),(834,8670969627573977489550),(835,544999334170386520),(836,12886147105),(837,16107307089),(838,9150666051479267770566),(839,972895730972352647),(840,1040449725315334286),(841,8191331766408306016398),(842,1058448728514699406),(843,463901001410535466),(844,100617059246215),(845,508942495779250208),(846,129204092354606),(847,12282380311),(848,8191322754810400415879),(849,113255066976270),(850,106114147655833),(851,544971292731129894),(852,224854490456104),(853,35738087784496),(854,132506722082992),(855,8191349782456284356758),(856,1044962122311065775),(857,136904768675993),(858,132504104542368),(860,1040449725382910154),(861,12214296627),(862,869297544232239264),(863,16643727447),(864,32439284318230),(865,136905573982361),(869,1085496716772614289),(871,842269349062525062),(873,132504104698031),(874,32989308706842),(875,712730),(877,12013289559),(878,100617461899411),(879,103916131229862),(882,1040432130981970062),(883,869291496716894365),(884,35737349390365),(885,544997684231585830),(886,15704318051),(887,134702188298408),(888,932347939015483531),(889,972895730905047175),(890,999917329071677587),(891,9150670557827942449320),(892,134702658117778),(893,869295345141883022),(895,102816619372691),(896,132505983983792),(900,8523395675534191083655),(901,12953550881),(902,292764765259038737),(903,70730351734181270345859210),(904,8634076139426088599690),(905,6494024117452704669832),(906,1085496168627437740),(907,991292),(909,14228807835),(910,1918659564040838266886),(911,32340684347767820887670790),(912,66528238559257),(913,2031733),(914,481917598876090382),(915,8191291231259122057351),(916,66525956890679),(917,8633913992245169733770),(918,32439351566358),(920,69521130730605173787492486),(921,93469629595694),(922,132505379938511),(923,128658296340550),(924,463924642386993199),(925,15905751100),(926,869297543963803808),(927,1058448728581857422),(928,62129386684433),(930,7969930299079226622057),(931,103915594293390),(932,127558852591655),(933,8892330556458223648903),(934,128106460790951),(935,7584178236),(936,69521425950599287017750662),(937,62129588273200),(938,1040449725315760270),(939,999917328870465671),(940,71637525718743957326094478),(941,8855301946026721869968),(942,9150670557827942711496),(943,134704738697416),(944,128656552321179),(945,968389382498336903),(946,122060220260487),(948,14564352146),(949,1130521717258764434),(951,12953428128),(952,977398780709625990),(953,1040455771018895529),(954,8120893496),(955,130307833176236),(956,8892393620046609809580),(957,62129588420682),(958,1121528813870252208),(959,106115489833113),(960,132502963167313),(961,1126034609567867050),(962,132504104689837),(963,999913480378343563),(964,66524816023601),(965,1085494518957400233),(966,66525755678752),(967,106114214789265),(968,1035925232752582790),(969,100616656593031),(970,106115422724249),(971,5903647236803349586055),(972,69521425955105635693084872),(973,999913480378728583),(974,3911169165215450349574),(975,69521425946094587946287304),(976,508966136822898735),(977,1035928531555958952),(978,544997684500291654),(979,136904701575337),(980,8560329705974331457736),(981,1040455772629491847),(982,1121530463808970968),(984,616566986015720789730278367437),(985,1121528264047100071),(986,136903627317308),(987,8670969627573507727499),(988,16712048856),(989,1040450275608510671),(990,1121528814205984976),(991,12282380423),(992,579425459811504062688765771947),(993,132504104632497),(994,118209782145162),(997,56825306493165181198278796),(998,7785554027),(999,5503410205),(1000,8120705053),(1001,12953550897),(1002,47834259185689),(1003,792729753094414482),(1004,16442474578),(1005,67103057766500569101770919),(1006,66528037625944),(1007,12953321533),(1008,75566719230552023475134634),(1009,75264524642109967228846280),(1010,16711876725),(1011,16711876668),(1012,35738087718944),(1013,7181320271),(1014,7584022607),(1015,999917878962192582),(1016,15772401851),(1017,132506990485703),(1018,127006076756137),(1019,1085495067505336465),(1020,8191327264457341984921),(1021,14362542169),(1022,869298643475431581),(1024,132504104444049),(1025,7564079388915934544008),(1026,198465338834984),(1027,8121098347),(1029,127008761258150),(1030,8523395679932774555783),(1031,103916064104594),(1032,9224214310052061986962),(1033,9224218816400803995787),(1034,1058449279075721355),(1035,118207768879242),(1036,126457662341207),(1038,544997682151170107),(1039,1058452027854921882),(1040,1040453574210543817),(1041,16443400242),(1044,8560329705972183711912),(1046,16712106016),(1047,9224457533572756660429),(1049,136903762043084),(1050,837765199746654363),(1051,1121523315976560841),(1052,5839167568),(1053,75264524642109967430238414),(1054,136903761952921),(1055,1058442131310518414),(1056,1777696),(1057,136905372786904),(1058,136905372664009),(1059,1085496168560468137),(1060,35738087784480),(1061,70428452388232082201436310),(1062,75264155666690598900261017),(1063,9224218816401273946282),(1064,1040450275608486038),(1065,1121515068162900149),(1066,16443482301),(1067,136905372663977),(1068,7969754636150751019153),(1070,544997684231733304),(1071,53199119357155448965939336),(1074,1044962122311327951),(1075,12953255969),(1076,1121524415823806571),(1077,932325396946477190),(1078,113809252556943),(1079,1126034609567867034),(1080,6577119285),(1081,12027736551604970176584),(1082,999913480378474635),(1083,64383048328715367900954771),(1084,819750800968704143),(1085,9187577533131924578412),(1086,121510599155912),(1087,119310837670039),(1088,463924643125338182),(1090,8670969628123868012742),(1091,9187564044874642219212),(1092,136354006221005),(1093,1040455772629557383),(1094,1044962121035997319),(1095,8523373161384344993938),(1096,16376332408),(1097,1040449725315375251),(1098,869291496381325465),(1099,224306345467980),(1100,4464621020978478514208),(1101,5906292758),(1102,5906292806),(1103,712778),(1104,14362288160),(1105,8892375600151817486536),(1106,1121528813870399686),(1107,1121517817747218592),(1109,16712007860),(1110,1117024664621359281),(1111,8191327264457341853834),(1112,1121523864994111639),(1113,824254950418817166),(1114,1058448728716075162),(1115,579423041480217957366827696266),(1117,66524815990816),(1118,4362510368),(1119,1747432393037717551),(1121,1126002723327918234),(1122,6899893028269067485329),(1123,1085463728873414798),(1125,8191286724913870004363),(1126,8486322025257252274310),(1127,1085463728604979342),(1128,1044962122311000233),(1129,106115020095645),(1130,8117409665079062012051),(1131,932341891634348177),(1132,106115557032093),(1133,8117414157133615882380),(1135,1040428282691272873),(1137,106115557187752),(1138,1126003273486385299),(1139,1085497266528559277),(1140,96218677100583),(1142,8486340044054479618216),(1143,105563585642528),(1144,134702389682322),(1146,98416425255046),(1147,579425458483194356600140841094),(1148,72543740504142208562675856),(1149,151044402599570505968350543878),(1150,127005875363990),(1151,8523413684433464967302),(1152,32439351566374),(1153,7969714102104837243027),(1154,8892389088408227872910),(1155,1040455773166624934),(1156,999917878962176071),(1157,69823804979453883109982342),(1158,69520097640890996886749318),(1160,63777513365559),(1161,864753254016565286),(1162,1062978720112394410),(1163,508942495980576800),(1164,129205167022126),(1165,8121024568),(1166,292766414526480401),(1167,4787230567801684267853193982386351),(1168,1121528813870399654),(1169,9187559539076595646664),(1170,12886179873),(1171,103916332572838),(1173,102266863739049),(1174,132504104632480),(1175,113259361722383),(1178,62127709175822),(1179,35738087735338),(1180,17531121683048928624328710),(1181,56826413423925238221193362),(1182,9224218816400871252138),(1183,9224457507731615899821),(1184,132504104444057),(1185,66498483964537087903039633),(1186,8523413693231168536710),(1187,9261387053816064991401),(1189,9187397371002539376776),(1190,75264524655623515695136942),(1191,1130531065322496166),(1192,58829241442374),(1193,968374537145409671),(1194,74962256293718160435380270),(1195,56826413423925238221193367),(1196,1035927977034801206),(1197,106115422920864),(1199,1053969871657287846),(1200,16108044397),(1201,96217066512527),(1202,96768768532615),(1203,1121528264047091879),(1206,9224457533572756398253),(1207,1121530463741853863),(1209,69520134529876093897367686),(1210,132503232192657),(1211,65289410557456870878118033),(1212,1121528814205984944),(1213,8670992134574984798343),(1215,15705358435),(1216,7181295642),(1217,69521425955103986492752072),(1218,486447590205251631),(1219,1121523315976298665),(1220,8191291231262544879761),(1222,35737819283481),(1223,58830784872486),(1224,4966539293),(1225,1117024664621293736),(1226,10201538649),(1227,106114617516192),(1228,8634076139426289926282),(1229,16107814944),(1230,58830785011762),(1232,70428415494743934782554318),(1233,8892330559207405863110),(1234,96768768655499),(1235,16443400338),(1236,102266863780006),(1237,14362288217),(1238,128649773236262),(1239,128104850071694),(1240,1121528814071316649),(1241,15705161754),(1242,463919145969901590),(1243,9664208929),(1244,15705161810),(1246,1121531011081502901),(1247,1810633),(1248,106114953126033),(1249,7969808679346547925128),(1250,12886081569),(1251,106115020071065),(1252,106114214731921),(1253,9187564045424129376432),(1254,1085496164869308521),(1256,103916131229846),(1257,8523413690482456576143),(1258,96768433111086),(1260,96768768565387),(1261,9150666051479267508390),(1262,65289927079803932852248712),(1263,15705292986),(1264,136904768463029),(1266,113811198722191),(1267,1121523862846480534),(1268,508942496047759407),(1269,58830449401898),(1270,1058449279075877039),(1274,118209782366361),(1275,842273747646120104),(1276,106115422871725),(1277,16443400372),(1279,106115489980585),(1282,62870636662092568835793031),(1283,1022417732472488078),(1285,8191291231262276198539),(1286,1121528813870096557),(1288,13356163207),(1289,842273747176317063),(1291,15704121419),(1293,788210208870621322),(1294,792729751819272330),(1295,8191349782456284315798),(1296,102814874558598),(1298,12282093703),(1302,118209782145048),(1303,9224453029973129044138),(1305,127005875388591),(1306,96768432914478),(1308,56630687948822),(1310,1040437628540108969),(1312,2031676),(1313,16710836284),(1314,108809485518330779562426408),(1315,66496823744058005491163275),(1316,9224218816400804126867),(1319,8633913996085943459883),(1320,117657945956491),(1321,508942496047685664),(1322,1121528813870252205),(1323,265742617134940179),(1324,8120885328),(1325,968358042658816138),(1326,8154402220872941338760),(1327,64080005136009323428872337),(1328,1121444141474398230),(1329,869298093920878737),(1330,517507299247044817684809220232),(1331,66801158213357756927279240),(1332,8120655901),(1333,90068884532268669761585190),(1334,98967926202513),(1335,100616455266439),(1336,127005875183751),(1337,74962256293718159898493070),(1338,4482848325663525781442146834940040),(1340,59929960882226),(1341,8523395675534191108231),(1342,62871780292669494613074056),(1343,102266863665299),(1344,932341891634380939),(1345,136905574195431),(1346,481917599077490714),(1347,8670811988390866698375),(1348,932341341542989970),(1349,106114617417881),(1350,7583563793),(1351,1085495067035623600),(1353,136904768585881),(1354,1121528812057993369),(1356,842273747377504394),(1357,481918149437308975),(1358,132503030800430),(1359,100615582834826),(1360,7969898747490334834833),(1361,936862535234707471),(1362,544997684231667760),(1363,136904701452441),(1364,58830784905258),(1365,96768432128039),(1366,297139463151911136130586968102),(1367,105556874756128),(1368,6678442016945168629896),(1369,103916399558813),(1370,7248289851),(1371,7785340978),(1373,8228094636420488208523),(1374,75564763632450092364177547),(1375,16643711008),(1376,7969808679346547925142),(1377,1040445325121503367),(1378,8120885280),(1379,1085494517682217105),(1380,4464621008333423632416),(1381,1004420376393031823),(1383,8560329705974331482318),(1384,96768164479022),(1385,936862535503691847),(1386,127558851780647),(1387,1269847),(1388,1049431081818857606),(1390,842269349196734606),(1391,136903693885490),(1393,463901001410535438),(1394,127005875159086),(1395,1085494517749383337),(1396,66496823744058005826723980),(1397,13355384919),(1398,1080969475833340078),(1399,3948067150369521066031),(1400,8228225255655572308142),(1401,59380809195562),(1402,991340),(1404,132503030833198),(1405,508942495175229478),(1406,1080943078560579598),(1407,1085494515534741673),(1408,9224430507025914781835),(1409,62871263855890825760309384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2501526,get4 s2501526 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2501526 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200418484ed0309 0x1741dc8a25022a 0xd4071862b0da6 0xa5c416405d844a) (w 0x89402e86fb030a 0x95419781590da6 0x40401a80e30c56 0x4dc0238156806b)) (q (w 0x5f40a840478276 0x23440df88de80bb 0x40656e862a81c7 0x4ea08ac1b70565) (w 0x1c0444137809a 0x54c4924089800a 0x147c31e417582b2 0x65628983b482fb))) (q (q (w 0x89631d82450bf5 0x93c0cb42458c62 0xa0e079865a832f 0x542149c68113b9) (w 0x271c2db4047808e 0x2a221e6c5e5061f 0x68407888f503c6 0x22200c8fd1466)) (q (w 0x228a208c6dd0d32 0x2712209c42d0c7e 0x1da217c159132e 0x19e421f407784a2) (w 0x9be0f1826e8897 0xb4401f81f103a1 0xb1c31e41f185a6 0x30408d44e98c22)))) (q (q (q (w 0x1d3c31c44ed818a 0x22d2284c63b0a07 0x1f4462836f09da 0x29b44cb802f0e7e) (w 0x2b9c28444ed82b2 0x117c0e689b50c6e 0xa0c09280e50c6a 0x34c098802f0cb6)) (q (w 0x18cc0ac8997124a 0x5f442e41cd8102 0x20f431b863b0c7a 0xec416e81990a8e) (w 0x8a411589af08be 0x49445980af014e 0xbc46280d3039a 0x265c17884ed124a))) (q (q (w 0x1d4a276ca6d02b2 0xc642a4863b07c6 0x5644cb8631039a 0x1e400480810c72) (w 0x5343bb809700fa 0xdbc00480d302a2 0x24940bf807d00f2 0x25e4f68159132e)) (q (w 0x4c40698a5d02a1 0x29b401780af118a 0x265c49284ed012e 0x56a04bc15914da) (w 0x1a220adc6890606 0x56e0ad815914c6 0x16c17382910299 0x1af20e6c13303be))))) (q (q (q (q (w 0x25a148c253132e 0x249204bc15b0302 0x28ba18cc1590522 0x239412b800912f6) (w 0x1a744f68585102a 0x1d3a276c2cd041e 0x46c07282a3062e 0xa0431680090056)) (q (w 0x18c40ac827104fa 0x1eac31b42a381b6 0x2bcc31984f50dda 0x4c400486390956) (w 0xa8c17482eb0386 0x564148863b12c2 0x2acc40984ed0c72 0xba60ad8319012e))) (q (q (w 0x288450283f91365 0xdf2284c257024e 0x5440338281143a 0x95c284814d05d6) (w 0x56c0ac80db05d2 0xc64559881309da 0x286c29342e9812e 0x1941068a49127e)) (q (w 0xba4536818503aa 0x2acc27681591026 0x1382174c319012e 0x2314032837d81a6) (w 0x14265598a6d030a 0xa0452f84330535 0x149e06d813111aa 0x474172863f02a1)))) (q (q (q (w 0xac50289650452 0x36c293800900fa 0xb5414d4151839a 0x54412b863b0546) (w 0xba428480db039a 0x56c14884ed0c72 0x25c18c8ab302b2 0x1f4015885e812f)) (q (w 0x56e112832082a3 0x73626b84131085 0x18da148c0f91095 0xcfc3d242a3954a) (w 0xba6063841c85ab 0x9aa0adc15b0c61 0xdc2101c2030152 0x1a3c35c83d900a2))) (q (q (w 0xc660758a5684d7 0xdc61cf83a309e5 0xe7e0da81af0961 0xe8e4bc83af0ef9) (w 0x19221d7c3370f61 0x72c34b441d92b2 0xfc1a085ca89db 0xd8420a840d13d6)) (q (w 0x12944c083c506e2 0xf061c483c10fd6 0x12820e0c1c115b1 0x18c20b2c3e502ca) (w 0xd43444415806a 0x133e26284ce8a13 0x12aa293c085150d 0x27122a0c88b0fe2)))))) (q (q (q (q (q (w 0x25fc2ab4547806a 0x150431a8577881e 0x7401287108a83 0xbf22cfc0030b0f) (w 0x9c42cf82ab003e 0xaae3f880030a82 0x17ea17ec61b0941 0x9c42bb416382c6)) (q (w 0x150630586350f7e 0x167e2fd84e90e19 0x7e22e4c4e90645 0xacc072801b0c36) (w 0x15040d282ab0a4e 0x1eca0fcc1a500c2 0x1efc509827d03de 0x7e42cf80610952))) (q (q (w 0x1504293862b0036 0x7e620a82ab0a8e 0xaae1ee850905f9 0xbf630d85090939) (w 0x18f43ae851315e9 0xbf403f801b0e96 0x1412293c1f907f2 0x216401488890862)) (q (w 0x80c13381b7005a 0x1fc01580f5015e 0x4541334431806a 0xbf401a852701ea) (w 0xe6c508836884cf 0x99c0018205078e 0x1fc00d84a90f36 0x1e6a102c2fd03f2)))) (q (q (q (w 0x1e6a133c01b0756 0x99c03483c70736 0x5b410280ab0416 0x6c25480030862) (w 0x7e403f802b0a4e 0x8dc151406985fa 0xf74055c63b0c7a 0x18ac20a852700d2)) (q (w 0x1a416482aa80d3 0x8dc2e4420583f2 0x99e4fb82ac8417 0x82c31d8ac70d96) (w 0xb24102860b0a12 0x10543158069034a 0x2b74133406983f2 0x1fc034819f1166))) (q (q (w 0x2fc2bf406983f2 0x2fe091812102da 0x120423f8af10d25 0x7e4015807f017e) (w 0x3d415780031532 0x5da05fc0691422 0x1fc4b383f912ea 0x1e8c509827d0032)) (q (w 0x2640fc803500c2 0x18204cc0bf00d2 0x2660348099034a 0x1a404c819f00c1) (w 0x29bc284860e80d3 0x10dc19c4099833e 0x20f409083750afe 0x6c07a84dd06d2))))) (q (q (q (q (w 0x66c0d2801f0132 0x665378019004e 0x18ea00fc0690c5d 0x105431580bf922e) (w 0x22320bbc01f0132 0x1f1434141a589ae 0x1fa400f41f98006 0x1a2404c862b046e)) (q (w 0xd40fc84150032 0x1c9a00fc1a50c76 0x7ec15941a5803a 0x7ee04c801f034a) (w 0x79c2898ab50c5d 0xdec24283370736 0xa1c2bf857d0306 0x105400f84a90df2))) (q (q (w 0x2640348003000a 0x7ec3df85930032 0x7e5088a2507aa 0x1bcc07e87690ec5) (w 0x1bca00fc005003e 0x79e00f83f11066 0x16b4233891d0bf1 0x142425083f90c6a)) (q (w 0x105404c80190c56 0x7c1ee81e700d2 0x7c0fc8176803f 0x6423e86f2803f) (w 0xf4a00cc01f0a12 0x125435083f71006 0x564015807f06a6 0x27a00fc0f50a8a)))) (q (q (q (w 0xfdc06e811d085a 0x217c03282010152 0x3741a684828133 0x66c01688590052) (w 0x24945588099030a 0x151c03f802b003e 0x3d400c803502b2 0xa60018676803f)) (q (w 0x25ca00fc01f0a11 0x89a016c0030106 0x2660cf81d50496 0xe4c02f887500b1) (w 0x2ad202fc07b0f0e 0x27e3f4849f0a66 0x142a08ec1810eb5 0x150c3ed41778fc2))) (q (q (w 0x66e1a88865120e 0x242c43c80230209 0xda419c419f920e 0x57c36941e786a2) (w 0x103c39184f083f3 0x88c38841fb8c72 0x27b2102c90706a2 0x16140f08177145e)) (q (w 0x82e19d874882ef 0x59e0b382c70e19 0x12fa113c4711131 0x94626d819904a2) (w 0x7860f085850f05 0x164c11483cf0a21 0xf6c02b871084cf 0xa8e26b85b484fb))))))) (q (q (q (q (q (q (w 0x265a155c6a9063d 0x1d341ec42c782de 0x12ea164c54b0456 0xbf63be84d70796) (w 0x6de0df81b70981 0x12220dfc2f50fcd 0x644360434d8876 0xdee01a862c86a7)) (q (w 0x25321d5c6b50309 0x6121e3c0350956 0x285c31943cb8f1e 0x1734440895087a7) (w 0x73c49c85bf0682 0x197a0e7c38909f2 0x2aba216c65d0b1a 0x8960be8631044a))) (q (q (w 0x6a12dc25b0e29 0x1e431544319596 0x9dc15b81f0886f 0x1f7c16941b18362) (w 0x256c317862d04ee 0x18bc4698129006a 0x4e431941f192b6 0x4e6497826503e2)) (q (w 0x2a82169c9950c79 0x884369443b8902 0x64c547422184aa 0x15d222cc45906b6) (w 0x117c2c04467939a 0x120625284f488e3 0xa8a241c4ff0c71 0x552151c921043a)))) (q (q (q (w 0xf4c27b40df81be 0x13fc24181c30a26 0x131419d873682ab 0x7ac1eb821f0e2a) (w 0xea44d183f110ea 0x7fc2958593066e 0x18d21d4c4ff02aa 0xea410282a303f6)) (q (w 0xfc443a81eb0956 0x7fc27f85930a56 0x263c328415582aa 0x55429441eb8ca6) (w 0x26120aac4ff03fe 0x7ee31b86390dda 0x4ee46d813b02a5 0x62e29d818b0a71))) (q (q (w 0x2a120ffc3eb0479 0x158c39e420584ee 0x804186423d9392 0xc363f987ee8403) (w 0x18da1d4c7f30bd9 0x7540d543d3868e 0xf344e2448382fe 0x6c21888ce879b)) (q (w 0x1216232885c8863 0xb0e50282c30159 0x23a415044bf84ae 0x1b5416b83170386) (w 0x109420c44db84ee 0x13d61608774884b 0x270c0a789bf0065 0x1240eb818501b6))))) (q (q (q (q (w 0x67403087f48067 0x75e2168660833b 0x10b63f1883b1089 0x74a27bc5150901) (w 0x21ac4e244ff83ea 0xac4249863c8a0b 0x7406389e504da 0x7cc0d785b88563)) (q (w 0x8642318015068a 0xa2c2208445042e 0x5a411a870d0642 0xd431885fb0812) (w 0x1b40728635095a 0x210c47c40158c56 0x28b40b3863d06a2 0x2402886b90bf6))) (q (q (w 0x54224862b0c62 0xac41dc801d04da 0x5601a80c713ca 0x15fc31e84e9044d) (w 0x1a2451686310c76 0x112421480f9006a 0x17cc1ec405185d2 0x1a242278495002a)) (q (w 0x5617480f9006a 0x125400a83f91415 0x11243798009089e 0x106c02880c705d2) (w 0x5b45234015818e 0x59e2c482d080a3 0x3fc2f285f30349 0xba424a80c7002a)))) (q (q (q (w 0x6be0b7814e82db 0x241cb85f307a1 0x1140d74227892a 0x241cb83db009a) (w 0x3dc11389c50b6e 0x109c21580c702da 0x1254224844f0fde 0x31c52d404585d2)) (q (w 0xe0c243416d85d2 0x5b407f801d07b6 0x12542278015018e 0x1143db840905d2) (w 0x116174844f092a 0x13142b685810c79 0x18ac0c8829f054a 0x121c1c183db13ca))) (q (q (w 0x10244d386ed0aa2 0x39431b8639092a 0xba42278449018e 0x5b600a862d008a) (w 0x2a02113c3dd0a6d 0x279413e82270336 0x22bc01184c51216 0x9ac25589070976)) (q (w 0x125400a80c702da 0x114174844f0892 0x8e0fe8630802b 0x293a022c3ef0ea5) (w 0x6440f582150d82 0x31e11c86370c5a 0x5b6001879501fd 0x6941b48999080d)))))) (q (q (q (q (q (w 0x760048025003a 0x740b68909018d 0x543dd849501ca 0x31e2c38008803b) (w 0x61c0f586bb05a1 0xcc178824d134a 0x9f433f833b02a6 0x5bc0e1804900ae)) (q (w 0x5b407f88cd11ee 0x18ac06380030106 0x543dd8495003a 0x29c0dc8894803b) (w 0x1240b78253134a 0x1eec46681e3003a 0x20c00a8003006a 0x113423b8692803b))) (q (q (w 0xb1c44a4033892a 0x20c019801d04aa 0x5424a8452803b 0x18b41a9862e80af) (w 0x1bac32b40c78c6e 0x131413b85830caa 0x18b40c884b3054e 0x98418180350c6e)) (q (w 0x1dfc1858185065e 0x39402b833b138e 0x3fc00e862b02de 0xc08380150f76) (w 0x1ae40634057806a 0xd40a68a650606 0x18c1c9862b02de 0x4cc3aa80c682db)))) (q (q (q (w 0x1a041c9816d009a 0x18ac02b8111022e 0x3fc08380e5003a 0x11a00ec0350006) (w 0x29c1d6825f0ffa 0x13403185310152 0x130406340578266 0x22b42dd862b08a2)) (q (w 0x4cc02b832f138e 0x1a0423e816f006a 0x1640e18afc80af 0x265c315808b125e) (w 0x6140d7847b10fa 0x5bc0a683090616 0x2c0a053c68100c6 0xc2c0c280a704be))) (q (q (w 0x15c0a68a650612 0x44408b868100c6 0x5bc08380e510fe 0x7401a800301fe) (w 0x24bc1e1863280af 0x5b60de832e814f 0x5bc0b6419b824a 0x1a9401a800301fe)) (q (w 0x49401a800301fe 0xd400180ff02de 0x2084063416d80ae 0x6be0b7876e834b) (w 0x54a0f5c03512ad 0xce2031c063074e 0x70c0f58063034a 0x5bc0728035042e))))) (q (q (q (q (w 0x18ac045801b125e 0x6bc0c28377049a 0x5bc0838327045e 0x37406d8057003a) (w 0xd400180ff02da 0x18dc11c8ae2834b 0x24bc01a862d035f 0xd3c1c041eb8c56)) (q (w 0x7ae20188d903d6 0x7a402c83830d45 0x180c315892f0116 0x1a3419d80a683d3) (w 0xe5402c83b709f6 0x22c31587a703d2 0x18b40d786030806 0x18ac49781eb0672))) (q (q (w 0xc0c46c830b006a 0x740b78107132e 0x3fc06e810f00ae 0x52c46c80350006) (w 0x27240b681a50292 0xc07f81a511b2 0x5140cd401d806a 0x743bf816f11b2)) (q (w 0xd400180ff00ae 0xd400180ff1282 0x1bdc29084ea803b 0x16612a862a80af) (w 0x612045c8a709bd 0x215c46987c30dce 0x54c12a8834814f 0x6040c1830900ae)))) (q (q (q (w 0x1d741d289150762 0x29c49685210666 0x1de202bc7f10116 0x234c02b828d0a42) (w 0x22e06d814c80af 0x1b4c12981590bbd 0x18bc0af83290656 0x41e04b89b6814f)) (q (w 0x21420a2c09702b9 0x1fa200ac7bb002a 0x52617a88490362 0x1f2a0a5c8150c39) (w 0x12aa024c0530092 0x284c004415d8b0a 0x11620b6c1e503ba 0x105c43b419b8e02))) (q (q (w 0x123c2138a1e834b 0x58e0b18630835f 0x6c603a80730b2d 0x15ca0a5c5850295) (w 0x77626684af06c6 0x193a0f4c70f0ea9 0x13420f5c01508fa 0x19c3e541fd8bd6)) (q (w 0x76003801c842f 0x1d4a113c88f0029 0x22c44f3424d87ba 0x8e4345875284bf) (w 0x281a11cc63b0c72 0x9860f18b010106 0x233a135c1a10c45 0x233a136c1a10102)))))))) (q (q (q (q (q (q (q (w 0x3f4082407d80fa 0x11f454f811e81fb 0x1b5c31e862d0c6a 0x3740ac87170daa) (w 0x18bc00389250d12 0xa3617a8630820b 0xb0a082c62f020a 0x258c492868902b2)) (q (w 0x39451c42b1938a 0xad615a862c8587 0x18cc1f2825d07c5 0xb1e07c84e884bb) (w 0x19d2168c98d0c59 0xb44421857f0dde 0x6c318861105c6 0x17ec12b826504c6))) (q (q (w 0x127c22f83e507c6 0x8bc24a8633093a 0xb4412e849e85a3 0x1acc308425d892a) (w 0xe8c41987ac85a3 0x2bd40ca849e85c7 0xed422f87b8832b 0x65431e849f093a)) (q (w 0x27120cac25d092a 0x10ba123c249048e 0xdbc1754249849e 0x5642c9895b0502) (w 0x19c149425d800a 0x271401780d309c2 0x9741958185124a 0x6540ac85931492)))) (q (q (q (w 0x5440c2425d8036 0x27140048a6d032e 0x54600d8159124a 0x1e5a0cbc1590656) (w 0x249400480db01ee 0x5640cb83cd12b6 0x16da0cbc25d032a 0x65c55d8925047a)) (q (w 0x65e00d819502b2 0x8f61298a8b0b6d 0x48a12ec159065a 0xc0e07b82e98056) (w 0xc0c00480f3023d 0x564184c7ed08be 0x18ec4928a6d01b6 0x97431989c504ae))) (q (q (w 0xc2e0ca84950036 0x47c196c45f0fd9 0x49c26d862d01f2 0xc2c02d80790f96) (w 0x65c31781590c62 0x18ec4928a6d01b6 0x97431989c504ae 0xc2e0ca84950036)) (q (w 0x18ea1a2c681023d 0xb8c520434f8fda 0x105c21980f30336 0xc0c24782f50012) (w 0x27140ac87010bc2 0x18c418581970c5e 0x12540ca801b04ba 0x66c184863a8337))))) (q (q (q (q (w 0x36c4e2863302b2 0x6c0ca825d124a 0x3cc1a2419b892a 0x66c09d804700ce) (w 0x24940cb815901b6 0x65400d825d138a 0x61401782928337 0x24940ac806500ce)) (q (w 0x9740cd8151138a 0x123a181c1950036 0x34c3e58127020a 0x65c181813b138a) (w 0x24940cd815102b2 0x4160ca801b04ba 0x70c11182d70569 0xecc1d6820d015a))) (q (q (w 0x3240178185020a 0x1f2c09d8a75024e 0x54407980d30606 0x271449281590336) (w 0x65c00d825d0c5e 0xce2082c30b032a 0x5d41d6803101ba 0x2764158854d029a)) (q (w 0x414003805b00f2 0x97449289c50616 0x41600d819502b2 0x2154178857f1481) (w 0x265c46c413b820a 0x18fc25f834e82eb 0x271409d807908be 0x125424881750c66)))) (q (q (q (w 0x41400d819502b2 0x36c0c2413b800e 0x27642a6814f005e 0x271402d807902b2) (w 0x1b543164197924a 0x1444fa862f024e 0x29b406d828f060a 0x271403c8747032e)) (q (w 0xbc400d8195124a 0x51a03cc13b020a 0x6540ac807902ea 0xcba03cc1050036) (w 0x4ee00d823d02b2 0xbc414b86c31481 0x239c1a74147820a 0x6143a38209002e))) (q (q (w 0xa0c08f802f08be 0x51c0a880f301a6 0x18cc03c801b02b2 0x41409d89c5124a) (w 0x1a2200bc195092a 0x5e0ca801710ce 0x9dc480810b054d 0x41612c862a80f3)) (q (w 0x22085c0170ec9 0x5643c7401d803a 0x23642b088668277 0x234c4e0413b8276) (w 0xf2a09dc13b02b2 0x18f2043c08702b2 0x219c17b87b514d2 0x256c09d86250c5e)))))) (q (q (q (q (q (w 0xc3c043c159010e 0xcc00a413b90ce 0x3cc00e40338d22 0x7604385b710ce) (w 0xeaa0a3c47d0c19 0x564373813b02b2 0x21c2db813b0f86 0x219c07b801c8277)) (q (w 0xcac0de88d8803b 0x48c04385b7065e 0x764338159003a 0x117c31d81190bf5) (w 0x7600e80870276 0x21e22b80dd0835 0x600085ab01dd 0x271407b815905d1))) (q (q (w 0x3be00e8689003a 0x564015810b0151 0x2714492868100ce 0x7434480ef003a) (w 0x46600e89c481ef 0x18cc1fe832d0c75 0x3dc4e2847707ee 0x3be00e868901de)) (q (w 0xf0c29e833b0e89 0x2a4058806d045e 0x54c06d820081ef 0x5209dc05b00a2) (w 0x4a436a415188be 0x1b5418b872c82eb 0xec4574841a832b 0x220cbc337075a)))) (q (q (q (w 0x6bc07d80dd00a2 0x56400b81970672 0x3e44e2892501de 0x29020cdc01d0d12) (w 0x106c19b83ff1086 0x18bc17a819b0196 0x111c1b680ef06b6 0x115c23e85c48337)) (q (w 0x1a2400b80f90336 0x29020cdc01d0c5e 0x6be00e868908fa 0x1cb2104c61f0c5d) (w 0x135c31d853d0636 0xf740728583098a 0xbd40d782090c7a 0xd6c317819b0c5a))) (q (q (w 0x65a0cdc36d01de 0xffc19b81978e36 0x18f40cd84571086 0x1a240ac80170412) (w 0xdb4077835b124a 0x7431782f5035e 0x6be00b845c8337 0x11dc4928159032e)) (q (w 0x82600e86890d02 0x4dc18e822f0a99 0x11c0a782bf05e2 0x3e407981110c5a) (w 0x24940ac8209022e 0x18fc23e863d0336 0x7434486810762 0x45e00b87f88223))))) (q (q (q (q (w 0x39421384d30329 0x56400b845b08a6 0x5c08887ee829f 0x3740a742098336) (w 0x3bc004805b0412 0x18b431789c5124a 0x1a240cd8111022e 0x65c19c414f803a)) (q (w 0x277422a8031082e 0x66c088814f01e6 0x24943448159002e 0x74318801d138a) (w 0x53e00e86308223 0x131c2bc846d1039 0x18ec31e855502fa 0x5400b81bf0c6e))) (q (q (w 0xfe4340814f003a 0x1a244e2862f07e6 0x18aa088c111003a 0x7b446341978102) (w 0x6220cdc0810eba 0x93c43a88171582 0x24940ac822b045a 0x5c08c8081003a)) (q (w 0x18ec37581870222 0xf5c1ec833b0336 0x5c08881190102 0x240a0cdc6370c7a) (w 0x56428281bf81e6 0x7b600e892501de 0x18b2104c159037d 0x18e411784ed09ca)))) (q (q (q (w 0x2402d8621015a 0x66c31581ed0412 0x4640778159002e 0x18f431789250222) (w 0x220cdc01d0c6e 0xccc0188a7d0526 0x740ac89250336 0x66e088811901de)) (q (w 0x18f4077801709c9 0x1314356863a83db 0x2b8c37584b3045e 0x1a14442806d0676) (w 0x8ec392420d8322 0x644106863909da 0x5c31581ed0c5a 0x19c31b862f02b2))) (q (q (w 0x46423d84770672 0x7431e89250222 0x1f7431d41ed8336 0x7b404080ad04ae) (w 0x18f431b845f02b2 0x11ec23b833900ce 0x66c49281110232 0x46600e8689003a)) (q (w 0xc320cdc01d0d11 0x7b600b875d066a 0x2402d849901ed 0x56419980310526) (w 0x2714492811101de 0x1ca431640f7803a 0xd6c3cc81170812 0x7b431d868701ee))))))) (q (q (q (q (q (q (w 0x66c08880ef002e 0x18dc57a85130ab6 0x18bc31e81190c66 0x1a1c3ae863a81ef) (w 0x144c07b845f08f6 0x66c088855b15ea 0x15fa07bc6370c7a 0xbc0c281f70696)) (q (w 0x1ec3108a7d0c72 0x2714492868902b2 0x45e23e81be80f7 0x17c44385650d85) (w 0x45c004862100f6 0x3bc00b81031246 0x1a2423e89c5124a 0x160a03dc01d02b2))) (q (q (w 0x1ec26c87ef0326 0x1a2423e80ef002e 0x2684359407b803a 0x45e23e80170926) (w 0x1bd43a889771305 0x5c08b80f301a6 0x11f44e2892501de 0x250a08bc01d0d12)) (q (w 0x1bd422b83390196 0x46600b80f301a6 0x116c4d3833b0af5 0x8020c9c01708ae) (w 0x43c3618047052e 0x2b431c84a50326 0x141402d862114fa 0x45c08181190012)))) (q (q (q (w 0x271449280ef002e 0x1ec344847d0c6e 0x44407b801d02b2 0x2a409b813a808f) (w 0x1c5a03dc05b0162 0x82423e863d051a 0x74492801d0c5e 0x8dc12081d08163)) (q (w 0x14f449b81f50abe 0x9dc55a858f0e9e 0x160c26282910c5a 0x18ec1f182f5002e) (w 0xbd438b863d039a 0x2c400480370c5e 0x5c00a882101de 0x3de00e8631008e))) (q (q (w 0x55a08bc0171099 0x65417880e5010e 0x21e0ac80170daa 0x106c03d810f08ad) (w 0x21c093805101ba 0x56408b862d029e 0x2402d862f0222 0x271449280ef0162)) (q (w 0x11c00e801701ee 0x4ac0088000808f 0xafc04386a70e5a 0x10e4316814f04ee) (w 0x16c01b862f0212 0x249407780b10012 0x600e80f7138a 0x3e422b818f0835))))) (q (q (q (q (w 0x2c44928159002e 0x431e4011803a 0x18aa000c011008e 0x11f42fa401184ae) (w 0x74344801d0002 0x36c182814c8003 0x1b41c483c4806f 0x17c031833b0c66)) (q (w 0x123c3b586390d5e 0x2af407c814b0836 0x54c0a680dd1276 0xdf4004813303b6) (w 0x60c0bf8065060e 0x40778159002e 0x744e289250d12 0x216408a8a66808f))) (q (q (w 0xdc0a9893b01f2 0x14601781590002 0x18e00e81470d11 0x143a03dc26307f5) (w 0x163431c85850e76 0x1ec31d88910ab6 0x11c0c28689005e 0x740ac8925138a)) (q (w 0x1ee19b85690002 0x21542b480dd083d 0x2902043c9250d12 0x1a2401781591296) (w 0x139c2c040b1938a 0x37419c87170c7a 0x18c03d80870162 0x1c4e2805105e2)))) (q (q (q (w 0x24940998037030a 0x564000801d0d12 0xf743214051808e 0x18e4054822f04c6) (w 0x1440f2804f0e26 0x4cc01b8185005e 0x2494344800102b2 0x13e023801d138a)) (q (w 0xdc0c2802f0505 0x56402780090262 0x2494344800101de 0xde023801d138a) (w 0xce40c282810349 0x3cc0698977005e 0x2434082930262 0x11c01b805b00ce))) (q (q (w 0x5643448925138a 0x600080ef003a 0x7631782050c71 0xd5445b40378c56) (w 0x18aa023c00314f6 0xbf4114404f83f2 0x15e2028c2550546 0x18e16084a10f02)) (q (w 0x36006800f131d 0x18aa03dc3010c55 0x5c31a408783aa 0x3be00b87fa8163) (w 0x125a04cc0990c55 0x21bc2bf40f3802e 0x7842bf40f78b26 0x18d4077889a81f3)))))) (q (q (q (q (q (w 0xf3c34a81848213 0x3bc24e410f8552 0x44640c863481df 0x422077c68901dd) (w 0x3bc01a801701d2 0x4261de877a81df 0x2c203bc0770c55 0x23f400d40b18d7e)) (q (w 0x2c424e411581de 0x45e1c384868163 0x28cc03080f10df1 0x6c0d081150afe) (w 0x2b5c45a411581de 0x46631780170c6a 0x12ac31c88690975 0xcec13882770232))) (q (q (w 0x18d4207844514c2 0x168411f4133802e 0x9d425385e30b9e 0x4641388ade826f) (w 0x18d425684ef026e 0x1f944884119802e 0x5c31a862f0277 0x18d456b80f6828f)) (q (w 0xbc43a740f7802e 0x3dc0c281d5109e 0x18e40a388430c76 0x18b409980ed0232) (w 0x118423187a7022a 0x164c31a849d08be 0x2c4077801b002e 0x12ac130841081ef)))) (q (q (q (w 0x22cc11589db0312 0x164c0d0826d0dca 0x2b5208ac08101de 0x176413a8901098a) (w 0x18f408a862d02fa 0x18bc4e280170c6a 0x3bc00d8631020e 0x2a7c06d8048822b)) (q (w 0x1b9447e89a9124e 0x225a024c0ef0342 0xd8424d4117822e 0x129c08b889d10e6) (w 0x166c2d185e30bae 0x4b453080ed0b42 0x136c13a82770256 0x18bc08a80490c5a))) (q (q (w 0x2042078631020e 0x3bc00d80f30772 0x18d44e28925095a 0x99a024c01701ee) (w 0xf243ac40f7945e 0xfe42188207118e 0x6c040801704ae 0x138c4de411581de)) (q (w 0x20f40c28a930afe 0x2c408bc0ef152a 0x12a44b680f3105e 0x164c077801b0092) (w 0x164c0ec80f68163 0x104408780e081ef 0x3862c98b0101de 0x18f40be88990c75))))) (q (q (q (q (w 0x27c31d41198c62 0x2c404fc62f0c62 0x3bc00d80b102ee 0x15fa058c0490952) (w 0x92c24141338fb2 0x18f42078132828f 0x18dc22f84650dda 0x12405880170c6a)) (q (w 0x25b407b40b1893a 0x6c2c980f301c2 0x38602484a901de 0x18d422f84651121) (w 0x1a7c44d40f7802e 0x1544138855901ee 0x18dc207899d094a 0x18d402480e10c72))) (q (q (w 0x45c08a40e1802e 0x20441f8593105e 0x121207bc0ef0036 0x2b4a08ac63d02fa) (w 0x20f444e83f70722 0x43a08bc45f08fe 0x45c09d862f01f2 0x20fc07b863b022a)) (q (w 0x18dc4e280f30102 0x18d425480ef0036 0x12405880e10c5a 0x25c31740f3802e) (w 0x18dc4e284a504ea 0x18b431a80ef0036 0x2c4079863901c2 0xe12024c0170092)))) (q (q (q (w 0x103c3f540b18846 0x1222070c6350c72 0x18d4317840f0252 0x6c0248a8b002e) (w 0x29c00d401781de 0x12400b82cd01de 0x6e0a88634802f 0xf640c3806d0e49)) (q (w 0x1652024c0170986 0x1c07f40ef802e 0x11c348803303d2 0x22a019c0170102) (w 0x14c02d8a510dbe 0x1cac37288fd14da 0x14e04081a10456 0x1e342e984690939))) (q (q (w 0x29fc004408b87be 0x3f427240f38342 0x16e41a140f7802e 0x12741b3813481f3) (w 0x1bcc272410f893e 0xa43154115802e 0x45642081148053 0x5c272808501ed)) (q (w 0xaec120832281ef 0x20fc4598184822f 0x4d60aa85488267 0xb8c41989fb08ad) (w 0x211209dc0170746 0x11bc0a0414f88f2 0x11d40f341418b66 0x25320a8c017002a))))))))) (q (q (q (q (q (q (q (q (w 0x14601a84ab00a2 0x5c1fc80810591 0x54e00585a68103 0x62631786190251) (w 0x63e076879d04e9 0xe601c80b502a5 0x10841c781c905ad 0x122c24e848906ce)) (q (w 0x18bc27783b9093e 0x9643158189047e 0x54e1e38960816b 0x2d40c4801d0209) (w 0x2d639187cc803b 0x1c843128a8b0c21 0x41631e872314d2 0x18dc0fd84a514f1))) (q (q (w 0x1274562801a8313 0x2a34302863a8037 0x152a0c9c5fb0c56 0x36c19c87c306fe) (w 0x1844091811f01ba 0x6440728901021a 0x18bc01a8637018e 0x3b409b40c788be)) (q (w 0x18d42078a6108c2 0x12b400d80150c7a 0xfb43128057018e 0x153c31d845f07ba) (w 0x64c546849d093e 0x742fd862f04ee 0x277a00ec01709de 0xdec00e8057802e)))) (q (q (q (w 0x153c30c8624803b 0x18cc24f83e50bf6 0x203200ec01d0c5e 0x62454d40dd802e) (w 0x10341c7410d84ee 0xb5c11f83eb0086 0x4a424f89910f9e 0x5c42ef40438c4a)) (q (w 0x13bc1dc801d0086 0x542021c63b0c5e 0xe0c4c441038206 0x127c4c8803707ba) (w 0x18bc0b886250252 0x7402185df002e 0xb4c27a40379336 0x43a021c6110c7a))) (q (q (w 0x14bc22f846b0fca 0x1844021849d09de 0xbdc0ba4043806e 0x10c0b7810f8c4a) (w 0x1202021c01d0c5e 0x26c40d581c302ce 0x18ac2a98255020a 0xd408686ed04ee)) (q (w 0xdc31c862f0c6e 0x5cc05041058086 0x47e00b83d08143 0xf6a091c01707b1) (w 0x5c1eb4129802e 0x54600b8456826f 0x1d5a0b3c0170ba1 0x5c3cd416f802e))))) (q (q (q (q (w 0x5d600b879e82e3 0x1fc20c4c0171109 0x5c4574193802e 0x66e00b8708832b) (w 0x26620dfc0171341 0x5c1a441d1802e 0x76600b859883ab 0x247a0edc01714f5)) (q (w 0x5c27241e1802e 0x79e00b855483cb 0x17a20f4c0171195 0x5c2ee41ed802e) (w 0x7e600b856e83ef 0x1c420fdc0170f81 0x5c07d4205802e 0x15600b805481f7))) (q (q (w 0x1372104c01706d1 0x5c1d7420d802e 0x17e00b805e8453 0x1a4a115c01704f9) (w 0x5c023422d802e 0x18441698062802f 0x18f2023c26502e6 0x41402881050036)) (q (w 0x17ea00dc0370086 0x18f402382d302ca 0x8844a640478c22 0x28402380350956) (w 0x41400e801b0c66 0x18aa00dc0370086 0x83c0d3401d84a6 0x10e0f1862a806f)))) (q (q (q (w 0x18aa023c0850c55 0x77c31540518346 0x2160d0862a80c7 0x23a050c2230c55) (w 0x20c315408f841e 0x41610f862a8107 0x18aa0b2c1990c55 0x8743154173849e)) (q (w 0x686378862a8333 0x18aa0d1c20f0351 0x1d1c315416782ce 0x6a61078828834f) (w 0x18aa0efc20f1219 0x83c47f41e391ae 0x87e46f862a843b 0x18aa110c93d0c55))) (q (q (w 0xe6431542238fae 0x8f64a9862a8477 0x18aa11fc9a50c55 0x27e4315424193fe) (w 0x93e4f2862a8497 0x18aa129c20f0bb5 0x1ac431541d583aa 0x95e10785fc84ab)) (q (w 0x23b212cc20f0b51 0x784315425d841e 0x7a60f4862a83c3 0x1e420fbc1f70c55) (w 0x83c09f4261841e 0x98e107894c827f 0x18aa133c9870c55 0x2414315426d86ae)))))) (q (q (q (q (q (w 0x7ee10781fa84eb 0x18aa13ec8b50c55 0x6ac3154283932e 0xa361078aec8357) (w 0x18aa147caff0c55 0x15431542919586 0xa4e519862a80ab 0x8320bdc17b0c55)) (q (w 0x25c315420d841e 0xaa6200862a812f 0x80a137c26f0c55 0x38c3154203841e) (w 0x67e107819e81c7 0x18aa128c2510c55 0xb431542b18d32 0x5de0bb862a805b))) (q (q (w 0x18aa15ac6cf0c55 0x1eac31542c994e6 0x51e0a3862a85a7 0x18aa151c2a30c55) (w 0x29c31542d79516 0x41e083862a814f 0x18aa0a2c1450c55 0x28f4315426b84d6)) (q (w 0x91e123862a85c7 0x18aa124c2490c55 0x83c0a9407d80fa 0x206040862a82a7) (w 0x18aa099c1330c55 0xcc315420f9256 0x3ce079862a8067 0x18aa07bc0f70c55)))) (q (q (q (w 0x431a405380a6 0xbde391891085d3 0x24e04a80930431 0x18bc00d82f705d1) (w 0x132c1218740812b 0x171c2d882cb02d6 0xa9c07685a10b3a 0x184416b81911202)) (q (w 0x1f54096812b0abe 0x9dc20786d71222 0x43c09e82e90626 0x15ac31b862f0c76) (w 0x31a121c0950036 0x18cc24d82290e6a 0x16bc0b580710126 0x39407685970426))) (q (q (w 0x1e4153812d0c22 0x418982770dae 0x56431481910632 0x18bc087813d0c6e) (w 0x6c17480950486 0x18e408681c480e3 0x1c600d862f00e2 0x6a03cc40f14c1)) (q (w 0x4ac0c74093838a 0x103c2448079025a 0x12b400d82e9012a 0x1c4317827709de) (w 0xde4117832680f3 0x8e413481a9098a 0x261417884a304c6 0x18e404a81530b22))))) (q (q (q (q (w 0x56401a862f00f2 0x18b404980710036 0x208c0df401b806a 0x18c2038c5830afe) (w 0x2b041b940798036 0x1c623e80708127 0x7cc0e980b70b81 0xa84152803b0016)) (q (w 0x64457186971202 0x49406980088017 0x8dc00589e8812b 0x2de05f80788017) (w 0x70c1c185130a19 0x18c449b8487156a 0x2fe13b82e9081e 0xc52063c4ef0291))) (q (q (w 0x12742c783670aba 0x1fa442482f5093e 0x31e03c862f018e 0xfc41c881e10a91) (w 0x118c1c7410d8a42 0x2060088080821f 0x46631e84650231 0x6c2fa41258c6a)) (q (w 0x4f619d821c8257 0x6c174812f017d 0x2dc31740bf8c5e 0x4be41e8842816f) (w 0x4da05fc0bf018d 0x65c1ee80c78706 0xbec0c541498ef6 0x54a0b5c51502a7)))) (q (q (q (w 0x8dc34d8a53056e 0x201426a41539592 0x63e28984728317 0x26c40d581c30902) (w 0x14920dfc323045e 0x4d40d541c595f2 0x1aa40fe413580ee 0x2fe05f80568357)) (q (w 0xaa204fc01b013d 0x74e2748ae501ea 0x12320f0c0bf0c59 0x4ca0fec40f059e) (w 0x1a2400481970dba 0x4ce0fb801f138a 0x27c31680010036 0xe0c0fe41f7817e))) (q (q (w 0x18dc0cb84a503b2 0xba400f8001138a 0x6c0fb81fd8c72 0x2fc04f862d0c5e) (w 0x7c154868883ef 0x271402989248453 0x18b4114800102b2 0x7dc029c01b017e)) (q (w 0x7441ae41f7813e 0x3dc45041d1840a 0x214a07bc63d03c2 0xce2114c14f1066) (w 0x53e0a7883301f6 0xfd42be875f0b05 0x76428384fd03aa 0x43400c82750452))))))) (q (q (q (q (q (q (w 0x53c12741d981de 0x48211cc1e103ee 0x22ac2b481c101ae 0x20f42bf86dd01e2) (w 0x8e431a824f0bde 0x7640cb810d0032 0x7dc0f080f7041e 0x74c424405780ae)) (q (w 0x78402b84150c5e 0x35c01480f281af 0x59a014c05703c2 0x202c014823f0a86) (w 0x35c2558255120e 0x78402b808503ee 0x12ac57c85228053 0x83c06bc921030a))) (q (q (w 0x2140fb802904d6 0x792014c1e100ae 0x18b431e8057803e 0xa402980bf0052) (w 0x3ce000813280a7 0x6c07981fd0c5d 0xa605f80290c5a 0xa4042826b01ad)) (q (w 0x18b40fb8053041e 0x14e05b8029817e 0x12ac44e833b0091 0xfdc0c483388093) (w 0x34c10980310e62 0x7e400480f10cb6 0x249400081590032 0x126a018c689138a)))) (q (q (q (w 0x4b41c783eb08c6 0x2ad436b855d0742 0xbd431d858f090e 0x13bc1dc840f00f2) (w 0x2de029862f05d2 0x18ea06bc28b02d5 0x18bc31c81cb09ee 0x3ce31b8029016e)) (q (w 0x14f41ee84990091 0x61c07984bd098a 0x14c17484ab042a 0x6c318863b046e) (w 0xa405b86390396 0x17dc09b40498c5e 0x18bc202812a80a7 0x5d205bc01b0c62))) (q (q (w 0x2aa4289838307ea 0xc431c81cb0902 0x27141fc80010c6e 0x19c4f081568063) (w 0x104c09781850532 0x295455388431506 0xfe40a1803109ae 0x1a2449289c50c5e)) (q (w 0x12401481e10036 0xa605b81590256 0xf0a018c393026d 0x2962024c2190416) (w 0x27c174802907c6 0xb0c15740f38c7a 0x10dc021873312ce 0x1eca021c2e90c6e))))) (q (q (q (q (w 0x10c0048a7f0dba 0x3cc15880290c66 0x6c34480bf0c5a 0x11c44da4043813e) (w 0x29fc26280e50df2 0x61c25782b3055a 0x10c31c898f094a 0xba431b8633067e)) (q (w 0x27c31680f30052 0xb0c0ef4043817e 0xa431980bf0c5a 0x97207bc2e90c6e) (w 0x3d401587931562 0x3d605f862d02b2 0x29fc078813f0cb5 0x1a2449280f501ee))) (q (q (w 0x27c05f862d0036 0x6c4e240438086 0x12aa07bc09f01eb 0x5cc078800904de) (w 0x2b941588945048e 0x401480850ce2 0x6c34480f70086 0x43605f809f0c5a)) (q (w 0x251415684a30db5 0x29c417480010052 0x2fc316801b0d12 0x18fc02682568243) (w 0x36c560814d02ae 0xabc143818313a2 0x27c31681590036 0x102a026c05b017e)))) (q (q (q (w 0xcf4222844308c6 0x20e429e851b036a 0x86403a83e30f42 0x39403c82370d56) (w 0x24942b58009009a 0x2fc316868914e2 0x4840c389130392 0x18cc17480f70086)) (q (w 0x43401480f30c76 0x13600d809f0c5e 0x1741d682010159 0x32419c80650f96) (w 0x84c157843b030a 0x3c406986dd011e 0x564014804d000e 0x1fd4538810d124a))) (q (q (w 0x6c34480f70086 0x3cc05f809f0c5a 0x10e2d2808a800f 0x13652083170cd1) (w 0xa40008a430221 0x6c318862f05ea 0x55a014c12b016e 0x20f44f080db00ce)) (q (w 0x2a9c42188ab039a 0x56400d8689124a 0x1c01484d7016e 0x1e05b80f50256) (w 0x2a34304401b859a 0x17614080068053 0x1a032c2ff000d 0x16140034079860a)))))) (q (q (q (q (q (w 0x27e48c8006811f 0x1a056c2df000d 0x4c400340b785ca 0x3261758006817f) (w 0x1a069c2ef000d 0x6c13d40f185ce 0x3d616e800681e7 0x1a043c087000d)) (q (w 0xb64003406380c6 0x43616d800681ef 0x1a090c6ff000d 0x207c003412b8342) (w 0x4c60c98006825b 0x1a099c8d5000d 0x884003414d8c2a 0x59e4ab800682af))) (q (q (w 0x1a0b5c93b000d 0x253c00341758476 0x64e12580068313 0x1a0d0c9f7000d) (w 0x238c00341b58f2a 0x72600d8a6a8383 0x1a0afc15f000d 0x6c04841018202)) (q (w 0x72e51080068123 0x1a0e6cab3000d 0xdbc00341d38f0a 0x77e13e800683b3) (w 0x1a0f0c947000d 0x184003407b80f6 0x5ee0bd800680c3 0x1a0fbc811000d)))) (q (q (q (w 0x25c00341ef83de 0x13e0278006812f 0x1a016c02d000d 0x1a4003417782ee) (w 0x26604c800680d3 0x73a0fcc8c3000d 0xad400341cf8036 0x80600d84fe83fb)) (q (w 0x29a0a3c147000d 0x41c003401b8036 0x41e0a28006814f 0x1a0a2c15d000d) (w 0x52c003415d82da 0x1a402380fc800f 0x3f629f806080d3 0x112a0a5c96700c1))) (q (q (w 0x5ba0b6c6350d7e 0x2b4401381950ed2 0x18ca002c0050216 0x5b2013c63907a6) (w 0xbc4011410b881e 0x2de05b80ee8047 0x5b631686410c61 0xf742798197018d)) (q (w 0x18e44b085df0dda 0x12a40bb8637093e 0x6c31840c79336 0x31e06380a7814e) (w 0x11a42e982ab0c61 0x145c027818d03ba 0x1c8c376849d0b16 0x31c31b863d0c72))))) (q (q (q (q (w 0x19f2027c62d0262 0x1644d8816f8382 0x4d609a80ee82ef 0x656207840d0661) (w 0xe0c1cd8487073a 0xbc405f80f083bb 0xc84082805d0c4a 0x5c409b80090dd2)) (q (w 0x4d40ee8185045e 0xfb41ee82bd00ee 0x17ec24f81bf093a 0xb431886370c72) (w 0x13c0bb856b0102 0xb606381470262 0xc8417d86a90281 0x22f41ee8135045e))) (q (q (w 0x127424f83e9073e 0x10742ff8645037e 0x20401686470c92 0x4c402781770ad6) (w 0x9c4064402d818e 0x56431489c480ef 0xb60638081005a 0xf7c1f082bd0329)) (q (w 0x18c40df89b9093a 0x18dc31c8633093e 0x13c0bb856b0c5a 0xb6098802d018e) (w 0x56431480971389 0xb6063802d009f 0x7b2034c06903d9 0x12a403481750006)))) (q (q (q (w 0x1a40164081805a 0x18cc16a863c80d3 0x266c17486390c6e 0x2a740d040978c76) (w 0x264001823d000a 0xc4d581108007 0xb404b863d03ca 0xc82001c0690102)) (q (w 0x174c0ff84cb0d52 0x121c0c3840d0966 0x48c1c1833b00c2 0xf741f383eb026e) (w 0xa424f88bd032e 0x4c431d86730cba 0x7544f04005806a 0x684031805501e2))) (q (q (w 0x65c080818503a2 0x402014c01901fa 0x52424f4055832e 0x1431b86ed0bbe) (w 0x2712002c1310c76 0xa601a80010052 0x9fc07d81c50309 0xfc4018406981fa)) (q (w 0x3f419281850452 0x4c431c40318106 0x14c26781228103 0x7f4018800880a7) (w 0x641f8814f0063 0x14e2528052812f 0x127422f80690061 0xc60028019012e)))))))) (q (q (q (q (q (q (w 0x267444b85c301e5 0x18c431a849d117a 0x14c04180090166 0x129424f83dd06e2) (w 0x640988035053a 0x20431b8031000a 0xb400181310052 0xfc20681ce8007)) (q (w 0x26cc3f581f5017a 0x285c1a383df09e6 0x18dc31c86330dda 0xe05380030262) (w 0x18ec31b84f70c71 0x159a014c1c3000b 0xbc402e829b034a 0xc840c2881701aa))) (q (q (w 0x21c1178a9d0c26 0x203c194402d80c6 0xfe117816c8063 0x2bca034c16d0c79) (w 0x20631c863312c2 0x1934324858d0c95 0x6f40dc89d4812f 0x18c41c586248133)) (q (w 0x61205ec63d0a3e 0x31e04381f10506 0x196206ac0e10c65 0xa2070c65d1302) (w 0x66419440298262 0xca2079c4ab0592 0x77c0af80f3020a 0x12ac32786350232)))) (q (q (q (w 0x3ce00180a703be 0x3cc07dc1c30101 0x73408340f383be 0x25c0e081d70226) (w 0x3c40a282f101c6 0xc0ef80f301a6 0x4141aa822a812f 0x61402e832903fa)) (q (w 0x25c07b80870482 0x257a079c09f0006 0x11c0cd81811326 0x7f4142805106aa) (w 0x3ea023c09f0006 0x492079c09f01e6 0x3cc04f84ab0c9e 0x70c04f80810006))) (q (q (w 0x271412481e281ef 0x40608d816281fb 0x1740c2816501f9 0x11e0438003008e) (w 0x11c07ec09f01f5 0x11e079809701ee 0x23c09681f90309 0x7e403d818481e7)) (q (w 0x34203dc00305c6 0xb8c07984ab0c9e 0x612068c0470006 0x12da079c05d0326) (w 0x3440798031003a 0x11c00182e3012e 0x25c03d810d0e16 0x1c8c2ea401d808e))))) (q (q (q (q (w 0x4aa018c6250c62 0x89201fc009007e 0xfc02e818500aa 0xc148863d01c6) (w 0x12ac00e8047012e 0x5f4150403f8262 0xc4ed81870c5a 0x12ac00e809704e2)) (q (w 0x5cc044407b8262 0x59410f82850e66 0xc01f807b0302 0x40201fc047012e) (w 0xa140b980c1018a 0x1ec0c0821f0132 0xc00e803f02b2 0x5ba00ec047012e))) (q (q (w 0x27c00e8003108e 0x241c050822a807f 0x322023c09f06a2 0x8aa011c03f0046) (w 0x1ee04f8ad10972 0x152403d80a113a5 0x25e043809f0e2a 0x4dc1c1889f0c69)) (q (w 0x4140cc81890a86 0x8c0aa8047012e 0xc00e809f0956 0x61416981fd00ba) (w 0x21c00e800304a2 0x10d204bc09f0956 0xb42334099953a 0xc13681fd010e)))) (q (q (q (w 0xafc2ad809f0956 0x18f401f801d0c62 0xafc48d402d8c5a 0x131431e862d0c62) (w 0x5541d4802d0f52 0x12ac00e80030046 0x8e04b803f013e 0x7f4028807d0145)) (q (w 0x7404c818500ba 0x25c01180870006 0x8e00e804f013e 0xb6011860d01e1) (w 0x7401fc28f02dd 0xa8203ec0230006 0xafc320822f1556 0x9c4318862d0c7a))) (q (q (w 0x13c011802d00fa 0x8e05b801d803a 0x18f42ad817d0a39 0x30c06581ae805b) (w 0xc32782e0809f 0x4c4255801d024e 0x7409381311366 0x8c306815680fb)) (q (w 0x2b433e8030812f 0xc14881cb012e 0xc600e802300fa 0x72c31287d10c61) (w 0xa4431e803100b2 0xc011807d003a 0x18a404e87f68063 0x38415f8774812f)))))) (q (q (q (q (q (w 0x54425c845f012e 0x28d44ea8127009e 0xc11180cb0186 0x18d401f802c809f) (w 0x18f4044862d009e 0x740018a350446 0xc4098807d0046 0x8bc02c8068805b)) (q (w 0x88a016c07d005a 0x27144928011017e 0xb40ac807d0c52 0x19c200ec023003a) (w 0x3ba011c9550ee6 0x74011802d828a 0x68414940238006 0x27c04384ab0f16))) (q (q (w 0xc6001801d0046 0x214018817b0525 0x76001801d0046 0x160c011c45f1139) (w 0x1ec102833b0c6a 0xc00e804700c6 0x1062018c09f0956 0x17414d80cf0aca)) (q (w 0x13141228378807f 0xc40508197097a 0x12ac07780f50652 0x27c07d8003013e) (w 0x8e01186348063 0x6d419c82170239 0xfc14d808d0aca 0xfe07a80d900ba)))) (q (q (q (w 0xfc023c01b11dd 0x99c0c281fd01de 0x664405822f010e 0x74081809f0956) (w 0x3f40018031020a 0xc16980808063 0xfe04f84ab0386 0x1e452f85650535)) (q (w 0x7449289c501b2 0x564063815900ba 0x61401f81fd0062 0x7404f84ab04ce) (w 0xc605b80870006 0xfe11381eb01fd 0x6140d380830011 0x7dc0a280e302d6))) (q (q (w 0x37a027c0030062 0x7a4116804b10fa 0x23c42be857f0972 0x20dc07181cd01e2) (w 0x20c39981f7028a 0x24095822f008e 0xc4001801d009e 0x18e402285fa808f)) (q (w 0x15400d863b048a 0x12ac07181850262 0x6e01880030262 0x11617881c102b5) (w 0xc1a8803302b5 0x8b40cb80448067 0x23423f80230676 0x15fc0198425019e))))) (q (q (q (q (w 0xbc40328295052e 0x7e402e808f01e2 0x74023801b0302 0x21040a8401b8062) (w 0x6e00d899a8047 0x12ac1708893007d 0x6c09380030262 0x49c09889b28067)) (q (w 0x8200dc01b0066 0x860288733005a 0xc401080a70035 0x30c111401b8006) (w 0xbf43f1813b02ce 0x283457c832506ea 0xa8c0f0818514aa 0xc09880ef0956))) (q (q (w 0x117c1e6849c8043 0x60c38a88430022 0x6c26b81310042 0x182008c003003a) (w 0xc00e8011010a 0x46254814c8007 0x6e31e88070c71 0x2adc17480230c69)) (q (w 0x59c13880cd0e46 0x76014860d01e2 0x8631d82f10a05 0x14543e6855910f5) (w 0x44010863b0c72 0x18c4008c029003a 0x5ac05988fa803b 0x7cc2de81c88043)))) (q (q (q (w 0x64434b81170047 0xa2c27786370c5a 0x7411b8a530d36 0x3401040298006) (w 0x1a5c57181170386 0x18dc31686390322 0x8dc178828b0052 0xc00e8a530d36)) (q (w 0x7d42de8200803b 0x7600e863a8043 0x23ec0e180b302d5 0xc605d86328053) (w 0xce13982b70541 0xaec01d80210b21 0xcc57d8219062e 0x18c40c8800b046e))) (w 0x18ec31684ef0c6e 0xb8006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1761313),(1,46),(2,131957100691498),(3,8670816491989286207622),(5,8855495627749740429345),(6,58830784421895),(8,8855473089409967358106),(10,127008090284239),(11,8634116671819178164359),(12,136903090692231),(13,16644915313),(14,8855473083362518974496),(15,113811735502881),(17,262461726365927323662845018150),(19,128658297176106),(20,2096517804135750565789730951494610659578265606),(22,227),(24,936859786455662607),(25,35737819324454),(26,1581239),(27,819747502366441519),(28,351295615885508623),(33,4464467878798529200160),(36,70126220293741950066352142),(38,1116959233880367137),(41,72846414644870435323076711),(43,1035941726030602273),(47,936862535705043083),(48,16711606438),(50,12953559221),(52,1116998272918356000),(53,106114483224721),(56,9187514494832977584178),(59,137451571200051),(60,12685058205),(69,224308492886048),(71,2056427),(72,126115634181390342),(73,65288340659813593830834321),(74,65287897924442825889480838),(85,9150666050919712956463),(88,35364364099998630740639750),(90,16643924075),(94,1116998272919240736),(95,10537361555),(105,137450900242586),(106,15705227470),(107,297139765530958013924033110064),(110,1040450275608043655),(116,117659959230487),(119,250),(120,103366039781530),(124,212949263467218823329530314758),(132,4169446099699859251215),(133,1117019165788061783),(135,262470190138098857857967022090),(138,8486470661638013788192),(143,114363102478534),(144,12282175635),(145,114363102445710),(148,113813011087502),(151,1121528813870219417),(152,235),(153,990891434562527379),(155,114363102478478),(156,7600927852614098739215),(158,8523413675634149875759),(159,126455045496879),(161,1121528812259319953),(162,2056419),(165,1121528264047124659),(169,34156139360236095259664416),(174,1058446529222992018),(175,1581245),(188,1842038772410589241),(190,136352328237113),(197,36271907132028932963270696),(198,544992186337779753),(199,132502963200032),(206,136904701305001),(207,69823804979453883109933103),(209,1035920284480225327),(212,8560329705972183662639),(213,33853797224871844670578728),(216,1751943688910684175),(218,12953297049),(219,127006882013353),(230,12684951709),(233,16174817453),(236,105563519238177),(237,1040445877024596103),(243,136355549855927),(247,132506923581613),(248,12953493664),(252,137451101569178),(253,70730646913613844368941103),(257,4868293345967713888056697907380271),(259,1085497266461343889),(260,113813212414094),(262,8486439136439615938607),(267,61964384938171274156474513),(269,463901001343385614),(270,8523413684433464639535),(294,114906549280816),(297,9187564044321865908271),(299,4868293345967529362060919318872111),(300,1080963428250681391),(301,8892384613397110849696),(303,9187523502031762809013),(304,1035925232282550319),(305,75264524655623515695136815),(326,1080969475833339951),(335,481942341645951023),(355,9150553435095270170681),(360,136904768675864),(372,704545),(374,508965587134193711),(377,1663002),(392,435803256654173686345998860422),(399,544971293066715168),(422,48934106120215),(463,56631425966121),(480,58830784946190),(497,16107814993),(534,9187564043226314358990),(576,59380809392170),(632,7785504850),(642,7637816817918155997217),(655,105565331071033),(662,277330306866150151540777033775),(699,128658296201266),(729,216057524879400),(731,10470162465),(754,10201727009),(761,1712160),(780,106113610784913),(820,8120885304),(821,1121528813870309583),(828,126457662332999),(836,12886147105),(843,463901001410535466),(845,508942495779250208),(851,544971292731129894),(875,712730),(886,15704318051),(906,1085496168627437740),(910,1918659564040838266886),(911,32340684347767820887670790),(913,2031733),(924,463924642386993199),(935,7584178236),(937,62129588273200),(944,128656552321179),(952,977398780709625990),(954,8120893496),(957,62129588420682),(964,66524816023601),(966,66525755678752),(967,106114214789265),(982,1121530463808970968),(990,1121528814205984976),(993,132504104632497),(998,7785554027),(1001,12953550897),(1052,5839167568),(1054,136903761952921),(1059,1085496168560468137),(1074,1044962122311327951),(1078,113809252556943),(1080,6577119285),(1085,9187577533131924578412),(1101,5906292758),(1102,5906292806),(1106,1121528813870399686),(1109,16712007860),(1117,66524815990816),(1119,1747432393037717551),(1155,1040455773166624934),(1170,12886179873),(1175,113259361722383),(1178,62127709175822),(1200,16108044397),(1207,1121530463741853863),(1210,132503232192657),(1223,58830784872486),(1229,16107814944),(1238,128649773236262),(1250,12886081569),(1253,9187564045424129376432),(1264,136904768463029),(1291,15704121419),(1314,108809485518330779562426408),(1321,508942496047685664),(1322,1121528813870252205),(1324,8120885328),(1336,127005875183751),(1361,936862535234707471),(1366,297139463151911136130586968102),(1375,16643711008),(1376,7969808679346547925142),(1383,8560329705974331482318),(1387,1269847),(1393,463901001410535438),(1397,13355384919),(1399,3948067150369521066031),(1405,508942495175229478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2501526 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xcec33c83dd1545 0xbb411b877b0432 0x18c43768191131e 0xc00586370c72) (w 0x7431d862d05d2 0xdac0d5400b8022 0xafc18f87750aea 0x9cc15c82a08023)) (q (w 0x146401e871c803b 0x86c24084f9001a 0x152c1ee84a08043 0x2b8c152822f0ae2) (w 0x8438f800f0026 0x154c00e84c504f2 0x64414f818d0e72 0x1c8c31e86390dda))) (q (q (w 0x18b4007c0030c6e 0x272a00ec00b0262 0x2b8c11780218be6 0x57c194403b8c6e) (w 0xbc4014403d8f86 0xcc11a8321042a 0xa401e86308053 0xa60d681430bf6)) (q (w 0x8649789750041 0x50c014806f0bf5 0x6140c8803b0042 0x12a400181ef0c6e) (w 0x62a010c00b003a 0x2b8c10d81b3038e 0x18e42f980528053 0x127a01dc06d0c6e)))) (q (q (q (w 0xec319803d8776 0x1ce41b288710052 0x18dc31c86ed053e 0x15ac29780030042) (w 0x76316800b003a 0x1dd2010c7c304b5 0x263c28f82a5087a 0xfe44e2403f8322)) (q (w 0xcc014806d0246 0xcec0108631007e 0x263c26283650c66 0x4c431c829f15de) (w 0xba431686370322 0x14bc001801d02b2 0x1f4c34b400b8016 0x1940fc81c30c6e))) (q (q (w 0x7604780030016 0x7e2010c1c303f1 0x8c57d4033811e 0x8dc529869b0576) (w 0x18dc31d86310322 0xc0058289003a 0x48a011c62d09de 0x2b8c4c781390676)) (q (w 0x194194822f0322 0xca412c809b014a 0x155a022c06503e2 0x1c7c13c82a70172) (w 0x8dc57d8ae3001a 0xa7c26580450c62 0x18ec31c86ed0322 0x8c31682890c6e))))) (q (q (q (q (w 0x1a5a011c00b0006 0xc04780218042 0xfe42808136808b 0x1c43084047840e) (w 0xa9c07580e70c6a 0x11c31981b104f2 0xcc0e1821b00da 0x8bc11a88bf0bf6)) (q (w 0x8c0058289008a 0x18c400186370322 0x1e403b4033803a 0xcc31e80bd0d4e) (w 0x74047800b0c62 0x7600186370322 0x18b2019c0650651 0x994019401d803a))) (q (q (w 0xc8c15e82d0808b 0x11431a86310097 0x131401d892f0cf2 0x2b8c31c829f131e) (w 0xc31b81910016 0xee011801d001e 0x18c411982311559 0xec11780330dda)) (q (w 0x2c144800f0ad6 0x64400e80230a5e 0x3e31680030c6e 0x18b400180210c6d) (w 0x7c200ec00b011e 0x2784078402182b2 0x7ec13884c50c7a 0x3542bb829f007e)))) (q (q (q (w 0x7401086370c72 0x400581830006 0x76007862d05d2 0x18f410b883d1581) (w 0x2494334807901b6 0x17ec15280e501d2 0x18c40c882350636 0x2c00181f10c6e)) (q (w 0x18b4174800102b2 0x42005c01d001e 0xbcc288400f8ab6 0x23c254800b024e) (w 0x1b402385fa8023 0x1a5c10d822f046a 0x18dc00180110386 0x154c13c871e8023))) (q (q (w 0x86c014855b031a 0x6444c7836510e2 0x74c38a401d853e 0xa7c2628ae3045e) (w 0x4a410487608043 0xcec010806d0047 0x860c88639131e 0x18ec5718535093d)) (q (w 0x18dc0988639053e 0x9341ea40338006 0xe0c019806d0422 0x8431d80050ef6) (w 0x263c19d86ed0016 0x18dc0c881310c72 0xf400e40058006 0x6444c783410a5e)))))) (q (q (q (q (q (w 0x42401940218006 0x1431980210c76 0x4c431c898f0dda 0x1600186370322) (w 0x7428f80130549 0x263c1b288710052 0x1a2009c29f0322 0x18d427c82110096)) (q (w 0x8c3198679077a 0x1bb4297801300da 0x263c19d829f098a 0x18c431b81910c72) (w 0xef41ee80308027 0x1dec1768ae30706 0x18c4009863b046e 0x6444c7833b000a))) (q (q (w 0x2c31b86390dda 0x1631680030262 0x18c40348233001d 0x285c49a400f8c7a) (w 0x4e09886330c76 0xf1430880dd0279 0x15cc50b82c108be 0x3540d484c50aea)) (q (w 0x3c391863d108e 0x12b4009852f04c6 0x4c400184ab000a 0x63c2c540138c66) (w 0x98c007872304ca 0x4c497899b0a5e 0x12b400181310956 0x6ec0cf400f800a)))) (q (q (q (w 0x21ea009c90710ca 0x1f343a7855905e2 0x25840a98631016a 0x18e400284ad0c76) (w 0x2afa00ec0030262 0x4c31a801d04c6 0xc00781310956 0x294a002c62d000a)) (q (w 0x3e2b5869b01ae 0x16cc03085e71489 0xbec17c839f0027 0x762b583210646) (w 0x1e3429687890ae9 0x22aa010c55b1176 0x514452842d04be 0x144cd80ef09ae))) (q (q (w 0xc840bc83228047 0x8c31e808b0042 0x18c44cd852f095a 0xc3198005006a) (w 0x18e41e086328043 0x8e09880210c6e 0x8c42b5855f0025 0x9a009c01d0466)) (q (w 0x1bb400e80230422 0x18c44cd852f0262 0x18dc0018005006a 0x8cc021401d8042) (w 0x8601a86310462 0xc8c17d82c50085 0x18c445d80210642 0xc3198005006a))))) (q (q (q (q (w 0x18200ec01d0c7a 0x604455402192de 0x8e03082530346 0x5422f855b0ae5) (w 0x18c411b800e802b 0x18e431d80b5006a 0x1409884ad0006 0x18f42628014801f)) (q (w 0x12ac00e866b10ca 0x13c200ac00f0262 0x227422f87ad0ab2 0x12ac452840f0676) (w 0x18e400a8635001e 0x5431a8abf0262 0x71c00680f8801f 0x12d457d82190992))) (q (q (w 0xaca006c2370962 0x340c38061058e 0xe7c01a86310872 0x15640108722801b) (w 0x3431a840f0aa2 0x18ec34d8a530516 0x1bb401a86310772 0x4c431c800f0c6e)) (q (w 0x36002801d0006 0x18f200ac0190045 0x18c200ac015022a 0x154439180350026) (w 0x14bc00a8635081e 0x3c31b86ed001a 0xc002801d0262 0x16dc0358184800b)))) (q (q (q (w 0x1fc00b400d82b2 0xecc0998008801f 0x2954097818500be 0xfe40ed81430f7a) (w 0x50c10680608013 0x6dc0c2401387f2 0x2c200ac0af0406 0x10fc1df835f04f2)) (q (w 0xcec1ac85510aae 0xdc0d484c10946 0x16c04a4017881e 0xc00a82570ee2) (w 0x1b5a00cc00102b2 0x128c2ab82790122 0xba42078001159e 0xbc00c401d800a))) (q (q (w 0x400b818102fe 0x1b43448925138a 0x1240398075003a 0x8dc174853d098a) (w 0x18ec316863307c6 0x18c400281610006 0x20f40128092802f 0xa341018067002a)) (q (w 0x5c01580af0152 0x24944e28159003a 0x1b431681610d12 0x1314024807500e6) (w 0x8dc1f180050a7a 0xc31986310c76 0x5e52c863c802b 0xf8c00282e9002a))))))) (q (q (q (q (w 0x1c3a98638802b 0x67453881cd03b2 0x18c411b8689124a 0x5400b80078006) (w 0xf8c31d800505d2 0x5e56b82e8802b 0x23c0ae814b01a5 0x4840c3898f0c72)) (q (w 0x66005863700c2 0x20e424d851b021d 0x2bac08f401d8a76 0x10400e83dd0932) (w 0x13bc24384890706 0xee40018631046e 0x7600282e9081e 0xd34048838d090d))) (q (q (w 0x111444e80eb01da 0x18e4007821d0676 0x2714316801d0956 0x103c001863102c2) (w 0x862007c00505d2 0x61c244889b0072 0x3c00380610932 0x18c411b8169081e)) (q (w 0xee400282e90006 0x3e0be8774800f 0x5400381310035 0x6405540078c76) (w 0xba41f18679002e 0xc00286890c62 0x2b5c0054015800e 0x66003800505d2)))) (q (q (q (w 0x4fc13085050621 0x27140ac80610242 0x79c00f8689124a 0xc00380150032) (w 0xb42164007800a 0x66026863c802b 0x18c41748001002a 0x540048018802b)) (q (w 0x271431882e902b2 0x1c0028689124a 0x4c40c389ac8013 0x5c005810b00c2) (w 0x2431b80010cf2 0x14a000c00505d2 0x4405f863910da 0x18c4009862d0016))) (q (q (w 0xc0048637124a 0x2714003800107f2 0x15c0074003800a 0x4001863d08ca) (w 0x600282e90012 0x7c42db878f0019 0x6d42f2400382b2 0x40ac80030c32)) (w 0xa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h31 h55 h57 h59 h61 h79 h92 h95 h97 h109 h112 h119 h123 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have u46 := (R u62 (R u48 (R u45 Z2332 45) 48) 62)
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2501526 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1113 82),(R Z2059 u112 112),Z3903⟩,⟨Z336,Z1267,Z2269,Z336⟩,⟨(R Z560 u79 79),Z1528,Z2736,(R Z560 u79 79)⟩,⟨(R u82 Z907 82),Z1850,(R (R Z3121 u92 92) u123 123),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1161,(R u34 Z2119 34),Z3936⟩,⟨Z396,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z396⟩,⟨(R Z615 u92 92),(R (R (R Z1630 u31 31) u64 64) u160 160),Z2782,(R Z615 u92 92)⟩,⟨Z961,(R u34 Z1911 34),Z3325,Z961⟩⟩,⟨⟨(R u1 Z212 1),Z1200,(R (R (R Z2193 u47 47) u59 59) u171 171),Z4030⟩,⟨(R u65 Z440 65),Z1404,(R (R Z2645 u119 119) u123 123),(R u65 Z440 65)⟩,⟨Z698,Z1765,Z2901,Z698⟩,⟨(R u82 Z1012 82),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3524,(R u82 Z1012 82)⟩⟩,⟨⟨Z281,Z1226,(R u48 Z2224 48),Z4077⟩,⟨(R Z509 u66 66),Z1491,Z2683,(R Z509 u66 66)⟩,⟨(R u48 Z793 48),(R u34 Z1800 34),(R u62 Z2977 62),(R u48 Z793 48)⟩,⟨Z1064,(R u48 Z2016 48),Z3765,Z1064⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1120 82),Z2064,Z3913⟩,⟨(R Z348 u79 79),Z1288,(R (R (R (R (R u45 Z2299 45) u46 46) u47 47) u61 61) u173 173),(R Z348 u79 79)⟩,⟨Z565,Z1538,(R Z2747 u119 119),Z565⟩,⟨Z922,(R u45 Z1866 45),(R u62 Z3195 62),Z922⟩⟩,⟨⟨Z139,(R (R Z1179 u95 95) u119 119),(R u98 Z2151 98),Z3959⟩,⟨Z401,Z1381,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z401⟩,⟨(R u45 Z628 45),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z2801 u114 114) u126 126),(R u45 Z628 45)⟩,⟨(R Z966 u81 81),(R u98 Z1937 98),Z3385,(R Z966 u81 81)⟩⟩,⟨⟨(R u65 Z226 65),Z1211,Z2200,Z4045⟩,⟨(R u65 Z449 65),Z1418,Z2653,(R u65 Z449 65)⟩,⟨Z714,Z1777,(R (R Z2909 u119 119) u128 128),Z714⟩,⟨Z1037,Z1989,Z3613,Z1037⟩⟩,⟨⟨Z289,Z1231,(R u48 Z2235 48),Z4110⟩,⟨Z522,(R Z1495 u95 95),(R Z2696 u114 114),Z522⟩,⟨(R u48 Z797 48),(R u34 Z1811 34),(R (R (R Z3016 u114 114) u121 121) u126 126),(R u48 Z797 48)⟩,⟨(R Z1071 u81 81),(R u48 Z2026 48),Z3799,(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1132,(R u45 Z2077 45),(R (R Z3919 u15 15) u79 79)⟩,⟨Z353,(R u82 Z1322 82),(R (R (R Z2378 u109 109) u112 112) u126 126),Z353⟩,⟨Z595,(R Z1552 u126 126),(R Z2752 u119 119),Z595⟩,⟨Z935,Z1881,(R (R (R u62 (R (R Z3201 u46 46) u61 61) 62) u64 64) u190 190),Z935⟩⟩,⟨⟨Z185,Z1184,(R u98 Z2158 98),(R (R Z3966 u15 15) u79 79)⟩,⟨Z405,(R (R Z1391 u92 92) u123 123),(R (R (R Z2616 u55 55) u59 59) u179 179),Z405⟩,⟨Z650,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2871,Z650⟩,⟨(R u18 Z981 18),(R u98 Z1944 98),Z3471,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1215,Z2214,Z4059⟩,⟨Z459,(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2670 u50 50),Z459⟩,⟨Z720,Z1789,(R (R (R (R u57 Z2933 57) u59 59) u61 61) u185 185),Z720⟩,⟨(R Z1046 u17 17),(R Z2005 u119 119),Z3639,(R Z1046 u17 17)⟩⟩,⟨⟨Z310,Z1235,(R u48 Z2242 48),Z4122⟩,⟨Z541,Z1500,Z2706,Z541⟩,⟨Z817,(R u98 Z1828 98),Z3091,Z817⟩,⟨(R u18 Z1077 18),Z2040,Z3823,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3928⟩,⟨Z386,(R u82 Z1334 82),(R u48 Z2453 48),Z386⟩,⟨Z604,Z1620,(R u62 Z2762 62),Z604⟩,⟨Z950,(R (R Z1900 u97 97) u109 109),Z3318,Z950⟩⟩,⟨⟨(R u1 Z205 1),Z1192,Z2170,(R (R Z3976 u15 15) u79 79)⟩,⟨(R u1 Z421 1),Z1398,Z2630,(R u1 Z421 1)⟩,⟨(R (R Z668 u79 79) u109 109),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2881 u55 55) u64 64) u184 184),(R (R Z668 u79 79) u109 109)⟩,⟨(R u82 Z999 82),Z1958,Z3495,(R u82 Z999 82)⟩⟩,⟨⟨Z244,Z1222,(R Z2220 u123 123),Z4067⟩,⟨Z491,Z1478,Z2679,Z491⟩,⟨Z777,(R Z1794 u97 97),Z2965,Z777⟩,⟨Z1053,(R Z2009 u119 119),Z3651,Z1053⟩⟩,⟨⟨Z329,(R u57 Z1251 57),Z2257,Z4158⟩,⟨Z548,(R u62 Z1513 62),(R (R (R Z2726 u55 55) u61 61) u181 181),Z548⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1838 98),(R (R (R Z3096 u59 59) u64 64) u188 188),(R (R Z827 u79 79) u112 112)⟩,⟨(R u82 Z1103 82),Z2047,Z3895,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1114 82),(R Z2061 u112 112),Z3906⟩,⟨Z342,Z1273,(R Z2270 u112 112),Z342⟩,⟨(R Z561 u79 79),Z1529,Z2744,(R Z561 u79 79)⟩,⟨(R u82 Z910 82),Z1852,(R (R (R Z3122 u92 92) u123 123) u128 128),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1167,(R u34 Z2131 34),Z3938⟩,⟨Z397,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2488,Z397⟩,⟨(R Z616 u92 92),(R (R (R Z1631 u31 31) u64 64) u160 160),Z2783,(R Z616 u92 92)⟩,⟨Z962,(R u34 Z1917 34),Z3327,Z962⟩⟩,⟨⟨(R u1 Z213 1),Z1201,(R (R (R Z2195 u47 47) u59 59) u171 171),Z4034⟩,⟨(R u65 Z443 65),Z1407,(R (R Z2646 u119 119) u123 123),(R u65 Z443 65)⟩,⟨Z701,(R Z1768 u33 33),Z2904,Z701⟩,⟨Z1023,(R (R (R Z1983 u47 47) u55 55) u167 167),Z3561,Z1023⟩⟩,⟨⟨Z282,Z1227,(R u48 Z2228 48),Z4103⟩,⟨(R Z510 u66 66),Z1492,Z2690,(R Z510 u66 66)⟩,⟨Z794,(R u34 Z1801 34),(R u62 Z2978 62),Z794⟩,⟨Z1065,(R u48 Z2019 48),Z3773,Z1065⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1121 82),(R u45 Z2065 45),Z3914⟩,⟨(R Z350 u79 79),(R u18 Z1299 18),(R (R (R (R (R u45 Z2300 45) u46 46) u47 47) u61 61) u173 173),(R Z350 u79 79)⟩,⟨Z571,Z1540,(R Z2748 u119 119),Z571⟩,⟨Z924,(R u45 Z1867 45),(R (R (R u62 (R (R Z3198 u46 46) u61 61) 62) u64 64) u190 190),Z924⟩⟩,⟨⟨Z172,(R (R Z1180 u95 95) u119 119),(R u98 Z2152 98),(R (R Z3963 u15 15) u79 79)⟩,⟨Z402,(R (R Z1388 u92 92) u95 95),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z402⟩,⟨(R u45 Z637 45),(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z2804 u114 114) u126 126),(R u45 Z637 45)⟩,⟨(R Z967 u81 81),(R u98 Z1938 98),Z3427,(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z227 65),Z1212,Z2203,Z4046⟩,⟨(R u65 Z450 65),Z1420,Z2654,(R u65 Z450 65)⟩,⟨Z716,Z1778,(R (R Z2910 u119 119) u128 128),Z716⟩,⟨Z1038,Z1991,Z3632,Z1038⟩⟩,⟨⟨(R Z298 u66 66),Z1232,(R u48 Z2236 48),Z4112⟩,⟨Z528,(R Z1496 u95 95),(R Z2697 u114 114),Z528⟩,⟨(R Z798 u15 15),(R u34 Z1813 34),Z3071,(R Z798 u15 15)⟩,⟨(R Z1072 u81 81),(R u48 Z2028 48),Z3800,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1135,(R u57 Z2080 57),Z3923⟩,⟨Z362,(R u82 Z1323 82),(R (R (R Z2379 u109 109) u112 112) u126 126),Z362⟩,⟨Z596,Z1606,Z2753,Z596⟩,⟨Z936,Z1882,(R u127 Z3255 127),Z936⟩⟩,⟨⟨(R Z190 u66 66),Z1187,(R u98 Z2160 98),(R (R Z3969 u15 15) u79 79)⟩,⟨Z406,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z2619 u55 55) u59 59) u179 179),Z406⟩,⟨Z652,(R u98 Z1735 98),Z2875,Z652⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),Z3488,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1216,(R Z2217 u123 123),Z4060⟩,⟨Z486,(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2671 u50 50),Z486⟩,⟨Z721,Z1790,(R (R (R (R u57 Z2934 57) u59 59) u61 61) u185 185),Z721⟩,⟨(R Z1048 u17 17),Z2006,Z3641,(R Z1048 u17 17)⟩⟩,⟨⟨Z316,(R u57 Z1239 57),Z2247,Z4153⟩,⟨Z542,Z1503,(R (R (R Z2721 u55 55) u61 61) u181 181),Z542⟩,⟨Z820,(R u98 Z1829 98),(R (R (R Z3092 u59 59) u64 64) u188 188),Z820⟩,⟨(R u18 Z1081 18),Z2041,Z3854,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3929⟩,⟨Z387,(R Z1337 u92 92),(R (R (R u48 (R (R Z2456 u46 46) u47 47) 48) u64 64) u176 176),Z387⟩,⟨(R Z612 u92 92),Z1623,(R u62 Z2767 62),(R Z612 u92 92)⟩,⟨Z951,(R (R Z1903 u97 97) u109 109),Z3319,Z951⟩⟩,⟨⟨(R u1 Z206 1),Z1196,Z2174,(R (R Z3977 u15 15) u79 79)⟩,⟨(R u1 Z423 1),Z1399,(R (R Z2641 u119 119) u123 123),(R u1 Z423 1)⟩,⟨(R (R Z670 u79 79) u109 109),Z1746,(R (R (R Z2883 u55 55) u64 64) u184 184),(R (R Z670 u79 79) u109 109)⟩,⟨(R u82 Z1000 82),Z1965,Z3496,(R u82 Z1000 82)⟩⟩,⟨⟨Z275,Z1223,(R Z2221 u123 123),Z4073⟩,⟨Z497,Z1480,Z2680,Z497⟩,⟨(R u48 Z790 48),(R Z1795 u97 97),(R u62 (R u57 Z2966 57) 62),(R u48 Z790 48)⟩,⟨Z1057,(R Z2010 u119 119),Z3661,Z1057⟩⟩,⟨⟨Z330,(R Z1256 u17 17),Z2258,Z4160⟩,⟨Z554,(R u62 Z1515 62),Z2733,Z554⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1839 98),(R (R Z3118 u123 123) u128 128),(R (R Z828 u79 79) u112 112)⟩,⟨(R u82 Z1107 82),Z2053,(R (R Z3897 u15 15) u79 79),(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1115 82),(R Z2062 u112 112),Z3907⟩,⟨Z345,(R (R Z1285 u81 81) u121 121),(R Z2271 u112 112),Z345⟩,⟨(R Z563 u79 79),Z1532,Z2745,(R Z563 u79 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u45 Z1854 45),(R u127 Z3165 127),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1176 u95 95),(R u98 Z2145 98),(R (R Z3940 u15 15) u79 79)⟩,⟨Z399,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u57 Z2499 57),Z399⟩,⟨(R Z617 u92 92),Z1646,Z2795,(R Z617 u92 92)⟩,⟨Z963,(R u98 Z1932 98),Z3328,Z963⟩⟩,⟨⟨(R u65 Z221 65),Z1202,(R (R (R Z2196 u47 47) u59 59) u171 171),Z4035⟩,⟨(R u65 Z446 65),Z1412,Z2647,(R u65 Z446 65)⟩,⟨Z703,(R Z1769 u33 33),(R (R Z2906 u119 119) u128 128),Z703⟩,⟨Z1025,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3582,Z1025⟩⟩,⟨⟨Z287,Z1228,(R u48 Z2229 48),Z4108⟩,⟨Z512,Z1493,Z2691,Z512⟩,⟨(R u48 Z795 48),(R u34 Z1802 34),Z3007,(R u48 Z795 48)⟩,⟨Z1069,(R u48 Z2020 48),Z3774,Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1126,(R u57 (R u45 Z2070 45) 57),Z3916⟩,⟨(R Z351 u79 79),(R u18 Z1303 18),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),(R Z351 u79 79)⟩,⟨Z575,(R Z1548 u126 126),(R Z2749 u119 119),Z575⟩,⟨Z926,(R u45 Z1872 45),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),Z926⟩⟩,⟨⟨Z175,(R (R Z1181 u95 95) u119 119),(R u98 Z2154 98),(R (R Z3964 u15 15) u79 79)⟩,⟨Z403,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2594,Z403⟩,⟨(R u45 Z638 45),(R (R Z1656 u95 95) u128 128),(R (R Z2805 u114 114) u126 126),(R u45 Z638 45)⟩,⟨Z970,(R u98 Z1942 98),Z3445,Z970⟩⟩,⟨⟨(R u65 Z231 65),Z1213,Z2205,Z4048⟩,⟨(R u65 Z452 65),Z1447,Z2655,(R u65 Z452 65)⟩,⟨Z718,Z1779,(R u57 Z2920 57),Z718⟩,⟨Z1039,Z1993,Z3633,Z1039⟩⟩,⟨⟨Z300,Z1233,(R u48 Z2240 48),Z4119⟩,⟨Z532,(R Z1497 u95 95),(R Z2699 u114 114),Z532⟩,⟨Z814,(R u98 Z1826 98),Z3086,Z814⟩,⟨(R Z1074 u81 81),(R u48 Z2029 48),Z3813,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u57 (R u45 Z2083 45) 57),Z3924⟩,⟨Z373,(R u82 Z1331 82),(R u127 Z2425 127),Z373⟩,⟨Z598,Z1617,(R u62 Z2755 62),Z598⟩,⟨Z948,Z1888,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z948⟩⟩,⟨⟨(R Z191 u66 66),Z1190,(R u98 Z2161 98),(R (R Z3970 u15 15) u79 79)⟩,⟨(R u1 Z417 1),(R (R Z1393 u95 95) u123 123),(R (R (R Z2620 u55 55) u59 59) u179 179),(R u1 Z417 1)⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1736 98),Z2878,(R (R Z666 u79 79) u109 109)⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),Z3489,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1217,Z2218,Z4061⟩,⟨Z488,(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z2673 u50 50),Z488⟩,⟨Z722,Z1791,(R (R (R (R u57 Z2935 57) u59 59) u61 61) u185 185),Z722⟩,⟨Z1051,(R Z2007 u119 119),Z3642,Z1051⟩⟩,⟨⟨Z319,Z1247,Z2252,Z4154⟩,⟨Z546,(R u62 Z1504 62),(R (R (R Z2722 u55 55) u61 61) u181 181),Z546⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1836 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R (R Z825 u79 79) u112 112)⟩,⟨(R u18 Z1083 18),Z2043,Z3866,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1156,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3934⟩,⟨Z388,Z1341,(R (R (R u48 (R (R Z2458 u46 46) u47 47) 48) u64 64) u176 176),Z388⟩,⟨Z613,(R (R (R Z1628 u31 31) u64 64) u160 160),(R u62 Z2768 62),Z613⟩,⟨Z952,Z1905,Z3321,Z952⟩⟩,⟨⟨(R u1 Z207 1),Z1197,Z2179,(R (R Z3979 u15 15) u79 79)⟩,⟨(R u1 Z424 1),Z1400,(R (R Z2642 u119 119) u123 123),(R u1 Z424 1)⟩,⟨Z671,Z1751,(R (R (R Z2884 u55 55) u64 64) u184 184),Z671⟩,⟨(R u82 Z1008 82),Z1971,Z3517,(R u82 Z1008 82)⟩⟩,⟨⟨Z276,Z1224,(R Z2222 u123 123),Z4074⟩,⟨Z498,Z1482,Z2681,Z498⟩,⟨Z791,(R Z1796 u97 97),(R u62 (R u57 Z2971 57) 62),Z791⟩,⟨Z1058,Z2011,Z3726,Z1058⟩⟩,⟨⟨Z332,Z1262,Z2259,Z4163⟩,⟨Z558,(R u62 Z1516 62),Z2734,Z558⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1840 98),(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1108 82),Z2056,Z3900,(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1119 82),(R Z2063 u112 112),Z3912⟩,⟨(R Z347 u79 79),(R (R Z1286 u81 81) u121 121),(R (R (R (R (R u45 Z2297 45) u46 46) u47 47) u61 61) u173 173),(R Z347 u79 79)⟩,⟨(R Z564 u79 79),Z1534,Z2746,(R Z564 u79 79)⟩,⟨Z917,(R u45 Z1860 45),(R (R (R Z3175 u109 109) u121 121) u126 126),Z917⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1177 u95 95) u119 119),(R u98 Z2148 98),Z3949⟩,⟨Z400,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z2511 u17 17) u33 33) u50 50),Z400⟩,⟨Z618,(R (R Z1653 u92 92) u95 95),(R (R Z2800 u114 114) u126 126),Z618⟩,⟨(R Z964 u81 81),(R u98 Z1936 98),Z3384,(R Z964 u81 81)⟩⟩,⟨⟨(R u65 Z225 65),Z1210,Z2198,Z4044⟩,⟨(R u65 Z447 65),Z1413,Z2652,(R u65 Z447 65)⟩,⟨Z713,(R Z1770 u33 33),(R (R Z2907 u119 119) u128 128),Z713⟩,⟨Z1027,Z1988,Z3586,Z1027⟩⟩,⟨⟨Z288,Z1230,(R u48 Z2230 48),Z4109⟩,⟨Z515,(R Z1494 u95 95),Z2693,Z515⟩,⟨(R u48 Z796 48),(R u34 Z1810 34),(R (R (R Z3012 u114 114) u121 121) u126 126),(R u48 Z796 48)⟩,⟨(R Z1070 u81 81),(R u48 Z2025 48),Z3794,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1129,(R u57 (R u45 Z2076 45) 57),Z3918⟩,⟨(R Z352 u79 79),(R u82 Z1319 82),(R (R (R Z2376 u109 109) u112 112) u126 126),(R Z352 u79 79)⟩,⟨Z593,(R Z1551 u126 126),(R Z2750 u119 119),Z593⟩,⟨Z934,(R Z1875 u33 33),(R (R (R u62 (R (R Z3200 u46 46) u61 61) 62) u64 64) u190 190),Z934⟩⟩,⟨⟨Z184,Z1182,(R u98 Z2157 98),(R (R Z3965 u15 15) u79 79)⟩,⟨Z404,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z2615 u55 55) u59 59) u179 179),Z404⟩,⟨(R Z639 u15 15),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2859,(R Z639 u15 15)⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),Z3469,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1214,Z2211,Z4054⟩,⟨Z455,Z1464,Z2656,Z455⟩,⟨Z719,Z1780,(R u57 Z2922 57),Z719⟩,⟨(R Z1044 u17 17),Z1999,Z3635,(R Z1044 u17 17)⟩⟩,⟨⟨Z306,Z1234,(R u48 Z2241 48),Z4120⟩,⟨(R Z534 u15 15),(R Z1499 u95 95),Z2700,(R Z534 u15 15)⟩,⟨Z815,(R u98 Z1827 98),Z3087,Z815⟩,⟨Z1076,(R u48 Z2031 48),Z3816,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2094,Z3925⟩,⟨Z383,(R u82 Z1332 82),(R (R (R Z2430 u79 79) u109 109) u112 112),Z383⟩,⟨Z600,Z1618,(R u62 Z2761 62),Z600⟩,⟨Z949,Z1894,Z3317,Z949⟩⟩,⟨⟨Z194,Z1191,(R u98 Z2163 98),(R (R Z3975 u15 15) u79 79)⟩,⟨(R u1 Z420 1),Z1395,Z2623,(R u1 Z420 1)⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1739 98),(R (R (R Z2880 u55 55) u64 64) u184 184),(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z997 82),Z1955,Z3491,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1218,(R Z2219 u123 123),Z4063⟩,⟨Z489,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2678,Z489⟩,⟨Z723,Z1792,(R (R (R (R u57 Z2938 57) u59 59) u61 61) u185 185),Z723⟩,⟨Z1052,(R Z2008 u119 119),Z3644,Z1052⟩⟩,⟨⟨(R Z322 u15 15),(R u57 Z1248 57),Z2253,Z4156⟩,⟨Z547,(R u62 Z1510 62),(R (R (R Z2724 u55 55) u61 61) u181 181),Z547⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1837 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R (R Z826 u79 79) u112 112)⟩,⟨(R u18 Z1094 18),Z2044,Z3868,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1158,Z2117,Z3935⟩,⟨Z395,Z1343,(R (R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64) u176 176),Z395⟩,⟨(R Z614 u92 92),(R (R (R Z1629 u31 31) u64 64) u160 160),(R Z2776 u50 50),(R Z614 u92 92)⟩,⟨Z960,(R u34 Z1906 34),Z3323,Z960⟩⟩,⟨⟨(R u1 Z211 1),Z1199,(R (R (R Z2191 u47 47) u59 59) u171 171),Z4019⟩,⟨(R u65 Z437 65),Z1401,(R Z2643 u119 119),(R u65 Z437 65)⟩,⟨(R (R Z694 u46 46) u142 142),Z1763,Z2897,(R (R Z694 u46 46) u142 142)⟩,⟨(R u82 Z1009 82),(R (R (R Z1979 u47 47) u55 55) u167 167),Z3521,(R u82 Z1009 82)⟩⟩,⟨⟨Z277,Z1225,Z2223,Z4075⟩,⟨Z504,Z1483,Z2682,Z504⟩,⟨(R u48 Z792 48),Z1799,(R u62 (R u57 Z2972 57) 62),(R u48 Z792 48)⟩,⟨Z1063,(R u48 Z2013 48),Z3756,Z1063⟩⟩,⟨⟨Z333,Z1264,Z2265,Z333⟩,⟨(R Z559 u79 79),Z1527,Z2735,(R Z559 u79 79)⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),(R (R (R Z3120 u92 92) u123 123) u128 128),(R u82 Z906 82)⟩,⟨(R u82 Z1109 82),(R Z2058 u112 112),Z3901,(R u82 Z1109 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
