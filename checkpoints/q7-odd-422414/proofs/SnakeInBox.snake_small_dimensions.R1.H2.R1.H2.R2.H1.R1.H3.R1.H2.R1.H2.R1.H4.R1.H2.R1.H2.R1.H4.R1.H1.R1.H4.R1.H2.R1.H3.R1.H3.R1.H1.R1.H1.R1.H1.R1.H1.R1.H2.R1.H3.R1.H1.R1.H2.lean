import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2563651 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 129205167022219) (lf 44535523106831) (lf 1693419988130136120)) (node (lf 44533509398543) (lf 63225610002451) (lf 16443449557) (lf 3391803)) (node (lf 3959644179) (lf 8120639541) (lf 995415378645057692) (lf 3277173)) (node (lf 160532187676712) (lf 15503794375) (lf 129758144512202) (lf 131953610063926))) (node (node (lf 11208417415) (lf 12684992653) (lf 53331750412305) (lf 3195139)) (node (lf 10134659219) (lf 1089971177462849682) (lf 53332287332377) (lf 3211591)) (node (lf 981886983818403978) (lf 33539064422427) (lf 15101304993) (lf 3539327)) (node (lf 96218610196615) (lf 15638012103) (lf 130307833036972) (lf 131955220676686))) (node (node (lf 2885804043) (lf 11812593834) (lf 123709085556881) (lf 3244315)) (node (lf 954862087519248530) (lf 12416622741) (lf 136903761928345) (lf 3244381)) (node (lf 8117414157133615939732) (lf 102816283967642) (lf 128108608643271) (lf 100065759117336)) (node (lf 3825606697) (lf 129207314784459) (lf 1085497268139327664) (lf 133056342933606))) (node (node (lf 918828891648401546) (lf 91882494582086001678942224) (lf 133604958691475) (lf 3162411)) (node (lf 84628054252200188107210772) (lf 101717107859607) (lf 53332555817045) (lf 3391851)) (node (lf 270361) (lf 175925887434800) (lf 13282196226605859799080) (lf 126454307012636)) (node (lf 58827831877675) (lf 6241787981) (lf 66528306159701) (lf 58827831877675)))) (node (node (node (lf 9799024774) (lf 3288703019) (lf 12322848423588720590862) (lf 136905641107641)) (node (lf 792721505079361672) (lf 11289920815357093109778) (lf 9003002018649834406036) (lf 3375425)) (node (lf 6107389979) (lf 101717107974297) (lf 794719) (lf 3375481)) (node (lf 12081004712) (lf 127007486173319) (lf 129207784521898) (lf 119859250413626))) (node (node (lf 84122371432583) (lf 1433647) (lf 53331750363153) (lf 3293443)) (node (lf 10403111059) (lf 3825639475) (lf 12691900403601361141784) (lf 3359055)) (node (lf 121506840682651) (lf 1414163272303001626) (lf 63229100089443) (lf 100065222246416)) (node (lf 127004935774343) (lf 15638143177) (lf 62129722695729) (lf 126458467762266))) (node (node (lf 10403029131) (lf 3288719405) (lf 8855378520966094717072) (lf 3473695)) (node (lf 3691192343) (lf 16443154581) (lf 12765570287955625001034) (lf 3440993)) (node (lf 2214813719) (lf 4094124061) (lf 127558852821158) (lf 123155503644696)) (node (lf 11879653543) (lf 120410416439435) (lf 1666395641519816754) (lf 133056611369066))) (node (node (lf 3154255887) (lf 132503030849705) (lf 133605361344659) (lf 3457327)) (node (lf 101715094462601) (lf 101167352135830) (lf 53332555702301) (lf 3309933)) (node (lf 794657) (lf 178126521466952) (lf 136904835915977) (lf 136349911810076)) (node (lf 10994520702001000833034) (lf 14832738507) (lf 136905641320661) (lf 10994520702001000833034)))) (node (node (node (lf 2617368583) (lf 7315267629) (lf 114363102478534) (lf 1121530463204868280)) (node (lf 936845490254913672) (lf 102816485367955) (lf 14161600663) (lf 3522881)) (node (lf 102814874558603) (lf 136901614297241) (lf 1843297) (lf 3219847)) (node (lf 30239724199943) (lf 5436416071) (lf 1639370194860736556) (lf 131953878499386))) (node (node (lf 110511187370119) (lf 25841409253391) (lf 132505178595533) (lf 3482023)) (node (lf 14161240211) (lf 7852204085) (lf 15101272265) (lf 3342673)) (node (lf 121506572230797) (lf 103916399648923) (lf 15705358563) (lf 123154966773776)) (node (lf 127005875298439) (lf 58829979639883) (lf 1657386792527724592) (lf 126458870415456))) (node (node (lf 13624369291) (lf 3288719377) (lf 63228026183699) (lf 3195173)) (node (lf 100615582834835) (lf 31339772796951) (lf 121510733439179) (lf 3162467)) (node (lf 1288081172622163982) (lf 103916399665309) (lf 1908841) (lf 133051108442136)) (node (lf 12416589993) (lf 981897982156300426) (lf 134706483716275) (lf 136355548954736))) (node (node (lf 5301723147) (lf 1080961228892078224) (lf 7852433491) (lf 3309875)) (node (lf 7969714099905612644488) (lf 1515577) (lf 123709890977949) (lf 3457393)) (node (lf 6509830161) (lf 14228750536) (lf 1117020816129196200) (lf 136351119769646)) (node (lf 96218878664843) (lf 15906513101) (lf 134706416484532) (lf 96218878664843)))) (node (node (node (lf 4765048839) (lf 15906218155) (lf 1712209) (lf 1974497)) (node (lf 3422740499) (lf 133603213631667) (lf 14497136790) (lf 3227973)) (node (lf 120409073868939) (lf 1116994424494424216) (lf 12986944728738600452128) (lf 3408255)) (node (lf 10846928735012546469894) (lf 7047094345) (lf 130307900154029) (lf 119860592590926))) (node (node (lf 900812294115631238) (lf 1360112928808026126) (lf 114912858284177) (lf 3162383)) (node (lf 99516071190675) (lf 12685058227) (lf 16711884953) (lf 3359067)) (node (lf 121508719730837) (lf 103366643826858) (lf 1612345848116297798) (lf 133050571571216)) (node (lf 1035927981531652230) (lf 12175328519691929477130) (lf 132507057660081) (lf 136354475212896))) (node (node (lf 112709673787531) (lf 7583703085) (lf 16309199059) (lf 3326245)) (node (lf 12282175639) (lf 1396146674501828630) (lf 120960977617050) (lf 3211625)) (node (lf 2214830097) (lf 103916332482716) (lf 66527500755017) (lf 102265050841116)) (node (lf 15637881001) (lf 1679437) (lf 134156727894194) (lf 15637881001))) (node (node (lf 43433863536647) (lf 63225878454323) (lf 14832804051) (lf 3473719)) (node (lf 7969822190145161560200) (lf 3825655833) (lf 123709890863261) (lf 3424627)) (node (lf 123705863905425) (lf 1468229558448218118) (lf 1630362445917470762) (lf 119858981978166)) (node (lf 129204227498123) (lf 15906480269) (lf 66528305946681) (lf 129204227498123))))) (node (node (node (node (lf 1138823) (lf 837765199746654346) (lf 43435743043599) (lf 1693419987324829752)) (node (lf 114908697043081) (lf 63225878437907) (lf 16443482325) (lf 3522875)) (node (lf 6107127827) (lf 3825541145) (lf 1008927826794610844) (lf 3309941)) (node (lf 1417385) (lf 13490512007) (lf 129758144512170) (lf 136351656640566))) (node (node (lf 13355901063) (lf 15906349229) (lf 62127843434513) (lf 3227907)) (node (lf 10403094675) (lf 1089973376486105234) (lf 66526963769417) (lf 3342663)) (node (lf 981886983751221386) (lf 32439015923739) (lf 15101206689) (lf 83572547584016)) (node (lf 127005338443943) (lf 13490512009) (lf 131957301805228) (lf 136353267253326))) (node (node (lf 5033287691) (lf 11812593830) (lf 123709085524113) (lf 3359007)) (node (lf 1237015) (lf 16443187381) (lf 9150593986187708924056) (lf 3342685)) (node (lf 8117414157133615939724) (lf 1548349) (lf 128108608413863) (lf 102264782405656)) (node (lf 3288670217) (lf 120410282221707) (lf 1990771) (lf 136354877866086))) (node (node (lf 918828892453707914) (lf 97318524526737) (lf 16309248211) (lf 3244331)) (node (lf 84628054252200188107210760) (lf 100617327796375) (lf 53332555817037) (lf 3457387)) (node (lf 6509830169) (lf 175925887434784) (lf 136905372803303) (lf 128653330300956)) (node (lf 58827831894059) (lf 7315529805) (lf 66528306159669) (lf 58827831894059)))) (node (node (node (lf 1105927) (lf 4094009387) (lf 12322848423038629232654) (lf 16712016089)) (node (lf 936836693155217544) (lf 102816619602099) (lf 14564352199) (lf 3440961)) (node (lf 85232590957988797898440714) (lf 136901614297269) (lf 6376087631) (lf 3424633)) (node (lf 1368103) (lf 15503777927) (lf 1941613) (lf 123157785346106))) (node (node (lf 92918464454791) (lf 26941189349415) (lf 62128917192721) (lf 3326211)) (node (lf 12013723795) (lf 4094074931) (lf 15101272277) (lf 3457359)) (node (lf 103914386186389) (lf 1414163272302936090) (lf 194620672491619) (lf 102264245534736)) (node (lf 100617059360903) (lf 15638012041) (lf 62129454063665) (lf 131956025983066))) (node (node (lf 11476770955) (lf 62125695688749) (lf 8855446076609772716176) (lf 3490079)) (node (lf 3691175955) (lf 9002857885867424759956) (lf 12765570287955625000986) (lf 3490145)) (node (lf 2214780943) (lf 4094074909) (lf 1044962122311188646) (lf 126454038577176)) (node (lf 12416524455) (lf 129206509461643) (lf 1666395641519685682) (lf 136355146301546))) (node (node (lf 5301739535) (lf 132503030849681) (lf 1089990970819895442) (lf 3522863)) (node (lf 101715094446217) (lf 828762948696850582) (lf 12839352759550854397980) (lf 3342701)) (node (lf 53328528777241) (lf 1679561) (lf 136904835915945) (lf 1277980)) (node (lf 10994736874783114616842) (lf 15906480331) (lf 136905641320629) (lf 10994736874783114616842)))) (node (node (node (lf 4764852231) (lf 7315365933) (lf 13960339658) (lf 3129438)) (node (lf 1204243) (lf 133603213615283) (lf 14497235142) (lf 3547567)) (node (lf 120407060603019) (lf 136901614280857) (lf 53332555800657) (lf 3416479)) (node (lf 56628540203047) (lf 5973286983) (lf 1639371844329504812) (lf 133053390143546))) (node (node (lf 92919001391241) (lf 1360113478899417126) (lf 114912858316945) (lf 3514795)) (node (lf 14161436819) (lf 4094074901) (lf 15101272217) (lf 3162451)) (node (lf 121508719730843) (lf 103916399583387) (lf 16242229475) (lf 126453501706256)) (node (lf 819750800968704134) (lf 58829174300683) (lf 1657386792259289136) (lf 128657893703776))) (node (node (lf 13624500363) (lf 7583703087) (lf 1522266157712302098) (lf 3227941)) (node (lf 10268893331) (lf 31339772698647) (lf 121510733373595) (lf 3309923)) (node (lf 1288081172622131214) (lf 103916399599773) (lf 66528037642343) (lf 136349643374616)) (node (lf 11879653513) (lf 1053955576194228362) (lf 134706483585203) (lf 1966192))) (node (node (lf 43433863536651) (lf 1466419) (lf 6241853525) (lf 3359031)) (node (lf 7969822190145161576596) (lf 3825655861) (lf 121510733455517) (lf 3482023)) (node (lf 88521223381137) (lf 1630279) (lf 1117024664621220008) (lf 1425454)) (node (lf 129204361732267) (lf 14027432077) (lf 136355885252788) (lf 129204361732267)))) (node (node (node (lf 10134560903) (lf 12685025453) (lf 53331750412365) (lf 16644964576)) (node (lf 5570224147) (lf 133602945163411) (lf 14094483606) (lf 3260741)) (node (lf 837755303000948874) (lf 1531963) (lf 12986944728738332016672) (lf 3441023)) (node (lf 10847144907794660253702) (lf 7047159881) (lf 132507057627309) (lf 123159127523406))) (node (node (lf 900812294652502150) (lf 96768768688294) (lf 132506252353743) (lf 3244303)) (node (lf 99516339658901) (lf 12148170901) (lf 123709622493337) (lf 3391835)) (node (lf 121508719730829) (lf 103366643826842) (lf 1612345848116297766) (lf 136349106503696)) (node (lf 1384489) (lf 120410416455883) (lf 16175145137) (lf 1835104))) (node (node (lf 112711552835723) (lf 3288670225) (lf 14295916691) (lf 3162407)) (node (lf 12282159251) (lf 1396146674501730326) (lf 120960977551514) (lf 3309929)) (node (lf 270365) (lf 103915929829532) (lf 66527500754985) (lf 113260167282716)) (node (lf 15637749897) (lf 5436448843) (lf 134156727763122) (lf 15637749897))) (node (node (lf 5301985295) (lf 63225475784723) (lf 16443416787) (lf 3506487)) (node (lf 1269787) (lf 8120639543) (lf 1008927827197329612) (lf 3506547)) (node (lf 123156108116112) (lf 13893181639) (lf 1630361895557480490) (lf 123157516910646)) (node (lf 102816082649227) (lf 8707854109071898132620) (lf 66527500640313) (lf 102816082649227))))) (node (node (node (node (lf 1204359) (lf 1053937981860438154) (lf 12322848423588720623686) (lf 16712114393)) (node (lf 114910844559497) (lf 11289668611578937106450) (lf 14832803989) (lf 3277117)) (node (lf 3959644171) (lf 8120639529) (lf 6510338139) (lf 3342709)) (node (lf 1482921) (lf 15503843527) (lf 1062978719843958954) (lf 1490998))) (node (node (lf 13356032135) (lf 15906218125) (lf 62128917192781) (lf 3260675)) (node (lf 12013707411) (lf 1089973376620322962) (lf 53332287234073) (lf 3162443)) (node (lf 1286173) (lf 11584825526706189451290) (lf 1013430876934635680) (lf 85771570872336)) (node (lf 100616656707719) (lf 14564335817) (lf 1974385) (lf 1687630))) (node (node (lf 2885902347) (lf 11745444006) (lf 132506252353681) (lf 3408159)) (node (lf 1677910035) (lf 12685058197) (lf 1794139) (lf 3318163)) (node (lf 8117414155484147122316) (lf 4094124085) (lf 127008828350631) (lf 113259898847256)) (node (lf 7046832169) (lf 129206375243915) (lf 63228563054643) (lf 1884262))) (node (node (lf 1140973579) (lf 132503030849709) (lf 14698569875) (lf 3309867)) (node (lf 84122774184073) (lf 828762948696850582) (lf 53332555816989) (lf 3178861)) (node (lf 270353) (lf 175925887369248) (lf 132506789404873) (lf 131951865233436)) (node (lf 58827026554891) (lf 7315628109) (lf 1675403390463148084) (lf 58827026554891)))) (node (node (node (lf 1006706695) (lf 7315234859) (lf 114912858300615) (lf 16712016057)) (node (lf 936845489248239752) (lf 100617462112403) (lf 14564352151) (lf 3473729)) (node (lf 102814874558611) (lf 101717107875993) (lf 778331) (lf 3449251)) (node (lf 56628003282983) (lf 1035941177416278150) (lf 62129722712141) (lf 126456320278586))) (node (node (lf 110510650499207) (lf 26941189349391) (lf 101553310987325458780586000) (lf 3350935)) (node (lf 14161207443) (lf 7852171315) (lf 16711885013) (lf 3490127)) (node (lf 121506572230805) (lf 1414162721943142426) (lf 194621209362531) (lf 113259361976336)) (node (lf 127005875364007) (lf 8560262142083443769480) (lf 1657386792527921232) (lf 136354072559706))) (node (node (lf 13624254603) (lf 3288719401) (lf 1728595) (lf 3522847)) (node (lf 3691175943) (lf 1499191) (lf 12765570287955624935450) (lf 3514795)) (node (lf 1812127759) (lf 4094009373) (lf 127558852591782) (lf 128653061865496)) (node (lf 11342766217) (lf 129207314768011) (lf 1666395090623021106) (lf 1917034))) (node (node (lf 43433863553039) (lf 132503030833297) (lf 5973385299) (lf 3211569)) (node (lf 119309428007061) (lf 101167352037526) (lf 123709890978005) (lf 3285391)) (node (lf 6509830173) (lf 1745097) (lf 136904835670185) (lf 100067235512366)) (node (lf 10994736881380184383498) (lf 13758980237) (lf 134706483601589) (lf 10994736881380184383498)))) (node (node (node (lf 2617434119) (lf 11879686315) (lf 13960339654) (lf 2040049)) (node (lf 1812111379) (lf 133602810945683) (lf 14497235094) (lf 3178821)) (node (lf 120409073885339) (lf 136901614182553) (lf 12986944728738600517712) (lf 3359103)) (node (lf 56628003266567) (lf 7047028807) (lf 132507057873101) (lf 136351925076026))) (node (node (lf 110511187435657) (lf 1360113478899417102) (lf 123709085573321) (lf 3547567)) (node (lf 7748434236364146507923) (lf 7852236853) (lf 16711885001) (lf 3342675)) (node (lf 121508719763613) (lf 102816351084699) (lf 16242262243) (lf 128652524994576)) (node (lf 1035923583082487942) (lf 58829979607051) (lf 16175177937) (lf 131956428636256))) (node (node (lf 909820593553113227) (lf 62125695688721) (lf 1522279351851835410) (lf 3260709)) (node (lf 100615582834823) (lf 30239992635415) (lf 120960977617098) (lf 3424615)) (node (lf 1288081172219478030) (lf 103916332548268) (lf 62129454243913) (lf 1245208)) (node (lf 15637815465) (lf 1053962173263995018) (lf 133605898215603) (lf 1982578))) (node (node (lf 3154239495) (lf 32439284441139) (lf 7852466261) (lf 3408183)) (node (lf 7969822186296669536392) (lf 66524279136309) (lf 121510733389981) (lf 3539313)) (node (lf 123705863938201) (lf 56630151012359) (lf 1925227) (lf 102266795671606)) (node (lf 102815948431499) (lf 15906611405) (lf 2039929) (lf 102815948431499)))) (node (node (node (lf 11208302727) (lf 11879686285) (lf 53331750412361) (lf 3162371)) (node (lf 3422773267) (lf 133603213598867) (lf 1777753) (lf 3293509)) (node (lf 981870491076804746) (lf 33539064487979) (lf 15101305049) (lf 3473791)) (node (lf 10847144912192706764806) (lf 14027399367) (lf 131957302051020) (lf 126457662455886))) (node (node (lf 1138699) (lf 96768768688294) (lf 123709085573265) (lf 3211543)) (node (lf 117108525703317) (lf 16443154611) (lf 136903762026649) (lf 3490139)) (node (lf 6936696433977169445004) (lf 103366643761306) (lf 1612345848116068390) (lf 1179664)) (node (lf 3288670247) (lf 129206509478091) (lf 132506789224625) (lf 128658296356966))) (node (node (lf 95118293082253) (lf 7583703081) (lf 133605361361107) (lf 3211559)) (node (lf 12282159239) (lf 1396146124410372118) (lf 120410617757850) (lf 3342697)) (node (lf 6509830173) (lf 4094107697) (lf 13282160193960348811304) (lf 119857237147676)) (node (lf 1400875) (lf 6241755211) (lf 133605831098546) (lf 1400875))) (node (node (lf 81605370723237347941498886) (lf 32439284424723) (lf 14295916693) (lf 3522871)) (node (lf 3959660571) (lf 66524279136297) (lf 1008927827197329564) (lf 3178869)) (node (lf 123156108083344) (lf 127007486189767) (lf 130307900137643) (lf 126456051843126)) (node (lf 129205167055019) (lf 1695823) (lf 1693419988130267224) (lf 129205167055019))))) (node (node (node (node (lf 1204363) (lf 1053944578930204810) (lf 12322848423588720623630) (lf 16712114361)) (node (lf 114910844690577) (lf 11289920813158069854226) (lf 16443416725) (lf 3350935)) (node (lf 6107127819) (lf 8120639513) (lf 6510338127) (lf 3252619)) (node (lf 1482925) (lf 13893165191) (lf 129758144315562) (lf 113262180548666))) (node (node (lf 891803995751907463) (lf 8707709976289488486540) (lf 62128917192777) (lf 3285391)) (node (lf 14161191059) (lf 1482805) (lf 66526963769369) (lf 3293515)) (node (lf 103914654638235) (lf 1414163272303001642) (lf 1859683) (lf 95667175669776)) (node (lf 127005875314855) (lf 15638077641) (lf 62129722695761) (lf 123159932829786))) (node (node (lf 5033385995) (lf 1450033) (lf 8855446076609906966728) (lf 3440927)) (node (lf 1677910023) (lf 16443220149) (lf 51133398212635) (lf 3375457)) (node (lf 8117414157133615890572) (lf 4094124077) (lf 127558852821190) (lf 119856968712216)) (node (lf 7046897705) (lf 129207314800843) (lf 1666395641519816786) (lf 131957099724906))) (node (node (lf 1140973575) (lf 97318524493969) (lf 16309182611) (lf 3359023)) (node (lf 119307280507029) (lf 101167352135846) (lf 53332555767837) (lf 3244397)) (node (lf 6509830161) (lf 175925618933792) (lf 132506789404841) (lf 133051376877596)) (node (lf 58827831861259) (lf 14027432139) (lf 1675405039931916340) (lf 58827831861259)))) (node (node (node (lf 1543626759) (lf 4094042157) (lf 114363102478534) (lf 16711884985)) (node (lf 936845490254913676) (lf 133602945179827) (lf 14564253847) (lf 3506497)) (node (lf 120407060603027) (lf 136901614297257) (lf 778319) (lf 3187075)) (node (lf 56628540153895) (lf 1646665) (lf 62129722712109) (lf 128655343566906))) (node (node (lf 92919001325703) (lf 26941189316623) (lf 123709085573325) (lf 3449251)) (node (lf 12013756563) (lf 4094107701) (lf 14564368537) (lf 3539279)) (node (lf 103914386186381) (lf 103916399648939) (lf 133606435250403) (lf 119856431841296)) (node (lf 127005338427527) (lf 1663051) (lf 1657386792527921200) (lf 1785946))) (node (node (lf 11476885643) (lf 62125695688745) (lf 63227623530515) (lf 3178789)) (node (lf 10256632912558071889926) (lf 31339772796967) (lf 12765570287405265141786) (lf 3539297)) (node (lf 1288081172622163990) (lf 11658617006051033448476) (lf 127008761233574) (lf 131951596797976)) (node (lf 15637749927) (lf 1053962173398221003) (lf 134706483716307) (lf 133057014022256))) (node (node (lf 3154239499) (lf 1080961229026328744) (lf 6241820755) (lf 3277107)) (node (lf 6789122479188201341064) (lf 100617260679318) (lf 123709890977997) (lf 3375473)) (node (lf 6509830169) (lf 1745101) (lf 1080992019110232232) (lf 131953073193006)) (node (lf 102816082665643) (lf 14832771277) (lf 136905641074869) (lf 102816082665643)))) (node (node (node (lf 4764917767) (lf 12684992683) (lf 13893189830) (lf 2040033)) (node (lf 1812127763) (lf 102816619585683) (lf 118761350283414) (lf 3195205)) (node (lf 120409073868947) (lf 1116994424628740264) (lf 12986944728738600517664) (lf 3383707)) (node (lf 56628540137479) (lf 5973352521) (lf 132507057873069) (lf 1523770))) (node (node (lf 110512261243017) (lf 1360113478899384334) (lf 132505178595529) (lf 3383707)) (node (lf 86321931657363) (lf 12416622771) (lf 14564270233) (lf 3211609)) (node (lf 121506572181645) (lf 846779546229620890) (lf 1892455) (lf 131951059927056)) (node (lf 1035927981128999046) (lf 12175328513094859710474) (lf 16175177905) (lf 133055940280416))) (node (node (lf 86321394720907) (lf 3288702993) (lf 14698586323) (lf 3309861)) (node (lf 10268893319) (lf 1396146674501828646) (lf 990912328639266970) (lf 3457383)) (node (lf 1318945) (lf 103916332548252) (lf 62129454243881) (lf 100066027552796)) (node (lf 12416524425) (lf 1053962173398212746) (lf 134156727894226) (lf 2031736))) (node (node (lf 5301723143) (lf 63225610018867) (lf 14564368595) (lf 3424567)) (node (lf 7969822190145161576584) (lf 3825655849) (lf 123709890928797) (lf 3391859)) (node (lf 123705863938193) (lf 1468216364308684806) (lf 1630362445917470794) (lf 113261912113206)) (node (lf 129205167038635) (lf 14832738445) (lf 66528306077785) (lf 129205167038635)))) (node (node (node (lf 13355786375) (lf 15906250925) (lf 62128917192783) (lf 3187075)) (node (lf 5570256915) (lf 837769598330101906) (lf 66526963769429) (lf 3342661)) (node (lf 981886983818403986) (lf 33539064487963) (lf 15101305041) (lf 3506559)) (node (lf 100617059377319) (lf 14564270279) (lf 131957302050988) (lf 128656685744206))) (node (node (lf 1812062219) (lf 96768768688294) (lf 132505178595473) (lf 3490073)) (node (lf 954862087250813074) (lf 12685090997) (lf 123709622395033) (lf 3539291)) (node (lf 8117288054694580748428) (lf 846779546229620890) (lf 1612345298024710182) (lf 85772107743256)) (node (lf 3825541159) (lf 113813212455051) (lf 16174948529) (lf 131956831289446))) (node (node (lf 112710479126669) (lf 7583703057) (lf 120410819158163) (lf 3309863)) (node (lf 819738705199775878) (lf 101717107957911) (lf 1810525) (lf 3359083)) (node (lf 2214797329) (lf 4094042145) (lf 13282196222757367775272) (lf 123155772080156)) (node (lf 58827026571307) (lf 7315497035) (lf 2007157) (lf 58827026571307))) (node (node (lf 1187857) (lf 63225878470707) (lf 14832836821) (lf 3359035)) (node (lf 6107144219) (lf 3825639449) (lf 1008927827197264028) (lf 3228021)) (node (lf 368681) (lf 113812943986823) (lf 129207851638955) (lf 128655075131446)) (node (lf 129204361715851) (lf 44535523139599) (lf 1693419988130267192) (lf 129204361715851))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c9a3ecc4630925 0x1012393c25f04a6 0xdc23edc41f0a0e 0x106420947dd874a) (w 0x105c1ce84128fbf 0x1f8e1b985388fc3 0x190a3f2c0690469 0x1f9e34486438e2e)) (q (w 0x1ee23f4c00701bd 0x1d2a3f5c7b10aa6 0x1c5c34447ed894e 0x1fc6084814e8fdf) (w 0x104a3f9c0a90675 0x18d434847f58866 0x1f0c3f687b08d23 0xd9c319868e8fdb))) (q (q (w 0x3ec19d47f78c96 0x1fee386870a8ff3 0x14bc2a3468b8d16 0x1ffe25b83708ffb) (w 0x1b22400c7170ccd 0x146a364c70b0e1a 0x200e0b4870b8a12 0x184a402c6430d8d)) (q (w 0x201e319871f8e3e 0x202e0a988098c96 0x18de31b87150c25 0x1c5c384480d8e12) (w 0x1b1c38b8714901f 0x204e28d88118c26 0x195a33fc7170cfd 0xda40c0869d0d8a)))) (q (q (q (w 0x205e4068600902b 0x14fc36bc6310dad 0x206e0e582e89033 0x19ca333c7ef0ccd) (w 0xf1c26a480f901e 0x207e17882e8903b 0x1352410c1cf0ae5 0xf9c3ee482388c6)) (q (w 0x1bba413c415104b 0x184c2d987150e2e 0x10e41b848298aa6 0x1514177482b8866) (w 0xdc2416c29b0bba 0x18d4326482f877e 0x194c38386e68c9b 0x9122c8c1810b22))) (q (q (w 0x64c119483183fa 0x20d614c82e89067 0xcf241bc8010ddd 0xa6419c483981f6) (w 0x20f612983669077 0x20fe3d584e50ec9 0x210630986350e41 0x210e33486f30c91)) (q (w 0x1d72422c3490ec9 0xba2423c3630692 0x30c174484981a2 0x14fc0c582ee9097) (w 0x1c6e38d8612909b 0x542427c0d70931 0x209c20b48518212 0x214e1e48416904f))))) (q (q (q (q (w 0x1cc242ac1e30469 0x16ca42bc16902ca 0xd9c28d88598bf6 0x216e34486c70dde) (w 0x2242ec1af0a99 0xbec16b485f853a 0xe842a1857090c3 0x219616185f290c7)) (q (w 0x126200ec01d0075 0xdc2433c39d074a 0x21a61ce838d0862 0x7cc435c2650481) (w 0x21be421815090db 0x54a3fcc3430ff1 0x1a22438c1630192 0x11dc41248738cfe))) (q (q (w 0x21d60d68548904b 0x1b2a43bc30d01dd 0x1a3e34786cb8d9a 0x1bcc35548798a32) (w 0x1ab636686ac90f7 0x1462317c62f0ced 0x44c0044677900a 0x1c5c35c487d821e)) (q (w 0x1a0243fc6c70d73 0x220e32288818e26 0x22442c87d0f11 0x2214443c10d0222) (w 0x21e643c8364910b 0x103a444c43506e1 0x13bc444488b870a 0x2106420867c9113)))) (q (q (q (w 0x19a23ffc4af0ffd 0xbc416d488d8c62 0x484003811e911f 0x4862178370823f) (w 0x19ea339c7170ce5 0x18bc32348918c66 0x192c44882dc8c8f 0x19a4379871c9123)) (q (w 0x224e11b86698c26 0x902335c6350cd5 0x6b4177489583e2 0x18ce319864a912f) (w 0x192e3bd82fb0f71 0x19ba44cc31105d1 0x189e32a82890c4e 0x196244dc69506d1))) (q (q (w 0xce2316c1810c5a 0x1b1a32cc33b009e 0x119424a489d9002 0x22860fe8586913f) (w 0x160a451c0af0011 0x1c5c35448a58a5e 0x1aea453c6c70d53 0x14bc2ee48a98e26)) (q (w 0x158e2b187d29157 0x1922456c37b0829 0x159c2a6464990f6 0x4e406048af8346) (w 0x1352458c2c5090a 0x6b412248b38792 0x22de1a4876a916b 0x184c1b287ef0e29)))))) (q (q (q (q (q (w 0x1fbe2a9853c8e2b 0x1eca3fbc7f702a5 0xaec06048b98a52 0x1d7c07f87a69177) (w 0x22fe0fd8240917b 0x230611b884302a5 0x166e218859b0b81 0x230e257845b0929)) (q (w 0x2316068829705d1 0x105c1d283e70895 0x18c437848c7882a 0x85c11185868c63) (w 0x23261f885a28de3 0x232e1b6836f0895 0x105236fc7170dbd 0x9441b347178712))) (q (q (w 0x233e22684dc919b 0xf5237cc70d0df1 0x105420b88d187ce 0x2356025808891a7) (w 0x136426e83e907a5 0x1de40c987a891af 0x1bdc389867491b3 0x23760ec83ac91b7)) (q (w 0x105246fc7090c05 0xafc19d48e18832 0x1c3c30e48e3856e 0x604000864f11cb) (w 0x23a60ef81e511cf 0x8e237bc7130ded 0x62c29f48eb83c6 0x8d4333836491db)))) (q (q (q (w 0x187c30e80008ccf 0x187e01184148c3b 0x1d4a103c215040d 0xcaa3a9c2f905f6) (w 0x78c3b848ef90e6 0x10dc1b847718f2a 0x23ce13f832c91e3 0x14fa31ac6350d05)) (q (w 0x1442c446838326 0xf1c20b48f5809e 0x23e617d836691ef 0x91246fc55311bd) (w 0x119426e48fb83ba 0x45c26c48fd822e 0x1b8e37986e291ff 0x240610b821b0481))) (q (q (w 0xca2481c1c90481 0x1c4c370490584fe 0x241e21b84148dc3 0x8d2484c5290af5) (w 0x1c3c3594837906e 0x1c3c35246b38d2a 0x222627688888d4b 0x1cda485c3c709b9)) (q (w 0x94c3b7c76f04a2 0x1c9c3b7490d8452 0x1dbe0ee83408e4f 0x12541bd84ab06e1) (w 0xe7c1c6490f8936 0x1262488c49b092a 0x2456258891386f6 0x137248bc2c30631))))) (q (q (q (q (w 0x1c3436a491988c6 0x1c3640d81b48dab 0xdc240dc385082d 0x13bc26a491b89de) (w 0x84012849a923b 0x248623f8370923f 0x248e1f78867092a 0x1262492c37b081d)) (q (w 0xe7c24a4927804a 0x24ae1f484d89253 0x9c2496c0a909b1 0x12ac24c4271830e) (w 0x20964128498925f 0x24c625584b106e1 0xbba499c3870935 0x11e41b8493584e6))) (q (q (w 0x24e6276891a926f 0x482206c40d0925 0x20dc2d84121886a 0x24ee4468234906f) (w 0xbba49ec1cb0369 0x239434a493f8e1a 0x239a34ac3690002 0x17ca13ac27504fa)) (q (w 0xa64177427d858e 0x250614c834091cb 0x13f627e836f09fd 0x125227fc051082d) (w 0x1ffc427494388c6 0x251e24185d6928b 0x126a4a4c3c7081d 0x1a439449299252)))) (q (q (q (w 0x189c0c0476d8eda 0xfbc1fb808c8c4f 0x36c06e80089297 0x91c1208726929b) (w 0x24ae49584dc8e4f 0x14ca4a7c2990bb9 0xa3417449518a8a 0x2556389864492a7)) (q (w 0x1c624abc8110a2d 0x184c26489599152 0xe9c1ce854c92b7 0x257e29785d692bb) (w 0xf4a441c8830655 0x258626c84d500a2 0x258e16c864702a5 0x259600f83a30075))) (q (q (w 0x184a35dc9550d75 0x1bce379871d8e3a 0x12ee25f84bb06e1 0x12fe1d880ff0999) (w 0x622403c8070d79 0x6bc0d1800903e2 0xaf4163833892ab 0x544402851a92cf)) (q (w 0x53a4b4c06b0842 0x115c1e8496b81fa 0xe1424d496d86e2 0x240e481824492df) (w 0x184a4b8c0510825 0x203430147198e32 0x25ce14c85d8901b 0x1aaa420c84105b1))))))) (q (q (q (q (q (q (w 0x1bce20586ab8de6 0x16b24bac809029d 0x8044a04977883e 0x69c2b3854892f3) (w 0x25f620e851a92f7 0x6d24bfc4df12ad 0x1c4c38c49818392 0x202640487f08e27)) (q (w 0xbb24c1c0a9127d 0x255a4c2c1a5061a 0x1a7c1b4498782d2 0x2626100885e8d3f) (w 0x262e14f80070405 0x184c19686350e41 0x263e1e58008931b 0x125233ec6930cf9))) (q (q (w 0x255a349c4930046 0x204428a499182de 0x264e1c384168a2b 0x104a41cc3431071) (w 0x19f416e49958876 0x1a4c1c68492932f 0x266e0b485169333 0xb9c17480210369)) (q (w 0x267e43f8518933b 0x268608481690996 0x149c4d1c5530a71 0x269e05682e8934b) (w 0x15ac4d4c1a70a91 0x17ac14785d89357 0x1a6634c8368935b 0x153a4d7c3890a9d)))) (q (q (q (w 0x1a02410c5471042 0x1c4e19586818e26 0xba24d8c2c70675 0x42419646098c12) (w 0x26ce1b98496865b 0x24724dac0290115 0x73c2b7491d8782 0x26e608484cc936f)) (q (w 0x124c24d80d90985 0x1a7634e83689377 0x17ca4dec3c109a9 0x26fe2eb85dd057a) (w 0x1ac20388a70a31 0x204640885189383 0x1af2359c6b306d1 0x46426e46bd8d9a))) (q (q (w 0x1a0634083289387 0xf424e2c4ab1331 0x271e2c1858100a6 0x125a345c68b06c5) (w 0x256426549c98186 0x13b440e49598c26 0x273605580089397 0x12524e7c3850925)) (q (w 0x1ac0a849d1939a 0x275617c836693a7 0x22ea00ec1cd0039 0x120c13e40a5814a) (w 0x21c628488709177 0x1fc2461c0d31185 0x3544c247f18a1a 0x25a62878968930b))))) (q (q (q (q (w 0x2314c6290001 0x1884000462b8c56 0x188e31180008c43 0x602000c6250001) (w 0x19440c046258c9e 0x194632981808c9f 0x602329c6550301 0x1a5c1b441818cae)) (q (w 0xda634d83688cab 0x18fa309c7210c25 0x1c3c368463f8d9a 0x18e638786388caf) (w 0x198232dc70f0cb5 0x1c4431046618e1e 0x193e388864e8c43 0x1bfa32ac7110ca9))) (q (q (w 0x1c1c31146978e0e 0x194638386508c47 0x234cc7070d31 0x1bb432940018dda) (w 0xda637683688ca7 0x18a234dc6c50d4d 0x1b1434e46298d8a 0x18ae343862a8d3b)) (q (w 0x25a2343c1cf10c5 0xd241b146a782ce 0x15642ad88148d8b 0x14056893e8ab3) (w 0x1b4610b835a8d9b 0xd0419d82170409 0x1bfe00380b10ddb 0x19c2383c6370d11)))) (q (q (q (w 0x3f4194470f8c52 0x11e44a347118692 0x176423d85dc8e43 0x12fe40384be902b) (w 0x101a431c70706cd 0x91c1b246ab8d56 0x25a6139881e928f 0xd8a4ebc38b0935)) (q (w 0xd0c38a49d98e0e 0x277610c85a293b7 0x27862c089df8b12 0x212a4f1c0c30931) (w 0x1b642ae484b84e6 0x2a400446d98c9e 0x279e07d84da93cb 0x12524f0c3c713c1))) (q (q (w 0x2cc36649e9889a 0x50c05180be8d9b 0xec44ad49eb828e 0x1ace359845492b7) (w 0x173228ac41f0a29 0x113426449ed8a4e 0x27c631686ea93df 0xd8a4f9c16f06c5)) (q (w 0x113424949f58556 0x1f6e3ed84c906e6 0x126424980ad08d5 0xe042b2854693ef) (w 0x27ee1c0854693f3 0x213a4fec52f13f1 0x14bc4df484f8716 0x2806297858093ff)))))) (q (q (q (q (q (w 0x1792501c2470e29 0xac62fe86030562 0x15322fec0d90931 0xf742024a058702) (w 0xdcc2a34a0787c2 0x1a6436084ea9413 0x16541e085808d83 0xfb61f6808a9417)) (q (w 0x12624ebc0dd13ad 0xf742bb4a0d86e6 0x18b436e4a0f87ca 0x284e1c084929423) (w 0x246250ac68f0a2d 0x29407a4a178226 0x153c1d085489433 0x28041f489c69437))) (q (q (w 0xe2c24c4a1d8a5e 0xcf415c82a0943f 0x19dc0a74a218682 0x289634483669447) (w 0x804513c1110679 0x35c06980089453 0x27be1d789ee9457 0x27da37fc0b30dfd)) (q (w 0x27a2516c36d0702 0x11342e54a2f8186 0xa641734a3184e6 0x13d427983709467) (w 0x16241fa89dc946b 0x198c0f549dd8b02 0x1a9444d46518ca2 0x28e61c18498946f)))) (q (q (q (w 0x6ca51dc2830b95 0x28f62a48547004a 0xbbc17682b70545 0x29061788366947f) (w 0x290e25a84ad06e1 0x16242cc804f0405 0x15a42a34a458b02 0x27ee2b489fa948f)) (q (w 0x12f626084bd06e1 0x130623f83ef0fb9 0xa823eec10f09b1 0x292619c833d015e) (w 0x292e38d86f90b8d 0xbba526c5510a8d 0x113424b4a4f852e 0x294e16385f094a3))) (q (q (w 0x176252ac03301ed 0x7dc19c46098c12 0x11a42ee4a578532 0x1aa435c87da94b3) (w 0xfd41f584d48fb7 0x29761f7837094b7 0xcea4f3c4df13cd 0xa4c2ed4a5f8532)) (q (w 0xa644ce4a618bd6 0x29961c2854694c7 0xdc2533c4771039 0x8641014a69877a) (w 0x984327866c94d7 0x29be1c3841494db 0x1a9644d86a5076d 0x171c2e682ad0bcd))))) (q (q (q (q (w 0x120c23d881c855b 0x29c651a84da8b8f 0x29ce1b6837b13ed 0x299a53ac3cb0825) (w 0xdf42074a6788fe 0x1b26364851694ef 0x29e612c825d0c59 0x156e2ad818f0a75)) (q (w 0x248253dc48d0c21 0x36c24a4a7d87d2 0x17a42eb4a7f88ce 0x1fd2541c4591503) (w 0xef42074a85877a 0x23c621888f0950f 0xa7a492c4371249 0xa741a04a898572))) (q (q (w 0x24de1f489369517 0x1c0a546c66f0509 0xe2420b4a8f8d3a 0x2a4e0f3857a9523) (w 0x11aa54ac4690fb9 0x2b44e74a9788ee 0x25ba54cc3850932 0x208254dc0b10152)) (q (w 0x291a54ec5470752 0xd241954a4786fa 0x2a861f88370953f 0x146c30185ab06cd) (w 0x18dc36587fb0d12 0xcea2d5c71f0e36 0x18dc46f4aa390be 0x2a96297882091bf)))) (q (q (q (w 0x2a9e2f981870b45 0x84554c0ad0011 0x90c0d785309557 0xe1c24c4aad83fa) (w 0x189433081ec955f 0x161c2db82409563 0x2ad60fd833c9567 0x1e0a55bc4b30931)) (q (w 0x7f41a04ab9860e 0x2af629785889577 0x2afe20b843307a9 0xe1c24c8477104d) (w 0x4143154ac19266 0x9343124ac38202 0x41c3144ac58492 0x13dc1b84ac78206))) (q (q (w 0xf8c2c94ac989f2 0xd1417f83629597 0x9241268180959b 0xcf415c8340959f) (w 0x120423b85d695a3 0x2b4e2dc82408903 0x91256ac52f0901 0x91256bc903036e)) (q (w 0x170c4a84ad9804a 0x246e23f891a92a3 0x81e12182070489 0x2b6e26d80b109a9) (w 0xf4256ec1a30a91 0x2b7e2c4858307d6 0xcea158ca8f0561 0x74c4b24a8f853a)))))))) (q (q (q (q (q (q (q (w 0x6da570c08b011e 0x14bc4ef4ae3839e 0x17ac2ec49df9402 0x2bc19c4ae58526) (w 0x8840304ae7867a 0x542110c13f0282 0x1d22574c0ff0a1a 0x2bae17c864b0972)) (q (w 0x2bb61b8847f09b1 0x1842577c18b046d 0x19ac5774af18bbe 0x2bce1d7840e95df) (w 0x2bd62498aab0931 0x8d257bc5090f75 0x23bc1b24af98cd6 0x136c23c8a5c91df))) (q (q (w 0x2bee1ce8a5d89ba 0x17742eb82bd053d 0x2346468841495fb 0x2442412c8250829) (w 0x118c2ee4aff88ca 0x175c15e85dc9603 0x82c4734b0388c6 0x2c0c14f85dc960b)) (q (w 0x7ec5104b0788c6 0x24ac1cf8aec9613 0xbb2576c49b092a 0x14c56b4b0b835a) (w 0x2c3620a8413070a 0x151c2a781cf0365 0x2bae575877a961f 0xe1c49984770931)))) (q (q (q (w 0x1ed421f87309623 0x1602589c25304a2 0x153a535c58914d6 0x2bec2094b15870a) (w 0xe041b84afb882e 0x2c661c28b0e962f 0x6140e582a305d1 0x239a58dca3f036a)) (q (w 0x189258ec195031a 0xfbc2254b1f8cc2 0x2c8e37b85ca9643 0xb5a592c66b0465) (w 0x94c4ea4b2784fe 0x206c412896e93ab 0x122c4134825870a 0xe8424c4b2988ee))) (q (q (w 0x15bc3084b2b8752 0x2cb611185a28adf 0x1262597c49d1419 0xd0c3334b318702) (w 0x2cd6011854e9667 0x176a59bc1930f61 0xdfc4834b39815a 0x24d60c58934920f)) (q (w 0x2cee2c183eb0b11 0x2cf603d80690e59 0x202a334c6690471 0x2cdc3bd4b3f80f6) (w 0x1e1c07e875a966f 0x1e4407e87649683 0x2d1607e875e9687 0x160a5a3c0c90fed))))) (q (q (q (q (w 0x107c2034b498b2e 0x160c596833c9697 0x18a43324b2d9676 0x1bea0f4c1e9169b) (w 0x205443246fb8d96 0x1b243004b4f8bb2 0x2d4605984dc8d93 0x15225a9c52f0a9d)) (q (w 0xafc19c4b558a5e 0x2d6605885da96af 0x2d6e0e881cb0479 0x81a018c03101e1) (w 0xcf25aec24503e6 0x2d5a5afc1ef1202 0x10ac3d04b57856e 0x13943b54b618842))) (q (q (w 0x1da4253873e96c7 0x1eb4253874696cb 0x2da6595857096cf 0x1d625b5c2b705dd) (w 0x101a5b6c78b09ca 0xec420246a98d52 0x2dc6233891096df 0xdc25b9c1ab05dd)) (q (w 0x2d8c3d74b7588b6 0x178c2ac87c496c7 0x2de6294877c96ef 0x162256fc1fd15bd) (w 0xdb42804b7b83fa 0x2d8c3dd4b7d86d6 0x2d665ac8a8e96ff 0x2e0624a869301bd)))) (q (q (q (w 0x90a5c1c1af0485 0x68411d4b858342 0x110c1b841a184ce 0x841214b878882) (w 0xf3408984da9713 0x160c02985809717 0x2e3e20f8518971b 0x2e460e881cb0485)) (q (w 0x3c25c9c5530b5d 0xec43554b95806a 0x14408d46ab8a16 0x2e5e1d884cc8237) (w 0xe325ccc11509b1 0x2e6e23589f7000a 0x1ff25cec1e30af1 0x15225cfc3a9073e))) (q (q (w 0x15cc51e4ba18ad6 0x2e960c181f31747 0xf425d3c2ed053d 0x15941b84ba986de) (w 0x14409145658b2a 0x2eb61e384129757 0xd625d7c43d0825 0x218a1abc357030e)) (q (w 0x1c721acc16f05f2 0x15ca40cc5291032 0x2cc1514bb1874e 0x2ed615e85d31767) (w 0x12525dbc3b10f99 0xe844cc4bb98162 0x14c42ee4bbb8926 0xb9c05582a2977b)))))) (q (q (q (q (q (w 0x35c07b4bbf85da 0x73c1214bc1805e 0x16fc1204bc383aa 0xcea5e2c971009e) (w 0x13645bf4bc78522 0x1340314bc989be 0x2f3605d80f89797 0x2f3e34f806f0c55)) (q (w 0x21e61a4816d10f1 0x294a48dc4b11235 0x14344dc4a538906 0x2dce06e8b729373) (w 0x21424e9c50f13a5 0x142438f48518a1a 0x2c360018b0c97a3 0x29ca5bbc5e116ed))) (q (q (w 0x141c5a54bd3896a 0x2e3e2838b8e9697 0x2c225acc29d16b1 0x141c28a4b09800e) (w 0x256e285895a8a2b 0x18ee311863b00f9 0x2f5602884d307a9 0x2f5e40a85f30bb1)) (q (w 0x14ea5ecc1ab147d 0x150c5714bdb8a52 0x108439e4ae3804a 0xd5c1654bdd8f4a) (w 0x2f861c6849897bf 0x9025f1c0b10bb9 0x286c2b94be5809e 0x154c3eb4be78a92)))) (q (q (q (w 0x17542994be98f8a 0x1604029820297d7 0x19740cc4bed8b06 0x2846508855e97df) (w 0x108e39884230f35 0x2fc62c18b3b0b45 0x4725f9c3b10af5 0xfac2d04bf58152)) (q (w 0x2fde06c82e88b43 0x14c25fcc299169d 0xa645198bd7034e 0x1dbe07d876e97f7) (w 0x6225fec4f91261 0x11ec2f84bff8516 0x194e32986849803 0x2b9c19e80510239))) (q (q (w 0x300e2a985fe8d0b 0x2d4608b8b510675 0x1a4a602c4630bad 0x31c3154c0788c6) (w 0x302e1e689c29813 0x30365ff83530679 0xd02607c26b0481 0xa2c19b4c0d981a)) (q (w 0x8c1764c1186a2 0x28cc01082e89827 0x2ffc1744c158532 0x1a7a60bc021034a) (w 0xe7c4904c1994f2 0x1532490c4950936 0x30762988c1b8716 0x17c260fc4d30d09))))) (q (q (q (q (w 0x30422f8c2990516 0x240419c4c118222 0x308e05483409843 0x160a612c28b06b5) (w 0x2fba613cbf1043e 0xebc26e4bef8c9e 0x30ae06d82e89853 0xb62616c1ad05cd)) (q (w 0x2d6c0c44c2f84fe 0xc3c0c44b5b96ae 0x26c44b94c318616 0x13c02989189363) (w 0x124c268840e9867 0x2b9e0f78ae6986b 0x30de3ce81930eed 0x1d7261cc28d05cd))) (q (q (w 0x5444288c3b81fa 0x1e6c1d887a6987b 0x30ee0848c3a987f 0x1dfa620c1b70485) (w 0x1d62621c77503c6 0x3243a54c4581fe 0x58c3984c478326 0x227411a415f82be)) (q (w 0x2c965928612913b 0x31263c181930f85 0x1f62576c46315d9 0x2eea1d4c3a10752) (w 0x150405580090792 0x1c8460387d90bb6 0xea41b88a7d0906 0x13644958aed1232)))) (q (q (q (w 0x1045824bbb88c6 0xd02625c2370466 0x464100858917d6 0x181c4b94beb9386) (w 0x94c1b24c4d97f2 0xbe40b08362989f 0x160c2db8c2698a3 0x314e60b82ec8b6f)) (q (w 0x315614d8b3905d1 0x168a59cc9cd1671 0x35c00443f987f2 0xc4c18580de98af) (w 0x1e6a62cc0070006 0x1ec4604c5b80f6 0x4f402f84fa98bb 0x64c3de4c5f8282))) (q (q (w 0x318611b88550efe 0x9ba631c1d104dd 0x74e047808b03a6 0x218a632c1610e95) (w 0xa642ed486385f6 0x31a6055849498cf 0x87c0474c6b8166 0x137c0a14c6d844a)) (q (w 0x424034815098df 0x31ce1298b2498e3 0x9024f9c30713e5 0x31de0fe8c758b6e) (w 0x162263cc04103d9 0x31e411b4c7b879a 0x8044b34c798466 0x20d45198bd71556))))))) (q (q (q (q (q (q (w 0x2fe44b98299129e 0x25f6251897c906b 0x31f60d880d505d9 0x26ba63fc5c3177d) (w 0x440ce4c81835e 0x2b72641c233046a 0x4345e34c858ace 0x66e00a819a978f)) (q (w 0x1524643cbc317cd 0x30860fd8c209913 0x321e43a81ad190d 0xcea645c10d0011) (w 0x196c6414c8d821a 0x64c29d4c838c4a 0xf842d64c8f8aa6 0x324e0ff82409923))) (q (q (w 0x2b6a64ac6e30af1 0xf345f54c97878e 0x32660d5824297d7 0x104a64dc3c91555) (w 0x41430e4c9d8792 0x2e860d18ba0993f 0x3286284816913b1 0x328e2ca83bd0b0d)) (q (w 0x32962ca83c10b0d 0x187211dc18b0475 0x77411f4ca7819a 0x30662128c18847f) (w 0x18922f3c4710bcd 0x9fc3404ca98cb6 0x1f8459084129957 0x14fc1ca85609643)))) (q (q (q (w 0x53416e4cad8a76 0x40464f4caf8472 0x329a658c625193f 0x179c2e64ca78196) (w 0x1c1429585e78b92 0x32ce312862d0cae 0x60429585e30b91 0x1bc314452b8da6)) (q (w 0xe642af46d380ea 0x83c10985b10b5e 0x32d642182348abf 0x2bea65bcb4f05d1) (w 0x161a65cc589009e 0x1adc2544cbb83e6 0x87c2c344a98caa 0x1740474655842a))) (q (q (w 0x32f60d682428d6f 0x26a265fc5290b99 0x62c17549a983b2 0x180c23a85e49983) (w 0x27c42c945e58bfe 0x330e1ef859293e3 0x15ea662c2530e29 0x331e29487190dc2)) (q (w 0xb9a656c6dd1959 0x214215cc2b9057e 0x67c5df4cc980f6 0x333617d87569997) (w 0x622144c70f0511 0x23e2387c35106a6 0x7ec51348f984a2 0xcec3688340944f))))) (q (q (q (q (w 0x188c320810a8da3 0x188e12187728217 0x1906123818b045e 0x184a144c09d0511) (w 0x96c1b34af995f2 0xd3e329834e999f 0x161a329c04b0289 0xbcc31245998b32)) (q (w 0x1c403b810a99a3 0x33565ee881099a7 0x1cda66bc1f70b31 0x2d865b0872d083e) (w 0x2b1a66cc56b0a99 0x120c2f84cdb80ea 0x7bc131824099bb 0x1d4c55c874099bf))) (q (q (w 0x2ae60fb8b488e83 0x90a670c07b02a5 0x29a42c04ce3833e 0x224e0c9889299cb) (w 0x11b41ed8075179d 0x132c2668ae908a2 0x255c45483970c9a 0x139438c88110c26)) (q (w 0xbc44664ae981fe 0x1f245748762919b 0x2f3e20f88128f93 0x339e128806d0ccd) (w 0x2b3a400c8010469 0x139c34f4acf8d3a 0x2bbc17644e789d2 0x13a640586130186)))) (q (q (q (w 0x2332577c1a7177d 0x13a631b84e90d12 0xc0418283470301 0xbc417648cd8d3a) (w 0xc8411a4bbf8316 0x8dc5df83668643 0x9b613686b6977f 0x204445483db0999)) (q (w 0x47235bc4e30e32 0x22674c003000a 0x33b608c8ceb822e 0x48a677c2bd0311) (w 0x4fa678c003000a 0x1a42744cf380be 0x33d605e813e89d3 0x29523b8c7710f95))) (q (q (w 0x18f40674a55861a 0xc241478bf6819f 0x33de12988628c7b 0x22a274c25109d1) (w 0x72c2a44cf980ae 0x5b40b8872499f7 0x33f60e8831682e3 0x1e8a666cccd0ed1)) (q (w 0x164a67fc77705f6 0x91c0474d018dce 0xdcc52689769a07 0x18ac35b869e92ef) (w 0x1bc03a814b029a 0xcb60f1832c8297 0x133a526c49d14a1 0x6221dac107076a)))))) (q (q (q (q (q (w 0x64c5ed4215842a 0x341607e815094a3 0x1f1a0d9c1b317cd 0x1e5a683c79103c6) (w 0x28645fb4d0990a2 0x1ec3c34a1981b2 0x34360ae896a9a17 0x20de0ee858b106d)) (q (w 0x220acc1590ebd 0x129c3d14d0f879a 0x129c3ca4d118e8a 0x1d5425387d69a27) (w 0x344e68987429a2b 0x146e68a8bdd0a35 0x58e0b381630e45 0x345e3a2816b0eb5))) (q (q (w 0x5ae3a7816b0ec9 0x4f40a18485017d 0x34661e38a6a827b 0x244241ac52f1069) (w 0x346e176849b004a 0x1eba68ec481137d 0x151424d4d099a12 0x1e5c08487ae9a3f)) (q (w 0x344c6868b649a43 0x348e54e84989a1b 0x1a439781090e55 0x135a692c153029e) (w 0xe146914d278226 0x1e5c0f187cc9a47 0x34ae1e584169a53 0x222a696cbb10829)))) (q (q (q (w 0x2ec44e78a2d1936 0xe145328a9d1042 0x9458d482197ce 0x2bba64dc6cd147e) (w 0x23242c34aef830a 0x1b1c21086a89a5f 0x34c61c284988d53 0x1e22699c2010b11)) (q (w 0x3fc3c44b6d96da 0x3444a94d358eb2 0x3cc23e80a492a7 0x29606c8bf7092a) (w 0x34de4b587f10eb9 0x34e60d381d50a91 0x22437c86f0469 0x2f744094d3b8402))) (q (q (w 0x16741f88c6c9a7b 0x145468b4c6d8b3e 0x146a0b5c95702d6 0xfa45ea4d178d8e) (w 0x89611283f897ab 0x22521fcc351178d 0x142c5b74bc784c6 0xed628683b496df)) (q (w 0x31723f9c0ab0fe5 0xa2c4d84c5d8a1e 0x141e283897c9363 0x288a4bec0051671) (w 0x5fc2af45098a12 0x157e2878b3e82ff 0x2fea511cc1f0679 0x60c6204b39830a))))) (q (q (q (q (w 0x1bce28586f2967f 0x2e5a282c50515d1 0x1434638450b8a16 0x14160ae850495d3) (w 0x6225cbc421080d 0x2ecc68d42198432 0xa6c08d4bb385d2 0x46e2ee84d909aa)) (q (w 0x2fc25fdcbe91019 0xa5c0044c1f8446 0x31c60d68be69883 0x1cc2546c0011519) (w 0x1f4a0acc17102b2 0xdcc4f1417197f6 0x1a8e351837693c7 0x1d7a5fdc5290f99))) (q (q (w 0x6146654b6596ca 0x348c0e788209997 0xdc2410ca65162a 0x12744f44a139426) (w 0xba45188d1a93d3 0x1bdc59e880b0186 0x34143b54a318e32 0x1c844df4d058f2e)) (q (w 0x14e208dc4630236 0x25ac29480c3141a 0x12745b287510e9a 0x173449a853e92d7) (w 0x125424c844d06e6 0x283614b8c2a926b 0x29d25b2c1ef0311 0x24d2691c3cb1a5e)))) (q (q (q (w 0xa6c6154d2f8a52 0x227e06d889e9a7f 0x6d26a0cb7f12ad 0x94c11941b5839a) (w 0x35062888d409a87 0x25e429889b117ad 0x1c344724d458532 0x36c49f470d8532)) (q (w 0x23226a4c2971a8f 0x9042c38413043e 0x176a10fc1ff0796 0x3646974d4b8906) (w 0xbbc0598a3e9a5f 0x353e288861a9a9b 0x1cfc3a385050ea1 0x1ea428287c09aa3))) (q (q (w 0x77459945058ec2 0xcea3e0c3410676 0x20243d44b339882 0x5cc07747a98f1a) (w 0x127424a4d53816e 0x26040da808c9aab 0x30c06c8d0c9303 0x344c3f88b669a1b)) (q (w 0x31ea6abc0c301b2 0x30c4ba4d5983fe 0x293e06d8a4e9ab7 0x7f46aec2970681) (w 0x20341a385589abf 0x1a2418389f3159a 0x23341b34d618c6e 0x1a2404084290e2a))))))))) (q (q (q (q (q (q (q (q (w 0xd404540818c6e 0x29ca466c1730853 0x230c3ff837114fe 0x358e15d814494e7) (w 0x132a52cc29b14b1 0x1c7c35e895713d2 0xb04076831893d3 0x29fc17780b5033e)) (q (w 0x36c14d84671a7e 0x25d406189e881db 0x1a04061896893d3 0x5124b4c9751942) (w 0x11dc5f04d65890e 0x30925f0c46b06da 0x8041a0833d1692 0x35446978766984b))) (q (q (w 0x27a424e84a701fe 0x1b5437c8b6312ae 0x1dcc38d85050f92 0x1d9c69787628a0b) (w 0x129c07f873f0ec2 0x2d8c4ab89e9093a 0x309438d86d50df2 0x104a3e4cd4f0a66)) (q (w 0x276c19e4c2580a6 0xebc40c857b0456 0x1b8420a841306e6 0x276e61285290e32) (w 0x15ec34c81df1a01 0x1e941d885070aee 0x1b2c2d2852913b6 0x1f1438c86e10e3e)))) (q (q (q (w 0x138c20c87cd0faa 0x1dcc4ab881309c2 0x344421f89da9a03 0x30c06c855f0e46) (w 0x1be436a8529126a 0x1f34274849d0e36 0x11e40a24935894e 0x2ffc235847d06a6)) (q (w 0x5cc49f849514aa 0x1d444edc05701b2 0x1cca39cc0070e72 0x1ce449a87ed13b6) (w 0x340424e84a709d2 0x1c6a785110ee6 0x9940c449358f92 0x304445f890313b7))) (q (q (w 0x1f2449a8d4f03f6 0x2340198754926b 0x18dc3448d3d13e6 0x3454019808c93e7) (w 0x1ce417885f91462 0x127425384e91942 0x134514834313e6 0x6242da85890796)) (q (w 0x1f2460885831692 0x8042db82410ee6 0x35146a789350a66 0x352400444e98f5e) (w 0x1ce66af80088bf3 0x2ddc1b3820f06c5 0x205c34484e30faa 0x1f2631b8957101a))))) (q (q (q (q (w 0x1c1c1b183431665 0x13a40048a0d05e2 0x84c263871289d3 0x14a45ce857b13e2) (w 0x1f343e28301060a 0x1e5c69487d50f92 0x255c27187190dc2 0x1e5c06188088e0f)) (q (w 0x24424f9cb1b126b 0x1c4f94a3197c2 0x1d8252ac4e913e7 0x5143b187671032) (w 0xbc417482a30576 0x91c38a83670686 0x1054120804d06e6 0x28fc612818b0826))) (q (q (w 0x139420c89351462 0x1c4ab881309be 0x1562151c6370d12 0x1064153881109c6) (w 0x9040f88c250312 0x32841b38247041e 0x1c6c36a853d0bf6 0x7c624f86370d12)) (q (w 0x1f415dc305199d 0xd1c1a286390c5a 0x25a4007889b0d3e 0x1ea408488510d6e) (w 0x62c0cf81f10f1a 0x28c451f837307fa 0x127c2518d570932 0x18cc34482a3093a)))) (q (q (q (w 0xf4003871f0c6e 0x1f652a84e90452 0x342427084e30101 0x204c31987970e7a) (w 0x1612040c71f12ae 0x7fc1e5841315a6 0x36468a808083e3 0x7fc60781f11462)) (q (w 0x353c2998a5500fa 0x1f3203ec00709d2 0x24fc13982a3865a 0x13846b0875501b2) (w 0x18d44ab879709c6 0x161627487730c26 0x1e5c30986350545 0x18cc6ab893f04e6))) (q (q (w 0x17ee27487730e3e 0x16162fd85850f89 0x342440480990295 0x18d438f86330546) (w 0x5cc3aa414b8c26 0x9ac02b8d61011e 0x13842718b7f0832 0x1f144ab88130102)) (q (w 0xc142f242a38a22 0xd1438085590c5a 0x25a41b4869f068e 0x1c6c08487fb0d6e) (w 0xa8c24f84a30f8a 0x353c2c285c30f2e 0x1e92151c07d09d2 0x18cc1b4ca751992)))))) (q (q (q (q (q (w 0x161640984190e3e 0x126422c886906d1 0x161424e8d571aaa 0x1dcc6a7871f0c66) (w 0x13a403e82a30f2e 0x104c2dc858686d3 0x16e60ff83cb1926 0x31d22f2c26919c5)) (q (w 0x18f468a45fb83fe 0x7fc6078d3d0c73 0x179443681890b72 0x353c03e82a306d2) (w 0x126464d8d5480fb 0x1b342ee42a39aae 0x2021b4c0090536 0x2dfc17681b51aa6))) (q (q (w 0x1e5c6b087550a22 0x1f144ab84e109c6 0x2406d87c905e2 0x1c7c31982a2836b) (w 0x13a403e81b5093a 0x2414d8d46836b 0x166a0dac07d036a 0x29cc0c48b6904d6)) (q (w 0x254c5d98ccb0102 0x35843e4875505e2 0x255c27084e30f8a 0x353c00480db0f2e) (w 0xa8e274807d036a 0x62413285970b81 0x21a440c83090f1e 0xdcc3c687931a26)))) (q (q (q (w 0xc7c35b85588b73 0x9e41b38363041e 0x127c29e85f70b96 0x1be436a86370d12) (w 0x12641b987c50e36 0x1f5417880db093a 0x62c0cf86870b72 0x116c0598d4d1856)) (q (w 0x12746aa8499089a 0x13a400480db0546 0x9e66a781b500fa 0x6d413c80ed0011) (w 0x67c11e407d80fa 0x1f43d740ed84d2 0x6d655a8b3280fb 0x9e65f587390bf1))) (q (q (w 0x1f32151ca030481 0x9cc3e287d5197e 0x136c22680530682 0x1c6c26f86f909b2) (w 0x116e03e85f912ae 0x119400481fb0545 0xd0c4ab84df09b2 0x9e403e845b036a)) (q (w 0x34bc68a427980fa 0x1be43e287d50f9a 0x1274151c71b0daa 0x2fac2fc427984f2) (w 0x31ea22dc07d04f2 0x9e422d873903fa 0x1f3213cc07d0a66 0x1f143ea8d29198e))))) (q (q (q (q (w 0x13a6232800888b7 0x137c26d83af08b5 0x1f413c877312ae 0x136c2328d0e88b7) (w 0x116c2acc97f09b2 0x17dc3f1445b80fa 0x14a406c8a4b0932 0x1f143ea87cd0eaa)) (q (w 0x1b5424e84dd089a 0x24243e645b98e36 0xebc3e287d51a52 0x129c38c86e10b72) (w 0x227c68784dc8b73 0x23345ee4687893a 0xdc440884190eaa 0x12c26f850315f6))) (q (q (w 0x1444535858909b6 0x241e68a0b094e 0x227c2dc868708ae 0x1dcc299845b093a) (w 0x116e6a7807d04f2 0x7841b1830513e1 0x15ec2bb85e3063a 0x11341d78a4b0b9a)) (q (w 0x137c1f084d909b6 0x14a434486f90dc2 0x1c6c38c89571026 0x1f543cb87cd0c6e) (w 0x7862ac85a50f8a 0x7821f0c0b3134d 0x7866a7807d04f2 0x227c0048d590545)))) (q (q (q (w 0x14cc22d81e1093a 0x1b3458d41e180fa 0x14a42fb8a4a84f3 0x1fb43a8874d12d6) (w 0x1c7c31985111a26 0xa8e253871b0daa 0x3d61cf83a301e9 0x136222dcd450011)) (q (w 0x129e03e81e108c6 0xcec23488bb18cd 0x26fa2acc29908b6 0x1a1c686853109e6) (w 0x12743198463092a 0x7842ac89570e3e 0x1f625384df00fa 0x35020f0c8f1081d))) (q (q (w 0x1eba207c009021a 0x1f42fc81110a0a 0x14166ab8d54894f 0x9e22acc7070f5d) (w 0x18cc2ac85051aae 0x169425387730e3e 0x4446a044a79a9e 0x103e03e840f00fa)) (q (w 0x127424a80d91a29 0x279424a440f881e 0x2d8c4f487ae8ab3 0x103c05880090222) (w 0x53a207c07d01f6 0x36428d86cf0c9a 0x3ec5e28a310186 0x13c2538c0f000e))))))) (q (q (q (q (q (q (w 0x345a253cd4f00fa 0x28c46ab80d90c86 0x1f241788c2a8a37 0x2405787af0b73) (w 0x35522fbc4a700fa 0x1a1e00489e50162 0x129e03e84a70bee 0x1c4a2fbc1190011)) (q (w 0x1b363cb88b71a52 0x204c69e841912e1 0x44c3668773181e 0x902380c0fb009e) (w 0x1c54389824703ba 0x1b343b98797116e 0x3ec3808009021e 0x2904052470199da))) (q (q (w 0x303c120817b048e 0x113415186cd0ee6 0x18dc6ad86891aaa 0x13c288849d01f6) (w 0x127444f80090226 0x353c2538ced0e02 0x33ac20740a580fa 0x294299807d11ea)) (q (w 0x5ec4f987ae82f7 0x103e04087ae8547 0x13c0bd82a3181e 0x146a253c07d1a9e) (w 0x129c1518c0f03e2 0x14cc03e8007009e 0x7c60bd8d4f014a 0x7c400480af0b71)))) (q (q (q (w 0x22151c7af00fa 0x1a1c15144a78162 0x34120f8c07d03e2 0x60433682610da6) (w 0x82415483050c9e 0x1c54340836300fe 0x207445b8bdd0e26 0x1e5c344863309be)) (q (w 0x18dc38f89571026 0x2404980b1021e 0x98629988f501f6 0x98424e889f0011) (w 0x2940bd81f111ea 0x14cc03e8d4f0b4a 0x5ee0578982814b 0x24027896717ad))) (q (q (w 0xa644a789730162 0x7c629880a500fa 0x22c0a380eb05d5 0xd0c13981731302) (w 0x263404087551ab6 0x137c2708d610656 0x1243cb87c51a52 0x255c36686350832)) (q (w 0x184c40986b70012 0x7c43d7877301f6 0x52c3cb408180fa 0x127c0f887730f5e) (w 0xda2040c0810946 0x14c40528081000e 0x103c31c81888103 0x13c2f28c0f10d6))))) (q (q (q (q (w 0x294040807d0012 0x2f8a040c1f11a9e 0x1f404080eb815e 0x46a040c531014a) (w 0x3ac2fb80090226 0x29403e85310102 0x6145ab8a628103 0x44432c86f106b6)) (q (w 0xa640048051009e 0x355440f88168237 0x2c42ed85df0152 0x352408d414b815e) (w 0x355c2ea893e8237 0x23d4309864d0a0a 0x243d787970b0a 0x294040811b0ee6))) (q (q (w 0x46e03e817b00fa 0x5ee028804f1565 0xb0c0cf886d0311 0x2c417482ef0bb6) (w 0x5ec00480af0152 0x2046a7807d0236 0x16d45d6411b814a 0x140c1b6847f1332)) (q (w 0x161c2ca846309aa 0x24028804f0226 0x2046a7807d0a22 0x1f40a5811b014a) (w 0x2fca03ec169014a 0x1c8427d40818a52 0x46e21f8414814b 0x1f5a0a5c2f11981)))) (q (q (q (w 0x10fc64e41f180fa 0xa8e1e38afa84c3 0x2bda1b4c1b1135d 0x6ac103440f9262) (w 0x143e28787a48a0b 0x24ca286c50d0f5d 0x146e0028b1108d6 0x1dca2c2c1fb0681)) (q (w 0x2dd448745b9848a 0x103426a45e5922a 0x17de1e184d4881b 0x2bfa31cc47d01e1) (w 0x25c426d466d81b6 0x94c11b46878792 0x1bc654c80088d9b 0x2582380c46511fd))) (q (q (w 0x115c09045f78bee 0x81c02784d68e0f 0x1d464d48aee8e73 0x223b0c3bb1261) (w 0x17923b3c68715b6 0x2bdc0048465125a 0x15662ac84d88bcb 0x29bc3b383bb0bc9)) (q (w 0x10322f2c50f0d0e 0x1794217840f0e0e 0x10362868af70a1e 0x30d4207c37b06e1) (w 0x10be27684ef0a3a 0x143e206850f15ee 0x143c57b851f0819 0x24dc4ee440d8a1a)))))) (q (q (q (q (q (w 0x2182286c721137e 0x143e3c087bf0326 0x1f622f2c21d00c5 0x7ec56b4687962e) (w 0xf561ea84168ecf 0x3c407b82c10181 0x1ea61f885808f27 0x1eba3e4c40d0c6d)) (q (w 0x1f8e3e687a50a16 0x1c921e7c3e9079d 0x132a392c16502b6 0x1cf23f6c40d0212) (w 0x11344ad47fb80d6 0x58c0af8748903f 0x58e03d889282bf 0x1eca434c1690f35))) (q (q (w 0x5843a4486b82d2 0x22ee206880690db 0x56c3ae48cd8a16 0x243e0b0873e9213) (w 0x1402496c40d12ad 0x287429783f50e42 0xdac1b684fa926b 0x1b43548518927f)) (q (w 0x2662036c40d0842 0x142a354c7a5103e 0x64c33449538d76 0x5a43d34669881a) (w 0x14bc1fa80a492cf 0x19dc4e940a5943a 0x26e233bc40d0842 0x201c3f1496987fe)))) (q (q (q (w 0x22a44b48d08900f 0x184c38c88110c9a 0x5a420687af0636 0x1e9430c87bb09be) (w 0xa9e15385f292d3 0x10344ff89ef13bd 0x25fe1b989a492d7 0x63e17e818f05b5)) (q (w 0x204217ec31117ed 0x30ec4034981881a 0x201e20684df126a 0x256c454896b0f99) (w 0x185c4b5c40d0e32 0x13dc27c8a13089a 0x1ebc3d284df100e 0x267c4dc480792d2))) (q (q (w 0x1f6a4c1c40d02d2 0xec44c147db881a 0x1eec052841f0f9a 0x1ebc3d284df100e) (w 0x124a403c9690fa6 0x11341d789dd12fe 0x4243f689b90fc6 0x1c6438d88a90daa)) (q (w 0x1f4c3d784df0fae 0x25a430b840d0f8a 0x11344d0497f900e 0x24fc3dd8999083e) (w 0x1e943d784df12fe 0x103440389690fa6 0x243a28ec51d100f 0x14543a7490f82b6))))) (q (q (q (q (w 0x107c3d549699322 0x10344b4497f8f32 0x14c440f89be92d3 0x137c4c3481f8f9a) (w 0x147440387bb093a 0x594396451d881a 0x25161c18944900f 0x1f6e5c787db0d8d)) (q (w 0x26460b4815b0ebd 0x3c24cfc26b0485 0x18924d0c0b701a6 0x37451c49a58602) (w 0x12640108b0e934f 0x26a629783811436 0x1c524d7c74106cd 0x10344ec4715881a))) (q (q (w 0x103425f87cc93b3 0x12fe26f87a50ed6 0x1e5a4f2c15b0ed5 0x11e44e249e98a3a) (w 0x2394493870c938b 0x27be29084fc924f 0x74c59e890d15f1 0x18642c38cd703ba)) (q (w 0x27bc3b983f707de 0xfd41f489e91142 0x13f449a89c50a02 0x1ebc20684bf16fa) (w 0x13f635487cc897f 0x1ca2280c07b0cd1 0x2d92354c7330326 0x10844e049358526)))) (q (q (q (w 0x27166348b809383 0x2a8a4f7cb89143d 0x11e46a549f3944e 0xa4c45781889407) (w 0xcf419d838b03de 0x3242af48af93e6 0x1b439e81730eaa 0xec43c288af0ee6)) (q (w 0x1e5c3e687bb14be 0x4a430c87a50f5e 0x147426f8157026a 0x10344e0406d897e) (w 0xcf449a833a915f 0x137c66a87ba926b 0x90a4e0c40d0c32 0xd4c1a881890346))) (q (q (w 0x9ac5c1888713e6 0x12fc4f489c11437 0x270450d88569383 0x270625f861913d2) (w 0x19dc0a889530e69 0x217c3764677881a 0x26ce22689b292a7 0x26c251841b0d65)) (q (w 0x255c408855f08da 0x1f343dd87d712b6 0x18642e184df0f4a 0x11b620689c10ee6) (w 0x255e0d880dd11c9 0x20ec52f804f1915 0x1ebc30a846c9437 0x28760b4878a88db)))))))) (q (q (q (q (q (q (q (w 0x176c144847f054d 0xdcc13981910926 0x41c205884105b6 0x1134285807b0292) (w 0x256c454862f10f6 0xec438c871b0e3a 0x1e6c3d9877b0c96 0x1dcc30c85c309be)) (q (w 0x11b428e8169081a 0x75c46a41499382 0x62459c81d110ae 0xd441a986ed0682) (w 0xa644ab8a1b0266 0x11b40368a1d0292 0x147425f89c10c32 0x11b430c861512ce))) (q (q (w 0x137c40f87a480db 0x1b40a4c5310e42 0x1ec40b1877a80db 0x12343044163881a) (w 0x1ebc30a806c8323 0x13e45fe8a1280db 0x25ac3d242a789ee 0x113427c84f709be)) (q (w 0x322c4f942a7854e 0xa9c30d446d944e 0x90a153c4bf00da 0x1f6c457873704ce) (w 0x6243dd8169176e 0x124c236854506a6 0x185c26f8a610d26 0x15ac16581888c13)))) (q (q (q (w 0x217409681ef0c1a 0x11b419d83390716 0x22096c5cf0baa 0x7ec4aa856b183a) (w 0xd441a983410312 0x119c2ea812d0266 0x4b430487a4825b 0xe2c42e46098f2e)) (q (w 0xcbc09980548fb7 0xa743ed846d0012 0x181430583f70bb6 0x1e5c09686091486) (w 0x18260d18cd8825b 0x207e1c581af0a9d 0x11b41a98ba10311 0x1e5c0968ae5103e))) (q (q (w 0xa9c03683cf0a3a 0x44442f412d897e 0x2e02457c339067a 0x19642e88611062a) (w 0x29840c487f3040a 0x323400448d5892a 0x22bc46a81f510be 0x124c2a086931436)) (q (w 0x147425f812d0f2e 0x28544ea48af854e 0x1e843bb874502de 0x1d320b7c40d0f36) (w 0x2fcc3bf87c713aa 0x1b3c36386910dbe 0x7740ab87bb0a2e 0x24088833d027a))))) (q (q (q (q (w 0x1d16206849d0a4e 0x5bc3a2810d151d 0x185c26f8a1b0ee6 0xfdc25c849d14c2) (w 0x19dc3dd47459486 0x4a40458857167a 0x338233bc4df01f6 0x1eec28b86cf0c9a)) (q (w 0x5bc33b813d02ae 0x126c061801b0ee6 0x1d14002838b12ae 0x12e452184c107ee) (w 0x1e5c53088af093a 0x12fc1538617025a 0x103426f851d00da 0x1d16443833a8cef))) (q (q (w 0x215c59e864d02a1 0x4a4265808b0d7e 0xcec20684df01f6 0x4a63b98a1f0036) (w 0x1ae4363899b0f75 0xcec20680fb0996 0xfdc3a28129093a 0x11e42ea84fb07de)) (q (w 0x4b43cb8677089a 0x147425f82a70c2e 0x1c376412989be 0x199a33bcb81138a) (w 0x7740e9890d167a 0x175427d834107de 0x14743cb867708f2 0x199e3dd81690ee6)))) (q (q (q (w 0x243442b8b3d0f81 0x184407c85d10066 0x15ac3b98667062a 0xb9a2e8c51d0f2e) (w 0x199e14c8c31034e 0x174628e87970ba2 0xd040ee8bf30f99 0x103428b86c70dbe)) (q (w 0x217c19780548cef 0x1eec29381690cee 0x174424e84b902de 0x4ec0998343079e) (w 0x199c3b981350272 0x4a41a983510312 0x1b425f86170f2e 0x4b415384df0a3a))) (q (q (w 0xe2c0d4854c8ba3 0xd4c0c4856b0ba2 0x14743cb812906a2 0x286a094c4bf054e) (w 0x33ec30841a992ae 0x17462b58b810ba6 0x30c486885718b9 0x7240e684951296)) (q (w 0x18442a485d30316 0x6242b585d1062a 0xcec19e885f03ea 0x2b9430b8887151e) (w 0x17463b987970f4a 0xc1c58af50a9d 0x6a63cb81a90ba2 0x77467381d30e79)))))) (q (q (q (q (q (w 0x254c02a81d310ae 0x17461a983430ee6 0x62457a856b0a95 0x4d42e880030716) (w 0x1e940d4813306a6 0x1e5c57283f707de 0x221c4a941a98c2e 0x94c03d8b468a97)) (q (w 0x1dec3da8aeb0e92 0x32467045d1881a 0x174e20687810e9e 0x4f40ab89690ba1) (w 0x2b942a58887000e 0x286c24e877302de 0x5842e8454b8972 0x5bc4b485d18e92))) (q (q (w 0x137c2a589570ee6 0x12e424e83f70c2e 0x193462785d28a97 0x5a428b86cf0d22) (w 0x12e424e87730ba2 0x253a2e9c40d0f4a 0xd0c2e982990322 0x13ec3cb81a90a96)) (q (w 0x185c09681290e42 0x12fc28e84df054e 0x4a63d7806d079e 0x22096c7af0292) (w 0x185c096414983f6 0x1f4c28a87ba825b 0x1e9449f84fd093a 0x137c0368129025a)))) (q (q (q (w 0x4cc0a4834080db 0x4a614c8b731436 0x902036c06d0f5d 0x175456f412d848e) (w 0x11b451383390d26 0xdc07c419183fa 0x2d6c09485d5138a 0x2cb454583410312)) (q (w 0x4cc1a8813906a6 0x24c41b885210322 0x12fc27b84f90c32 0x228201bc06d03fa) (w 0x2662094c3f507d2 0x13ec09cc47908fe 0xdc49f80a50252 0x26a201bc9e900da))) (q (q (w 0x646297850d17fa 0x1f44624807b0d99 0x4cc19c41a98f46 0x9cc11c81dd0682) (w 0x1e04287819300f6 0xd44d041338f7e 0x5944a287330012 0x27742938c8f18ca)) (q (w 0xd841a18a2907a2 0x1b425f82fb19ee 0x1c6c36a86370d12 0x4cc3c2840d04a6) (w 0x2ff427c89e90f4a 0x1c6c31787731592 0x18640c8871d111a 0x103425f806d006e))))) (q (q (q (q (w 0x1c7444687730352 0x1b401b86190322 0x4ce290840d097e 0x29fc4d3888708b5) (w 0x4cc41a8bfd1592 0x4ce4f4806d097e 0xd8c123808f10ad 0x2f043a0419186c2)) (q (w 0x4d40c4819105e2 0x3ec19d834306a2 0x119c2ea84cb0012 0x22a426f8999089a) (w 0x103431b86890e32 0x30dc0b481628323 0x17041238b2510c6 0x103417d880d0aa2))) (q (q (w 0x6a44c387b88353 0x137c0c8849d0f0a 0x16040ee8201081a 0xfdc1f48cd70b0e) (w 0x4e427d83ef07ea 0x1dcc49f89e9097e 0x1b409980a5006e 0x6220c8c1330c36)) (q (w 0x239426181a50c7a 0x8042fc894d124e 0xfd41f48cd70b0e 0x29449f813909f6) (w 0xdc099819100da 0x1dbc265403793d2 0x1c6433588a9046a 0xda099c40d0c26)))) (q (q (q (w 0x28745c741918c2e 0x18dc36386150f22 0x147426f87870f16 0x6a62068191006e) (w 0x10343d08c3718e5 0x1efc0c98780854f 0xf3e03d889c86c3 0x116e3df85010f01)) (q (w 0x204459e815703a5 0x107c20687730266 0xa9c22d825302c6 0x1dcc4cc844d0baa) (w 0xf3c5c7413383ba 0x116c2e8825302d2 0x4cc24e84b902de 0x161c0ee877309be))) (q (q (w 0x4a430a8cd70b02 0xfd41f780370352 0x4e427d83e907ee 0x64449f806d014a) (w 0x30545068d3a8253 0x161c0d48cd71862 0x4e427d83f507d2 0x644052893f006e)) (q (w 0x253201bc12900da 0xdc3d7406d83fe 0x296206871a806f 0xd9a094c40d10c5) (w 0x33dc3da412d825a 0x1ee2099c40d0f72 0x10344ac416382d2 0x297c027883a82df))))))) (q (q (q (q (q (q (w 0x266409c8b9a8323 0x2ff451641a9806e 0x91c11d42a79592 0x1a4433e836705b6) (w 0xf3e20686c88477 0xbbc5b980db0011 0x53e206814e87eb 0x145a0a9c40d02a5)) (q (w 0x10340a843f7881a 0x556206815482a3 0x132a22dc40d0999 0x1034264447f881a) (w 0x130e2068518897f 0x216a264c40d099d 0x103420344cb881a 0x10262068408880f))) (q (q (w 0x102a202c40d0809 0x1034405440b881a 0x133e20688c0899b 0x258a27ec40d0fed) (w 0x10344204501881a 0x143e20688168a1b 0x1c6228ac40d0c25 0x103438f4517881a)) (q (w 0x1476206871c8a33 0x25d2290c40d1319 0x1034503454b881a 0x174e20688128ba3) (w 0x292a2fcc40d1031 0x10341ac4613881a 0x18de206887886b3 0x1a0231ec40d1879)))) (q (q (q (w 0x10345924667881a 0x1a0620688928cef 0x1c4a35bc40d0d6d 0x103467b46bf881a) (w 0x1b362068cc48d93 0x21ba36fc40d1955 0x10340b846ed881a 0x1c4e20688de82e3)) (q (w 0x34da38cc40d172d 0x1034692471b881a 0x1c7e206880c8e3b 0x1f20b5c40d02d5) (w 0x10345e7407d881a 0x16ae20685aa8e8b 0x20223b7c40d1051 0x103467047c1881a))) (q (q (w 0x7c620681f08fef 0x6a2206c193099d 0x9043b948099272 0x20360128c129017) (w 0x20460a787f11889 0x1622409c06b02a5 0x222a40bc1fd0d0a 0x278c20448198776)) (q (w 0x20d602b813e9053 0x1a7a153c4f1054d 0x1022250c4a1094a 0x32f43b9484186e6) (w 0xd94627824710b7 0xa361468c2a90c7 0x1022437c0dd155d 0x138c261487980f6))))) (q (q (q (q (w 0xaf460048938836 0x54215ec2e9092a 0x314315489d81fa 0x22be08a8c0c9143) (w 0x1a52460ccb502a5 0x8ca04fc46f013e 0x6fc5824233837e 0x8d404b8045002a)) (q (w 0x19ac0a98151046e 0x25ba11ac2af0c9a 0x229c261469588ca 0x23560e38a10914f) (w 0xd9246fc2331905 0x8d63488367046a 0x3140708095029d 0x1a443358bbe812b))) (q (q (w 0xaf615e8610924f 0xaf41d089b705d9 0x252e25c83110932 0x5544a9c64d0a29) (w 0x25663e486ee92ab 0x168c1128223028d 0x256e0c285728447 0x14824b1c2470e29)) (q (w 0xd0c38a496983c6 0xe941cf894892d7 0x1f9612a87e4874b 0x31024a4c2971845) (w 0x25d617682e90356 0x2cb24c3c1ad0a9d 0x1f2a4c6c5830b2e 0x9a43b949998a52)))) (q (q (q (w 0x26a635d84c89337 0x2706357864d02a1 0x271618a83130311 0x1e424eac3390f21) (w 0x309402a49e384fe 0x27ce372859293d3 0x274a503c1290e75 0x101a324c4070c92)) (q (w 0x2e443b949c19382 0x28563e48a249427 0x1dd2512c06902a1 0x289e630878d0d02) (w 0x2852514c0fb0a95 0x1b143af4a2d85e2 0x22f42a54a398f16 0x20443c448bd9302))) (q (q (w 0x20464a9871b8e36 0x130a520c34313b1 0x25642d94a4b89be 0x29560fe812c92b3) (w 0x16c2531c2530f41 0x18c442c4a7384be 0x143242cc51d142a 0x19f428a4a8b84fe)) (q (w 0x2a8e1298a149533 0x1472557cb230a2d 0x29543b94ab390f6 0x13e627c8cf294ab) (w 0xbe01780d510ed 0x53a43bc0c30a95 0x127449647e78fce 0x129e2538a60956b)))))) (q (q (q (q (q (w 0x2b4e0c2818704dd 0x1472575c6e30a39 0x2bde29d8aef8dae 0x130a57cc0b30541) (w 0xaac3134aff8856 0x2c1620f870a8c4f 0x1322588c3730bf1 0x17161d88bf30b8a)) (q (w 0x1b6258dc1af0489 0x10642e946d9838a 0x2c964a981509647 0x289a599c3b10991) (w 0x1ac3244a278cd6 0x83c15988e68c93 0x25407081c3001a 0x360a980e306ce))) (q (q (w 0xd8c12b825b1349 0xe7c53e409586ca 0x1b12070c413082a 0x353c3da40e382b6) (w 0xace0ad87648387 0xd8a1cfc2471429 0x1f9c1b1400d801a 0x2aac298894e8d8b)) (q (w 0x7ec0fe8a33035a 0x14941bd8ac88fcf 0x62405d84f90976 0x22a4d2c43d082a) (w 0x2df401a83c900c6 0x230c0044b4787d2 0x2dd620a8b65803e 0x2c325bbc34117bd)))) (q (q (q (w 0x2dde0798b7705c6 0x9145bb83091619 0x2f2c0458b7500a6 0xdc424184850312) (w 0x2ebc1f480e1168e 0x1f52070c9a5087a 0x12cc2924295852a 0x38621e80e1134b)) (q (w 0x3ca575caeb0af5 0x2a140fe84bb16ae 0x2c345ea89a4961b 0x47c5fa81890146) (w 0x10f44b88baf023a 0x2c3625d85248147 0x1e52269c4d30776 0x10a45644b4785f6))) (q (q (w 0x12cc292813116eb 0x10f407084d30146 0x28e1338263175e 0x18a070ca270a29) (w 0x22c1bf821d1592 0x18e21e8029082a 0x4c63ae89b90eb1 0xdfe3c48909108d)) (q (w 0x14941f488c306e1 0x3e410e8c6289a7 0x2df401a80b70116 0x18c00480a309a6) (w 0x12cc29283e90c32 0x3fc22d4063887a 0x22a41bf813109a7 0xbc428a85170d22))))) (q (q (q (q (w 0x4c4269890886ff 0x145c32688a90e36 0xdfc07980c30a2a 0x12140e9821b1446) (w 0x1494564837109be 0x22c25d80350c32 0x18c029804d077e 0x18e1d780a3087a)) (q (w 0x13c449c85e50851 0xeec1e484bb0a4a 0x18e5d7843d00c6 0x28e3d581090f21) (w 0x1482098c9970a29 0x1134264437f84fe 0x134e1a28180890b 0x5422f2c95310a1))) (q (q (w 0xbcc17b83471962 0x285438a864d019a 0x1892423c515099a 0x5346538329068a) (w 0x143464f8cd09213 0x18d413a89090a96 0x7fc2c442758a2a 0x1dc13a49098796)) (q (w 0xd1c17b899780e2 0x1a241b28367108e 0xc741b148478f92 0x26e60de81c105ae) (w 0xfb2511c3c71971 0x210424c43ed87ce 0x45c37f88d69083 0x3243e046ff800e)))) (q (q (q (w 0x2dde0b98b94944f 0x20c25cacd131609 0x2e5e0fe82410392 0x133a5cdc07b0815) (w 0xebc4f344cf80d2 0xc2414582e893cf 0x3b44ed823c9767 0xec45754bbf8516)) (q (w 0x21b60b4886c9783 0x310245cc8b90f61 0x35942f84bc581ba 0x13944c04bcb99ba) (w 0x2f5624689c2979f 0x157a5eec2530fa5 0x157c3d04bdf8186 0x157c3d24be18d9a))) (q (q (w 0x20d2608c0c317c7 0x55c4c888570222 0xb8c0fd82449827 0xd0c5f04c1d978a) (w 0x17c43084c23867a 0x39e16f80bd01ce 0x2fc24384ad0c21 0xb7c145829701ce)) (q (w 0x30c60b487ba81cf 0x304c09d8a7d00a9 0xcf41a18be11322 0x2dfc0b587ba8277) (w 0x2fc09d81190222 0x30c06c84b5095a 0x4ee3b9849d0c2e 0x17c460884871825)))))))))) (q (q (q (q (q (q (w 0x1dcc30b8bc519ba 0x754044416b983a 0x444606805703b6 0x121e0ab899110ae) (w 0x185c2438c230ee5 0x2d8421187b48be3 0x185406185f08847 0x121c5148bc5183a)) (q (w 0x17c630b8bc50186 0xa5c2f8813b0c21 0x18545e282df0516 0x230209dc16b183a) (w 0x215c2f8c90d167a 0x317c4c848c18ee6 0x2fc4608be302ae 0x18445ea80d9095a))) (q (q (w 0x215a460c7730186 0x27da514c1570112 0x23452e844706de 0xc1c680530096) (w 0x76c0ea8a290be2 0x182c0c4856d0ad6 0x7d402580531182 0x4ec0ee832f066a)) (q (w 0x185c60e877302d6 0x30c14582970532 0x4ee30a8bc505be 0x1f3a0b5c9810f75) (w 0x14e411785290b66 0x1b543e687c50a7a 0x1f2405284cd0dde 0x105c20c856b06e6)))) (q (q (q (w 0x8040298c250312 0x30c145829903ea 0x1dcc09d8615178a 0x1b32223c551183a) (w 0x15b63e9854b1072 0x17c608c811116fd 0x111c3b980c30ad9 0x29ea223cc1d0c2a)) (q (w 0x1dca3e7c9c31802 0x30c30a8c1d0ada 0x17c420c88bc8adb 0x20e608c811112e2) (w 0x18445e58b7f02d5 0x105c3e78419091e 0xcf40258053184a 0x20e422382df0516))) (q (q (w 0x30c5e2813b0c2e 0xcbc2b6413b8532 0x1304308413b8276 0x74c0738c1314a6) (w 0xa641978353090e 0x55c60e861505be 0x4ec4c8885700ae 0x4f2073cbc50c2e)) (q (w 0x44402b80e701b2 0x4ec0ab899110ae 0x2f1414582970c2e 0x206c1e5853481cf) (w 0x23d4596413b962a 0x22743b5413d8402 0x94c2d942df8f2e 0x121e1318772888f))))) (q (q (q (q (w 0x15b60e588e30311 0x10523e7cce30311 0x199a41cc41707ce 0x26da425c54b1096) (w 0x39c17648bd8a86 0x270e47884149183 0x206a529c0531035 0xa64529834100a2)) (q (w 0x119c06d849a94a7 0x294c0048a7b870a 0xd02529c61503e2 0x1eea53ecc2512e2) (w 0x15b41774a5394a6 0x85c14c897d18aa 0x319c0588a5f1282 0x9401188e492fb))) (q (q (w 0x2f1606e8ac096c3 0x294e30c87a514a6 0x2f2e60a85311899 0x2d5c0c4835319d1) (w 0x30542bf883b0682 0xa6417788f7034a 0x105c5e58c4d16c2 0xa6406e82ef0362)) (q (w 0x2d5e3d28b61182a 0x14c25e5c7f30011 0x14c5198c4d1036 0x10f43924bd58402) (w 0x190c0a74be19322 0x4445f086c49803 0xbc45ea834101f6 0x29f40c883431466)))) (q (q (q (w 0x130a5eac0c30532 0x1dcc5898c4f107e 0x91c3938be5087a 0x1a24027841906ca) (w 0x2f943b9483f8d8e 0x2f84600883e981b 0x44407d81910686 0x30c14c8a7d0232)) (q (w 0x14c4248894e907f 0x26c40c4494f882e 0x105c4a781a70a8a 0x25044bc821700a6) (w 0x20fe0c88bd5107e 0x253e4a082170ad9 0x15140c48c211279 0x253c0288417189a))) (q (q (w 0xbbc17481cb057e 0x20fe14c8191107e 0x1c34455854507a9 0xb0c0c485cf1202) (w 0xbbc4a781170396 0x25f4303886506de 0x20fc14c82e90012 0x1c342a288d28b9f)) (q (w 0x297c5738a57022e 0x25f416181890b9e 0xba40e5883f0012 0xba4626829905de) (w 0x1e9441f894d0532 0x297a0e5ca5316ae 0xa6417482ef129e 0x1c3619982408b9f)))))) (q (q (q (q (w 0x20fe1c383bb082d 0xc3c460c8c105cd 0x347c29841a5834a 0x352249ecb0108c6) (w 0x14336494f800a 0x13e60bb84f88cdb 0x17da4bcc1911795 0xdac4a245f79166)) (q (w 0x18e0bc80629167 0x90209cc36d0271 0x17d403e494583fa 0x252e06c894a80fb) (w 0x5c24bec1fd1319 0x12cc60341718bea 0x26c625c8c06931b 0x1612529c07b0ee5))) (q (q (w 0x75469645858232 0x297e1c4885d1706 0x29ba53ec2470485 0x2a842094b579056) (w 0x3ec6374aa18fc2 0x1dca5e5c4c9097e 0xe8445e419f833e 0x1edc45c8af68743)) (q (w 0x5a43d847b78f62 0x11fc35d8150917b 0x2bde69087e28d77 0x48c08f8049028d) (w 0x1d0c1838794823f 0x2f8666f877297ab 0x30063cc81090f0d 0x18f2599c1091665)))) (w 0x542441cc3b1106 0x177231ec63d1a6a 0x1eba14ec467053a 0xbb7976e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,6491079259499060025380550817792010),(14,109962371203209),(23,6752269527285920596103),(24,65289410570967669760229511),(27,133605495619790),(49,1013423727491358865),(54,1058446529491460247),(62,1035928528602734689),(64,109412029908202684592807978),(74,14316114619603850887185),(79,28110587807869520008265734),(81,1080983769819512859),(82,420),(103,14462490561363849658374),(112,70730646787499302584705038),(113,175925820325917),(115,1121499123834839191),(117,133605830647955),(118,1085468127255675049),(122,7416487435122425118868),(133,27202970889757340920266758),(141,132505044304017),(143,544759510679549847462451773586),(144,123709286916303),(148,66524144861216),(150,1441248099434954784),(152,30239925518358),(153,74962256262121486197055520),(156,126458669998286),(157,1089998117309563019),(158,1080993118353318027),(164,842269349062525062),(165,824256598410469415),(167,157232310468630),(168,157232310468622),(169,157232310435854),(170,157231907782670),(172,123155772473377),(175,123155504037921),(177,136354475212833),(181,123151476981792),(183,50583642456090),(184,1080990362527006776),(189,1085496714557874315),(191,111234457600773039487164461),(192,222104838832168),(199,11437526317883373985814),(200,1094478076094898315),(205,10847144907794660253719),(207,100616656707630),(208,788223404620783751),(210,1121499123834757255),(212,8486497689285307252936),(217,614090803558139169737283010694),(218,6936818045462168944774),(225,136355549806704),(229,133603213631566),(233,72543223806133317556904076),(240,1085484072322023622),(244,17531121683048928624328710),(248,1117019163707097185),(259,1053944579131490442),(266,98967926169768),(268,130304208887976),(271,1080993117078151307),(272,544755278406032920444406988938),(273,72544293924472767756083348),(274,16108069005),(281,11142090152090762821673),(282,1950085030084870158),(285,130872677099352133174820886),(287,96768768655403),(304,1085487920612253835),(310,8892267487368991449233),(312,1080963428250878096),(314,146093548989188213653976989702),(316,599232500034115663481835536518),(318,136355885252797),(324,34456525915544701768908806),(326,101167352160403),(330,99517816004722),(334,133605830910099),(337,129207314800794),(339,1089998118517973149),(342,112443752355270242096283730),(344,930967483754975380807849967688),(345,131951865233441),(348,103916131229862),(349,1441218403963764753),(350,75264561540096214703726742),(367,1288131758478589966),(382,136901480038553),(400,91276150149420264703877134),(406,11585037213481465954351),(423,2250764014361208225820),(427,12685099164),(428,53330005327897),(432,8855473083357954695207),(436,1040455772629557383),(447,517946396431958042),(463,11878727712),(464,131957033328807),(466,1058466323519627465),(468,133606300934345),(474,1558304301049856011),(487,36574286124867380446691360),(490,8634058125027982229642),(496,116010826260627),(502,923349534779777160),(506,824256600089084042),(507,1585320401323098144),(508,102816485187731),(514,1504246261309063238),(515,1504246261309063182),(516,1504246261309030414),(517,1504245711217672206),(518,31131869213123432084062222),(519,116562125750471),(529,1080987069696835665),(532,7674750846159474008204),(535,1013431426891776207),(547,1657386792259289135),(557,1558296054712582170),(566,8965964399368870273158),(575,1558296054712647706),(576,133605831155925),(578,1558361475654434842),(579,97318390079534),(592,1837521980254421017),(595,75264598230903135491145862),(596,4427619444241717592088),(605,123709622419609),(606,136903761952921),(607,1558296054712647754),(608,14832836817),(609,1585320401323032608),(612,1558295504352788506),(613,124523824041332732282142752),(614,2147663886),(615,1771099121151471960081),(617,1819487788522111016),(627,1837521980522823709),(628,120410684342406),(636,8301958157414907936913),(638,252227969559478286),(639,113812742299787),(640,2066283061724913516558),(642,8633913996643820191879),(643,12987052816778052313120),(644,3579082725447983906838),(645,12765628834750780792858),(646,30790016974870),(647,66528238829624),(650,432),(651,416),(652,428),(653,1089990970483851399),(654,424),(656,32438948806682),(661,8195009592078595304595239553302568),(677,2147696662),(684,8117553799511946641542),(685,13208413748962376736809),(687,43433863675926),(689,136904835915888),(690,8892398125847945208020),(694,842274846687944858),(695,616567892894588971334980010152),(706,986391134678147211),(712,4021867631414115401768),(716,1058458625931321514),(717,8892375592454766067885),(720,130307833028780),(725,4464621025927824343072),(731,129207784317098),(732,11409866798),(738,7343088965789655503642497999257626),(739,1103511116020621519),(743,1094477526070411414),(744,1504253408134668358),(745,53332220182560),(754,50031738748942),(755,112443752355270242096021554),(760,1008909131271200861),(763,1053963273782313099),(764,517972787932479526),(765,129207784300683),(766,118760544854169),(772,1121523314097250473),(777,63779392733266),(782,213856219643910),(783,114363102060679),(784,216055242899462),(785,11812519982),(786,213308745809960),(787,34456636623030742931537938),(788,222652312666118),(789,224851335921670),(790,224853617901608),(791,3449143),(792,3481969),(793,3514655),(794,3547451),(795,3579082725449796026397),(796,65289853522512868277403784),(797,23575750664013640577925126),(798,10552519497145680920590),(799,3514649),(800,3288653839),(801,3383583),(803,2547999),(804,2951834876848168452113),(805,1117015865104793657),(806,3547423),(807,216057524879400),(808,32038452888361113923944458),(809,66497856824778177679360139),(810,129206173704365),(811,3187043),(812,103366643826827),(813,3186983),(816,3186987),(819,32989308665882),(820,463901001343385614),(821,3547439),(822,1035948324644380819),(825,3383607),(827,26391433527334),(830,3547447),(831,3383611),(832,463901001410535438),(833,13208332681418425950255),(834,8043694750228364476572),(835,8966158071747785162956),(837,207261968826400),(839,2892097),(840,3547457),(841,14497235079),(842,1040451924338589843),(843,3252597),(844,218258695880776),(845,3318091),(846,222656742391880),(847,224306009833544),(849,1837511533753065478),(850,32039633624114613744893962),(851,436897547668373521),(852,8486322008206566809616),(853,481935193277063182),(854,3514703),(857,4206235996809310306322),(859,436899196801646618),(860,3383643),(861,3394610782210772647950),(862,3514715),(863,32989308600346),(864,3431499767861029175324),(866,270246766115504150),(868,544997681010171936),(869,3514721),(870,62126433886240),(872,842272098311438490),(873,222654258888719),(874,3449191),(875,3481959),(876,33853797224871843798065196),(879,517946946456313882),(880,3416427),(881,3481963),(886,1771099123350495248398),(888,1040450275071049862),(889,409871001766641678),(891,3416435),(892,3449203),(893,3039585),(895,8634062628076712738963),(896,120960977428627),(899,1013430326843285711),(901,1585320401054597152),(902,851283145722814619),(903,103916399558813),(904,172627285393437),(905,544997684231733304),(906,4026925088),(907,127007553347719),(908,12322861933837510909966),(909,10552519497145680920598),(910,86446239720610822038487062),(911,66527433523256),(912,133605831188693),(914,10470162465),(915,131952805019697),(924,4746628607068213612765908798103718),(928,136351656902713),(930,508960090113040416),(936,8929264587446643253417),(937,136349642858551),(944,1013430327245922507),(947,8486344547104015343750),(950,819750799357165583),(951,544997684231667760),(952,9150639005139001606187),(969,534854175943384603354314457224),(980,1058470171273437386),(987,73148646198862627717513254),(992,50031738748950),(996,413),(999,824257699667894444),(1004,133605361385670),(1005,127558852403335),(1006,990912328638898323),(1007,13893189713),(1008,13893189833),(1009,12766200861180407021594),(1010,1360149213027319825),(1011,73449143452635238231269527),(1012,819738705199718534),(1013,9150621011627119288416),(1014,1558296054712647739),(1015,13208413754460270542886),(1016,1288079525166710806),(1017,103366643605651),(1018,113813212446865),(1019,1288072927291637782),(1020,102816283074587),(1021,9664323599),(1022,1094503917638443206),(1023,14564294809),(1024,1860013037537542158),(1025,193520556769360),(1026,2892063),(1027,113259361976353),(1028,8486515705333084176584),(1029,11812552750),(1030,109413756493959),(1031,3088695),(1032,981886983817396246),(1033,1288072926284922897),(1034,133605831123122),(1035,71032730812568866141888668),(1036,1040451924406165709),(1037,15503843530),(1038,1058466873409683663),(1039,127008761045127),(1040,9150675063626660593871),(1041,133605428519114),(1042,15503843478),(1043,119311240388806),(1044,12323397862743259406350),(1045,116562259992721),(1046,73450766883216111613165715),(1047,954876934080757899),(1048,129205167055014),(1049,11142297321521979711530),(1050,66496823744058005491163275),(1051,71635164107590728847581198),(1052,13893214406),(1053,1094478076094898346),(1054,1441214006924009504),(1055,120410416455815),(1056,12323397901226233946126),(1057,2482463),(1058,1080949679992578107),(1059,355816809846669344),(1060,828762948696744083),(1061,6789226010846232313882),(1062,108205613165563492789141574),(1063,127008089776263),(1064,1288079525166710798),(1065,120410416398475),(1066,11142315338119512449038),(1067,15033565217),(1068,4464621021529240895520),(1069,127005875372078),(1070,1044962120431952007),(1071,1094477525801844870),(1072,1396182408629731366),(1073,11806956639300933353504),(1074,136355885252793),(1075,14027399318),(1076,123159127375905),(1077,128657893703713),(1078,15033630753),(1079,118761148833927),(1080,1288082823433101326),(1081,2629947),(1082,1044962122311065775),(1083,10133700634),(1084,1504246261309030447),(1085,3481935),(1086,120407060603014),(1087,2892123),(1088,3416379),(1089,65892212823396703455674382),(1090,707150362641645626),(1091,102814874558598),(1092,1013431426891784399),(1093,127007553347786),(1094,3481903),(1095,1396217593001721878),(1096,1292563332980850710),(1097,12986944727088460570656),(1098,96768768712843),(1099,1040432131183337622),(1100,1121496924475826326),(1101,213310893555784),(1102,1288061931168702478),(1103,120411020255379),(1104,1841985993033465862),(1105,98416693690502),(1106,1094504467595583658),(1107,1508759207657734176),(1108,3416411),(1109,1094503917571162290),(1110,13960339657),(1111,8080516178031825715357),(1112,121508719665298),(1113,13490135175),(1114,127005875364010),(1115,10469482555),(1116,8634112177563386011744),(1117,347),(1118,126458870415393),(1119,102816149790859),(1120,1121499123901980838),(1121,14295441555),(1122,842274297670213779),(1123,8855446081008020537488),(1124,131957301846188),(1125,1080987070167130256),(1126,481935743771074586),(1127,120410080493651),(1128,8634058125027915120778),(1129,1053962173465280650),(1130,36271648864101102483046444),(1131,8634062630277010899082),(1132,8486484158686758821927),(1133,3039543),(1134,65289669010057027776749704),(1135,6125540257300004097690147737665578),(1136,13893156945),(1137,102816753819802),(1138,1094477526070509718),(1139,1918659564040838266886),(1140,32340684347767820887670790),(1141,11142315338119445266446),(1142,1612380482732572742),(1143,2213875027614258954266),(1144,132505379938511),(1145,11585073224686030372890),(1146,129207784136843),(1147,129207314800838),(1148,11806461172968749006865),(1149,11745411115),(1150,120410080764051),(1151,990912328639144083),(1152,12685009069),(1153,11745444009),(1154,11585073225236054728730),(1155,132505044328583),(1156,1058470171138973835),(1157,1058466323049865370),(1158,131951059410991),(1159,10470228001),(1160,1035943376841785478),(1161,118761148981398),(1162,123708951306390),(1163,1117027410178801816),(1164,133605361270938),(1165,123709890978009),(1166,1058469622188753101),(1167,14094229639),(1168,121510129402006),(1169,121510129442966),(1170,132505044336841),(1171,130872972157180921396854798),(1172,14094508182),(1173,120410617782426),(1174,53332488683552),(1175,123709353934998),(1176,15101272268),(1177,115462613680263),(1178,8965964399368870363290),(1179,121510196502728),(1180,123709890977992),(1181,1914056233065988110),(1182,8966171582544116768918),(1183,123160135155913),(1184,1094477526070542490),(1185,133605361385622),(1186,129205167063215),(1187,175933739204640),(1188,842273747041968275),(1189,9187568551774012235929),(1190,12282159242),(1191,1035930730914758803),(1192,124807925784691),(1193,287),(1194,1745010702),(1195,1094501715594895495),(1196,62129386946608),(1197,1117024664621220021),(1198,127007620407462),(1199,1099011915513651410),(1200,8634067138824709456076),(1201,11878760480),(1202,109412682498185),(1203,123159932780577),(1204,481917599077490714),(1205,12683968544),(1206,7785453852792479875210),(1207,127007687565462),(1208,114363102093451),(1209,1099011914909311159),(1210,6899911046515867697290),(1211,911193692718559914615343013959),(1212,8965964399369407094918),(1213,1085494518957400233),(1214,8670987630975357657242),(1215,8855419053355559501905),(1216,53332488618016),(1217,3579082731498519478331),(1218,100616656593031),(1219,1040455772025577647),(1220,8966176068551625236614),(1221,56221766037669437796352171),(1222,1094498419207250055),(1223,1058459725509836934),(1224,15033663521),(1225,13893189767),(1226,132506252337354),(1227,23878461900911795373342735),(1228,9150638968851158327395),(1229,132503030800430),(1230,8486331036855090659496),(1231,132502896558225),(1232,7969714102104837218440),(1233,13208413754460270772294),(1234,1013430876397371545),(1235,118760746180743),(1236,1292583126337929242),(1237,1121523315976364201),(1238,1121529913046130869),(1239,11807033199947459985440),(1240,1121529912576123015),(1241,118757322809415),(1242,7674566194725924208775),(1243,1080992019110232231),(1244,792375319070627035314632597536),(1245,74961665912330613857763511),(1246,1058466873409683661),(1247,1117026313418997970),(1248,2951834876848168452110),(1249,132505379922118),(1250,136901614207129),(1251,8707921672962785788108),(1252,118761350283287),(1253,8670983144970466771151),(1254,98416425255046),(1255,127008090243279),(1256,972892980246560902),(1257,1288072926284955665),(1258,8855283929978474725434),(1259,127007687368839),(1260,4026990624),(1261,1085466478122492072),(1262,1080993118353596618),(1263,8966198612941531087050),(1264,8855495625552529318092),(1265,8855274888140710928435),(1266,1277985),(1267,120402764980251),(1268,7674777890847049482379),(1269,544757697290793403921059741836),(1270,1666456664415027250),(1271,1040450272990978183),(1272,4132561606655254822952),(1273,1747458235386396716),(1274,1441182670641324064),(1275,1089990971088339142),(1276,132506655146185),(1277,136904701657289),(1278,1094507216374653129),(1279,9150679564477508780242),(1280,1094504467595583690),(1281,133605495578802),(1282,127558852616358),(1283,9150233609146070204432),(1284,127558852821063),(1285,1085496717980950733),(1286,102816686727315),(1287,1630361895557636173),(1288,36271648864101102147436584),(1289,12416524334),(1290,3758489632),(1291,1094495119531548811),(1292,65289816507440175504367752),(1293,8965964399369407144070),(1294,123157785034785),(1295,127008089751687),(1296,8929066404872709161106),(1297,1058470171944542347),(1298,1288055334098911249),(1299,409860005374984217),(1300,1008903082950590497),(1301,10268893322),(1302,12415533088),(1303,14496194583),(1304,73148498570856949995421830),(1305,1094477526137757862),(1306,121510733349021),(1307,181974812164168),(1308,96722330548270654896406560),(1309,13651113095329265180691),(1310,8560329705972183711912),(1311,8929061901822569136274),(1312,12684034080),(1313,16711885004),(1314,71032730754029767500349595),(1315,1121523315976560841),(1316,8929070911221921120426),(1317,1585388571379499040),(1318,108861718208595),(1319,102816619479187),(1320,108203104088588605979025455),(1321,11677589519),(1322,11806974655894640771104),(1323,8966176069101918019757),(1324,1094498968963309715),(1325,130306826453197),(1326,986403230916870298),(1327,9150666051477992497287),(1328,1121529911972421813),(1329,1080977165501472815),(1330,127558852821199),(1331,1058466323519676623),(1332,1058462474557808840),(1333,8670987639222433071242),(1334,33851841631294956146851856),(1335,13960339591),(1336,986399382491603098),(1337,1657386792527724561),(1338,129206576603275),(1339,1040445877025063113),(1340,224857711607857),(1341,1094501716937072787),(1342,11745411121),(1343,133605159788691),(1344,1121529913046376658),(1345,136905506963669),(1346,129206509478033),(1347,1058460275534569670),(1348,851282596369686674),(1349,517946396499173398),(1350,17531416866987303042629638),(1351,1094478076094660755),(1352,127007486197895),(1353,13355924648406880313355),(1354,1094495670428213395),(1355,1089990971155439762),(1356,311),(1357,127007485812883),(1358,9150666051479267909830),(1359,1414162721406165018),(1360,130306356666570),(1361,62126165450784),(1362,74962367014719950362837190),(1363,9150688574425945243852),(1364,116008611299462),(1365,116009685147786),(1366,8375664079363223412871),(1367,63779392602162),(1368,32038674276311596202786826),(1369,335),(1370,119303521927200),(1371,123708346933398),(1372,1085496717980688557),(1373,1058448728716075162),(1374,1094503917571096746),(1375,70730204169238078947467402),(1376,13892763783),(1377,224854087524358),(1378,213308745850927),(1379,222657211752454),(1380,123709890822301),(1381,1639371844329545772),(1382,1441184319908610073),(1383,3099395317540793491503),(1384,102816485294234),(1385,131953543487662),(1386,1094503917571219669),(1387,1035927981598785670),(1388,109413152407687),(1389,120960977551507),(1390,1044962122311000233),(1391,71032730812578761746538634),(1392,7674741838960152158348),(1393,128106460790951),(1394,1121529913046163637),(1395,846779546028318867),(1396,10551947470166701637649),(1397,58830449360938),(1398,133605360877718),(1399,359),(1400,1121523865061097589),(1401,114363102445643),(1402,118760544723082),(1403,12766200861180407791708),(1404,1089987120515678387),(1405,120410416431258),(1406,8966135548799832473746),(1407,12987016787981905428497),(1408,133605831172274),(1409,133605831172277),(1410,12987016787981637378080),(1411,8966135553747634798738),(1412,8929066404873044705419),(1413,1040432681274695830),(1414,8302025739450220544153),(1415,8523413684433464967302),(1416,896279554946818086),(1417,8265082711149895884847),(1418,127008761307302),(1419,127007821758663),(1420,8523413689381267292294),(1421,127005338452103),(1422,31131758528153741401669642),(1423,164380478373928),(1424,8855446083207043825808),(1425,114905475383328),(1426,2147696654),(1427,11437499272096421175334),(1428,14564352207),(1429,15638012054),(1430,8855495625550381531290),(1431,10067058759),(1432,127008090169494),(1433,12765628834200420999227),(1434,1040455769877831815),(1435,8486511180284925698087),(1436,74962366987671961165291689),(1437,129207784546474),(1438,113259361722383),(1439,8486322025807343886470),(1440,927843788289327131),(1441,1080966175620202523),(1442,1008892084880891931),(1443,1116994966062047287),(1444,1085496717980573866),(1445,12322934001327489499150),(1446,164378196393990),(1447,1117026313418776754),(1448,986399381686542483),(1449,1094503917571063974),(1450,1094503917638443174),(1451,116562125267079),(1452,1099011912359174291),(1453,842274846889312426),(1454,837765749569536138),(1455,102816082665626),(1456,1094484123408851079),(1457,119857237205085),(1458,959376132305666185),(1459,9150566928848098377817),(1460,1117020816128934038),(1461,833266548525547670),(1462,8265123232005697019962),(1463,12322906976431257542726),(1464,8966153560996902494342),(1465,100617260753031),(1466,557139818504521028891992793228),(1467,65289410557456870878118033),(1468,8486321992267675230262),(1469,1058470170803527855),(1470,121510666248348),(1471,123159933321309),(1472,972892980448002194),(1473,127005405601927),(1474,96768768680071),(1475,123709286916241),(1476,96768768532615),(1477,1058466873409249419),(1478,129758144512139),(1479,12987016787981905813536),(1480,12416573609),(1481,13577348635934797389872),(1482,7140022254965532469084536254709792),(1483,129205167055017),(1484,990912328639144093),(1485,1504245711217672239),(1486,13355929156955920621615),(1487,1094503917571219657),(1488,1121523315976298665),(1489,614090803558139179633424580776),(1490,5030631863957386563715866889134251),(1491,56221839824645732097507474),(1492,981901830581215370),(1493,981896331680506002),(1494,129207314809039),(1495,123708951314577),(1496,1117024664621293736),(1497,842273747780182166),(1498,134704335896755),(1499,128657490829387),(1500,118757658902675),(1501,133606300934298),(1502,1094503367748239538),(1503,72844680538322124993282214),(1504,481939042305957930),(1505,15637799081),(1506,13893034119),(1507,96218878451851),(1508,1008921775722152029),(1509,856711332602670283501880361034),(1510,65288783476248604570755208),(1511,436899197002973213),(1512,3506273),(1513,1121529362753642697),(1514,1116994972370288697),(1515,1117026313418735794),(1516,73146875099735434166681735),(1517,13208386729564038815782),(1518,16106528815),(1519,83018429882400),(1520,102815948218414),(1521,113252852039702),(1522,96768768565387),(1523,9150666051479267508390),(1524,136354877808745),(1525,1058472370967634059),(1526,8707921672960638042284),(1527,16322417233370934451429382),(1528,1080993118353195178),(1529,13355924648408021327914),(1530,981870491076845706),(1531,101167352135833),(1532,9150679559526753444023),(1533,128650578813027),(1534,123709890961565),(1535,842273747646120104),(1536,981897980947316763),(1537,13872496542763753201720),(1538,134156727894235),(1539,133605361385607),(1540,1841985993033531402),(1541,1058466323049701515),(1542,96767426256942),(1543,132502896590993),(1545,8265132239754171080737),(1546,1094477526137757831),(1547,6899911046515666509959),(1548,34155733450810477590773809),(1549,127558852329607),(1551,8855504637700055998634),(1554,114363102224523),(1555,1080993118353236138),(1556,120410617364555),(1557,101167352135827),(1558,1040432681274720431),(1559,11437499272096421175318),(1560,1835041),(1561,133605361016971),(1564,828762948898177171),(1565,119857236893723),(1567,8265123242997524987979),(1568,842273747645841542),(1569,8633913996085943459883),(1571,8486186851289478258711),(1573,6125438744705404038538038238920710),(1574,1094498966815842487),(1575,1441214007192444960),(1576,175925887426585),(1577,6899911046515666370695),(1579,84122774159498),(1580,1121498024188764299),(1581,1008919572671488015),(1587,1099011913835569335),(1589,14496981139),(1590,1080994218401595537),(1592,74962256293718160435437736),(1595,129207784399023),(1596,747805852612901954708832616486),(1598,1040432681274515591),(1599,6863017558368784269427),(1600,1040455772629491847),(1601,6125540256393235927987932551790632),(1602,1085494518957334697),(1603,9150666051479267631279),(1604,9150666051479267565734),(1608,13577312604388730839117),(1609,129204428857483),(1610,1914089222441812010),(1611,1058466873409659027),(1612,100617126535303),(1615,213858971246598),(1616,6510051384),(1617,1085496716705767594),(1618,1085496717511073962),(1619,213858702778378),(1620,162181455118376),(1622,1010267275345448851108805279782),(1623,767614100285683728870908674075),(1624,2176950012070290743302),(1625,7504788693721075031186426613301288),(1627,9150679559526484951190),(1629,1062978718233125037),(1630,127005875372207),(1633,1639371844329496620),(1637,8929061902373466005673),(1638,1116992773615460380),(1641,27203745788116975902408719),(1645,1824007880018452495),(1650,8707921672962383143112),(1652,119857237680263),(1655,134702188298408),(1656,119859250946183),(1657,66498483964537087903039633),(1658,66498779112442267255906444),(1660,7674566196924947456136),(1662,1116994424628740273),(1663,1117005969499996217),(1665,936836693155217457),(1667,8855491099955487432747),(1668,1288149352677900302),(1669,927843781712404495),(1672,9150512885652569923662),(1673,9150422813660022513722),(1674,136349643186265),(1676,71032730817082911062605962),(1677,8486448143090188738710),(1678,1117026313419038930),(1680,14631256091),(1681,8855495615104014434443),(1683,8117553796212875042955),(1684,128655343083563),(1685,129206509420683),(1688,127008090218646),(1689,1058470170803527819),(1690,981886983817609243),(1692,1040455771018895529),(1695,133603012305043),(1697,1360149213027319846),(1702,8929174493463661822102),(1703,16644964449),(1706,14094090329),(1708,1058470171944280203),(1710,842273747041992851),(1713,66497856869826268782346380)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563651,get4 s2563651 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563651 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2602608c0c90a95 0xa2260ec1670842 0xa2616e82db0552 0xaa60ab81431321) (w 0x1dd2610c25f10b1 0xbec3e84b47968e 0x1d143e84c238f02 0x1bb261ac7a30f72)) (q (w 0x268261bcb3d121a 0x281c3944c3d8ffe 0x311603d87a0940f 0x50245bc8b70f2d) (w 0x9a44ed411f823e 0x16cc20f87a48283 0x31260ff824493b7 0x8662c082190b11))) (q (q (w 0x1e4250bc3cd142d 0xf342ac4c55883e 0x156641184630d26 0xc9c02282090ca1) (w 0xdec4e146518652 0x644102883a9387 0x317624e8c06840b 0x154c178849d0e3d)) (q (w 0xa9605582a498bf 0xa6c2338a7b1779 0x3dc16080f094f7 0x2ef661d8d348583) (w 0x1afa3adc3490eb5 0xbe43a34c3b83c6 0xd8c6278c2298c3 0x246648c803698c7)))) (q (q (q (w 0x15da5b8c00516e1 0x14ea1edc3db07c6 0x225a0dfc1c7037e 0x12520e3c29b0152) (w 0x2742632c459095e 0x120622c88150902 0x27463c785290f19 0x20ca5bccb790efd)) (q (w 0xe941b84c6983c6 0x1b742b043a594ce 0x199633281ec8ac3 0x2aea533c4df1301) (w 0x10ec4864abb90be 0x20dc2c44c6f887a 0x59439e48378b02 0x151c3058a9c98e7))) (q (q (w 0x2b545cf837098eb 0x117c51a87dc95ab 0xb161628142973f 0x2fe0038057017e) (w 0x145463dc0690469 0x31ee1288c7a9917 0xe7a23bc47701e1 0x32643b94c8d85e2)) (q (w 0x32660348736991f 0xbb417781d917fd 0x5e403180909937 0x31ec28a4c9d887a) (w 0x32ae69488de98f7 0x11da5ecc00517b1 0xc282447788fa 0x24ce06e89328a0b))))) (q (q (q (q (w 0x32d600481171ab9 0x30961e58c250b0d 0x8f23b3c0030ecd 0x32e60d581ef04ca) (w 0x25c41df805913d1 0x34fc3078a7e80b3 0x27a630b89908c1f 0x260253fcb890ee5)) (q (w 0x97c50a4b89883e 0x9c60c28270997f 0x216612988590ba5 0x1522660cc3b0ee5) (w 0x33160d782430b76 0x2cd2663cd1d0d25 0x6bc6444b358042 0x15240ec8be69913))) (q (q (w 0xeac0ed857283b3 0x332655984088757 0x126a667c49d0e25 0x3ca416c467105a) (w 0x2c405386d111c6 0x2d405c86d099a3 0x307c2c140b599a2 0x307e302895e8173)) (q (w 0xe1453285bd0829 0x2c640108ac08b7b 0x20e41b84cd1962a 0xa7c5448d6299ab) (w 0x33561c28cd49513 0x335243fc87f097d 0x1e6a66bc9cf08b2 0x32fa466c7b3119a)))) (q (q (q (w 0x2b346584cbf82ca 0x33765118d1899b3 0x337e12683031429 0x40c2a5809b0991) (w 0x101a670c5190d7a 0x13641d784df114e 0x292c26a48a789ba 0x270432183af0d8e)) (q (w 0x229e45380fb02a2 0xb621f1c3e30b21 0x19f4064854b063e 0x8441845918a2a) (w 0x2ec18982ca9497 0x338e15b88968627 0x234a0b6c16d179d 0x12825e7c41700a6))) (q (q (w 0xe6436c48a19142 0x6ac0d6807c8733 0x90c571841499cf 0x264e1e3899295c7) (w 0x7560ea81c90a99 0x2d6a559cab316dd 0xc7c2864b6f8436 0xce2675c54b13b2)) (q (w 0x6b411e8c2d16de 0x32f4147814096df 0x181c48b4141985a 0x113c2e646078bb6) (w 0x1b9c30e869904f6 0x16a42c989f10dca 0x10c0098211038a 0x2f6c11c8677072a)))))) (q (q (q (q (q (w 0x147436b85150cd6 0x2bac1ef85170dee 0x8f43b942118a52 0x113e103877284f7) (w 0x2e022d4c36d1385 0x20a4409446b88d6 0x2d4c3ea469980d6 0x27604e85cc8dcf)) (q (w 0x204e27084e31135 0x10cc41c805f15c1 0x20a658087d48867 0x1e8a48bcad50ab1) (w 0x1d524e1c73b00d6 0x9542064ae18192 0x103603487d30f8a 0x24e22eec5dd0fa9))) (q (q (w 0x6221d4c0370752 0x7f45688b9716be 0x2d4e5b887d49603 0x1e4442282b30e29) (w 0x2e064a2877296e3 0x1e94592c07b1649 0x2e1c0288cf499db 0x33d622083d1009a)) (q (w 0x87610e821b13d5 0x33de0b281610e45 0x332267dc9870ee5 0x17b44af4d0180f6) (w 0xbcc32845ed93fe 0x349a4afc1c104fe 0x4c2682c3c9146a 0x4c61bf827f0462)))) (q (q (q (w 0x1f52452c8a50fa9 0xa3c3ea446388c6 0xa4e14987d4851f 0x1f522f5c5eb0fa9) (w 0x175c3ea45d98bb2 0x176e2ed87d48baf 0x1f52297c52f0fa9 0x170c29a485f90be)) (q (w 0x17562ea87d48a6b 0x1f52150c5c30541 0x11743ea445988b2 0x118623087d488bb) (w 0x1f52234c4690fa9 0xa643ea446788ce 0x17a62f487d48533 0x14ca14dc29b0fa9))) (q (q (w 0x26fc3ea45338b86 0x26264c487d4937f 0x1f52472c8e50fa9 0x170c4fb49ff93fe) (w 0x27f64fe87d493ef 0x1f523fec7fd0fa9 0x20543ea47218e42 0x2a0e54187d4902b)) (q (w 0x1f52500ca010fa9 0x2a943ea47d98fb2 0x2f4e2e18bd2954b 0x1f5254aca950fa9) (w 0x2c0c3ea4b07960e 0x28fe2e18a3e9607 0x1f524efc9df0fa9 0x170c5844ae595ca))))) (q (q (q (q (w 0x2a3e54787d49613 0x1f525accb590fa9 0x2fe43ea4b4f969e 0x2f5e5eb87d497f3) (w 0x1f52603cc070fa9 0x30543ea4c05980a 0x25ce4b987d4982b 0x1f5241dc83b0fa9)) (q (w 0x2ce43ea4a339466 0x319e63387d49673 0x1f52530ca610fa9 0x30cc3ea4afd95fa) (w 0x295e52b87d49867 0x1f524a1c9430fa9 0x2bb43ea4bbb9776 0x313662687d495db))) (q (q (w 0x1f524d6c9ad0fa9 0x32dc3ea4abd957a 0x29262e18a48996f 0x332a410c5c31041) (w 0x29643ea4ccb8b86 0x9e62e1827894b3 0x146a686c5c31a99 0x170c518451b8b86)) (q (w 0x1d462e187509463 0x1f52075c0eb0fa9 0x255c3ea4037806e 0x11b623687d492af) (w 0x1f52411c8230fa9 0x286c3ea41918322 0x24d649a87d49437 0x1f52343c6870fa9)))) (q (q (q (w 0x170c15e49419282 0x252e2e1894a857b 0x1f52253c4a70fa9 0x1f9c3ea48ab9156) (w 0x2d565aa87d48fcf 0x1f520e5c1cb0fa9 0x25e43ea45cf8b9e 0x28862e18a2092f3)) (q (w 0x1eda54bc5c3152d 0x24f43ea47b78b86 0x26c64d887d4927b 0x1f5209dc5c30275) (w 0x2a043ea4b6196c2 0xa962e182a49503 0x1f522acc5590fa9 0x8143ea49199232))) (q (q (w 0x317662e87d4840b 0x1f5250bca170fa9 0xa743ea4a7b94f6 0x20b641687d4853b) (w 0x2f6256acad50fa9 0x26343ea4bd98b86 0x335e66b87d4931b 0x1f5255dcabb0fa9)) (q (w 0x31943ea44818902 0x71e0e387d498cb 0x1f5257cc5c315f1 0x331c3ea460f8c1e) (w 0x307e60f87d4998f 0x1f52153c5c3054d 0x181c3ea41418282 0x280e50187d48c0f))))))) (q (q (q (q (q (q (w 0x1f52235c5c308d5 0xea43ea45c3922e 0x17b62f687d48753 0xd1c192820906c9) (w 0xbdc17982d10c4a 0x1e42192c6350d22 0x34543dd47d5908a 0x2a3c0a4833c908b)) (q (w 0x2a3e23188d6922f 0x622687c2fb0e3d 0x2852131c26704c6 0x13c3294d178e82) (w 0x14742948c948ca7 0x22464488154992b 0x1dd268cc55317b5 0x34763c7878d14a2))) (q (q (w 0x1e1a60cc4271831 0x347e3c8878b0e8a 0x1492692c27f12d1 0x2f409b8d27970e) (w 0x34be10d83549a5b 0x2c3218bc2bf062d 0xd4564805f0106 0x12ec69680f08107)) (q (w 0x9cc2ed44bb80be 0x34b61e08822961b 0x31da69acc771479 0x20c0474d378a5e) (w 0x32760318c9d087a 0x104c57185a10b81 0x1a434045a1887e 0x34ee0f7824095c7)))) (q (q (q (w 0x17fe17d868b0bfd 0x1a2e0ad80ff1649 0x66e16c819b05ad 0x34f60018b17161d) (w 0x1e9a69fc13112a9 0x16ba0aec75d02ba 0x313c129868d0c62 0x3ac0558aec8b5f)) (q (w 0x18c658380ab9052 0x1282346c5df1619 0x338430e475d8c56 0x2c365e18188960f) (w 0x249a5e1c3471965 0x2a8c3da49278186 0x351617d83629a83 0x31863bc8c6105b5))) (q (q (w 0x2e62425c2f11095 0x141403e4d4789e2 0x2f6606e8bd88a0b 0x146a60ccc191301) (w 0x10ac5394d4981ba 0x95612a8ae294e7 0x105243fc87f0985 0x20bc0f04ae39056)) (q (w 0x20ac20841e18b52 0x55c09f87248823 0x20be03484cc8b53 0x1c744d4c1091351) (w 0xd9a6a5c72f0e56 0x1a24474822d05fe 0x337c6708aeb00ea 0x72c29484cd0f92))))) (q (q (q (q (w 0xf2c3978d4b0e6a 0x1c8c00487330792 0x113441783af07fa 0x4ec4ae8cd68e47) (w 0x133e12884ce8277 0xb8c26783411a95 0x14c028813b0316 0x113439186f10792)) (q (w 0x105c20a8cf7075e 0x2b4246886f01b2 0x26a43f844cf8186 0xd0c19b872b0de3) (w 0x482391c72f0e2a 0x2f2c0a2817d08fa 0x132425f8bbd09be 0x336245dc8bb089a))) (q (q (w 0x54c0a7830300ce 0x1454348864d06ce 0x22ec3a38789068e 0x19e67b8343066e) (w 0x1340338cf70e29 0x9141718723082a 0x14c0288241048e 0x123443780090792)) (q (w 0x33dc2678773015a 0x113420b83af01b2 0x21bc55440678186 0xe7c0444337891a) (w 0x133e5518790873f 0xe7c0438a41044d 0xc3c0c4803b0b3a 0xee43682f118b2)))) (q (q (q (w 0x21b401d81f11a81 0x10fc21c813b0ee6 0x21bc20a8245087a 0xb8417880d9091a) (w 0x1341e583bf00ce 0xcdc0298417066e 0x1544223403b882e 0x353c07386110146)) (q (w 0x1bbc37c85cd1172 0x9cc3e480a50a96 0x91409d82e70ee6 0x1064246844d0186) (w 0x1eda043c47b08b2 0x1ee43da87b10aa6 0x62c4db861103e2 0x1934690814e8277))) (q (q (w 0x1bc43c842278dea 0xd0411384470f56 0x22d453287730aa2 0x30c04382e30276) (w 0x1064246886f089a 0x21b422c853508f6 0x10f4415843f0872 0xec1d780d9082a)) (q (w 0x14c1e583c900ce 0x21bc004841700a2 0x1c5201dc0ad091a 0x14409f4067916e) (w 0x4ee20b8087809a 0x89e3d386f10f15 0xea043c175010d 0x5cc41a403b8922)))))) (q (q (q (q (q (w 0x31bc0348a06866f 0x294439a439f887a 0x1cf221cc7290e66 0x11e4110440d881a) (w 0x10343c2444786de 0x10641d7887e881b 0x11ee011861f082e 0x167622c849115c5)) (q (w 0x105a391caa70bb1 0x2b4394c0d7131e 0x30c20647478922 0x1b9c2ce877302be) (w 0x116424888f10042 0xec3a380df14de 0x34842a5440d815a 0x57c437c0c3106b))) (q (q (w 0x37c2068a4b0b3a 0x1036056803b0e8e 0x2dfc1138bbd0a11 0x292c091817d0442) (w 0xc0af844d0186 0x88605683af01be 0x1a412882f909f9 0x1dcc3aa87850e7a)) (q (w 0x29bc20b84190442 0xec06180df02be 0x11e423e836f015a 0x1234248840d13ee) (w 0x88624880ad0e52 0x2ef227ec0ad18ad 0x152c07d833f028a 0x2e411281870542)))) (q (q (q (w 0x896299858317e2 0x145433e88d918c1 0x138c3ae87548543 0x9dc0c045838ba6) (w 0x2b1c657824f0496 0x1dec3da8b371066 0xa8467084bf0b06 0x1af4335867d007e)) (q (w 0x146428a84cd0a96 0x30c4378a4b0ee6 0x8940ee87c50016 0x27dc23c847d0186) (w 0x29bc21f8419091a 0x124420b83af0442 0x2b401d84fd01be 0x160a112c44d081a))) (q (q (w 0x13342a58ce1007e 0x92e061800b08f6 0x292c3b98b1312b1 0x30c12587b5044e) (w 0x15342a887af0832 0x10fc555844d044a 0x105c1d7822114de 0x2b401d84fd01be)) (q (w 0x13f443642218922 0x23dc2488d2b0442 0x124420b42218922 0x184c578873a844b) (w 0x10e42948d190aa2 0x29436a82550e6a 0x59c0a942278326 0x92e39b87b51932))))) (q (q (q (q (w 0x19f40c9888f044d 0x59c41742278a2a 0x13320b3c7330f62 0x35c113815f0eda) (w 0x1dcc00481670496 0x1234056844d0186 0x15ea0b3c5190c66 0x139c57f422791f6)) (q (w 0x1f1c3d9810b0c56 0xa0413f82270e6a 0x1be43e486c70b9a 0x42e28b86e1014a) (w 0x89e121824706b1 0x89c3a5424b8e9a 0x42c45c824b0a52 0x57c266854b007e))) (q (q (w 0x2c54061800b01ae 0x59c3c280090a6a 0xebc26280ad089a 0x115c1dd8371071e) (w 0x8941e48aab162a 0x118c01d82210a6a 0x23c430f80088217 0xf2422b80ad0216)) (q (w 0x115c2488ae3044a 0x1de437887748217 0x16f45e7824082bf 0x33aa0b3c5351632) (w 0x89637887ad05f6 0x8945a3823b0a29 0x18541d7885702be 0x6e43b38417179e)))) (q (q (q (w 0x105457a843f02ce 0x2c2458c81b882bf 0x264440841678042 0x105c028833702ce) (w 0x37c20a815f1196 0x11340618af50042 0x88429a80ad0076 0x12444fb847908fa)) (q (w 0x9120afc10b091a 0xcdc38d4167979e 0x4c45b641b98e3a 0x2ef40ae815508fe) (w 0x6e40ab87850276 0x146431986bd09fe 0xc06f81670ee6 0x11f4056844d0186))) (q (q (w 0x123424889f708f2 0xec110815f0216 0x12444fb836f07aa 0x4c6110810b091a) (w 0x884085849111a5 0x3ec0298a208277 0x4ec60984170a96 0x27dc23e84790262)) (q (w 0x123401d80ad0186 0xa22098c10b0922 0x1db403480750d52 0xc6c01e87670ee6) (w 0x14542a584cd0cfa 0x29942ea834082ab 0x105c66b8053074e 0x2b8c0aa84ff082a)))))))) (q (q (q (q (q (q (q (w 0x4c422c848d0186 0x1f920aac03b0922 0x20d20aec7d31a52 0x42e08580c302aa) (w 0xefc026842906e1 0x215c0aac82b0822 0xc06f810b02ae 0x1164248803b015a)) (q (w 0x1052085c13b0262 0x124446981318e0e 0x91c033413b8216 0x148c12185a9088e) (w 0x10f412281f300c2 0x48423e8435126e 0x23dc41881231062 0x18620a8839082e))) (q (q (w 0x10f46378cf7135d 0x1dcc30b87c90d12 0x105455480d700c2 0xec0568aab0276) (w 0x1332030c10b0922 0x105a033c773073e 0x11f40338725010e 0x105421e81210a3e)) (q (w 0x42c24880c30c2e 0xec030800301be 0x208456b4067815a 0x10ec22c85350c2e) (w 0x105c20a80530242 0x18400180671a56 0xee01d84910216 0x18624784af104d)))) (q (q (q (w 0x1dcc29a8d3d01c1 0xc2c60b88c080cf 0xb4c50a40ad830e 0x273c01d8d3081c3) (w 0x1c5a091ca430217 0x170a09dcb830b7e 0x282c60283710906 0x14220afc52f13fa)) (q (w 0x2ac20b3c9230186 0xe1c41341b98416 0x137c20c81668443 0x8962cb8cba82cf) (w 0x3b611280ed0311 0x1362112c2690485 0x222a113c3c112da 0xd9a11dc10b0982))) (q (q (w 0x209a125c69114fa 0x93e1c2810b0956 0x2b605681a50311 0x14bc30c8c7515e9) (w 0xf420d2c0030dce 0x2ec41b589df082a 0x186430b85fb0ae6 0x2c3c37387fd039e)) (q (w 0x27fa0d2c1a50a5e 0x2d2430b8aa506da 0x14bc2eb85dd19de 0x116437387fd039e) (w 0x15a4171872284ab 0x9541b885650932 0x14bc4528b3b15aa 0x9560d287fd0dce))))) (q (q (q (q (w 0x15942b9836b13bd 0x86414789ad102a 0x14bc12a80531402 0x69437387fd039e) (w 0x14bc54e8af4834b 0x185c30c81a50dce 0x14bc59d8b16834b 0x95622c81cf834a)) (q (w 0x15cc1718d3515f9 0x168c0c1849517ce 0x2cec56a88a50c32 0x14bc0e7881506da) (w 0x2e8a12ac2550c2e 0x168c61382410306 0x229412a829b0c32 0x73c40a836d1676))) (q (q (w 0x220e7c6170a5e 0x27fc1c5824188ce 0x280402981a50c2e 0x2c3456e4255839e) (w 0xa545d2898b0312 0x262400486170536 0x20544e386190712 0x14c12a836d06de)) (q (w 0x73c0d2852f1402 0x9a630c89de84ab 0x73c12a857d06de 0x6141478a3c8543) (w 0x69c14f43598a5e 0x14bc5aa83590432 0x7640c28ba68433 0x14bc10c83a10ae6)))) (q (q (q (w 0x32dc0c28ba283b3 0x17ec10081d917ae 0x12441c584670012 0xdc42ca861713fe) (w 0x9542be81a50a5e 0x9a20d2c2a1039e 0x73c12a857d06d6 0x140c4b041a5834a)) (q (w 0x1c40838150839f 0x9560628c0883b3 0x9ba112c1a30449 0x74a134c08f0436) (w 0x17c11482690306 0x23a0e9c61902ee 0x18640e989eb15a6 0x17c1b7822902ee))) (q (q (w 0x9a6608874883a7 0x75c0448cf713b1 0x624178830d03a2 0xd441a98887182a) (w 0x20ec1a18127025e 0x49e51682ec8113 0x4be29c89b30b99 0x180c30085e30db1)) (q (w 0xf1c3d48bac8543 0x305c004435993c2 0x13621cfc20103ee 0xdc21e8c4570272) (w 0x134449043d588ae 0x20c45cb81b6881b 0x10a621f8a6e8823 0x10d627d84791241)))))) (q (q (q (q (q (w 0x2d5221cc24b0ee5 0xd7c60c443b8ad6 0x96412e834f09ca 0x111e06d869486bf) (w 0x118c2ac891d1261 0xdc456a8b3088f3 0x125450f824088f7 0x1f5c68787848483)) (q (w 0x6c430587fd0aa2 0xe2c24e87fd0dce 0x13944bf447f943e 0x27fa246c92d0ba6) (w 0x14bc00384670902 0xa7c4ad82188903 0x2f5c0c281b2891f 0x2cec1f581ff091e))) (q (q (w 0x2bf422c847b06d6 0x11fc24080090a5e 0x123e22c84948367 0x6ca23dcad508f6) (w 0x165400483eb1a66 0x11fc240847b0a5e 0x2cf441b80a28367 0xfae211890d186e)) (q (w 0x34e40ed82a9011a 0x2f5c0c483550432 0x76e3b9852f034a 0x1ec11c88430c79) (w 0xb2415486530f4a 0x2f9c2ec818b04fa 0x6cc0ed8185051e 0x12c48c87730b2a)))) (q (q (q (w 0x80450083f114ea 0x13c02981ff03f2 0xdbc23f84810012 0x14bc23d8b3b03ba) (w 0x26b40c441b3834a 0xfaa0edc52f1356 0x7240e6808d1452 0x14bc0d281890876)) (q (w 0x220c35d8788811b 0x7242d78c448393 0x2dfc4f488b7177a 0x28f42ec85511512) (w 0x113404681850bd6 0x16541f881db15fa 0x24642c087730b16 0x7fc0fc8201104a))) (q (q (w 0x1c47a804b078a 0x14bc23d8b3b03ba 0x307a025c1b3034a 0x12c004824108ce) (w 0x20a2025c47f0366 0x12c6198aed1146 0x14bc23f847b1676 0x31d42ea849a8097)) (q (w 0x318a046ca1f0716 0x2a8a0d9c7c90d12 0x8d20e4c7a119fe 0x736129851500f6) (w 0x1cc30e41db8392 0xc744ea407380f2 0x2b14039823903ba 0x4a413980990556))))) (q (q (q (q (w 0x1f4461182db05ae 0x7240ed878106c2 0x147444680a50c5e 0x2092039c1b30686) (w 0x336c0a740798186 0x17a42ed41db82a6 0x86642589d883f3 0x204a120c3071471)) (q (w 0x10740ec82a9994e 0x14642e9892d0c66 0x204c1c98ab28593 0x30e463f43618a26) (w 0xb64323814e878b 0x10765958a0487d7 0x11fc010838b0dcd 0x10ee468881a8043))) (q (q (w 0x208223dc3851539 0x3ca23fc10b0972 0x12cc0ba89a103ae 0x14459641d7816e) (w 0x8061008abd0a5e 0x1afc319822d1139 0x1d943c8851916e2 0x2eb2116c2b30faa)) (q (w 0x14c41d2881d07de 0x2a4414894316a6 0x1dca057c0b1015e 0x34c49042b388da) (w 0x11b629487c6874b 0x27b2041c0830975 0xe8c55b4481889a 0x34c4d081d70072)))) (q (q (q (w 0x28c13f83ea8073 0xa6c44c41d78f22 0x34c24a44bb81a2 0x2260448940897f) (w 0x1432268cac913c9 0x2762272c50f0d1a 0x36c41644fb8ff2 0x8760c3821c89fb)) (q (w 0x13fe0858a9712dd 0x70e25c84b30385 0x544190c32106c9 0x145431986910cd6) (w 0xf2457d45098a32 0x148e1c288528a27 0x1c2c3dc82410e91 0x90624e8a43095e))) (q (q (w 0x15362a58b450f15 0xc03e86150fad 0x90424a80c30a9a 0x146428a86cb0d22) (w 0x115c682815908ae 0x104c20c88f10862 0x148c4928261132a 0x15c42cd42418792)) (q (w 0x90408c8afa8a47 0x258c5f242418792 0x904366822c8a9b 0x22dc2a6877301f6) (w 0x10f4031808e8483 0x55c4c88725121e 0xf2457d80490482 0x12408985128093))))))) (q (q (q (q (q (q (w 0x12408c85128093 0xc0278ad68093 0x2bec02483c91036 0x1a444840638792) (w 0x5640b38731166e 0x30c0c388c904c2 0x280c4908273053e 0x1e1441184631396)) (q (w 0x2eb42998aa107e2 0xf240038a230b0e 0x3ec03187730092 0x144c08c8113009e) (w 0x1aa42fc873282cf 0x14643198a250e6a 0x26540ac83730c62 0x1241e48261082e))) (q (q (w 0x144c08c811301f6 0x18c3b981670a62 0x59c298863082b3 0x90602485130232) (w 0x310c3ab8a9f0ee9 0x145431a811301f6 0x59c02485130232 0x17e2130c0630ee6)) (q (w 0x64c31585550d46 0x34943c8878d1a3a 0x1d8c1a486de853f 0x984065829f0f1e) (w 0x18cc36a8151001e 0x90428c80a50a96 0x44c07d803d07fa 0x59c0ac80630ee6)))) (q (q (q (w 0x12602485130232 0x144c024811313c9 0x22024c3c91036 0x1362031c049192e) (w 0xa74318415988c6 0x90601483ec82cf 0x1cf2130cb2f0811 0x27940b28ac91a4e)) (q (w 0x55c0b087550966 0xa7e618836f06d6 0x29c1b883830011 0x2d941b843c9817a) (w 0x12541e48b7701e2 0x27940b487bb156e 0x5843aa87ff02ae 0x1d5214fcc73053e))) (q (q (w 0x2cbc3f743c982c2 0x8340f443ed8e26 0x8361d88bf30aee 0x148a1f8caef17b5) (w 0x80c30a81830caa 0x1654651888b184a 0x80e1de836b0862 0x2f7c2e780fb1649)) (q (w 0x1452204c7970396 0x185c59c4513846a 0xe7c1a983510312 0x28cc60a88c51436) (w 0x255c50d45238112 0x6240fb82170a62 0xc44184830d17ae 0x1d543dd80890a46))))) (q (q (q (q (w 0xa640b0816913ca 0x8165208204842f 0x2dba184c4090ee5 0x14c414c830903de) (w 0x1452186c79717f2 0x81429881ad0496 0x1e5c5fc82f1061a 0xce44808b5a840b)) (q (w 0xa64204877303fa 0x72a102c2050f2e 0x190c0a8894514a6 0x86c07d83630d12) (w 0x7dc52b89410686 0xc2618d8308861b 0xa6460a897905d1 0x2edc24285dc8813))) (q (q (w 0xd9412389450a62 0x190c3d788a90d12 0x240a785850c8a 0xd0c4a0894901f6) (w 0x102461680c30fce 0xc2414c8c1505d2 0x1ebc5db84848a47 0x225c0d5893d1222)) (q (w 0x1a2406186b911ca 0xd0c07d83630d8a 0x7bc18683391282 0x814185830f0312) (w 0xc6c1fe852305e2 0x85c0e583090532 0x85e30c87d2840b 0x622184c1ad133d)))) (q (q (q (w 0x2dac12182ed03a2 0xbb40d5800316ba 0x3362186c1ab1062 0xd1c3aa814f0606) (w 0xc0c30b8bd48607 0x1a243268715142a 0x91c00587c90a2a 0xc3406a80c30486)) (q (w 0x3541e481ab1062 0x2d0c1164303861a 0xc36293884c845b 0x17ec29388ed0489) (w 0xc3465b436383fe 0xc361b180090536 0x152a1d9c3b31525 0x75a168c66705a2))) (q (q (w 0x1b7c3c241d780f2 0xc5425e80f8890b 0x7e623081f881f3 0x325218ac41f114d) (w 0x12cc5e642118422 0x12f62c58c9488c3 0x2352291c9e30f01 0xd9c58282af0736)) (q (w 0xe6e34486c706ca 0x35122a6cce31615 0xaa22aac90510e6 0x18cc36581d90a0e) (w 0xb4c27d81508553 0x146431980e10c82 0x101c1ee898089f7 0x106e28c86ad0836)))))) (q (q (q (q (q (w 0x16cc2d882130735 0xa1417f89f48acb 0x1dc1ba840a850b 0xe4c30e881285ff) (w 0x131c20284070026 0x33a202c1d90206 0x1fc403b80cf8c42 0x226a205c1d910a2)) (q (w 0x76465382c9093e 0x29b22b5c5190c66 0x21841a28347037a 0x1dca2b9cd450252) (w 0xe2c2a74577964a 0xa4160454f8362 0x43c485457d81ae 0x17ac2ed458188ca))) (q (q (w 0xadc2ed4295852a 0x297c3b942b78586 0x160e31086a08587 0x162e69f8d0b12a9) (w 0x16563c986390929 0x137c5bf84570911 0x2094030810a8913 0x12dc06b803080c3)) (q (w 0x165e1e18a708063 0x250a2cdca351a59 0x296c3ff459d8ffe 0x13222d4c94308c6) (w 0x74c22744c98806 0x12cc498847919ee 0x2e6448f8c070006 0x1ffa0e9c46313ca)))) (q (q (q (w 0x74c43688570482 0x74e60381571046 0x2ff451a84b710d9 0x74e4f28c0703a6) (w 0x21b44c888b31469 0xe0c06b8ab68483 0x9042788939121e 0x24c402f808a8483)) (q (w 0x12cc487844f99ee 0x11e60ab82410a4a 0xb1602f82c509f1 0x34343c2837f0f2d) (w 0x4544b2801b0936 0x9140ee82c501f6 0x23c10e826f0312 0x17c23c802b003a))) (q (q (w 0x12c4498890f19ee 0x186429284b30956 0x74e12081d302ae 0x21b406b8003053d) (w 0x23720e9c1d30483 0x1741b881890706 0x55c4da405d80be 0x14944598ac8853f)) (q (w 0x11e60ab829f10ae 0x1494564802d0115 0x55c23c886d19ee 0x29bc23583a888f3) (w 0x269c1c1802d075a 0x33dc29284f71592 0x74c002815710da 0x2b2409b8030805b))))) (q (q (q (q (w 0x2f402e40318a4a 0xa42be80f701e2 0xb406b803110ae 0x1652016c15708f2) (w 0x243c39280d70052 0xb60028157005a 0x26443ff805f053d 0xc601684b310ae)) (q (w 0x55c436844f0059 0xfea02ec031121e 0x33c441883d718da 0x8741378189058a) (w 0x174015801d011e 0x2ff402f861914de 0x33dc25584b11262 0xb4018886d121e))) (q (q (w 0x76001815703a6 0x7c67b8ab710ad 0x24bc5c3402b8036 0x6c015802910da) (w 0x85200dc01d003e 0xae121824503a2 0xac3b98b3d1991 0x106455b8373004a)) (q (w 0x48440382c101ee 0x35c07880bd170e 0x7400d81570966 0x35c25985950792) (w 0x6c00281570792 0x2ec697401b8482 0x7602b83370286 0x19a016c01b0011)))) (q (q (q (w 0x2cfc3938773167a 0x34bc1aa854701b2 0x50c1d3839d10ce 0x1345c380bb0892) (w 0x115c04383e700a6 0x12cc29285f709b6 0x44c0ac85350036 0x13c45c581570c32)) (q (w 0xc6618802d0092 0x4fc05f847d0bed 0x2e2c0188cf700ae 0x55c278802d0226) (w 0x12fa016c9e51862 0xc6232890f0966 0x119401884f10fb9 0x42a016cc31005a))) (q (q (w 0x34043cf4031893a 0x1e1c68586aa80bb 0x17407d8c3b110a 0xdcc1c688b50ee6) (w 0xd0c00d80d90932 0x13dc0ab80bd023e 0xcc18b4067805a 0x1e1a043c0f301e2)) (q (w 0x17461d88851566 0x162c22c849306e6 0x1763c280fb0036 0xd5404282bf08c1) (w 0x2f419b8bc717ca 0x1dca05fcb8709ee 0x21c06180bf00ba 0xd0c027858700ce))))))))) (q (q (q (q (q (q (q (q (w 0x33d408f83370446 0x55c27b8617017a 0x110c2228419005a 0x11044988b87000e) (w 0x1d52003c9e50792 0x240b08b871186 0x30c463980070036 0x6b41318242800f)) (q (w 0x974312405d8a9a 0x1c21e8c7280cf 0xec24940079862 0x2fe48a837b010f) (w 0x12cc079c5251592 0x55c67b88570e4a 0x149405f84d081ef 0x1dca05fc00702ae))) (q (q (w 0x2fc6184121981e 0xd1c4d189f0817f 0x14a464a82ab031a 0x78c19685f91876) (w 0x145c440886b14f6 0x4de08480a50daa 0x149c4d182030385 0xdcc09b83bd14d6)) (q (w 0xb44b38a1d1376 0x3dc02c800907b2 0x12dc2578371000e 0x1dcc05286d50036) (w 0x2fc25988bd02c6 0x21ac6818c68826f 0x19ac09b8785150a 0x28740ab87730a2a)))) (q (q (q (w 0x12bc1b8805f117a 0x264400380f7096e 0x186a09bc0bf0966 0x55c09b808f04d6) (w 0x12dc257837100be 0x12cc4c8800701ee 0x1af43f64137817e 0x2c409f851909be)) (q (w 0x122c0aa8009016e 0xdc402f8137089a 0x12dc4c88a1d12ce 0x55c05f84b3095e) (w 0x1c07b802d0036 0x10cc49880f2817f 0x3dc05f886d121e 0x2205fc00702ae))) (q (q (w 0x1dca045c08b00ae 0x27742fd83af1736 0x22c403800915ee 0xe8c35686bd187a) (w 0x2df44fb851906e6 0x137c404813906d6 0x55c25985250c32 0x2fc003802d0036)) (q (w 0x22e61885330792 0x30c2079c0d316a5 0xf240458037134a 0x1c0168157017e) (w 0xdc40588cf28117 0x34c05b88c3092a 0x47c697808e817f 0x3941228ad300ae))))) (q (q (q (q (w 0xe342fe8499036e 0x23c00e8971009e 0xb467c8033006a 0x15c30a886d0972) (w 0x215c4c8801b0012 0x55c003808b0c2e 0x120c074856e803b 0x33e41b884350066)) (q (w 0x7449f81a900b2 0x2644016801b0012 0x185c43684b910ae 0x22c30a8157000e) (w 0x2fc1f487f4803b 0x12645bb8371071a 0x7406980b71186 0x21b44c888570972))) (q (q (w 0x6c0ab808b0c2e 0xce2598c30803b 0x149401b82a713c9 0x42c003802d02ae) (w 0xe8451f4007803a 0x3642fe8311057a 0x1e0038c30803b 0x1a016c26b0ee5)) (q (w 0x2b22003c3c90066 0x149407880b5006a 0x2e1c05880b3014e 0x55c06988c3092a) (w 0x6c00484b3000e 0xe400440339862 0x55c25980330e4a 0x6e1e48c310036)))) (q (q (q (w 0xcdc29280bd170d 0xcc28f8b748067 0x1c0ab811100ae 0x1cf461884b30036) (w 0x27940b081650eaa 0x6e1298512800f 0xce24c8b290935 0xc38b8389157d)) (q (w 0x152c517816e8073 0x1f04449856a8117 0x152a053c7c90d8e 0x1ab427184050ad6) (w 0x146425189810c66 0x5a43cf8745083e 0x1dc56140b58f8e 0x396061894281a7))) (q (q (w 0x17e2074c1030a95 0x2baa008c0110026 0x8ca009c045008e 0x9943b940f18382) (w 0x47e0f7877281ef 0x1dca09bccb90ee5 0x18243b9413996be 0x5561a388de827f)) (q (w 0x1dca0b0c34706c9 0x1a3c43141639912 0x4b6096877282df 0xfda0c6cb010ee5) (w 0x34dc3b941a9900a 0x70622e8a80836f 0x197a0e1cb7b0ee5 0xd744af41d18c52)))))) (q (q (q (q (q (w 0x31c20f7cc2f03a7 0x203c59342038ea2 0x34ea10ec5510c06 0x1d143df422384ca) (w 0x31ec39642338f3a 0x9160158b0a8483 0x912132cca90335 0x116a122c1ad0a9a)) (q (w 0x912137c98107fe 0x1e5a14fc54b0186 0xa9e3d7829f0212 0x1e543ba85070ad5) (w 0xaf628c86cb1126 0x1f2c1648ca706c1 0x146431981d90f06 0xc5e13f8572858b))) (q (q (w 0x9bc3eb82a90f09 0x146431981510a96 0x145c4548d210f76 0x127434c426f854e) (w 0xaa600b86f2854f 0x17841a285ff0339 0x1a7c562865d0aba 0x18ac30e86210dba)) (q (w 0x2e6a19bc24d002a 0x1a6c31483b9002e 0xc8e11c83230a56 0x2c1a15ec2bd0f15) (w 0x7643bf889b0762 0x34221aac5190c66 0x18cc137877300f6 0x18643d78c310a32)))) (q (q (q (w 0xe0e061804a84df 0x1f021cec61912cd 0x33b43b943a180f2 0x1e5a1d4c29f074f) (w 0x9be13787a50742 0x25415d834709a5 0x2a1a04ac61d0c52 0x1d5425787ff11e2)) (q (w 0xa1c3698670875b 0xe145e788b4850f 0x9be13787ae87cf 0x299424e818b0439) (w 0x21a210ec10b162a 0x186461843e98c32 0x1682137c26f07ff 0x9b621f826b04da))) (q (q (w 0x4242bb8109053d 0x91403688b48867 0x78c1db8ce080db 0x10d60848b24876f) (w 0x1106592829f0ee5 0x974221cca70c49 0x1f041a383450082 0x199c29088470bca)) (q (w 0x4243c187d104fe 0x29c25182c8888b 0xb2612e8274814f 0x11263cb84330f49) (w 0x4a2227c26f0fa5 0x12141a387850592 0x113c2f2807100ee 0x11243cb8109088a))))) (q (q (q (q (w 0xb263d787a504de 0x111612f842b0995 0x1d0c5ea8d130019 0x1464319863f00c2) (w 0x1dca006c5150d22 0x30c0a6801b048a 0x152a006c107001a 0x1e2c006824580f2)) (q (w 0x9c463f400d8f22 0x1dcc17881ad197a 0x1e443958c7b197e 0x11862bf88b488b7) (w 0x11ae5d782030a6a 0x2f540bc8c9d116d 0x116c23587731546 0x1e4428a869110c6))) (q (q (w 0xb241378789001a 0x206c1e5894c801b 0x78c46f445b904a 0xb241d0800c83c7) (w 0x308c0eb400d8f5e 0x34164826f0f02 0x2d1c2d5878a83af 0x12741d0846b8f2a)) (q (w 0x75c00682c90216 0x11ae018846a83af 0x1de417d80310b55 0x75c3d687ab0f4e) (w 0x93c00682c904de 0x1f02006c0070592 0xe6c2d940a7814e 0x14bc64341d7883e)))) (q (q (q (w 0x1e8c21987948593 0x193435684048737 0x145428c87451302 0x10cc3c5841f0882) (w 0x1a6c1db86d28867 0xc141a381811906 0x1b34129806f0602 0x1adc3b9866b1546)) (q (w 0x1e6c2f2829f0a2a 0xe6c21987871802 0x1cba1cdc2cd0a6e 0x30843b980d900ba) (w 0x1e643a2885916ce 0xe6c3d3897f0f5a 0x127c155835e80bb 0xaf409489d90a1a))) (q (q (w 0x1e2c3ba87950e8a 0xe0c16242bd968e 0xd5459980b4858b 0x141c0258495089a) (w 0x2e3c24e8473058a 0x1dc08487450d6e 0x1b1c3e080c30bca 0x2d628c86bd0f92)) (q (w 0x329c1a3834500cd 0x192c3bd89d9142a 0x17943e08071016a 0x34227805d057a) (w 0xed431d406784de 0x32c35986bd0f3e 0x146465f800f0706 0x1e1c2f287c10d6e))))))) (q (q (q (q (q (q (w 0x33fc2d584a3093e 0x1e8c3cd87770392 0x113c02e80671802 0x1742033c26f001a) (w 0xd2424c86c106e6 0x1274251849f0186 0x260467589d90d5a 0xbec3c485190e8a)) (q (w 0x1eb43d3877912fe 0x9bc02e80670f32 0x11243d7405d889e 0x66c06681d080cf) (w 0x97467086270a1a 0x351436483b104b2 0x1dd45a3878f0252 0x76433e86910f2a))) (q (q (w 0x115205ac5150c9a 0x3384237862b0d6a 0xec4599850b057b 0x4242f280770f9a) (w 0x145432681d9016a 0x1ebc3d285190d7a 0x113c02e81a500ce 0x42a02ec00d0a6e)) (q (w 0x1a9458340b588f6 0x109421384e11026 0x2164496807500de 0xc416487730036) (w 0x15d41fe87950f16 0xb261c187c0858b 0x82c2bc42c5858a 0x195c31685a70a5a)))) (q (q (q (w 0x226c34f82b110c6 0x138434887090dc2 0xc041828425084e 0x24b428a87c90a2e) (w 0xc43c785ab0ba6 0xe8429b87950f16 0x3413787d3058a 0x1ebc02e824f00ba)) (q (w 0x1843f4843a8563 0x1e4201cc039104a 0xac402e826f08d6 0xb22162c00d034a) (w 0x231a006c2c5001a 0x9bc08583850072 0x93c00682b100ba 0x1e4675400d80ba))) (q (q (w 0x1e243d6877905f6 0x1c02e82b1001a 0xe6123823e801b 0x1c6202ec07b0f49) (w 0x11040358c1d13ce 0x1ab43c3878b0e56 0x203442e406b8a32 0xf140ff80090b76)) (q (w 0x92c17888b50486 0xc8a03cc515035a 0x1ab40828101066e 0x145433584cd0a32) (w 0x106c5928249049a 0x1cb439d82438a0e 0x2cf428482510e62 0x1bdc03580790ee6))))) (q (q (q (q (w 0x14dc3e485170d8e 0x16940068575098a 0x1b1c12187a480d7 0x19ac34883210f92) (w 0x1e602e87bb0a2a 0x1f5c18487730752 0x1ac28b86f70f2e 0x15d400684c50a6e)) (q (w 0x4a43c2406b8b4a 0x7aa125c7d70487 0x1ab415341eb969a 0x145428c85d30c9a) (w 0x14ac46d819a849f 0x13a424a42518cbe 0x1a9c24e8a1f04df 0x944314803d020a))) (q (q (w 0x140406180cb019a 0x9fc17d825704b6 0x3429b87850e7a 0x1ac3cb824b0fae) (w 0x96e3d287fb0aea 0x1e2153cc7b0e75 0x1e659285170dee 0x1eec12d82a70482)) (q (w 0x3426285370f2e 0x29c2120c5a50aea 0x23ca113cb8b044e 0x28d411380fb047e) (w 0x62c061876b083a 0x19fc4308c2f0e22 0x9fc1b386890ce6 0x2a64593422785f6)))) (q (q (q (w 0xd1c1a28a6d037a 0x96e17d807f0b4a 0x6f4104862904a1 0x21846178327002a) (w 0x351434486730cfe 0x14dc082810104b6 0x94617d827f0aea 0x544479807103d5)) (q (w 0x19ec33a86331102 0x33453681bd164e 0xfac1a383450196 0x15d411382510aaa) (w 0x1dcc135807f0b4a 0x1e43c282fb04fe 0x1e5c3eb8575098a 0x342d2806b0482))) (q (q (w 0x80a035c7a50a6e 0x89e03d877308c2 0x28ea0ebc6ef03ad 0x1a7c2a5809b0bc2) (w 0x18943168c9f0c3a 0x1d403783470dee 0xc041828425084e 0x216400d86cd0a2e)) (q (w 0x107c42c42419546 0x1ae035861a84a3 0xd1c1a2825d04c9 0x1ac0af800c84b7) (w 0x9744cb406b8c36 0x57e42384cd04b2 0x586344816103ad 0x2eea0ebc64b13b1)))))) (q (q (q (q (q (w 0xb8c4e68b5511ea 0x14bc02580211052 0x2a4411d806284cb 0x18a153c3c704d7) (w 0xa9c03542b19522 0xa9e30c806b801a 0x1e943b580fd0881 0x22d2162c00d09e2)) (q (w 0xe9c1818009009e 0xb1426d8adb01f6 0x13e006806b0f2e 0x2411e8c8d0789) (w 0x80c0d683030afe 0xb165ee8508847b 0x1ac113823d0ee6 0x3402783cd054e))) (q (q (w 0x21da027c7a50f2e 0xe043b5849901fa 0x3449c84f11236 0x3f42aa8784844f) (w 0x9ba11ec76b116e 0x2b8455b84b30716 0x2e2c17d8a8b0186 0x34035823d0f0a)) (q (w 0x1f5c0358797044e 0xa04669404f809e 0x13c132800c844f 0x8f42978630847b) (w 0x29da027c00d009e 0xf1c15889391112 0x1c006806b009e 0x1e9403d82de809f)))) (q (q (q (w 0x18cc1238cbd0ee6 0x1ae45b85190e2a 0x1e1c3c58b890f21 0x3f44828784847b) (w 0x14544ec8635199a 0x1ac137c797116e 0x13c29a89f880d7 0x1f4c5c787ba854f)) (q (w 0xa9c3e486c70f4a 0x137c006806b146a 0x165c1ea406b9862 0x3432153c11309b2) (w 0x14c10342b18922 0x7440ce4053916a 0x40442a81bd002a 0x1ec2af88eb020a))) (q (q (w 0xb3429b80790882 0x563d285150cd6 0x3ec158805309ad 0x1dcc14f8987035a) (w 0x169426287d7002a 0x13c006806b0a6a 0x9fc38840158f2e 0x1e63ca87830ed2)) (q (w 0x93a0cecd450f09 0xc5c3c241d18842 0x4140808336840f 0x157c4758b250836) (w 0x141c0e8820700f6 0x18bc3e486c70d12 0x90c28a866b014a 0x1f343eb87970f76))))) (q (q (q (q (w 0x542d285370f4a 0x20040b04015809e 0x1f443b8807b04a6 0x1dcc3d187950f72) (w 0x1e2c128879083a3 0xcdc475424f8f0e 0x41408082530f8e 0x157c28385090836)) (q (w 0x19ac29b807b0882 0x9463e486c70a2a 0x90612882410f41 0x1ed4128cc5b0035) (w 0x1dcc0e8824f0482 0x13c29a85370406 0xa9c0044203802a 0x125424c84650702))) (q (q (w 0x12740618241903e 0x74461a807902be 0x1e8c3ca87830fa2 0x145431a85350a6e) (w 0x139c1a58a7883a3 0x136c02b83d2854f 0x5cc44283d90286 0x207c15387590d82)) (q (w 0x11cc3b9872b0686 0x2e5422281291a8a 0x347c11e824f0a0e 0x1e1c3c587910eea) (w 0x1b1c3448535098a 0x2c940cd40578f92 0x6f4312865b193e 0x2c9c1a38345019a)))) (q (q (q (w 0x148c0948d4519d6 0x1a243d087811846 0x8f6052862f0f92 0x93e1f289770ba1) (w 0x93c13781250d81 0x141c5c7874508e6 0x1b1c29a800d098a 0x146435687c90dde)) (q (w 0x93e29b804f047a 0x32841b3827f04b5 0x93c67f87770392 0x29431787c90d12) (w 0x3512127c537047a 0x1b24094827f04b6 0x8f4127877b0c96 0x1a2431781d100ae))) (q (q (w 0x5410187c9014a 0x1ac027800d0a6e 0x111c0044015800e 0x14d400a83690092) (w 0xe6202bc00d009e 0x143c38f820f0bc6 0x2d1c2e981291a8a 0x14dc3c580310eea)) (q (w 0x1e1417d821c8063 0x145434880570062 0x13c29a85a50fae 0x1dc40aa4031802a) (w 0x15e15787730f2a 0x13c29a80311041 0xf140044015802a 0x30c400a4031835a)))))))) (q (q (q (q (q (q (w 0x118c4a6896e802b 0xb44071406b8092 0x1f2434480fd0692 0x137c07d815881c7) (w 0x25bc061892d0a96 0x7460858463093a 0x364004811315d9 0x2e4415b831909fa)) (q (w 0x44e23189d70282 0x2a540a0c5f70011 0x12740d487f68407 0x13d449486870186) (w 0x80c26f8a3509e6 0x1cfa0d4c46313ae 0x3f41838aed01b2 0x22dc22089d901f6))) (q (q (w 0x1e5c3eb8015001a 0x1d6c14f8cc08407 0x13c101879f1682 0x34441fb42038f2e) (w 0x56436380d909be 0x6a443e87c915da 0x13c10181130ee6 0x54006846313ae)) (q (w 0x107c3e941138f76 0x80e12988ee8353 0x44e61881130c35 0x141c24e86d90e3d) (w 0xd1436589430f4a 0x32845e8820f0186 0x1e1417d824319d6 0x8f60668152843b)))) (q (q (q (w 0x1e5c2d285370439 0x44c3eb8015001a 0x1274072424f8f76 0x87417d85ab19d6) (w 0x3429b87970f0a 0x39608987d7002a 0x18c431485270765 0x32c37083450302)) (q (w 0x276412c825d019a 0x1ed4423815f0a2e 0x1e2c3cd877b0c96 0x3412780e50f66) (w 0x30c40898015009e 0x394035800c81cb 0x30c272406b802a 0x118c24e82fb12de))) (q (q (w 0x3400a810b0f0a 0x5603580e50fae 0x1ae26680d30a95 0x6a069c6190029) (w 0x2b12072c7911a16 0x44e0a88321193e 0x13b4277891b0d0d 0x1e945a18440843b)) (q (w 0x1a2427888b710c6 0x14c26d424f8f92 0x96e0d6829f01f6 0x1dcc072805d0589) (w 0x13c30c824f04b6 0x93e003800d002a 0x93c05ac5350169 0x1cf2137c0d3009e))))) (q (q (q (q (w 0xdf420a429f887a 0x93c00a88891272 0x218c11642a7801a 0x1f2412d86890ee6) (w 0x3402780d3054e 0x31f4004422d916e 0xd1c65542b78e86 0xabc02b8307056e)) (q (w 0x218c129883d05e2 0x1a2433587730fa6 0x14dc3e4851504b6 0x8b454a8049059a) (w 0x9bc127804f054e 0x2202bc0d3001a 0x13c454a829f0e2e 0x15c4f281650092))) (q (q (w 0x54006824f04de 0x152c113878680af 0x494545850d099a 0x22dc0ce807882cb) (w 0x2b84259824080f3 0xbec3b981650186 0x13c43c287d70d92 0x1a2431a87d300f2)) (q (w 0x14d406987c90a2a 0x54027800d098a 0x12cc4a1407980ae 0xbec67580c315c2) (w 0x1e43cb87850fae 0x15e02b8015001a 0x208203cc7611045 0x13c02b853501a6)))) (q (q (q (w 0x42c10e807881a7 0x15c00a800d01a6 0x23343d3400d800e 0x15e5ec807c802b) (w 0xcb41bf823f0ee5 0x145431a827f0212 0x34e5e2807c80f3 0xf840c582f107d9)) (q (w 0x2f644888a311a1a 0x62c320812682cb 0x1b5401983730fde 0x2b340674127814a) (w 0x14cc02b8cdc844f 0xebc670863a845b 0x8a44698417007a 0x14a4097423f87fa))) (q (q (w 0x78e0f187bc8483 0x1dcc2d980390af5 0x1e6c12884010806 0x44a127c7c90dde) (w 0x1ec0828101044e 0x15c3b98be3164a 0xb3433585190c66 0x1a2428a807d0016)) (q (w 0x15e3eb87a50f92 0x29b43128c9f13a5 0xd1c0cb81bd0326 0x9fc6a28861068a) (w 0x1f5c12187c50f0a 0x16943cb80570f4a 0x146431987c90d12 0x1eec00680a50c5e)))))) (q (q (q (q (q (w 0x1044dc844280af 0x35144798345068e 0x1f0406982430f0a 0x1a243d78d211a12) (w 0x18bc28c86330f92 0x41628a8635014a 0x95c1a280cd1961 0x35140f788f30576)) (q (w 0x90c0ee8785040e 0xf1c11682290b12 0x1f5c3cb810519ba 0x1f2434485750a66) (w 0x145431a80a50c5e 0x15c2d287bb001a 0x164a02bc7bb1a9e 0x327c28486e50492))) (q (q (w 0x104a082cb2500f6 0xebc08287a5087e 0x2e74575873d07be 0x14143b98d2918f6) (w 0x14a42d2807d0016 0x145c37087c50f9a 0x1e435a84528017 0x62c06584710c5a)) (q (w 0x17342e48345068e 0x2c9c2ad82470a1a 0x90c13f82fb1a8a 0x1b5437c800b0f0a) (w 0x14a405286910cfa 0x1f143eb87cd0a2a 0x2e00680570f2e 0x1e624e85fd1089)))) (q (q (q (w 0x1d5401480d5004d 0x1f403c8603060e 0x293203ccbe90fae 0x14342e685ab0186) (w 0x1e43c2827f05f6 0x268c39e818b06e6 0x1f4c29484451a32 0x1c243e287d70f9a)) (q (w 0x29437c86d50f92 0x15c00687970016 0x330c575400b8f76 0x1c142f3831d0af2) (w 0xd141a3862d0dd6 0xfc202bc0a50df2 0x285402b81c5037a 0x18a202bc52913b2))) (q (q (w 0x544575800f0086 0xa0c18f831d0a96 0x18b40c087050bce 0x14643198345068e) (w 0x30ba021c0a50df2 0x1864005407995c2 0x16cc10983e2820b 0xc04182835d1726)) (q (w 0x49c0b241138aa6 0x2444f80db1a12 0x18cc03c87850606 0x29436a862f0a32) (w 0x17ec24e87c50f2e 0x1f24344883d0ee6 0x2b240a340798a66 0x34405b808316ee))))) (q (q (q (q (w 0x20e0bb83030012 0x65c3208c9f02a1 0x1e40418785164e 0x1dcc39e86250bf6) (w 0x20f465f825d093a 0xd1c0898a1502e2 0x14cc1a188b7068a 0x18cc3e486ef0d12)) (q (w 0x1e5c052862f0a32 0x1e62ba87d30f8a 0x9cc64988490011 0x1dcc32887550606) (w 0xc1c18282470f0a 0x351436682f10602 0x15d403c89d90e2a 0x1f2434487d70016))) (q (q (w 0x1e5c00685150c6a 0x10b203cc1050fa6 0xe440cc8b2502ba 0x1ac432e8c9f0b1a) (w 0x193c3128b930b66 0xbec182835d0c5a 0x145433587c90dde 0xd1400c87cd0fa6)) (q (w 0x16b2041c797068e 0x1a7a05bc3db0b1a 0x300c53c84750726 0xd140418a1502e2) (w 0x34643cb87c90e12 0x1f143e685291346 0x20e3e980a50daa 0xc04182825917dd)))) (q (q (q (w 0x276438a8d450d9a 0x268c00c80b70106 0x1e43e685291a32 0x1b843e287d317d2) (w 0x145c34486ef0daa 0x144400687c9014a 0x2e08287d70016 0x2b2c24f869d0dd1)) (q (w 0x260449683db072e 0x107c2028b8e80f3 0xe9450b80088107 0x26fc4228c5d0a62) (w 0x24ac26f84f3125a 0x3ec288846302b2 0x41630c87ba816f 0x1e5c07e876b016e))) (q (q (w 0x2de006800b1a42 0x562089cce705d9 0x1dac6a787bb09e2 0x34843cb80fd016e) (w 0x2bb205bc0fb0016 0x22b41b840fd8186 0xa3c01541479056 0x3740d58b7305da)) (w 0x97412c827482bb 0xc920b2c84700e2 0x145465f8065194e 0x1778a96))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(3,33),(5,136351925035040),(6,16644890810),(8,517972787932028935),(9,58830448975883),(10,70730425570698803507068954),(13,62125561348110),(14,616566683083127464639046238323),(16,129208119517298),(21,101716906598566),(22,132503030603822),(23,6752269527285920596103),(24,571984519989683841333472575603),(25,13893157014),(27,121510666289266),(28,96218407903275),(29,14161666199),(33,297140369993849804640953368608),(36,14698537099),(37,129208119640178),(39,136355214319802),(41,70730683757550851753107622),(43,7342529416892083051269769405071392),(44,936862535705043083),(46,13824811023),(48,15503843481),(49,1058466873409659014),(51,8523377660034761023520),(53,1842015682263515158),(54,129208119910575),(57,74962256289203565623631904),(60,60150021258161001077572885187320447008),(62,1035928528602734689),(64,109412029908202684592807978),(65,58492806847479776270408966350062223387),(67,118761148956823),(68,842273747042017394),(69,972828103154073626),(70,8855477585310865481842),(74,792318197325546644250522894342),(78,13651108582383788711955),(79,28110587807869520008265734),(81,1080983769819512859),(82,420),(83,36573585121563832947761184),(85,124259511984242),(86,1121499123834781831),(87,1035948321221533810),(90,9150666053128870813811),(91,136351924355099),(92,1080993118353334442),(95,544758906659244802677180358801),(103,1992356458997280227334),(105,1035941726030602337),(112,247724370401951767),(113,32439284269085),(114,8855364999162297180192),(115,1121499123834839191),(116,50029926727699),(117,124255217016946),(118,72846451511323793389117610),(120,1360118426701742121),(121,1035941174261735538),(122,7416487435122425118868),(123,132503030833198),(124,75263159303789047847223432),(126,120406858940439),(130,1974368),(133,15503917263),(137,6789226074074258546785),(141,132505044304017),(143,102815948431406),(144,132502560841774),(145,136904701501644),(147,512562490154963022890076995599),(148,66524144861216),(150,1441245343005392928),(151,7505377983706775189520537713655858),(152,1013430326843269318),(153,74962256262121486197055520),(155,8892172917275247042606),(156,102815948292142),(157,1085494517682266247),(158,1080993118353318027),(159,1121523314097201198),(160,8634067138824708964486),(163,116562125750417),(164,842269349062525062),(165,824256598410469415),(167,157232310468630),(168,157232310468622),(169,157232310435854),(170,50180425797706665224329715836525076522),(172,120960977158258),(174,100617059098738),(175,4169319977468205203478),(176,8356649896469834682729152777682976),(177,9150666051479267237934),(178,34155069255419537026834438),(179,1017933924523991154),(181,123151476981792),(182,53332421509149),(183,13024441748165763760160),(184,1080990362527006776),(187,34154331367629545348931599),(189,1085496714557874315),(191,111234457600773039487164461),(192,222104838832168),(198,129205166882862),(199,11437526317883373985814),(200,846779546564911218),(205,767611684168065468537604784168),(206,1441251944437350432),(207,100616656707630),(208,788223404620783751),(210,1058472921126355058),(212,131947905556559),(217,9150666024530091565088),(218,6936818045462168944774),(219,1058472918575366190),(220,32038784983802034270830602),(223,1612345298024603689),(224,1121520566727778418),(225,1058470170803527726),(227,8523220017003292156018),(228,74962256181103973447884832),(229,102816619053134),(230,62127708954656),(231,579423646312085170754906849436),(232,8523382164179311665184),(233,777461105199508220569635397678),(234,127006882013353),(235,9150593966938469662752),(236,1288079526508888075),(237,14943150779229098213398),(240,1085484072321990795),(241,411099983824577139094696388581190034382892),(244,17531121683048928624328710),(245,32038231518424478720802822),(248,1117019163707097185),(252,1121513417150193778),(256,8855495628299160346738),(257,34154368279140338688589850),(258,12550856818),(262,60149737269758787654810196241998233606),(264,34760565381062160053256230),(266,98967926169768),(267,1843312),(268,824191721117319194),(270,1040455223813562482),(271,1080993117078151307),(272,119311240388743),(273,132503701938349),(274,132506654728361),(281,72544035606949261717733408),(282,1950085030084870158),(285,127008425763018),(286,1288059732145324039),(287,38884340954569409895577405924059504646),(288,7505377983706775189522187048247346),(289,100063678693408),(290,127007484805146),(293,136351656050720),(295,4036739808165792000743809577095825676849905679),(298,224851805790218),(304,12323100630115722846222),(305,98967926202513),(306,1058472920723415154),(308,8264825944945488822298),(309,1058472920723611850),(310,596757828733772546174040121489),(312,131953543487632),(314,146093548989188213653976989702),(316,569516195771272647961903939699),(317,96768433111086),(318,136355885252797),(322,792374110107909430037184716818),(323,34456378341592113434738703),(324,6287829244992428595538186706436102),(326,101167352160403),(327,100617462112370),(329,102816485367922),(330,1121511768084078706),(332,102816619585650),(333,100617327632498),(334,124257364500594),(336,62476170258213150600719049684406378540),(337,129207314800794),(338,837769598262763635),(340,3357663246469174509575),(342,112443752355270242096283730),(344,7785422317698141175923),(345,6936818031165765992494),(348,103916131229862),(350,282278439840054003673600180230),(352,7969808679346279465096),(353,9150666051477992169518),(382,136901480038553),(383,1504258905692782599),(385,1058469619772547207),(390,59487983430843824204122642770574499910),(393,75264635128894884081279129),(394,66196436765371994835517454),(423,2250764014361208225820),(427,12685099164),(428,1080993118353580239),(432,117269752542751101043810383),(433,13208927198905067429958),(447,517946396431958042),(449,129208119345175),(462,132505781616673),(463,71031291813405979613388946),(464,1040445319483449376),(469,136355549880457),(470,8892389108751340716056),(484,1245217),(487,36574286124867380446691360),(488,1035948325114331290),(496,116010826260627),(499,8634116677870653202607),(500,132504976212001),(504,517972787999858726),(506,824256600089084042),(508,102816485187731),(511,1974305),(515,1504246261309063182),(516,846779546632380530),(517,708129208448485055769109266450),(518,995415927863992470),(519,116562125750471),(520,8671005645374336917638),(525,436892599731879950),(529,1080987069696835665),(532,132505043869831),(535,1013431426891776207),(538,409871000759820320),(540,1950149901875003424),(545,2029376059480614297610),(556,14295916658),(557,129208120107191),(558,120410819158130),(561,14698569842),(563,14161174642),(564,120410684416114),(566,8855491060922825105507),(571,7859263322892843270280),(575,8855477611153214087283),(576,1666456670857748530),(579,97318390079534),(580,73752740110732029506781277),(582,72543592885088743304986653),(583,118761551216754),(592,1837521980254421017),(595,75262532168530987465097330),(596,4427619444241717592088),(605,1121496922798055538),(606,1067416340786896938),(607,118761349914771),(608,14832836817),(609,1585320401323032608),(612,104575441073425443669098511),(614,2147663886),(615,8855274856800871374880),(637,6899883954540231524375),(639,8523377660582100615283),(643,12987052816778052313120),(644,265738769448304654),(646,30790016974870),(647,66528238829624),(649,26391433445390),(650,432),(651,416),(652,428),(653,981898528287678579),(654,424),(656,32438948806682),(661,8195009592078595304595239553302568),(663,129208120270962),(665,15436898419),(666,15705333875),(677,2147696662),(679,127008761110663),(684,1058466873409732722),(685,13208413748962376736809),(687,43433863675926),(688,15053083657681976754216),(689,136904835915888),(690,560846487607681651636061303842872865718304),(693,2454411749915450809180565459435543),(694,842274846687944858),(704,1058466322848129171),(705,179771359182854),(706,986391134678147211),(712,2250768520160596983833),(716,1058458625931321514),(717,8670956115675248304242),(718,986400478849056882),(720,596757828733772546724802691217),(724,1067473518478934130),(731,129207784317098),(732,11409866798),(738,7343088965789655503642497999257626),(739,1103511116020621519),(743,842273745968218226),(745,53332220182560),(748,134155586650226),(749,134154512908402),(750,124258908258418),(754,50031738748942),(755,112443752355270242096021554),(757,136905640812658),(758,9150643533480057020530),(760,1008909131271200861),(763,1053963273782313099),(764,517972787932479526),(771,7748465774756885626994),(775,136901479784562),(782,213856219643910),(784,216055242899462),(785,11812519982),(786,213308745809960),(787,34456636623030742931537938),(788,222652312666118),(789,224851335921670),(791,3449143),(792,1017933924792713330),(793,3514655),(794,3547451),(795,3579082725449796026397),(797,23575750664013640577925126),(800,3288653839),(801,3383583),(804,2951834876848168452113),(805,1117015865104793657),(806,3547423),(812,103366643826827),(816,3186987),(818,14905446625006609326090),(820,463901001343385614),(821,3547439),(822,1035948324644380819),(827,26391433527334),(830,3547447),(832,463901001410535438),(833,13208332681418425950255),(834,8043694750228364476572),(835,8523382169133691535474),(837,50033081049117),(840,3547457),(841,14497235079),(843,3252597),(846,222656742391880),(847,224306009833544),(854,3514703),(859,436899196801646618),(860,3383643),(862,3514715),(868,544997681010171936),(869,3514721),(870,62126433886240),(872,842272098311438490),(873,222654258888719),(874,3449191),(875,3481959),(879,517946946456313882),(880,3416427),(881,3481963),(886,1771099123350495248398),(889,409871001766641678),(891,3416435),(892,3449203),(893,3039585),(895,8634062628076712738963),(896,120960977428627),(901,1585320401054597152),(902,851283145722814619),(903,103916399558813),(906,4026925088),(907,127007553347719),(912,124259646742642),(924,4746628607068213612765908798103718),(928,136351656902713),(930,508960090113040416),(937,136349642858551),(947,1035930730847658123),(951,544997684231667760),(969,534854175943384603354314457224),(987,70730646958599258543751206),(992,50031738748950),(996,413),(999,824257699667894444),(1004,120411020378226),(1005,127558852403335),(1007,13893189713),(1008,13893189833),(1009,12766200861180407021594),(1013,9150621011627119288416),(1015,13208413754460270542886),(1016,1288079525166710806),(1017,103366643605651),(1019,1288072927291637782),(1021,9664323599),(1023,14564294809),(1025,193520556769360),(1029,11812552750),(1034,124259109585010),(1035,71032730812568866141888668),(1036,1040451924406165709),(1038,1058466873409683663),(1039,127008761045127),(1040,9150666051479267827827),(1041,120960977551474),(1042,15503843478),(1044,124259512238194),(1045,116562259992721),(1048,129205167055014),(1049,11142297321521979711530),(1052,13893214406),(1053,846779546565165170),(1054,1441214006924009504),(1055,120410416455815),(1056,12323397901226233946126),(1063,127008089776263),(1067,15033565217),(1068,4464621025927287398432),(1069,127005875372078),(1070,1044962120431952007),(1071,842271545871089778),(1072,1396182408629731366),(1074,136355885252793),(1077,128657893703713),(1078,15033630753),(1080,1288082823433101326),(1082,1044962122311065775),(1084,1504246261309030447),(1085,3481935),(1088,3416379),(1091,102814874558598),(1092,1013431426891784399),(1093,127007553347786),(1094,3481903),(1097,12986944727088460570656),(1098,96768768712843),(1100,1121496924475826326),(1101,213310893555784),(1103,120411020255379),(1104,29319734988387194905903110),(1109,1058472920119394418),(1111,8080516178031825715357),(1112,121508719665298),(1113,13490135175),(1114,127005875364010),(1115,12483526717),(1116,8634112177563386011744),(1119,102816149790859),(1120,1121499123901980838),(1122,842274297670213779),(1124,131957301846188),(1125,1080987070167130256),(1127,120410080493651),(1129,1053962173465280650),(1131,8634062630277010899082),(1132,8486484158686758821927),(1136,13893156945),(1137,102816753819802),(1138,842273746773524594),(1139,1918659564040838266886),(1140,32340684347767820887670790),(1144,132505379938511),(1146,129207784136843),(1148,11806461172968749006865),(1150,120410080764051),(1151,990912328639144083),(1153,11745444009),(1155,132505044328583),(1156,1058470171138973835),(1157,1058466323049865370),(1160,1035943376841785478),(1161,118761148981398),(1163,6936818041062712983666),(1165,123709890978009),(1167,14094229639),(1171,130872971697813208642543630),(1172,14094508182),(1173,120410617782426),(1174,53332488683552),(1177,115462613950599),(1178,6936818041063652671602),(1181,1914056233065988110),(1184,842273747041992818),(1185,120411019985010),(1187,175933739204640),(1189,9187559539074044993651),(1191,1035930730914758803),(1192,124807925784691),(1193,287),(1196,62129386946608),(1201,11878760480),(1204,481917599077490714),(1205,12683968544),(1207,127007687565462),(1209,1099002566443196530),(1210,6899911046515867697290),(1212,6936818045460558168178),(1213,1085494518957400233),(1214,8670987630975357657242),(1215,8855419053355559501905),(1216,53332488618016),(1217,3579082731498519478331),(1218,100616656593031),(1219,1040455772025577647),(1222,1013430322950365298),(1224,15033663521),(1225,129207314800775),(1228,9150638968851158327395),(1229,132503030800430),(1230,8486331036855090659496),(1233,13208413754460270772294),(1238,1121520564311597170),(1239,11807033199947459985440),(1240,1121516714007257202),(1243,1080992019110232231),(1246,1058466873409683661),(1247,1117016966630621298),(1248,2951834876848168452110),(1249,1117005966950203407),(1250,136901614207129),(1252,118761350283287),(1254,98416425255046),(1256,8634112156672665083962),(1260,4026990624),(1261,13577731441902855397424),(1262,1080993118353596618),(1266,1277985),(1268,16711385121),(1269,544757697290793403921059741836),(1271,1040450272990978183),(1272,4132561606655254822952),(1273,1747458235386396716),(1277,136904701657289),(1284,127558852821063),(1285,1085496717980950733),(1286,102816686727315),(1287,1630361895557636173),(1288,36271648864101102147436584),(1289,12416524334),(1290,3758489632),(1292,65289816507440175504367752),(1295,127008089751687),(1296,6899902032168378056819),(1298,1288055334098911249),(1299,409860005374984217),(1301,10268893322),(1304,69521278336081311319507059),(1305,842274297670320242),(1306,121510733349021),(1307,181974812164168),(1308,96722330548270654896406560),(1313,16711885004),(1314,71032730754029767500349595),(1315,1121523315976560841),(1316,6936818044912748806259),(1317,1058448728514551943),(1319,102816619479187),(1320,108203104088588605979025455),(1322,11806974655894640771104),(1324,1017933924591100018),(1325,130306826453197),(1326,986403230916870298),(1328,1121511768487010418),(1329,1080977165501472815),(1331,121502545084448),(1332,1058462474557808840),(1335,13960339591),(1337,1657386792527863825),(1338,129206576603275),(1340,224857711607857),(1341,1053956124540297330),(1343,96767157788718),(1345,136904366006386),(1346,129206509478033),(1350,17531416866987303042629638),(1351,8634062628074497851506),(1355,981904029939548275),(1357,127007485812883),(1360,130306356666570),(1361,62126165450784),(1366,8375664079363223412871),(1367,63779392602162),(1369,481935193277063238),(1370,119303521927200),(1371,123708346933398),(1372,1085496717980688557),(1373,71031291772857637833588850),(1376,13892763783),(1377,224854087524358),(1378,213308745850927),(1379,222657211752454),(1382,1441184319908610073),(1383,3099395317540793491503),(1384,102816485294234),(1387,1035927981598785670),(1388,109413152407687),(1389,120960977551507),(1391,71032730812578761746538634),(1392,10200997911),(1394,1121520564580032626),(1395,846779546028318867),(1396,10551947470166701637649),(1397,58830449360938),(1398,120406859235442),(1400,1121523865061097589),(1401,114363102445643),(1402,118760544723082),(1403,12766200861180407791708),(1404,950359589014364275),(1405,120410416431258),(1407,12987016787981905428497),(1409,124259512262770),(1410,12987016787981637378080),(1412,6899902034917157068915),(1415,8523413684433464967302),(1416,896279554946818086),(1418,127008761307302),(1419,127007821758663),(1421,127005338452103),(1422,31131758528153741401669642),(1423,164380478373928),(1424,8855446083207043825808),(1425,114905475383328),(1426,43433863675930),(1433,12765628834200420999227),(1434,127008760848519),(1444,1085496717980573866),(1445,12322934001327489499150),(1447,1117016964818419826),(1448,986399381686542483),(1449,1035941174060408946),(1450,1058473471284396146),(1451,116562125267079),(1452,1098981675721973874),(1453,842274846889312426),(1456,896319142465953906),(1457,119857237205085),(1460,1117020816128934038),(1463,8523238035801391882410),(1465,100617260753031),(1468,8634112154473641828406),(1471,123159933321309),(1472,129205167063086),(1473,127005405601927),(1474,96768768680071),(1476,508960090381475872),(1478,129758144512139),(1479,12987016787981905813536),(1485,1504245711217672239),(1487,986405429805555859),(1488,1121523315976298665),(1492,981901830581215370),(1493,981896331680506002),(1494,129207314809039),(1497,842273747780182166),(1498,134704335896755),(1499,128657490829387),(1500,118757658902675),(1503,72844680538322124993282214),(1504,481939042305957930),(1505,61479228978963046655519744161149763624),(1506,13893034119),(1508,1008921775722152029),(1511,1053962173465280683),(1513,1121516167875862643),(1515,1117016964482875506),(1516,837770147750010995),(1518,16106528815),(1520,102815948218414),(1525,1058472370967634059),(1526,8707921672960638042284),(1530,981870491076845706),(1531,101167352135833),(1533,128650578813027),(1535,842273747646120104),(1538,134155586986098),(1539,120411019862130),(1541,1058466323049701515),(1542,96767426256942),(1549,127558852329607),(1555,1080993118353236138),(1556,120410617364555),(1557,101167352135827),(1558,1040432681274720431),(1559,11437499272096421175318),(1560,1835041),(1565,481918149437284378),(1567,8265123242997524987979),(1568,842273747645841542),(1570,1080977167783157775),(1571,8486186851289478258711),(1572,129204361674891),(1573,6125438744705404038538038238920710),(1574,1017916332539568242),(1575,1441214007192444960),(1576,175925887426585),(1577,6899911046515666370695),(1578,8855274878243026100282),(1583,977382832086065255),(1586,117108257243250),(1587,1098993770350174322),(1589,14496981139),(1592,74962256293718160435437736),(1595,129207784399023),(1596,747805852612901954708832616486),(1597,3154378769),(1600,1040455772629491847),(1602,1085494518957334697),(1605,26391433445393),(1607,100617126207534),(1608,13577312604388730839117),(1610,517973337956999210),(1613,8597025012095827361942),(1615,213858971246598),(1616,6510051384),(1618,1085496717511073962),(1619,213858702778378),(1622,1010267275345448851108805279782),(1625,7504788693721075031186426613301288),(1626,8080516178031825469574),(1631,7583760401),(1634,1085494518957334663),(1635,1117016966495789170),(1637,6863017558368448749683),(1639,977347647177023544),(1640,1040455772629549230),(1642,127007821783240),(1644,792299458421976331781299970054),(1646,8670987648569691291822),(1648,50032745381907),(1650,8707921672962383143112),(1651,824254950284402785),(1652,119857237680263),(1653,265743168031686678),(1654,113252852039706),(1659,10201727009),(1661,1040455772025577518),(1662,1116994424628740273),(1663,1117005969499996217),(1667,8855491099955487432747),(1668,1288149352677900302),(1674,136349643186265),(1675,1116992773346951200),(1676,108203325485551235583762470),(1677,8486448143090188738710),(1680,14631256091),(1681,8855495615104014434443),(1684,128655343083563),(1687,103916332548273),(1689,1058470170803527819),(1692,1040455771018895529),(1697,1360149213027319846),(1698,1441218405239021600),(1699,1013430326775996573),(1700,981898530502271091),(1703,16644964449),(1706,14094090329),(1708,1058470171944280203)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563651 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa032c0650129 0x148204ac11319ce 0xbc41398a150072 0x1f40898ce716e6) (w 0x25414782ee8073 0x34c676409599ce 0x152c06180390ee6 0x132201cc6190f76)) (q (w 0x574488830d089a 0x29436a85190d7a 0x2edc15e8b3281a7 0x1c406987cd15ee) (w 0x3c67687a50ee6 0x146435e87af0bca 0x49c3e2854b0186 0x152c06187af0bca))) (q (q (w 0x1f5c01c87d30f8a 0x3400580b70f2e 0x59410b87ba8073 0x1ebc2f287a5014e) (w 0x17c01a8370814f 0x29c415808f0122 0x1d5439e8c6502e6 0x324123876b00ca)) (q (w 0x1e1412180e30196 0x3c34480c30072 0x1ebc2f287c90a96 0x1e5c05b800b0fae) (w 0x250c62f8d1a806b 0x254082403988c6 0x945a782ea80cb 0x29644b4800904e6)))) (q (q (q (w 0x2eb420a85310f9a 0x1e9439e8049087e 0x1943b9807b144a 0x1f12032c1510fae) (w 0xe63e980c30072 0x2bb449980af0011 0x19401c804908c6 0x14642a586330186)) (q (w 0x2c00687970fae 0x1ffa01cc035016e 0x250c49485310b36 0x1dac3aa84630c62) (w 0x1e5c3c280e30192 0x3401c854b0186 0x2e01a80b70016 0x2e3c24e84df0ab1))) (q (q (w 0x189c16c4035960a 0xdec5344039831e 0xcc632840e80cb 0x34840a780c3011f) (w 0x1ffc48983708123 0x2e003800a812b 0x29e34f858d1921 0x592057c6150015)) (q (w 0x59205bc5e5001e 0x106c27540d380ee 0x9741b341138d86 0x348405b854a824f) (w 0x1e943cb87af0f0a 0x19e05780670fa6 0x49a05bcc550f0d 0x1dc11e412785ee))))) (q (q (q (q (w 0x666185828c831f 0xe3206dc0db16a5 0x228424c84a9071e 0x127427080c3001e) (w 0x1f042f286b703b2 0x107c31985d31302 0x17d45ec87d30a32 0x1e5c21a87730212)) (q (w 0x2bc00580670f4a 0xd8c00441bd8f5e 0x127424c815d06e6 0x1f043a286d50186) (w 0x36c3e987c5014a 0x10d43d2415d8f4a 0x19c3cb815d0ee6 0x102a0aec1bd015e))) (q (q (w 0x1d1467086331142 0x1c403b85190f82 0x107c4c189c109c6 0xb340848bb70fa6) (w 0x2bc0ae87a50f2e 0x1f4a084c7bb0f5e 0x1794007878502ca 0x5763cb87a50f82)) (q (w 0x1ab406181651081 0x14640af80cd093a 0x1e643bc87ab0ba6 0x2bc3cb815d12fe) (w 0x306a084c7bb0212 0x277426d415d8362 0x2e3c45b816e82bf 0xc20b7c4df146a)))) (q (q (q (w 0x6c65ec860d1892 0x94c2d982350de9 0x6b40d841bd80f6 0x158c20f81bd0ee6) (w 0x28da0d8c00b0aa2 0xe4c1ee83b908e6 0x21e420388030986 0x2435786cf007a)) (q (w 0x94c18a8465046a 0x1f4c036877300f6 0x13140d8815d0352 0x1b60848575015e) (w 0x5bc45a80530e71 0x6b44c382b10ac6 0x57600585690a6a 0x6f20d4c0af0fa5))) (q (q (w 0x5743b981a9083e 0x57603681090aa2 0x8d43578a0910f1 0x1ec3e9841f04a6) (w 0x57429a88750ee6 0x1b63d280af00da 0x1a1a0aec16f0fa5 0x5be1b5836d096a)) (q (w 0x1ec3b981ad00a5 0x57441187d3062a 0x5bc13284630c2a 0x6c3e940538016) (w 0x5be5c487d282bb 0x1e94084806d00a5 0x27c04e862a80a7 0x9540a9854b00ee)))))) (q (q (q (q (q (w 0x1e3c4e88a0f0942 0x1d0c01e8d59094a 0x19b45ec801d0012 0x174c24e89810a66) (w 0x1be428c8633016e 0x145c3b986e1014a 0x332a036c00b01ca 0x2844053409d861e)) (q (w 0x2b3425287bd14f2 0x74004874b1ab2 0x97412c877317b2 0x7345c7849d08e6) (w 0x17d43df823302c2 0x1b1c344866d0a66 0x1d1204fc7c90dde 0x30c3e9841f04c2))) (q (q (w 0x29e28c86ad099a 0x1d54450806b0941 0x743e68529141e 0x5bc3e98745093a) (w 0x746ac8008803b 0x2f64053807700e2 0x145c370866d0a66 0x14c057806d013e)) (q (w 0x336200ec00b0212 0x934124874f018e 0x2c942af850904a6 0x743b9894b00f6) (w 0x1b400587c90d12 0x1e940848053015e 0x137c6038140803b 0x1d145c78035093a)))) (q (q (q (w 0x14c06d87d308c6 0x1b1c084801d0c2a 0x1eec3d2800b0f92 0x14e42ab8042803b) (w 0x1bbc2b2871480a7 0x2b0c0a8406b8f92 0x1464319818f02ca 0x1b4239811280db)) (q (w 0x1b1c3a28b8f02ca 0x18cc0c780e30f92 0x743c2406d8a32 0x1e5c03687d2813f) (w 0x2bc04f806d898a 0x1e1204fc7a50212 0x1d52036c7a500da 0x115c58b40a78972))) (q (q (w 0x174a05bc4950932 0x12b466a40c791c2 0x1ffc05b40e58216 0xec4e685dc8227) (w 0x5862598ae08283 0x59620b8ad915ad 0x26c15a855711cd 0xca42e685c9025e)) (q (w 0x18d405286f90daa 0x1f5a097c0c30a2a 0x4bc31280a70ab6 0x79c2e48ca7056a) (w 0x9fc1bf85290416 0x29437c86d50dbe 0x29e2a580c9019a 0x32c020820b03d5))))) (q (q (q (q (w 0x4be00786df06fe 0x264155828702a1 0x25a461d854b0c66 0x11bc496416f8a32) (w 0x32c2c183768353 0x9dc47441b1819a 0x133416e80750502 0xa220dec0a50c5e)) (q (w 0xfe01f819300ea 0x11410486290cc9 0x3340a686690d02 0x11c5a540458196) (w 0x252023c07102a2 0xdc41bd87ff010e 0x53c01f815280e3 0x167201fc64d0cfa))) (q (q (w 0xfbc4114087994a 0x12fa04ac8190776 0x2f4c072415388ca 0x11346148aea83cf) (w 0x7ae05286f90b9a 0x1dca0f7c1ff0ee5 0x7f43b941f383e6 0x6ae0d5877283fb)) (q (w 0x1dca0d7c1af0ee5 0x7ec3b941ff90ba 0x6b60d6877283f7 0x1dca0d1c1a30ee5) (w 0x22fc3b9420784ce 0x85e48187728427 0x1dca113c2291489 0x2b5c3b9422d955a)))) (q (q (q (w 0x8f658487728467 0x1dca121c229161d 0x2b7c3b941a18342 0x956418877284a3) (w 0x1dca12bcb730ee5 0x2e143b94259916a 0x976114899c84b7 0x1dca130cae70ee5)) (q (w 0x32143b9426596b6 0x9be1148bec84cf 0x253a140cc710ee5 0x8a413c42878452) (w 0xa261148cdc84f3 0x1dca10fc21f0ee5 0x5ec3b941b5836a 0xa3e49a877282f7))) (q (q (w 0x1dca14fcba10ee5 0x2e0c3b942a7903e 0xac64f787728557 0x1dca15bc7db0ee5) (w 0x25d43b942bb87ea 0xb1640b8772857b 0x1dca164c97d0ee5 0x8a437f42d19212)) (q (w 0xb8e58d877285bf 0x1dca175c5850ee5 0x1f3c3b943018e1a 0xc266168772860b) (w 0x3342186cbbf0ee5 0x2aec3b942298452 0xc5e3b38772862b 0x1dca0e3c1c70ee5))))))) (q (q (q (q (q (q (w 0x33143b9431998ee 0xc7e5258772863b 0x1dca190cb6f0ee5 0x5243b9432399ce) (w 0xc9664087728293 0x1dca131c2630ee5 0x16843b942238446 0xca644a8772864f)) (q (w 0x1dca196c9170ee5 0x3b43b9413b8276 0x896112877281db 0x1dca19bc4110ee5) (w 0xc0c3b9402b8056 0x27604e87728607 0x1dca11fc23f0ee5 0x5943b940318062))) (q (q (w 0xd261f3877282cb 0x2072136c26d0ee5 0x5421aac2890902 0x1040dc435d825e) (w 0xbcc3c686811066 0x133c12986cd024e 0x19ac3e486890f22 0x154457841b98a2a)) (q (w 0xdcc226853d155e 0xb740618499092a 0x29436a85150cfa 0x189464f835c86bf) (w 0x33ac1078345019a 0x14543268ca1142a 0x65c64f854a86bb 0xd1c1af862505a6)))) (q (q (q (w 0x74c3aa87150972 0xd7417882f905e6 0x1eec3e287d3024e 0x1f2428a86890c6a) (w 0x1e5c13f800b0aea 0x1bc03a8274832f 0x313c09383471a12 0x145432687c90d12)) (q (w 0x14cc14481d38fa6 0x1eec04f85750372 0x2c30b8c31032e 0x3484097854a832f) (w 0x4be28a864d1a12 0x1242c089930011 0x23a0dcc0e30ed6 0x30c39e8755150a))) (q (q (w 0x1ebc2a58177144e 0x65c3e98d091a42 0x1e5c0dc85150c9a 0x1f4c01a87a48373) (w 0xd63e486c70f76 0x185c0cb81b90212 0x9431141978016 0x185c61881968373)) (q (w 0xbe421c41978016 0x65e057819684eb 0x1d5417c859118a1 0x65a1aec7c90d12) (w 0x79c033404f809e 0x28e2033c04f032e 0xbc434486c7171e 0x12241ab82cb0f92))))) (q (q (q (q (w 0x2843e98b9f0f4a 0x2dc00485ef054a 0x27ec52182a706e2 0xa7c0c48359000e) (w 0x18542d1826f171a 0x2861668197009e 0x23d411382a70011 0xf040af89dd15b6)) (q (w 0x2860cb80a11416 0xdfc2e680fb119d 0x57e05286f904fe 0x124a0f3c09f0f15) (w 0x177c22686110a82 0x30bc2e485cd05e2 0x145433e852704fe 0x2840f380a50df2))) (q (q (w 0x2dc0618123000e 0x2de0cb804f1486 0x149c0ee857f02bd 0x89e04f87ba82bf) (w 0x65c05b83c104d5 0x1c0af81e684d7 0xf04050858704d6 0x9fc0f3415f816e)) (q (w 0x113405286f90b9a 0x232452d80071032 0x284293819702be 0x2860278615016e) (w 0x30c405bc575025d 0x2f0a050c0a10f2e 0x2a8c366812705e6 0x19a097c27f0fa6)))) (q (q (q (w 0x4bc3cb40679862 0x17d40cb85370aea 0x29437c87c90d12 0x18540508c31009e) (w 0x166409140a1809e 0x7cc0278197078e 0x2863cb80b70142 0x10641aa86fb0e15)) (q (w 0x42c445823b093a 0x1eec3cb827f078e 0x27c0cb80a100ce 0x13c30b8c310f76) (w 0xb440a0804a80cf 0x74c050c52f064a 0x19c29783590f2e 0x34c3cd40b7832e))) (q (q (w 0xe0c04f84cd0f6a 0x65c03380b703ce 0x185c618804f0c2e 0x13e0278615009e) (w 0x20fc01d8a430925 0x54a033cac1070e 0x241ae80b78972 0x12400580670f2e)) (q (w 0xb3403687ba81a7 0x3484053406d81a6 0x13c3e687d30f8a 0x1b6618879700da) (w 0x2a053c46d0f7d 0x392036c06d0c2e 0x13c29a822713f6 0x3430b806d001a)))))) (q (q (q (q (q (w 0x1b2069cc3100da 0x360698617001a 0x42a036c0cb1895 0x2fc00440d38972) (w 0x20ac5ab817300b2 0xdac1b7873d09be 0x342404881770116 0x18c425c8d210f5e)) (q (w 0x14c4006861b059a 0x1dac3e985150c9a 0x13c3cb835d01c6 0x164318810880b3) (w 0x13c298800d059a 0x27c069835c801b 0x1eec006861b0f2e 0x48c1c28838801b))) (q (q (w 0x185c618800c809f 0x2edc324400d8016 0x3202cc7a50e7a 0x2463c2800d815e) (w 0x6240f98c271015 0x14cc5e280090332 0x24430d809d043e 0x104c59187ba817f)) (q (w 0x227c24e8a430776 0x186c5e280490012 0xdcc02940e38122 0x3484008823f0432) (w 0x14543268d090f5e 0x10a029c0a50daa 0x14c10c8cbf037e 0x2fec05286d51a42)))) (q (q (q (w 0x38c3e987c50f9a 0x2fc04887970bea 0x183c00440538c36 0x186c5e28053043e) (w 0x296400440bf8122 0xca418240e38092 0x2dfc31b876a81cb 0x5f405e80708213)) (q (w 0x260c26f8143028a 0xebc5d5804d077e 0x26dc5da8610809b 0x36425c82ed092a) (w 0x27aa038c2fd0622 0x112c1f9807102fa 0x1f842098b211196 0x1cf42158109009a))) (q (q (w 0x1e5c3dd87d30f5e 0x3941238d2f04c6 0x38c4d68a7b0012 0x14c05f8531178a) (w 0xc2026c0910c36 0x188c0f782150616 0x2f140d6809d04b2 0xc630d804d0122)) (q (w 0xc40d685351629 0x181a018c04d0122 0x11a425d83091426 0x2f1402480090536) (w 0x13404880a10692 0x185c003861b0062 0x350a018c0af0016 0x552026caa30296))))) (q (q (q (q (w 0x1b34551866b068a 0x1252029c2530a2a 0x30c5428a4304f2 0x3484034854b0e7a) (w 0x2f1428c86331a12 0x14cc144800b0122 0x77410140698062 0x22dc2818a5b0b0e)) (q (w 0x7e448580fb021e 0x1f4c004829b08d2 0xc402483c700c6 0x51a038c00b178a) (w 0x30c5428a43091e 0x1ebc57487f10e7a 0xc400585190c66 0x1e5c048806900e2))) (q (q (w 0x1eec3ef898080d3 0x2f141e3806309be 0xe843d740638122 0x185c3cb806300d2) (w 0x2c30b8c310016 0x2a3438185e680c7 0x1a603a806f0da6 0x1bc6948b1d0ced)) (q (w 0x14241a381e30126 0x19ac15787970012 0x3428a86cd1546 0x1f4c031803104a6) (w 0x1c60248091178a 0x3a422880990b99 0x6c37b82af00d2 0x133c3c485170d9a)))) (q (q (q (w 0x17d4006879113a2 0x1a601880630016 0x14f44ac839106ed 0x1b5458e81810aae) (w 0x1b4c31086a1014a 0x1d32049c06f00ea 0x25a42a580c51296 0xc400582830202)) (q (w 0xd1c04981e2813b 0x1b345518509055e 0xc41fe800d04a6 0xcaa049c5150cd6) (w 0x28c02b80f10086 0x1efc68387c7014e 0x1b84335809d0126 0x17d428b85151102))) (q (q (w 0xc403180910016 0x38a021c07100d2 0x1f3202bc531178a 0x15c3cb8d2102de) (w 0x18c0488031001a 0x34a402940438086 0xc429b800d0fa6 0x30c403180430f2e)) (q (w 0xc6057800b0c2e 0x1dea021c4670529 0x36018800d013e 0x3600680310039) (w 0x107c129885900d5 0x2c30b800c803b 0x3540d582ec801b 0x185c618800c8063)))))))) (q (q (q (q (q (q (q (w 0x3618d800b8016 0x2c0fe83c702c9 0x15e299831880a7 0x70c29981cb00a5) (w 0x14e00583fd078e 0xd202bc0570015 0x63201ac05700a6 0x2c01a89e5022a)) (q (w 0xf7c1a589f0806b 0x1bf2031c34d15d6 0x11342a582ad194e 0xebc26d84d501f6) (w 0x14a426f847315d6 0x1f143a28b8f008e 0x1f2436387850f4a 0x147443d85150c9a))) (q (q (w 0x235a023c0a50df2 0x2b441a0823d15f2 0x14a43e240698016 0xebc038caeb00d7) (w 0x774033814911fa 0x186c01a87cd0016 0x24e145800a8123 0x2a04ec2910015)) (q (w 0xd44005409f8526 0x28e0fb800a8143 0x2a057c1fd0015 0x46400540bd90be) (w 0x31608b800a817f 0x2a071c1150015 0xcc400540e5866a 0x3c6088800a81d3)))) (q (q (q (w 0x2a080c10d0015 0xcf400541098672 0x43e19f800a821b 0x2a088c33b0015) (w 0x340f641158682 0x46614c800a822f 0x2a08fc11f0015 0xa5c005412383f6)) (q (w 0x506197800a825f 0x2a0a1c1f50015 0xccc005414586a6 0x52e462800a828f) (w 0x2a0aac2130015 0x2394005415f8cb2 0x5be116800a82cb 0x2a0b9c8ff0015))) (q (q (w 0x8f4005417795ca 0x65e00681e882fb 0x2a0e1c2510015 0x95400541d396b2) (w 0x4e609c800a83c7 0x2a0f3c8e30015 0x302c00541e997fe 0x7be3f9800a83db)) (q (w 0x2a0f9c9730015 0x20ec00541f58d0a 0x7e6519800a83ef 0x31e20fdcb510015) (w 0x319c00541fd801a 0x84e530800a8407 0x2a10acbeb0015 0x984005421998a6))))) (q (q (q (q (w 0x89e626800a843f 0x2a116c2650015 0x341a7423b87f2 0x9465f0800a847b) (w 0x2a12ac8870015 0x28340054259850e 0x6d60da800a84c3 0x2a131c2b30015)) (q (w 0xa3c00541918322 0x9ae368800a84cb 0x2a137cd330015 0x25040054279949e) (w 0xa0e15e800a84ff 0x2a143ca490015 0xb240054289858a 0xa3e457800a8517))) (q (q (w 0x2a148c4a70015 0xb7c00542938e1e 0xa5e52a800a852b 0x2a14cc7010015) (w 0xbac00541cb8396 0xa96180800a8537 0x2a156cb810015 0x39c00542b39182)) (q (w 0xaf6186800a81cf 0x2a162c56d0015 0x25e400542c98b9e 0xb46510800a8597) (w 0x2a16fc5f10015 0x2ecc00542eb9572 0xc065b0800a85fb 0x2a14ec29d0015)))) (q (q (q (w 0xc5400543059936 0xc5618b800a861b 0x2a18bccb50015 0x4dc00543198632) (w 0xc6e18f800a826f 0x2a18fc3210015 0x524005432195a2 0x88e111800a8293)) (q (w 0x2a194c32d0015 0x6dc005432b9a8e 0xcb6620800a836f 0x2a056c0ad0015) (w 0xe7c00540898112 0xcc619b800a865f 0x2a0c6c18d0015 0x4f400542018402))) (q (q (w 0x816102800a827b 0x2a106c00d0419 0x3414243338812 0x2e27d800a850b) (w 0x11201cc00d0071 0x343134045801a 0x36006803e866b 0x1f4a01fc0350f99)) (q (w 0x17d401f87bb008e 0x30c404881dd0c36 0x24610b8188807f 0x826104820b0e29) (w 0x26404d8b790b99 0x8240cb40998196 0x19c11940418082 0xc8409c80908137)))))) (q (q (q (q (q (w 0x186c01f809a8273 0x1f3402080468137 0x54400785f50f76 0x152c04c85150c9a) (w 0x29437c806901f6 0x186c01f809b0fa6 0x2201fcc31006a 0x186c020c0ab00ce)) (q (w 0x48c01f80350a62 0x20a40728a8e808f 0x26e103825a80cf 0x11c298812300cd) (w 0x22023c03f006a 0x2ae2318167198e 0x12401f80350a62 0x65c0248040832f))) (q (q (w 0x10601f80350a62 0x2ac2f987210bed 0x2ae5818c0508c6 0x1f640c483a301f1) (w 0x290c1b88145026a 0xc06f88b1039e 0x2a3c57681591256 0x1e9207cc463021a)) (q (w 0x26c424e82690e8a 0x3ec05f80bd180e 0x2c0c05581c101f2 0x1f4c3c281671052) (w 0x11c01f80350a62 0xb9201fcc310082 0x276426e82f10076 0x2bac0c58343075e)))) (q (q (q (w 0x1fac45c87b70222 0x353c19680c50f66 0xff40e58bc50292 0x10609181dd0fa6) (w 0xaec13980e503d5 0x77445c87b70316 0x1fac03387b30246 0xd429880411a9e)) (q (w 0x106091803f0fa6 0x11e0248bc5062d 0x33c24c8307199d 0x133404b80130186) (w 0x641b9824f02a2 0x22e468c89a30316 0x1ee43d887b30fd6 0x193436b86e31a9e))) (q (q (w 0x1f4c16685150a3a 0x6408c88288033 0xfc2988041008e 0x67c1594019806a) (w 0x6640c44035861e 0xd408f80ad0292 0x22020c03f0032 0x45414d80c504ae)) (q (w 0xa0a033c03f0082 0x86c4ec82f102aa 0x7a4073810d0686 0x6ac2dc40ad806a) (w 0x2b405f832d01f3 0xfc00c80670082 0x52c01881488033 0x186c01a8311051e))))) (q (q (q (q (w 0xfc00c886d1322 0x1e146a287d68033 0xd0c3e48689007f 0x106453340418222) (w 0xe1c22b841509b2 0x2b64cd825a80cf 0x152a01fc343007d 0x10642e9849d1392)) (q (w 0xe1c1b8841508ae 0x1eec00c8907107e 0x4a44e18150826b 0x17020a5c247005a) (w 0x10643e287cd097a 0x6e424c41678ba6 0x7745b48167093a 0x1e140a58a7f015e))) (q (q (w 0x14543268019015a 0x48c0628009026a 0x156c031416781f6 0x22e40eb875f192a) (w 0x1dec3dc87b10f66 0x38c28e86d702ce 0x77400c85a50082 0x2bc2988829015e)) (q (w 0x5cc495840c80c7 0x5244e680b303f6 0x18c0a080e50246 0xeec033837082cf) (w 0x3940b3890715f6 0x7aa033c01900c6 0x1f0a0b3c7b31172 0x2fec3e241739332)))) (q (q (q (w 0x29437c81978b9a 0x59c03388d7089a 0x9cc09180af03ba 0x992033c06301ca) (w 0x50403380bd015a 0x64091806301ca 0xd0c4b182a480c7 0x242033c109022a)) (q (w 0x1e12056c2230642 0x4d428c86330296 0x2fc062880b0012 0x18c00c80ad01f6) (w 0x2b6090885680c7 0x18a090c02d064d 0x185400c4063800e 0xb14130406380c6))) (q (q (w 0x124004813584f2 0x18c5e28047023e 0x19b46478148808f 0x9ec19187ba8297) (w 0x52e30a814b0fae 0x7a40b3c96b0221 0x52c12380f71336 0x18c00c80471862)) (q (w 0x52e5e28008808f 0x5240d58a7f05dd 0x11c062880b01ca 0x7a412b419980c6) (w 0x240cc80f71336 0x6402380bf018a 0x94469401980c6 0x247a031c623008f))))))) (q (q (q (q (q (q (w 0x6660128af5152e 0x1df20dcc0050c46 0x4320e0cd1910c2 0x2c58841cf8686) (w 0xa74560814883af 0x11e02385b883f7 0x1dda103c109017a 0x8263be87790102)) (q (w 0x1efc3d580810f41 0x93e47a81c2842f 0x28c42dc80030331 0xcc20ccc54b0186) (w 0x31ac0eb42619582 0x1d5400484b90932 0x2b040ebc0c30f9a 0x193426688710186))) (q (q (w 0x9a629983190a2a 0x2bac31d84c715fd 0x1b1c3e685290022 0xe1c11981dd0f92) (w 0xc541fe826911a6 0x41c08185330632 0x1f4c3e287850f5e 0x2b0406481d68207)) (q (w 0x53c3e280c30f0a 0x145432683150206 0x186c00c85330632 0x152c06182608207) (w 0x2fd418d8254820f 0x9a601281e283af 0x2bc09c80fb020d 0xec1108692820f)))) (q (q (q (w 0x2a0c14e81fb0012 0x2420fdc531062a 0x81c075811d028a 0x14c40fd81770272) (w 0x6418a8103020e 0x338410641038c36 0xb4c1c9853e820f 0x20c270854b0952)) (q (w 0x1e943a28b8f1126 0x145432687af0f8a 0x1b5c28c86ad0d8e 0xa5c17c87c90a3a) (w 0xc6429385150d22 0x9a424c40838fa6 0x1e142fa808283f7 0x20e30d80190206))) (q (q (w 0x81e0a780fb0319 0x2e3c670861d06c1 0x2edc3a281d9031e 0x145432687cd0f4a) (w 0x1f4c3d787c90d8e 0x6408180830f0a 0xa5a041c7bb02d2 0x1f5c28a82fb0d22)) (q (w 0x2b404186150f0a 0x542056c083015e 0x197c0668641158e 0xbec0cd82d910c2) (w 0x8f2081c67d0c9a 0x6ec6aa850f056a 0x8ec088818915f2 0x83c17d812504aa))))) (q (q (q (q (w 0x35141a181ef0252 0x3252092c5150d22 0x1f343e2852900f2 0x1e628e86e316c6) (w 0x83c0318149024a 0x7740948d45048e 0x145434883150b4a 0xbec09641698446)) (q (w 0x1f5c28a869102d2 0x1e1400c80ad0106 0x63e14e814882d3 0x4a4096824700c6) (w 0x1f5c28a869105f6 0x6405683150a62 0x20c30a878502d2 0x88c09088570f76))) (q (q (w 0x522090c0ad0106 0x48c03c81b9024a 0x91c107812d03ba 0x169417d81291a8a) (w 0x1f5c28a86910446 0x2b400c80830f0a 0x33842b5803880f3 0x1e941d888930a0e)) (q (w 0x145433e87c50f9a 0x351410787c90d8e 0x145434882fb0252 0x1e43c287af0fae) (w 0x1eec05681210032 0x2edc29481068073 0x147437187c50f9a 0x1e628a864d03b2)))) (q (q (q (w 0x1c04186150071 0x20e5e281f08073 0x20c0e1800303e1 0xe400c85330f76) (w 0x21945d480ec815b 0x2c41748203057e 0x186c0bd800917ea 0x7dc04483fd19d2)) (q (w 0x2b40e5811904fe 0x2b601c8019015e 0x20e01c80830f75 0x3b624c8a970935) (w 0x95c0dc899b03d1 0x1f5c03e81370006 0x41e01c80191a9e 0x83403b83750de5))) (q (q (w 0x1e6c0038ce103b2 0x1e9c3d988b9187e 0x193437181070f62 0x2b404185150a3a) (w 0x9f40c840778032 0x205412b80db0012 0x72c08c81f307fa 0xe4056853100ee)) (q (w 0x14cc18c87cc80ef 0xdcc008823e8107 0x62c06185f9099a 0x7a418582b305d2) (w 0xd403f82510312 0x6fc157823c8023 0x32fc38a816d0b1e 0x1cf412f842b14e6)))))) (q (q (q (q (q (w 0x147436b87c90dde 0x1f4c3d780110a52 0x1f1404185330632 0xe403b80070c2a) (w 0x452008c7bb0032 0x30c073854b01f6 0x2acc1ba8078806b 0x1f343d787a5083e)) (q (w 0x4400c87d30f8a 0x83203cc5330632 0x1fe1d8852905fe 0x1de03b861500f1) (w 0x1ab437181d900fd 0x1464670851d0c66 0x1e9c3d98c3f0f36 0x4400380770f62))) (q (q (w 0x81400c85330632 0x222421740118072 0x8cc0a480110532 0xebc03887cc8033) (w 0x141688afb03ba 0x235a00cc0530032 0xe6057814908ca 0x2cc344803f0221)) (q (w 0x2bc0a488d70f92 0xcaa01fc01902fa 0x454145835b15f2 0xfc0348321050e) (w 0x6600c85330022 0x444139806b03d5 0x1f343eb819d0686 0x77405787c90d12)))) (q (q (q (w 0x1600c800505a2 0x66276845d09b1 0x26fc29881ed0619 0x118c0ac891b0d26) (w 0x176200cc0110032 0x1400c403f84fa 0x12742a98240800b 0x4a417d81710206)) (q (w 0x6ec3e687d70f0a 0x9cc04e89cd0312 0x5243e987af0082 0x1b5c28a8123023e) (w 0x15c05286f90a3a 0x91c1254069800a 0x15c034806300d7 0x4430c8123000a))) (q (q (w 0x1f3404087c480c7 0x1b8c0ee87a50f5e 0x1403180570a3a 0x1f5c0e7819c800b) (w 0x14031c7c90d12 0x1a60a0803e800b 0x1164034825b04c9 0x2bc298818f198e)) (q (w 0x16031806b000a 0x12cc1c38131092d 0x1a62a580c315c2 0x3140a480718f0a) (w 0x1de00280fb0022 0x12cc1c38bb90291 0x152c0618ae111a6 0x1e1409180fb0022))))) (q (q (q (q (w 0x1de0028077015e 0x5e43c984770d25 0x2b8425987fb0052 0x18cc0a8854b0186) (w 0x1e63c287a50a32 0x4407180c50292 0x1fe03b800501f6 0x702040c2090efd)) (q (w 0x1f5c10b85c50016 0x19f43d787a50f9a 0x146435e86d70a2a 0x1b8c07d854b0102) (w 0x1dc03f86190a3a 0x440ee80af01ca 0x16dc405400b800a 0x34643c0407f8a66))) (q (q (w 0x1a40c5877d0efe 0x147436b82330b72 0x3ec00887d70c32 0x1a6002800b00fe) (w 0x3ec00880790011 0x38c03480c5017e 0x942dc4069800a 0xc540238232804b)) (q (w 0x1a40058057008f 0x1254058819880f3 0x12cc07d854b0186 0x443c2854b15c2) (w 0x1e4005800501f6 0x75c130400b80d2 0x14e0298315000a 0x25ac08480710179)))) (q (q (q (w 0x3ec008880b048e 0x1dc18a800b000a 0x11e03b8053008e 0x81c3218689135d) (w 0x7ec3c284b315c2 0xab412383310636 0x14c405540538022 0x2f5a034c00b00a6)) (q (w 0x2adc0ba801f0582 0x152c0618ae10966 0xa7408e81490f0a 0x14c4072812301f6) (w 0x1402980690016 0xfc084401f8022 0x960128262807f 0xe3407a8cfd1015))) (q (q (w 0x3a40128ce90182 0x2adc632803f013e 0x152c061878515c2 0x7c00280fb0022) (w 0x14c414e804700d2 0x622002c00b00a6 0x2e08f81490136 0x432002c0070009)) (q (w 0x185c002401f83ba 0x185c00840058022 0xff402b81ca804b 0x2fc0044047800a) (w 0xc0c02bc0c500a7 0x1a60c680050022 0x1a412785330409 0x11e0c68047000a))))))))) (q (q (q (q (q (q (q (q (w 0x5540cf832d05cd 0x1c5417882470312 0xd0c050814513b2 0x145e281b5178a) (w 0x9ac146814880d3 0x91c0aa832d022a 0xd0c4ec871505e2 0x1a40028bc5036a)) (q (w 0xc1c5fb875480d3 0x43c1a189d905e2 0x1a6003806880e3 0x95c2268273032d) (w 0x1be4091803911ae 0x660028019014a 0x67c1d182931431 0x12cc55b82ed071a))) (q (q (w 0xc1c3aa803101b2 0x4341a189d905e2 0x1c1e880190fae 0x11c03480050022) (w 0x24c01582828033 0x140d5825701ba 0x1dc09a814880ef 0x1de0028123023e)) (q (w 0x1d5401880d91461 0x2762018c2f1060e 0x1c40978031039e 0x1dc13f87d7000e) (w 0x185c00280690032 0x30ac00440198022 0x3c2a5403184ae 0x3e28c863302a2)))) (q (q (q (w 0xb840588d5502e1 0xaec018814905e2 0x394091800504ae 0x4430c87d70032) (w 0xdcc3f787c48063 0x1f4c0048051082e 0x62c3eb8005178a 0x19e018806680d3)) (q (w 0x240d0802f19ed 0x4ac05081450312 0x3c40808157000a 0x56c3b581090032) (w 0x16e2017c03100ce 0x1b5c018801900d2 0x14017812f0a3a 0xcb405f8a3080cf))) (q (q (w 0x3ec2a580c301f2 0x19c00c812f0062 0x660038005005e 0x6408c8815007d) (w 0xc40238531000a 0x1601280110c32 0x145434889470c45 0x660b181488023)) (q (w 0x102012c535000a 0x11a446b402f800e 0x9605780248063 0x143457084b318d5) (w 0x943eb878505f6 0x9601782730c36 0x2341c581d514fd 0x50401280bd04ca))))) (q (q (q (q (w 0x4e401780050246 0x2bc1c28bce804b 0x188c2a18bce805f 0xc740a4403f815e) (w 0x14d41338189013a 0x10408f8005004a 0x8ec0c44047815e 0xb415582670292)) (q (w 0x11c30c899110ae 0x14057811f0a6a 0x941ff8063004a 0x5041128264808f) (w 0x2f041ce4063800a 0x2f5c1f480310a4e 0x215c050826d0016 0x1040ab89e510d6))) (q (q (w 0x2bc09180630222 0x94023861903ba 0x2084002400b8272 0x62012c0af0a6a) (w 0x2c29a8005018a 0x5842a54019815e 0x12743c2848d0f76 0x404058876b092a)) (q (w 0x1415381490152 0x9429a800b01f6 0x660038019015e 0x9606282a70291) (w 0x2bc29a800b000a 0xc401780048063 0x125455a8014805f 0x2a408080b116fe)))) (q (q (q (w 0x1430c82a70292 0x2bc29a800b01f6 0xbe01780310032 0x40401682ab0291) (w 0xbc30c899110ae 0x6600580050032 0xb0c016ca9b0291 0xb2017c0050016)) (q (w 0x14005802f0276 0x152c0618026805b 0x6bc15b838b0756 0x145413a8784805f) (w 0x151430d84b30eaa 0x2a405884950936 0x3ec017814901d6 0xbe00c80050016))) (q (q (w 0xc7415b85bb02dd 0x2c06281490063 0x98a020c005005e 0xbc00581470062) (w 0xf3a018c0050032 0x2dfc3c2801505f6 0x12542ef849d0fae 0x4745fa80b103a6)) (q (w 0x51c09180fb0062 0x186401680af0016 0x1c0208019005e 0x16e44a88416802b) (w 0x348a00cc28903ea 0xb8c40580090436 0x2c424d402d800a 0x16ec0ff402f8152)))))) (q (q (q (q (q (w 0x1ac00a880a8063 0x279417182548083 0x54002800b0082 0x1a2435c87e28017) (w 0x34e442d401586ca 0x78c29a40418502 0x140058041035a 0x7e40f3802a8083)) (q (w 0x48c15d4047835a 0x6b40208119063e 0x22020c0050016 0xc1401182b903de) (w 0x25ec2a48cfb0312 0x2bc08f81230a6a 0x140058041035a 0x3dc11683088047))) (q (q (w 0x6b4011827b057a 0x8e002800b0082 0x24180803114fd 0xc7c0918047038e) (w 0x104011811902ca 0x2e002800b035a 0xdc422f8bc902d5 0xfc20a88390832)) (q (w 0x62411d86170a8e 0x2c523811f053e 0xe140578535000a 0xe2011c0050292) (w 0x22a018c0230246 0x12344bf849d01fe 0x2dfc01cc7bb1302 0x8ec3b580230062)))) (q (q (q (w 0xa7c0c481490c2e 0x1400580af0a6a 0x2740b34023823e 0x47c14f81890292) (w 0x14d40058023048e 0x1f4a011c005015e 0x1f243dd86ef13b6 0xa9c0024031848e)) (q (w 0x264201fc0af0a6a 0xa7c0c486170476 0x47c00280af0a6a 0xfc0a480230016) (w 0x2bc29a80248047 0xc2012c0050046 0xc9415585490aa2 0xc60578535035e))) (q (q (w 0x1dac5bf8a9b0071 0x94018814904aa 0x2c00280230c2e 0x2ec59a80ee804b) (w 0x215c12a89c50052 0x940ab899110da 0xa7c0c480230c2e 0x14057811f0a6a)) (q (w 0x9609c80238016 0x2a6c27f847f01bd 0x6454d802c8053 0x15c12a8023000a) (w 0x14d40144019804a 0x9400280570032 0x254401780ec8033 0x3ec2a580c303c6))))) (q (q (q (q (w 0x2dfc3f140298632 0x3ec30b85190d7a 0x6402b82550052 0x27a200cc00b004a) (w 0xb8c00c802504aa 0x66002800b0046 0x6419483430021 0x1408f81890346)) (q (w 0x47c0c4813f0716 0x4609c80050016 0x2c40e986050929 0x2c0a381490152) (w 0x62409f838b0032 0x44002800b023e 0x14027800a8047 0x2405f8058804b))) (q (q (w 0x121c10d8423043e 0x185c048880b01f6 0x4400281b70016 0xb8c00c80250046) (w 0x185c61880050046 0x10c00440118016 0x2c00883210246 0x21413840238032)) (q (w 0x188c38b803b004e 0x992012c1af0712 0x91c0b7402792d6 0x6141908023004e) (w 0x64005801102ee 0x151420b80148047 0xb7c2dc82470686 0x15c0288c0d02be)))) (q (q (q (w 0x1430b82910292 0x2c407d809f02ee 0x19340a740158426 0x30c20c85b30dea) (w 0xdc450f805f07f6 0xdc2a885690c16 0x2c3e982b708b2 0xaac123800307ae)) (q (w 0x9c41584027800a 0x38c15b80270c16 0x9407d81870b3e 0x84c0db8023002a) (w 0x64002800b0022 0x94231811c804b 0x8c05880150006 0x6dc00580110426))) (q (q (w 0xc4a001c0050032 0xc4f2886d0142 0x185c008809f0bd6 0x2c30a800b0032) (w 0xacc185802a8007 0x1400181ad0016 0x1621e8a6e8007 0x2e266804502a1)) (q (w 0x461058b1f03f9 0x223412988330f89 0x1b341a1801f0a3a 0x198408b40158f0a) (w 0x9dc17982d68033 0xc00a87d2803f 0x9344744015800e 0x1a040058099019a))))))) (q (q (q (q (q (q (w 0x1be428c8633099a 0x8e052862f003e 0x178c33782850b91 0x64748001019e) (w 0x6541ef861d13e5 0x223411c8c9515d6 0x329c56240258a3a 0x2c00f82db00de)) (q (w 0x18cc3eb82fb0252 0x64c052862f0a32 0x2b1465382da8017 0x18bc67f801f0252) (w 0x9e037807b014a 0x1f142ba800b0005 0xbd416b40298f0a 0x110c0de402b84ee))) (q (q (w 0x156c10881e503be 0x1b5c3e685290bf2 0x18bc0c9802b0a3a 0x18ac656402b814a) (w 0x26406681c503ca 0x1be426686810cd2 0x1b5c0c9853b014a 0x46c3d1402d8a3a)) (q (w 0xb439d837300f6 0x5cc3e58c7b0d06 0x147436b85a50056 0x1e1400187c50057) (w 0x1582014c0150052 0x5c1ca81c50c56 0x5e2fc83f1046e 0x1c00a86150051)))) (q (q (q (w 0x6600c8624802b 0x20f417b80111a85 0x6c2008c2530d9a 0x6c40de4029872a) (w 0xe540f28557039a 0x17e428e86d714a2 0x1bc00c402d8326 0x350c011820b005a)) (q (w 0x1a24366883d05ee 0x64c28e888d0f92 0x10645798aea8033 0x268c3b7823106e6) (w 0x8e28e86d71a32 0x2a016c93b0a39 0x1f1400185750c2a 0x2a84672402f8f0a))) (q (q (w 0x125452184ad077a 0x2f4c28d80090162 0x15d400588f506b2 0xc07d854b0186) (w 0x94c0938c4a8017 0x2c622801f189e 0x54406587c50326 0x3ec299854b001e)) (q (w 0x1a2428c8633002a 0x18bc28e888d0f92 0x1e14001802f014a 0xbcc1698c4a8017) (w 0xa429d400f824e 0x147436b80a70d06 0x185401540298326 0xae001800b0f8a))))) (q (q (q (q (w 0xac014801f0031 0x54403787c50326 0x5407d8b250a96 0x29431785190c66) (w 0x2e3c280030016 0x298c41e800f0d99 0x30c06588250f42 0x1a2403d80750a96)) (q (w 0x3e28a866b0f92 0x60200ac04f1041 0x2b1c00cc6db02fe 0x9c1178128803f) (w 0xb6a013c07b0f46 0x38411b4029845e 0x441678cb28057 0x1a2433586f90416))) (q (q (w 0x29401682f705e6 0x28543e485150d9a 0xa2016c2530252 0x145468b802f8cfa) (w 0x157c00140318ea6 0x19ac5ee802a806f 0xe60018515099a 0x113411c82d50b99)) (q (w 0x3294495852703ba 0x1be428a866b1416 0x44c3aa403b814a 0xee06180030076) (w 0x351411e82770a55 0x1ebc3eb868b158e 0x924126803b0f4a 0x1be40a8802b01f6)))) (q (q (q (w 0x33431986910cd6 0x146428a80a50192 0x15d429b8003099a 0x17401c800b0c2a) (w 0x574001402b8006 0xee001803980ba 0x226c004803d194d 0xa8424e849f109e)) (q (w 0x3243aa85370a0e 0xf644958465020a 0x1d5406185a50226 0x160c1bc403d8192) (w 0x2e6c20381d90722 0xf201fcbb70f5e 0xc17d81290492 0x1f2438485190d96))) (q (q (w 0x1ab429b87d7007e 0x133406680cb0006 0x1464319815101f6 0x185401387a50c2a) (w 0xac001800b0076 0x1f4c29b802c804f 0x8f2015c5750006 0x313c551817f05e6)) (q (w 0x145434886c9024e 0x76c36d87c90dde 0x53415187af01fe 0x14dc015824501f6) (w 0xc3e985190c66 0xac29a80148057 0x13c0308030802b 0xae00580270006)))))) (q (q (q (q (q (w 0x560058015004d 0x3241c283ad0215 0x2c0138015099a 0x9140a6802a802b) (w 0x5600a800b004e 0x5400185350451 0x2e3c2800b004e 0x1ec28a89270abd)) (q (w 0xc12987a5002b 0x622013c00b0fa6 0x4540f381a70146 0x52015c2e905de) (w 0x1854013402d84a6 0x9411580168063 0x19ac04b85290026 0x6a42e540178a2a))) (q (q (w 0x14ac34e85e1093e 0x1eec3eb841b0a0e 0x29437c85190d96 0x924126802b04e6) (w 0x2c9400a80c301f6 0x15d403d85370abe 0xaa401f402b8006 0xee03d8bb70f5e)) (q (w 0x34543aa83070541 0x50c02a403d8fae 0x44c0c4805b0786 0xa54004803d05fa) (w 0x1eec3eb85070076 0x18cc4bd85370b4a 0x1c2428c86cb0d5a 0x25c07d80c30f92)))) (q (q (q (w 0x54124855f164a 0xac29a854f0006 0x186400580270062 0x2b3a00ac7a5004e) (w 0x3452015c5e30bc2 0xac2878189130a 0x144c10c82f103ce 0x30c07d86cb0a0e)) (q (w 0x157c59285190836 0x1ec3eb82eb00fa 0x18643dd85330006 0xc4013800b0f4a) (w 0x92400b402b802a 0x157c3e587c3046a 0x5e28a807b164a 0x8ac2fc83750001))) (q (q (w 0x9241268013004a 0x1f143e682350a52 0x157c5928097002e 0x1a442d282cd00f6) (w 0xc05286f90a2a 0x9c005802b0f4a 0x179a000c031002a 0xcb434b813d0a4e)) (q (w 0x45c084866304e6 0x62c6a181dd0416 0xabc1a1806f0566 0x2a8c366851305e2) (w 0x15d42fa87d317ba 0x145433580a50df2 0x45e280030c2a 0x13c00040138016))))) (q (q (q (q (w 0xdcc01a8032802b 0x62c6a185f903ba 0x1f1455182f10566 0x145433587d30f9a) (w 0x400a86150006 0x2a009c0130016 0x405a800108b6 0xf2c13740158026)) (q (w 0x240f7804c802f 0x1b341a1810903ba 0x19ac3e9832d0006 0x5e29980170a2a) (w 0x14cc00b83591a91 0x1f342948022802f 0x6c12987c50fae 0x543e980170006))) (q (q (w 0x5600580010026 0xe1430c80c70f75 0x400a810b093a 0x964024814a802f) (w 0x1f5c03e87ba8047 0xc0118d490c32 0x40098017002a 0xc4415940018016)) (q (w 0x600380008017 0x724551801d0c95 0xb22009c0730a6e 0x1fdc0a880c301f6) (w 0x1ec00081cb0006 0x254c00081cb0006 0x5e0068514802b 0xdc00ecae10f09)))) (q (q (q (w 0x2e45a481888047 0xccc19781a7058e 0x7cc11383e103f2 0x408c852f1156) (w 0xf2401187a4804b 0x9e43680150047 0x40e5802d0005 0xae00386190fa6)) (q (w 0x2a8a011c0270046 0x8740ac402785f2 0x19420a402d8002 0x13c01140318826) (w 0x9c00b874a8067 0x9e3c280010006 0x311c06582f71895 0x19ac03a8785055e))) (q (q (w 0x145455186cd0a26 0x8c1fe81cb004e 0x1f4c00182530002 0x1332013c6150066) (w 0xc28a8a15005e 0x9c3a08785005f 0x401183fd0396 0x8c1fe81cb003a)) (q (w 0x1e7200ec0070002 0x428a855f001a 0x5c001400d8006 0x7b405e40178002) (w 0x14bc23188290042 0x7b400440238002 0x26c423180b7004f 0xce30d8001003a)))))))) (q (q (q (q (q (w 0x1704123805d0dd9 0x13042f981850ae2 0x77407289bd0bb6 0x16a404387ff01f6) (w 0x1a4c4598aed18ca 0x118c079800901ae 0x85430a801d0002 0x8e01980230006)) (q (w 0x171c2c380e50bb5 0x23c42da8a5d08ba 0x8c1e38413086e 0x22011c0010066) (w 0x42978021053a 0x62019c0010402 0xb4c0c988d903b6 0x223417b82f30022))) (q (q (w 0x1b3431986890dde 0x14643e4851d1546 0x1f4c00185f50aea 0x6653a80088023) (w 0xcc01180110f09 0xc36487d68023 0x4600887d30f0a 0x6140c1808906b5)) (q (w 0x354165825d065e 0x2264188800b01a2 0x408c801d0006 0x2e008861b004a) (w 0x2e6c3d240118c2a 0x62c16e867910f6 0x624139856716aa 0x9bc2f685dd075e)))) (q (q (q (w 0x90c00483730922 0x12c010829d0186 0x429782eb0006 0x8a43c280110016) (w 0x8600080030a5e 0x8e0c9833510c1 0x32c124824d0f8a 0x3409489d90c5e)) (q (w 0xc3eb82fb014a 0x4401087850002 0x31942188030801b 0xbec01780c3011e) (w 0x1e14000801d0fae 0x81400680110016 0x3630b800b8002 0x12cc2318153004d))) (q (q (w 0x2c00e8001131a 0xc30c80728023 0x2c0008011034a 0x119c25f4011801a) (w 0x62010c001003a 0x12cc010843d000a 0x1b2439d4005803a 0x1f4c12980051916)) (q (w 0x3400886190006 0x1c00a87850016 0x740698038800b 0x5a005c6150006) (w 0x1d43e2819300da 0x144c17b82f3111a 0x94c55186cd0a3a 0x2c006c7d30006))))) (q (q (q (q (w 0x4a005c7850c2a 0x400187d303a2 0x3a008c0030266 0x1eb41798075003e) (w 0x1b24551801b024e 0x1bbc34481b30a6e 0x3e00187d30f92 0x463c2800b0022)) (q (w 0x1e8c67f80290251 0x294317855f099a 0x3f407d8cec8027 0xc00580010026) (w 0x42c04a87fe802f 0x1e1400e8001002e 0x32c43d803e802f 0x1743d2851d019a))) (q (q (w 0xc28c86330026 0x1400b85370016 0x1f5c47c873c800b 0x2421487c90d12) (w 0x784515896f08ce 0x140858385095e 0x4005801d0006 0x1332002c7850022)) (q (w 0x8c00140098052 0x32c3e2862f0002 0x3514124824d0012 0x1a243eb82fb0252) (w 0xc052862f0f92 0x543c2800b000a 0xe30b80019862 0x213c01080530059)))) (q (w 0x16000801d0966 0x140008619001d 0x32001c7850006 0x1e1400080030c32) (w 0x802b000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h59 h61 h62 h71 h79 h95 h96 h97 h107 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2563651 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1069,Z1965,(R (R Z3094 u59 59) u64 64)⟩,⟨Z363,Z1251,(R u98 Z2157 98),Z3591⟩,⟨(R u15 Z630 15),(R u32 Z1407 32),(R Z2380 u126 126),Z3847⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u107 Z1780 107),(R (R Z2747 u119 119) u125 125),Z4046⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1119 82),Z2020,Z3319⟩,⟨(R u65 Z434 65),(R Z1285 u81 81),Z2236,Z3644⟩,⟨(R Z668 u79 79),Z1455,(R u128 Z2477 128),Z3886⟩,⟨Z949,(R u98 Z1828 98),(R (R Z2804 u114 114) u126 126),Z4110⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z1179 u71 71) u95 95) u119 119),Z2052,Z3445⟩,⟨(R Z510 u66 66),(R u82 Z1328 82),Z2269,Z3745⟩,⟨Z720,(R (R Z1499 u95 95) u125 125),Z2623,Z3923⟩,⟨(R u18 Z981 18),Z1886,(R Z2908 u119 119),Z4155⟩⟩,⟨⟨(R Z296 u66 66),Z1205,Z2100,Z3517⟩,⟨Z588,Z1375,Z2330,Z3803⟩,⟨(R u32 (R u15 Z783 15) 32),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z2673 u50 50),Z3955⟩,⟨Z1032,(R u34 Z1916 34),Z2968,Z1032⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1077 18),(R Z1983 u55 55),Z3113⟩,⟨(R Z400 u71 71),(R Z1260 u17 17),Z2166,Z3614⟩,⟨(R u15 Z634 15),Z1423,(R u63 (R u15 Z2392 15) 63),Z3858⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1791,(R (R Z2752 u119 119) u125 125),Z4055⟩⟩,⟨⟨Z172,Z1129,Z2029,Z3325⟩,⟨(R u65 Z443 65),(R u18 Z1290 18),(R Z2247 u43 43),Z3680⟩,⟨Z701,(R (R Z1470 u31 31) u61 61),Z2499,Z3901⟩,⟨Z953,(R u98 Z1839 98),Z2872,Z4127⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1184 32),Z2060,Z3464⟩,⟨(R u15 Z518 15),(R u82 Z1334 82),(R Z2297 u61 61),Z3760⟩,⟨(R u15 Z725 15),(R u32 Z1503 32),(R (R Z2642 u119 119) u123 123),Z3931⟩,⟨(R u82 Z997 82),Z1893,(R (R Z2934 u59 59) u61 61),Z4159⟩⟩,⟨⟨(R u15 Z308 15),Z1215,Z2109,Z3540⟩,⟨Z599,(R (R Z1390 u95 95) u123 123),Z2344,Z3816⟩,⟨(R u32 (R u15 Z787 15) 32),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2681,Z3959⟩,⟨(R Z1044 u17 17),(R u98 Z1936 98),Z2994,(R Z1044 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1089 18),(R (R Z2006 u71 71) u111 111),(R Z3121 u123 123)⟩,⟨(R Z404 u71 71),Z1267,(R u107 Z2211 107),Z3619⟩,⟨Z652,Z1430,Z2435,Z3868⟩,⟨Z934,(R u34 Z1800 34),(R (R Z2778 u50 50) u62 62),Z4061⟩⟩,⟨⟨Z176,Z1141,Z2040,Z3335⟩,⟨(R u65 Z450 65),(R u18 Z1303 18),(R u107 Z2254 107),Z3696⟩,⟨Z706,Z1479,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3909⟩,⟨Z963,Z1866,(R (R Z2883 u55 55) u64 64),Z4135⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1190 32),Z2083,Z3489⟩,⟨Z541,Z1344,Z2307,Z3765⟩,⟨(R (R u15 Z748 15) u31 31),Z1532,Z2647,Z3937⟩,⟨(R u82 Z1007 82),(R Z1900 u97 97),Z2947,Z4163⟩⟩,⟨⟨(R u15 Z315 15),(R Z1234 u96 96),(R u34 Z2125 34),Z3560⟩,⟨Z613,Z1394,Z2359,Z3829⟩,⟨(R u32 Z797 32),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2697 u114 114),Z4032⟩,⟨Z1052,(R u98 Z1943 98),(R (R Z3016 u114 114) u126 126),Z1052⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1109 82),Z2011,(R u128 (R u127 Z3298 127) 128)⟩,⟨(R u1 Z420 1),Z1274,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3635⟩,⟨Z664,(R Z1446 u96 96),(R Z2459 u64 64),Z3882⟩,⟨(R Z938 u17 17),(R u34 Z1811 34),Z2789,Z4104⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1155 u31 31) u55 55),Z2044,Z3382⟩,⟨Z488,(R u82 Z1319 82),(R u107 Z2259 107),Z3733⟩,⟨Z716,(R (R Z1495 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3915⟩,⟨(R Z969 u81 81),(R Z1877 u33 33),Z2901,Z4139⟩⟩,⟨⟨Z277,(R u32 Z1197 32),(R u107 Z2093 107),Z3496⟩,⟨(R u107 Z548 107),(R (R Z1364 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3794⟩,⟨(R u15 Z779 15),(R (R Z1550 u96 96) u126 126),Z2655,Z3945⟩,⟨(R u82 Z1011 82),Z1905,(R (R Z2960 u123 123) u125 125),(R u82 Z1011 82)⟩⟩,⟨⟨Z319,Z1242,(R u98 Z2148 98),Z3577⟩,⟨Z617,(R u32 Z1400 32),Z2370,Z3837⟩,⟨Z821,(R (R Z1770 u33 33) u43 43),(R (R Z2722 u55 55) u61 61),Z4040⟩,⟨Z1059,(R u98 Z1950 98),Z3087,Z1059⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1070 u81 81),Z1971,(R (R Z3096 u59 59) u64 64)⟩,⟨Z392,Z1254,(R u98 Z2160 98),Z3596⟩,⟨(R u15 Z631 15),(R u32 Z1411 32),(R Z2381 u126 126),Z3848⟩,⟨(R u82 Z906 82),(R u107 Z1781 107),(R (R Z2748 u119 119) u125 125),Z4048⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1120 82),Z2021,Z3321⟩,⟨(R u65 Z437 65),(R Z1286 u81 81),Z2240,Z3651⟩,⟨(R Z670 u79 79),Z1464,(R u128 Z2481 128),Z3895⟩,⟨Z950,(R u98 Z1829 98),(R (R Z2805 u114 114) u126 126),Z4112⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z1180 u71 71) u95 95) u119 119),Z2055,Z3460⟩,⟨Z512,(R u82 Z1329 82),Z2275,Z3749⟩,⟨Z721,Z1500,Z2630,Z3924⟩,⟨(R u18 Z982 18),Z1887,Z2912,Z4156⟩⟩,⟨⟨(R Z298 u66 66),Z1211,(R u107 Z2102 107),Z3521⟩,⟨Z590,Z1381,Z2331,Z3806⟩,⟨(R u15 Z784 15),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2678,Z3956⟩,⟨Z1038,(R u34 Z1917 34),Z2969,Z1038⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1081 18),(R Z1984 u55 55),(R u128 Z3114 128)⟩,⟨(R Z401 u71 71),Z1262,(R u107 Z2198 107),Z3616⟩,⟨Z643,Z1424,(R u63 Z2396 63),Z3860⟩,⟨Z917,(R u107 Z1792 107),Z2753,Z4056⟩⟩,⟨⟨Z173,Z1130,Z2031,Z3327⟩,⟨(R u65 Z446 65),(R u18 Z1293 18),(R u107 Z2250 107),Z3684⟩,⟨Z703,(R (R Z1471 u31 31) u61 61),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3902⟩,⟨Z960,(R u98 Z1841 98),Z2878,Z4129⟩⟩,⟨⟨(R u65 Z226 65),Z1186,Z2063,Z3465⟩,⟨(R u15 Z524 15),Z1337,(R Z2299 u61 61),Z3762⟩,⟨(R u15 Z729 15),(R u32 Z1512 32),(R Z2644 u123 123),Z3934⟩,⟨(R u82 Z998 82),Z1894,(R (R Z2935 u59 59) u61 61),Z4160⟩⟩,⟨⟨(R u15 Z309 15),Z1218,(R Z2115 u97 97),Z3543⟩,⟨Z605,(R Z1391 u123 123),(R Z2354 u62 62),Z3817⟩,⟨Z790,(R u98 Z1735 98),Z2682,(R (R Z3960 u62 62) u126 126)⟩,⟨(R Z1046 u17 17),(R u98 Z1937 98),Z2995,(R Z1046 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1094 18),(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z406,Z1268,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3620⟩,⟨Z653,Z1436,Z2446,Z3875⟩,⟨Z935,(R u34 Z1801 34),(R (R Z2779 u50 50) u62 62),Z4062⟩⟩,⟨⟨Z184,(R (R Z1151 u31 31) u55 55),Z2041,Z3337⟩,⟨(R u65 Z452 65),(R u18 Z1305 18),(R u107 Z2256 107),Z3697⟩,⟨Z707,Z1481,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3912⟩,⟨(R Z964 u81 81),Z1868,(R (R Z2884 u55 55) u64 64),Z4136⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1191 32),(R (R Z2086 u33 33) u43 43),Z3491⟩,⟨(R u107 Z542 107),Z1349,Z2311,Z3773⟩,⟨(R (R u15 Z749 15) u31 31),Z1534,Z2652,Z3938⟩,⟨(R u82 Z1008 82),(R Z1901 u97 97),Z2948,(R (R Z4164 u62 62) u126 126)⟩⟩,⟨⟨Z316,Z1235,(R u34 Z2128 34),Z3572⟩,⟨Z614,(R u32 Z1395 32),Z2362,Z3830⟩,⟨Z814,Z1746,(R Z2699 u114 114),(R (R Z4033 u62 62) u126 126)⟩,⟨Z1053,(R u98 Z1944 98),(R (R Z3017 u114 114) u126 126),Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1113 82),Z2013,(R u128 (R (R Z3316 u96 96) u126 126) 128)⟩,⟨(R u1 Z421 1),Z1277,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3637⟩,⟨(R Z665 u79 79),Z1447,(R Z2460 u64 64),Z3883⟩,⟨(R Z940 u17 17),(R u34 Z1813 34),Z2795,Z4105⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1176 u71 71) u95 95),Z2045,Z3385⟩,⟨Z497,(R u82 Z1322 82),Z2262,Z3735⟩,⟨Z717,(R (R Z1496 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3916⟩,⟨Z970,Z1880,(R u128 Z2903 128),(R (R Z4140 u62 62) u126 126)⟩⟩,⟨⟨Z283,(R u32 Z1199 32),(R u107 Z2094 107),Z3498⟩,⟨(R u107 Z554 107),(R (R Z1366 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3799⟩,⟨(R u32 (R u15 Z780 15) 32),(R (R Z1552 u96 96) u126 126),Z2656,Z3949⟩,⟨(R u82 Z1012 82),(R u34 Z1906 34),(R (R Z2961 u123 123) u125 125),(R u82 Z1012 82)⟩⟩,⟨⟨(R u15 Z320 15),Z1245,(R u98 Z2151 98),Z3578⟩,⟨Z618,(R u32 Z1401 32),(R Z2376 u126 126),Z3840⟩,⟨(R (R Z827 u79 79) u96 96),(R u107 Z1777 107),(R (R Z2726 u55 55) u61 61),Z4041⟩,⟨Z1063,Z1955,Z3091,Z1063⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1072 u81 81),(R Z1979 u55 55),(R u128 Z3109 128)⟩,⟨Z398,(R Z1256 u17 17),(R u98 Z2161 98),Z3602⟩,⟨(R u15 Z632 15),(R u32 Z1412 32),(R u63 Z2385 63),Z3849⟩,⟨(R u82 Z907 82),(R u107 Z1789 107),(R Z2749 u119 119),(R (R Z4049 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1121 82),Z2025,Z3323⟩,⟨(R u65 Z440 65),(R Z1287 u81 81),Z2241,Z3661⟩,⟨Z671,(R Z1468 u31 31),(R Z2483 u111 111),Z3896⟩,⟨Z951,(R u98 Z1836 98),Z2859,(R (R Z4113 u62 62) u126 126)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1181 u71 71) u95 95) u119 119),Z2057,Z3462⟩,⟨(R u15 Z513 15),(R u82 Z1331 82),Z2276,Z3756⟩,⟨Z722,(R u32 Z1501 32),Z2636,Z3928⟩,⟨(R u18 Z983 18),Z1888,Z2932,(R (R Z4157 u62 62) u126 126)⟩⟩,⟨⟨(R u15 Z302 15),Z1212,(R u107 Z2103 107),Z3524⟩,⟨Z593,(R Z1388 u95 95),Z2333,Z3810⟩,⟨(R u32 (R u15 Z785 15) 32),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2679,Z3957⟩,⟨Z1039,(R u34 Z1922 34),(R (R Z2990 u50 50) u62 62),Z1039⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1083 18),Z1985,(R u128 Z3115 128)⟩,⟨(R Z402 u71 71),Z1264,(R u107 Z2200 107),Z3617⟩,⟨Z650,Z1428,(R u63 (R u15 Z2398 15) 63),Z3861⟩,⟨Z924,(R Z1795 u97 97),Z2756,Z4059⟩⟩,⟨⟨Z174,Z1132,Z2033,Z3328⟩,⟨(R u65 Z447 65),(R u18 Z1297 18),(R u107 Z2252 107),Z3686⟩,⟨Z704,(R (R Z1473 u31 31) u61 61),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3906⟩,⟨Z961,Z1850,(R (R Z2880 u55 55) u64 64),Z4131⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1187 32),Z2064,Z3467⟩,⟨(R u15 Z529 15),Z1341,(R Z2300 u61 61),Z3763⟩,⟨(R u15 Z735 15),(R u32 Z1514 32),(R (R Z2645 u119 119) u123 123),Z3935⟩,⟨(R u82 Z999 82),Z1898,(R (R Z2938 u59 59) u61 61),(R (R Z4161 u62 62) u126 126)⟩⟩,⟨⟨Z310,Z1224,(R u34 Z2119 34),Z3546⟩,⟨Z607,(R (R Z1392 u95 95) u123 123),Z2356,Z3823⟩,⟨(R u32 Z793 32),(R u98 Z1736 98),Z2693,Z4017⟩,⟨(R Z1048 u17 17),(R u98 Z1938 98),Z3001,(R Z1048 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1103 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R u128 (R u127 Z3295 127) 128)⟩,⟨(R u1 Z411 1),Z1271,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3632⟩,⟨Z654,Z1440,(R Z2456 u64 64),Z3880⟩,⟨Z936,(R u34 Z1802 34),Z2782,Z4063⟩⟩,⟨⟨Z185,(R (R Z1153 u31 31) u55 55),Z2042,Z3339⟩,⟨Z455,(R u18 Z1306 18),(R u107 Z2257 107),Z3706⟩,⟨Z713,Z1490,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3913⟩,⟨(R Z966 u81 81),Z1872,(R u128 Z2899 128),Z4137⟩⟩,⟨⟨(R Z244 u71 71),Z1192,(R (R Z2088 u33 33) u43 43),Z3493⟩,⟨Z546,Z1355,(R (R Z2323 u111 111) u125 125),Z3787⟩,⟨(R (R u15 Z750 15) u31 31),(R (R Z1548 u96 96) u126 126),Z2653,(R (R Z3939 u62 62) u126 126)⟩,⟨(R u82 Z1009 82),(R Z1903 u97 97),Z2958,(R (R Z4166 u62 62) u126 126)⟩⟩,⟨⟨(R u15 Z317 15),Z1236,(R u34 Z2131 34),Z3574⟩,⟨Z615,Z1398,Z2364,Z3832⟩,⟨Z816,Z1765,Z2700,Z4034⟩,⟨Z1057,(R u98 Z1948 98),Z3071,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1114 82),Z2016,Z3317⟩,⟨(R u1 Z423 1),Z1280,Z2223,Z3639⟩,⟨(R Z666 u79 79),Z1452,(R u128 Z2473 128),Z3884⟩,⟨(R Z941 u17 17),(R u98 Z1826 98),(R (R Z2800 u114 114) u126 126),Z4108⟩⟩,⟨⟨Z194,(R (R Z1177 u95 95) u119 119),Z2046,Z3424⟩,⟨Z498,(R u82 Z1323 82),Z2265,Z3739⟩,⟨Z718,(R (R Z1497 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),(R (R Z3917 u62 62) u126 126)⟩,⟨(R u18 Z971 18),Z1881,Z2904,Z4153⟩⟩,⟨⟨Z287,(R u32 Z1200 32),Z2096,Z3500⟩,⟨(R u107 Z558 107),(R (R Z1367 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3800⟩,⟨(R u15 Z781 15),(R u32 Z1617 32),(R Z2670 u50 50),Z3951⟩,⟨Z1023,(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125),Z1023⟩⟩,⟨⟨Z323,Z1247,(R u98 Z2152 98),Z3579⟩,⟨(R u15 Z621 15),Z1403,(R Z2378 u126 126),Z3842⟩,⟨(R (R Z828 u79 79) u96 96),Z1778,Z2736,Z4044⟩,⟨Z1064,Z1958,(R (R Z3092 u59 59) u64 64),Z1064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1074 u81 81),(R Z1982 u55 55),(R u128 Z3110 128)⟩,⟨Z399,(R Z1259 u17 17),(R u98 Z2163 98),Z3613⟩,⟨(R u15 Z633 15),(R u32 Z1413 32),(R u63 Z2390 63),Z3854⟩,⟨(R u82 Z910 82),(R u107 Z1790 107),(R (R Z2750 u119 119) u125 125),Z4053⟩⟩,⟨⟨(R Z139 u71 71),Z1126,Z2028,Z3324⟩,⟨(R u65 Z441 65),Z1288,Z2242,Z3668⟩,⟨Z700,(R (R Z1469 u31 31) u61 61),Z2488,Z3900⟩,⟨Z952,(R u98 Z1837 98),Z2871,Z4124⟩⟩,⟨⟨(R u1 Z212 1),Z1182,Z2058,Z3463⟩,⟨(R u15 Z517 15),(R u82 Z1332 82),Z2285,Z3758⟩,⟨Z723,(R u32 Z1502 32),(R (R Z2641 u119 119) u123 123),Z3930⟩,⟨(R u18 Z985 18),Z1892,(R (R Z2933 u59 59) u61 61),Z4158⟩⟩,⟨⟨(R u15 Z305 15),Z1214,(R u107 Z2106 107),Z3536⟩,⟨Z595,(R (R Z1389 u95 95) u123 123),Z2342,Z3813⟩,⟨(R u15 Z786 15),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2680,Z3958⟩,⟨Z1043,(R u98 Z1932 98),(R (R Z2991 u50 50) u62 62),Z1043⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1087 18),(R (R Z2005 u111 111) u119 119),(R u128 Z3116 128)⟩,⟨(R Z403 u71 71),Z1265,(R u107 Z2205 107),Z3618⟩,⟨Z651,Z1429,(R u63 (R u15 Z2402 15) 63),Z3866⟩,⟨Z926,Z1799,Z2757,Z4060⟩⟩,⟨⟨Z175,Z1135,Z2039,Z3333⟩,⟨(R u65 Z449 65),(R u18 Z1299 18),(R u107 Z2253 107),Z3688⟩,⟨Z705,Z1478,Z2525,Z3908⟩,⟨Z962,Z1852,(R (R Z2881 u55 55) u64 64),(R (R Z4132 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z237 65),Z1189,Z2074,Z3488⟩,⟨(R Z536 u43 43),Z1343,(R Z2302 u61 61),Z3764⟩,⟨(R (R u15 Z747 15) u31 31),(R Z1525 u62 62),(R (R Z2646 u119 119) u123 123),Z3936⟩,⟨(R u82 Z1000 82),(R Z1899 u97 97),Z2946,Z4162⟩⟩,⟨⟨(R u15 Z314 15),(R Z1230 u96 96),(R u34 Z2122 34),Z3559⟩,⟨Z612,(R (R Z1393 u95 95) u123 123),Z2357,Z3826⟩,⟨(R u32 Z796 32),(R u98 Z1739 98),(R Z2696 u114 114),Z4030⟩,⟨Z1051,(R u98 Z1942 98),Z3007,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1107 82),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u128 (R u127 Z3296 127) 128)⟩,⟨(R u1 Z417 1),Z1273,(R (R u107 Z2220 107) u123 123),Z3633⟩,⟨Z663,(R Z1442 u96 96),(R Z2458 u64 64),Z3881⟩,⟨Z937,(R u34 Z1810 34),Z2783,(R (R Z4064 u62 62) u126 126)⟩⟩,⟨⟨Z187,(R (R Z1154 u31 31) u55 55),Z2043,Z3341⟩,⟨Z486,(R u82 Z1316 82),(R u107 Z2258 107),Z3726⟩,⟨Z715,(R Z1494 u95 95),Z2594,Z3914⟩,⟨(R Z967 u81 81),(R Z1875 u33 33),(R u128 Z2900 128),Z4138⟩⟩,⟨⟨Z275,(R u32 Z1196 32),(R u107 Z2091 107),Z3495⟩,⟨(R u107 Z547 107),(R (R Z1363 u31 31) u59 59),(R Z2324 u111 111),Z3789⟩,⟨Z777,(R (R Z1549 u96 96) u126 126),Z2654,Z3944⟩,⟨(R u82 Z1010 82),(R Z1904 u97 97),(R (R Z2959 u123 123) u125 125),(R (R Z4167 u62 62) u126 126)⟩⟩,⟨⟨(R u15 Z318 15),Z1239,(R u98 Z2145 98),Z3575⟩,⟨Z616,(R u32 Z1399 32),Z2368,Z3835⟩,⟨Z818,(R (R Z1768 u33 33) u43 43),(R (R Z2721 u55 55) u61 61),Z4038⟩,⟨Z1058,(R u98 Z1949 98),Z3085,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1115 82),Z2019,Z3318⟩,⟨(R u1 Z424 1),(R Z1282 u81 81),Z2235,Z3641⟩,⟨(R Z667 u79 79),Z1453,(R u128 Z2475 128),Z3885⟩,⟨Z948,(R u98 Z1827 98),(R (R Z2801 u114 114) u126 126),Z4109⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1178 u71 71) u119 119),Z2047,Z3437⟩,⟨(R Z509 u66 66),(R u82 Z1325 82),Z2267,Z3741⟩,⟨Z719,(R Z1498 u125 125),(R (R Z2620 u55 55) u59 59),Z3918⟩,⟨(R u18 Z972 18),Z1882,(R u128 Z2905 128),Z4154⟩⟩,⟨⟨Z288,(R u32 Z1202 32),Z2097,Z3505⟩,⟨(R Z559 u79 79),Z1370,Z2329,Z3801⟩,⟨(R u15 Z782 15),(R u32 Z1620 32),(R Z2671 u50 50),Z3952⟩,⟨Z1027,(R u34 Z1911 34),Z2965,Z1027⟩⟩,⟨⟨Z353,Z1248,(R u98 Z2154 98),Z3589⟩,⟨(R u15 Z622 15),(R u32 Z1406 32),(R Z2379 u126 126),Z3845⟩,⟨(R u18 Z890 18),Z1779,Z2745,Z4045⟩,⟨Z1065,Z1962,(R (R Z3093 u59 59) u64 64),Z1065⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
