import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2577777 : Store4 := (node (node (node (node (node (lf 155655) (lf 35737416572945) (lf 4501428942933745811482) (lf 3162451)) (node (lf 927820697673220230) (lf 67624059232283) (lf 136905372803303) (lf 126454307012636)) (node (lf 6789122479188201341064) (lf 127007486173319) (lf 1990771) (lf 126456320278586)) (node (lf 1368103) (lf 114912858316945) (lf 68727732084797) (lf 16644014200))) (node (node (lf 13355835527) (lf 16308920467) (lf 778319) (lf 3211631)) (node (lf 7674638256168252850316) (lf 35738222026781) (lf 138004481728683) (lf 15704342558)) (node (lf 85232590957988797898440714) (lf 58829174317131) (lf 2007157) (lf 13825065027)) (node (lf 7046766631) (lf 1744981) (lf 909407) (lf 7046766631))) (node (node (lf 13624254603) (lf 1499191) (lf 133606435250403) (lf 13087408144)) (node (lf 14161240211) (lf 4228309023) (lf 110016824868412175078228012) (lf 102266258800686)) (node (lf 8117414157133615890572) (lf 13758980237) (lf 66528440393817) (lf 128656685744206)) (node (lf 128655344124075) (lf 14967054487) (lf 3162371) (lf 128655344124075))) (node (node (lf 43432789811215) (lf 101167352037526) (lf 128108608643239) (lf 13087473688)) (node (lf 10256632912558071889926) (lf 11953940565911115726914) (lf 1974385) (lf 13087719478)) (node (lf 2214830105) (lf 936862535504150670) (lf 136904768684216) (lf 16643981413)) (node (lf 97318524477583) (lf 8120901657) (lf 3326247) (lf 97318524477583)))) (node (node (node (lf 1597575) (lf 11879694480) (lf 6241869901) (lf 3211609)) (node (lf 1187857) (lf 4501284809600976371738) (lf 131957033582792) (lf 136349911810076)) (node (lf 7969822190145161576584) (lf 5973352521) (lf 138005152948435) (lf 136351925076026)) (node (lf 88859811084653856798556166) (lf 132505178579089) (lf 4722929499901061333052) (lf 88859811084653856798556166))) (node (node (lf 7305658333200028598407) (lf 133603213598867) (lf 6375989279) (lf 3252619)) (node (lf 1812127763) (lf 68723839311917) (lf 1126029664987136170) (lf 1015838)) (node (lf 102265051635858) (lf 129206375243915) (lf 16712114419) (lf 15436636262)) (node (lf 58827026571307) (lf 14832804051) (lf 2056415) (lf 58827026571307))) (node (node (lf 11476885643) (lf 65424633159703) (lf 827491) (lf 126453501706256)) (node (lf 10268876947) (lf 4722659250934311747632) (lf 16108069068) (lf 113261375242286)) (node (lf 3468267126078467915790) (lf 15906611405) (lf 66528305946681) (lf 13825441870)) (node (lf 3288703019) (lf 14161600663) (lf 3326211) (lf 3288703019))) (node (node (lf 25840603750407) (lf 35737953558553) (lf 127558852821158) (lf 128653061865496)) (node (lf 10268893319) (lf 1679561) (lf 4722875450107926216784) (lf 126456051843126)) (node (lf 2214797329) (lf 1712209) (lf 8389615707) (lf 133056342933606)) (node (lf 96768768688270) (lf 16711885001) (lf 3309875) (lf 96768768688270)))) (node (node (node (lf 106662426919046) (lf 63225878470707) (lf 8389369941) (lf 3195235)) (node (lf 97317584773261) (lf 138001260044443) (lf 61030211084363) (lf 12482723870)) (node (lf 50029859676187) (lf 14564270279) (lf 138005018599603) (lf 737344)) (node (lf 127005338427527) (lf 1080978823225868432) (lf 1056879) (lf 127005338427527))) (node (node (lf 109961364447366) (lf 2007219) (lf 576512435524665376) (lf 85771570872336)) (node (lf 5570453523) (lf 4362592315) (lf 1941613) (lf 13825064995)) (node (lf 121506840682651) (lf 1053955576127045770) (lf 8121147507) (lf 16241942642)) (node (lf 90067113590792198824411146) (lf 16443449557) (lf 1056893) (lf 90067113590792198824411146))) (node (node (lf 86321394720907) (lf 4353710855362368028694) (lf 1892455) (lf 136349106503696)) (node (lf 10537345173) (lf 581699) (lf 7584210991) (lf 128654538260526)) (node (lf 35736342749213) (lf 1695823) (lf 4722911483302723125304) (lf 16107044954)) (node (lf 26941189349391) (lf 118761350283414) (lf 3244315) (lf 26941189349391))) (node (node (lf 96216999387275) (lf 66524816023577) (lf 66528037642343) (lf 10201563160)) (node (lf 819738705199775878) (lf 1630279) (lf 132507057856689) (lf 136351656640566)) (node (lf 10805805200) (lf 5436465169) (lf 8255332411) (lf 133056611369066)) (node (lf 35737416622125) (lf 136903761928345) (lf 3178821) (lf 35737416622125)))) (node (node (node (lf 9597689991) (lf 12282388627) (lf 14832795804) (lf 3309929)) (node (lf 114910844690577) (lf 1126003273486385306) (lf 4501501008774590709802) (lf 13825064990)) (node (lf 32437673615371) (lf 14027399305) (lf 1126034063570518194) (lf 16107044928)) (node (lf 126456052375686) (lf 16309199059) (lf 1007679) (lf 126456052375686))) (node (node (lf 2885902347) (lf 1548437) (lf 63229100089443) (lf 100065222246416)) (node (lf 10403111059) (lf 4228341815) (lf 68726792478797) (lf 16241279011)) (node (lf 8117288054694580748428) (lf 7315628109) (lf 7986896951) (lf 1597564)) (node (lf 129205167055019) (lf 14967054547) (lf 8658034753) (lf 129205167055019))) (node (node (lf 112160656195725) (lf 100617327796375) (lf 4353927054535982596134) (lf 95667712540696)) (node (lf 17044108140551) (lf 1630403) (lf 7449927759) (lf 11677958190)) (node (lf 2214846489) (lf 4058707078566841499662) (lf 136905574121688) (lf 15435874405)) (node (lf 4058562945784431820814) (lf 8120901717) (lf 3260709) (lf 4058562945784431820814))) (node (node (lf 113811198713999) (lf 136901614297241) (lf 66527500754985) (lf 10469507100)) (node (lf 101715631349911) (lf 127007486189767) (lf 132506990739632) (lf 13087752250)) (node (lf 417827) (lf 7583965257) (lf 16846315755) (lf 136355548954736)) (node (lf 62126769446959) (lf 67626206978123) (lf 3293509) (lf 62126769446959))))) (node (node (node (node (lf 9518817198302440800262) (lf 62126769446953) (lf 4501428942383386017818) (lf 3277139)) (node (lf 927837190414786698) (lf 4501284810151336230954) (lf 132506789404873) (lf 128653330300956)) (node (lf 7969714099905612644488) (lf 15503777927) (lf 4501537042520553046098) (lf 128655343566906)) (node (lf 56628003282983) (lf 132505178595529) (lf 68727732019261) (lf 56628003282983))) (node (node (lf 11208417415) (lf 102816619585683) (lf 778271) (lf 3285391)) (node (lf 7674638256168252850312) (lf 68723839311931) (lf 129207851638955) (lf 16107044894)) (node (lf 102814874558611) (lf 58829979639883) (lf 68727597867123) (lf 13826023502)) (node (lf 7046832169) (lf 6241853525) (lf 909375) (lf 7046832169))) (node (node (lf 10403045515) (lf 65424767508519) (lf 128658297348290) (lf 113259361976336)) (node (lf 14161436819) (lf 4228243487) (lf 132507057873101) (lf 11677466670)) (node (lf 3468267126628559306774) (lf 14832771277) (lf 66528440393785) (lf 131955220676686)) (node (lf 128654538793098) (lf 14564253847) (lf 3187075) (lf 128654538793098))) (node (node (lf 43433863553039) (lf 100617260679318) (lf 128108608413863) (lf 113259898847256)) (node (lf 100615582834835) (lf 1646787) (lf 62129856946257) (lf 113261912113206)) (node (lf 35736342732817) (lf 999913480378728590) (lf 2056315) (lf 1015909)) (node (lf 96218744414351) (lf 12691900403601361141784) (lf 3162411) (lf 96218744414351)))) (node (node (node (lf 1204363) (lf 16107577518) (lf 8389369947) (lf 3277145)) (node (lf 88520417992841) (lf 138001394393267) (lf 136355080093896) (lf 10469998620)) (node (lf 7969822190145161560200) (lf 7047094345) (lf 134706483716307) (lf 12483264570)) (node (lf 88859811120682653817520134) (lf 132505178546321) (lf 4722929499901061201980) (lf 88859811120682653817520134))) (node (node (lf 84122371432583) (lf 1515699) (lf 1827023) (lf 3187075)) (node (lf 3422740499) (lf 68723839311901) (lf 1062978719843958954) (lf 12214255651)) (node (lf 102265051635850) (lf 129206509461643) (lf 16443662549) (lf 15705071722)) (node (lf 58827831894059) (lf 16443416787) (lf 2048222) (lf 58827831894059))) (node (node (lf 13624369291) (lf 2287648496959042666518) (lf 860261) (lf 128652524994576)) (node (lf 117108257235091) (lf 4722659250934311747616) (lf 7584211051) (lf 11677679662)) (node (lf 1318945) (lf 14832738445) (lf 4722911483303528562776) (lf 827482)) (node (lf 4094009387) (lf 14966907031) (lf 3350935) (lf 4094009387))) (node (node (lf 43432789794823) (lf 66524816023607) (lf 127558852591782) (lf 131951596797976)) (node (lf 12282175639) (lf 1745097) (lf 4722875450107926216752) (lf 128655075131446)) (node (lf 4362346521) (lf 5436465229) (lf 8389615675) (lf 136354877866086)) (node (lf 96768768655502) (lf 14564270233) (lf 3211577) (lf 96768768655502)))) (node (node (node (lf 1543626759) (lf 11289668611578869858322) (lf 8389369933) (lf 3309923)) (node (lf 114909770817677) (lf 846779546229620890) (lf 4501501009324950700106) (lf 524318)) (node (lf 50031738724379) (lf 15638012103) (lf 138005018468531) (lf 827456)) (node (lf 127005875298439) (lf 1728595) (lf 1056831) (lf 127005875298439))) (node (node (lf 1138699) (lf 1548473) (lf 576512435524599840) (lf 9663922192)) (node (lf 10134659219) (lf 4362592311) (lf 68727060930667) (lf 737315)) (node (lf 121508719730843) (lf 1679437) (lf 8121147495) (lf 16643981379)) (node (lf 90068884478223274941366282) (lf 16443482325) (lf 8658067521) (lf 90068884478223274941366282))) (node (node (lf 112709673787531) (lf 4353710854812276670486) (lf 65427989127267) (lf 9664692240)) (node (lf 117108525703317) (lf 614467) (lf 7449960551) (lf 131953073193006)) (node (lf 2214846493) (lf 61028331806795) (lf 136905641238745) (lf 16241279066)) (node (lf 61026184060943) (lf 122060287819926) (lf 3178789) (lf 61026184060943))) (node (node (lf 113809185431691) (lf 11511308765289750265880) (lf 62129454243913) (lf 10469228572)) (node (lf 1253401) (lf 56630151012359) (lf 132507057660081) (lf 12214829110)) (node (lf 10805772432) (lf 62127843434513) (lf 8255266907) (lf 136355146301546)) (node (lf 35737416622121) (lf 1117012018828214424) (lf 3195205) (lf 35737416622121)))) (node (node (node (lf 11208302727) (lf 16308953267) (lf 14832730268) (lf 3342697)) (node (lf 6493974569610265067656) (lf 1126002723126591642) (lf 138004616011947) (lf 737310)) (node (lf 50029859659787) (lf 15638143177) (lf 1126034063570387122) (lf 16241279040)) (node (lf 1035927981531652230) (lf 14295916691) (lf 974959) (lf 1035927981531652230))) (node (node (lf 9597722763) (lf 2007229) (lf 106993846205060452603936802) (lf 102264245534736)) (node (lf 12013723795) (lf 4228341807) (lf 68726792478765) (lf 16643981347)) (node (lf 8117414157133615939732) (lf 14027432139) (lf 7986798647) (lf 13825163342)) (node (lf 129204361715851) (lf 14564352199) (lf 1056881) (lf 129204361715851))) (node (node (lf 1171471) (lf 101167352135846) (lf 4353927054535982366758) (lf 100065759117336)) (node (lf 30238650343447) (lf 1663171) (lf 7449927727) (lf 102266795671606)) (node (lf 35736342749201) (lf 4058707078566841466894) (lf 136905574121656) (lf 15704342629)) (node (lf 4058562945234340462606) (lf 5973385241) (lf 3309861) (lf 4058562945234340462606))) (node (node (lf 113811198697611) (lf 16711622809) (lf 108807456308923179341512744) (lf 13087506460)) (node (lf 119307280507017) (lf 15503794375) (lf 132506990543024) (lf 113262180548666)) (node (lf 811043) (lf 7583965201) (lf 16846315707) (lf 16107143280)) (node (lf 62125695688721) (lf 51133398212635) (lf 3342661) (lf 62125695688721))))) (node (node (node (node (lf 1138823) (lf 62126769446929) (lf 1810525) (lf 3342675)) (node (lf 927837190414786694) (lf 4501284810151336230938) (lf 136904835915977) (lf 131951865233436)) (node (lf 7969822190145161576596) (lf 8486430125394151096454) (lf 4501537042520553046066) (lf 131953878499386)) (node (lf 56628540203047) (lf 114912858284177) (lf 68727731888189) (lf 56628540203047))) (node (node (lf 13355901063) (lf 133603213631667) (lf 6376087631) (lf 3309941)) (node (lf 7674638256168252833928) (lf 68723570860077) (lf 138004481532075) (lf 16241279006)) (node (lf 102814874558603) (lf 129206509478091) (lf 13724918087124272316500) (lf 737347)) (node (lf 7046897705) (lf 7852466261) (lf 778303) (lf 7046897705))) (node (node (lf 11476787339) (lf 65424767508503) (lf 133056343859394) (lf 9664413712)) (node (lf 7748434236364146507923) (lf 35738356260921) (lf 16108069098) (lf 11677491246)) (node (lf 3468267126628559306766) (lf 15906513101) (lf 66528440295513) (lf 133054732320846)) (node (lf 128655344099466) (lf 14967005383) (lf 3227907) (lf 128655344099466))) (node (node (lf 25840603750411) (lf 1515577) (lf 127008828350631) (lf 10201284632)) (node (lf 10268893331) (lf 1679555) (lf 62129856946225) (lf 12214550582)) (node (lf 4362346525) (lf 999913480378695822) (lf 8389615731) (lf 128658296356966)) (node (lf 792729753094504590) (lf 16711885013) (lf 3244331) (lf 792729753094504590)))) (node (node (node (lf 1597579) (lf 16107577488) (lf 6241869853) (lf 3318163)) (node (lf 97316510998665) (lf 138001394393259) (lf 136355549880520) (lf 11677319198)) (node (lf 1269787) (lf 7047159881) (lf 134706483716275) (lf 1597504)) (node (lf 100617059360903) (lf 1080978823360118984) (lf 4722929499900524331068) (lf 100617059360903))) (node (node (lf 110511187435657) (lf 1548467) (lf 5973352481) (lf 3219847)) (node (lf 5570224147) (lf 11658900734477227884572) (lf 1126029664986939562) (lf 12482723875)) (node (lf 102264984453258) (lf 927853687049044106) (lf 16712114389) (lf 16107724912)) (node (lf 58827026554891) (lf 14295916693) (lf 8658067577) (lf 58827026554891))) (node (node (lf 13624500363) (lf 4353710855362368127014) (lf 893029) (lf 131951059927056)) (node (lf 10537312403) (lf 4722659250934311682080) (lf 7584211047) (lf 11677769774)) (node (lf 18144022470681) (lf 15906480269) (lf 4722911483303528562744) (lf 15435874394)) (node (lf 7315365933) (lf 122060287918278) (lf 3244303) (lf 7315365933))) (node (node (lf 43433863667727) (lf 66524279136281) (lf 127008761233574) (lf 133051108442136)) (node (lf 12282159251) (lf 1745101) (lf 4722875450107926020144) (lf 131953610063926)) (node (lf 4362346513) (lf 5436465225) (lf 8255332459) (lf 15436054630)) (node (lf 96218677297294) (lf 16711884953) (lf 3277117) (lf 96218677297294)))) (node (node (node (lf 2617434119) (lf 11289920813158002606098) (lf 8389369885) (lf 3342691)) (node (lf 97317584773257) (lf 1126003273486450858) (lf 4501501009324950700074) (lf 548894)) (node (lf 32437673615379) (lf 14564335817) (lf 133605898215603) (lf 15435874368)) (node (lf 100067236438150) (lf 63228026200147) (lf 1007735) (lf 100067236438150))) (node (node (lf 2885804043) (lf 1515669) (lf 576512435256164384) (lf 9663963152)) (node (lf 10403094675) (lf 4362592303) (lf 62129722712141) (lf 15435874339)) (node (lf 121508719763613) (lf 6241755211) (lf 8121147447) (lf 16644595832)) (node (lf 90068884532266470469812234) (lf 16443416725) (lf 8658034801) (lf 90068884532266470469812234))) (node (node (lf 112710479126669) (lf 101717107957911) (lf 65427989127207) (lf 85772107743256)) (node (lf 1237015) (lf 680003) (lf 7449960527) (lf 133052584837166)) (node (lf 18144022437905) (lf 44535523139599) (lf 136905641107641) (lf 16643981402)) (node (lf 4058562945784431853606) (lf 122059885166742) (lf 3195173) (lf 4058562945784431853606))) (node (node (lf 96216999387271) (lf 12416639129) (lf 62129454243881) (lf 100066027552796)) (node (lf 48932092846103) (lf 12027736542807803314182) (lf 132506789224625) (lf 12482773050)) (node (lf 319523) (lf 7583965261) (lf 8255266875) (lf 15704490090)) (node (lf 62125695688745) (lf 51133398278219) (lf 3227973) (lf 62125695688745)))) (node (node (node (lf 10134610055) (lf 12550824083) (lf 1826911) (lf 3244397)) (node (lf 7674566190327676371080) (lf 1548349) (lf 130307900137643) (lf 827422)) (node (lf 50031738740763) (lf 15638012041) (lf 1099011914909499570) (lf 16643981376)) (node (lf 3288670247) (lf 16309182611) (lf 974943) (lf 3288670247))) (node (node (lf 10403029131) (lf 2007189) (lf 106994141352965631956762658) (lf 9664200720)) (node (lf 14161207443) (lf 4228341791) (lf 68727060930637) (lf 1015843)) (node (lf 8117414157133615939724) (lf 14832738507) (lf 13798705064518622167094) (lf 13825253454)) (node (lf 129205167022219) (lf 14564352151) (lf 8657969217) (lf 129205167022219))) (node (node (lf 17043571204107) (lf 101167352135830) (lf 4353927053985891008550) (lf 102264782405656)) (node (lf 30238650327059) (lf 1728707) (lf 7449731119) (lf 12214337590)) (node (lf 2214846481) (lf 4058707078016750108686) (lf 136905573990584) (lf 16107044965)) (node (lf 97318524510375) (lf 8120901705) (lf 3326245) (lf 97318524510375))) (node (node (lf 113811198697607) (lf 1531963) (lf 108807751456828358694338600) (lf 113260167282716)) (node (lf 119307280490633) (lf 15503843527) (lf 132506722107568) (lf 12482986042)) (node (lf 368681) (lf 101553901283135817486237712) (lf 16846250171) (lf 136355683172466)) (node (lf 35737416605713) (lf 4501428942933745877066) (lf 3162439) (lf 35737416605713))))) (node (node (node (node (lf 1204359) (lf 132503030849681) (lf 6241869909) (lf 3178841)) (node (lf 927837190347636870) (lf 4501284810151336165402) (lf 136905372803273) (lf 133051376877596)) (node (lf 7969822186296669536392) (lf 7047028807) (lf 4501537042520552914994) (lf 133053390143546)) (node (lf 56628003266567) (lf 132505178595473) (lf 4722929499901061333084) (lf 56628003266567))) (node (node (lf 13356032135) (lf 133602945163411) (lf 6376087583) (lf 3162487)) (node (lf 1204243) (lf 68723570860061) (lf 1126029664987136202) (lf 16643981342)) (node (lf 85772310036618) (lf 113813212455051) (lf 136905641320661) (lf 1597530)) (node (lf 1400875) (lf 14564368595) (lf 4722915986902753198142) (lf 1400875))) (node (node (lf 13624270987) (lf 65424633258023) (lf 133056612294850) (lf 9664503824)) (node (lf 86321931657363) (lf 35738222010417) (lf 15906717900) (lf 13087653934)) (node (lf 3468267126628559273998) (lf 14027432077) (lf 66528440164409) (lf 136353267253326)) (node (lf 1053944579064422538) (lf 14967005335) (lf 3293443) (lf 1053944579064422538))) (node (node (lf 43432789794827) (lf 35737953558569) (lf 127558852821190) (lf 126454038577176)) (node (lf 100615582834823) (lf 1745091) (lf 62129856716849) (lf 12214640694)) (node (lf 35736342700049) (lf 999912930287337614) (lf 8389615723) (lf 131956831289446)) (node (lf 96768768688294) (lf 14564368537) (lf 3162419) (lf 96768768688294)))) (node (node (node (lf 1597587) (lf 1466419) (lf 68725718605853) (lf 3162467)) (node (lf 114908697043081) (lf 138001260109995) (lf 1925227) (lf 12214255646)) (node (lf 32437673631771) (lf 14027399367) (lf 138005018599635) (lf 13825065024)) (node (lf 127005875364007) (lf 941365585509941392) (lf 1056887) (lf 127005875364007))) (node (node (lf 109960827576454) (lf 1466517) (lf 576512435524665424) (lf 83572547584016)) (node (lf 5570256915) (lf 12685107357) (lf 1126029114627145898) (lf 524323)) (node (lf 1286173) (lf 1053954476615417994) (lf 136355885498580) (lf 16241279043)) (node (lf 58827831861259) (lf 14832836821) (lf 8658067569) (lf 58827831861259))) (node (node (lf 7453250302387237781643) (lf 4353710855362368126998) (lf 958565) (lf 133050571571216)) (node (lf 14295408787) (lf 4722659250934043246624) (lf 7584211023) (lf 126455514972206)) (node (lf 18144022470673) (lf 8707854109071898132620) (lf 4722911483303528431672) (lf 15704342618)) (node (lf 1433647) (lf 122060287918230) (lf 3162391) (lf 1433647))) (node (node (lf 81605370723237347941498886) (lf 35737953443865) (lf 1908841) (lf 136349643374616)) (node (lf 12282159239) (lf 116561924391106) (lf 4722875450107657584688) (lf 133053121708086)) (node (lf 88521223381137) (lf 7583965263) (lf 8255332443) (lf 131957099724906)) (node (lf 1450033) (lf 136903762026649) (lf 3350935) (lf 1450033)))) (node (node (node (lf 4764917767) (lf 12550856883) (lf 14832795852) (lf 3211625)) (node (lf 114910844559497) (lf 1126003273486450842) (lf 4501501009324950503466) (lf 1597470)) (node (lf 50029859659795) (lf 15638077641) (lf 1126034063570518226) (lf 15704342592)) (node (lf 126455515504774) (lf 12470512450370236071954) (lf 1007727) (lf 126455515504774))) (node (node (lf 5033287691) (lf 2007225) (lf 1859683) (lf 95667175669776)) (node (lf 14161191059) (lf 4362592287) (lf 62129722712109) (lf 16107044899)) (node (lf 6936696433977169445004) (lf 7315529805) (lf 7986896999) (lf 1015875)) (node (lf 102816082649227) (lf 9003002018649834406036) (lf 1056889) (lf 102816082649227))) (node (node (lf 112159850864778) (lf 101717107859607) (lf 4353927054535982596166) (lf 10200793112)) (node (lf 17044108140563) (lf 811075) (lf 7449960495) (lf 136351119769646)) (node (lf 35736342749209) (lf 4058707078566841499718) (lf 136904835801273) (lf 1015898)) (node (lf 4058562945784431853582) (lf 1777753) (lf 3227941) (lf 4058562945784431853582))) (node (node (lf 113809185431687) (lf 16711622839) (lf 66527500755017) (lf 102265050841116)) (node (lf 84122774184073) (lf 13893181639) (lf 132506990739664) (lf 12482797626)) (node (lf 352291) (lf 5436448785) (lf 8255135803) (lf 133057014022256)) (node (lf 35737416622097) (lf 51133398278171) (lf 3260741) (lf 35737416622097)))) (node (node (node (lf 11208351879) (lf 16308986035) (lf 778331) (lf 3309933)) (node (lf 7674638247921714299016) (lf 35738222026797) (lf 138004481728715) (lf 15435874334)) (node (lf 50031738707987) (lf 1663051) (lf 1126033512673722546) (lf 1015872)) (node (lf 3825541159) (lf 1089987672217763986) (lf 974911) (lf 3825541159))) (node (node (lf 11476770955) (lf 1098981675520901268) (lf 106994141370980030466244642) (lf 9664225296)) (node (lf 12013756563) (lf 4228309039) (lf 110016382146554406048989228) (lf 100067235512366)) (node (lf 8117414155484147122316) (lf 15906480331) (lf 2039929) (lf 126457662455886)) (node (lf 102266259726474) (lf 14967054535) (lf 1056833) (lf 102266259726474))) (node (node (lf 25840603766799) (lf 828762948696850582) (lf 128108608643271) (lf 10201071640)) (node (lf 30238650327047) (lf 1859779) (lf 110620845065368920025317422) (lf 12214362166)) (node (lf 4362346527) (lf 999913480378728646) (lf 1121530463204868280) (lf 16241279077)) (node (lf 97318524510351) (lf 5973286937) (lf 3162407) (lf 97318524510351))) (node (node (lf 783705509597364358) (lf 33539064422427) (lf 108807751488355205353373736) (lf 10469720092)) (node (lf 119309428007049) (lf 13893165191) (lf 1085497268139327664) (lf 12483076154)) (node (lf 1315106069726691362) (lf 132505178595533) (lf 138004951548090) (lf 16241361010)) (node (lf 62126769446957) (lf 4501428942933745877018) (lf 3244369) (lf 62126769446957))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e0e0fd82050d85 0x1e0c31b81f90c79 0x133c21083568f07 0x133c39f478586de) (w 0xc541774787899a 0x1d9c26886ce8f13 0x133426d86d28f17 0x7dc167478b8f16)) (q (w 0x1e3e1f086668f1b 0x57c15b811d0285 0x1d543538709083e 0x1de41f0866a8f23) (w 0x1e561c083628f27 0x1e3c3b5479780f2 0x1e6622084668f1f 0x1afa3cdc3eb05dd))) (q (q (w 0x10d23cec2b50566 0x1c023cfc15f0846 0x169a3d0c74d023a 0xadc0a347a38aee) (w 0x1e9e26685a68f4b 0x9ac12647a98a66 0x99412e47ab8566 0x1ebe29a854c8f5b)) (q (w 0x1e223d8c01d06c9 0x1ed61b287b38676 0x1ede1c0838505dd 0x13042fa86290c39) (w 0x6e40f644c185c2 0x39c0c682608f73 0x1ef60fc82ce8f77 0x1a4a3dfc2a10d09)))) (q (q (q (w 0xf4a3e0c6dd0582 0x15d437e47c381d2 0x134c3b347c58ae6 0x4740a247c78996) (w 0xd9a3e5c15f0f93 0x14d437447b58f6a 0x14ec3b547cd8a66 0x1a6a3e6c7cd0de2)) (q (w 0x75a3e7c41f0846 0x8a400847d18356 0x1d4c220874c8fa7 0x179a3eac5310a66) (w 0x8542e985e78c56 0x118c24547d782fe 0xc9c1af47d98626 0xb223edc5a906fe))) (q (q (w 0x7e40ea47dd8546 0xc3c18a83d28fbf 0x134c238845a8fc3 0xdfc177445b8a66) (w 0x51a3f1c30f060a 0x1f96160815901b6 0x57c3f3c2a30595 0x63c23447e98b62)) (q (w 0x1b0c36e87150902 0x15823f5c71d0e32 0xadc16647ed87da 0x1fc615882cc8fdf) (w 0x1c2a15cc2b90d21 0x1fd637e87f38ad2 0x4943fbc7270021 0x423fcc6fd0246))))) (q (q (q (q (w 0x1c3400847fb8e72 0x1ffe37c80108ffb 0x177417085cb0bf5 0x200e17e835e9003) (w 0x79a3cdc3e70f35 0x2c0944805831e 0x83c14241298256 0x1d1c29a86e28257)) (q (w 0xac415e8692900f 0x202e37080109013 0x1572406c18f04c5 0x18b42ea480f87da) (w 0x162a408c17f0bd6 0x17c417048138aca 0x205e29a86a6902b 0x133c34c48198d1e))) (q (q (w 0x133c387481b8d46 0x172c2ee481d8e32 0x10c0f645cb82fe 0x207e159868e8bbb) (w 0xa52410c5290ab9 0x79a411c2970092 0xb741ea48258372 0xafc361482785b2)) (q (w 0x15f40dc84ac9053 0x1c74298871a9057 0x1b7429a871c905b 0x20c622084a8905f) (w 0x1dea419c4410a3d 0xd9241ac76d0902 0x16dc353483785fa 0x16fc2db871c9073)))) (q (q (q (w 0xd7c023807e9077 0x15dc3a7483d86ca 0x1b0241fc7c50e06 0x1a42420c68d057a) (w 0xaee42082c30576 0x210e36484290d19 0x211635184cb0d41 0x1a62423c18f03d9)) (q (w 0x1a82424c69f09b2 0x1a2a425c69909aa 0x1dd2426c2a30542 0x1c3a427c6830556) (w 0x214e361885189ba 0x215634982b50d19 0x215415b82c30d85 0xb6416f846c90ab))) (q (q (w 0x2124240881a90af 0x2046408827290b3 0x16a40db85dd0531 0x2176363801090b7) (w 0x4242fc8270021 0x10e435048618e46 0x6dc0f448638d4a 0x762433c07b10cb)) (q (w 0x1f8c27e48698586 0x21ae1cd83ce8fc7 0xc5c245486d87ce 0x1dba437c4fb09f2) (w 0x1de2438c4d3099a 0xa52439c5bb0b6e 0x88c12e4875842e 0xc6c27e487781c6)))))) (q (q (q (q (q (w 0xcec1c84879862a 0x21ee1b28367062a 0x21f63b784d70da5 0x21f426884cb0da1) (w 0x21fe1a284c890fb 0x220617582ed0721 0xd92441c5230a9d 0xaac16548858602)) (q (w 0x22261088284910f 0x222e01f80450135 0xa5a446c47109d1 0x76a447c22b0466) (w 0x6ac0ed4891834e 0x174c31585c09127 0x153244ac17f0006 0x148c353489788de))) (q (q (w 0x170400148998d52 0x12cc2c645c18b86 0x226e01283648b87 0xa1a44ec5230a0d) (w 0xb3244fc1e9034e 0x60412848a183de 0x228e0f782ce84a3 0x2296134826b0cdd)) (q (w 0x76a453c38305dd 0x12c25748a9830a 0x12c42c648ab8092 0x11402384ae915b) (w 0x22c613582ce915f 0x7b2459c1fb09dd 0x22de0c088b5834e 0x13b245cc1b903d1)))) (q (q (q (w 0x84412648bb83f2 0x22fe1358692917b 0x2306386826b0e69 0x93a461c18503b1) (w 0x231e13688c581b6 0x1802464c29d0599 0x1d222f8c5f10c56 0x7dc32646018a46)) (q (w 0x232e0e781f90da6 0x13b2466c26d0e39 0xbf41b348cf8966 0x234e153867891a3) (w 0xf4a46ac3af05dd 0x122c27b48d7804e 0x236e17f83d491b3 0x1bd246ec4b10b0d))) (q (q (w 0x8dc2b048df8356 0x12242ac48e18ab2 0x239625984e891c7 0x98a473c57d094d) (w 0x198400848e9832e 0x23b6112826291d7 0x5fa477c2250535 0x14842c548019002)) (q (w 0x16c42df871e91e3 0x1064176841a91e7 0x106e1bd84348833 0x145a3e1c79b0f85) (w 0x15dc3a848f58766 0x3b4077801091ef 0x15ec112851e91f3 0x23f6232844491f7))))) (q (q (q (q (w 0xa1247fc21904b9 0x169a480c2bd0546 0x16c42d349038a62 0x11aa483c41f120b) (w 0x221a484c317061e 0x16e416548878b66 0x24361a484c69217 0x243e1e483c3076d)) (q (w 0x2446267836f06b1 0x159c26584b30925 0x245624084fc9227 0x245e08e82bd0285) (w 0x100248cc11d0801 0x246e2b983230222 0x126248ec90d09ed 0x8ec14a491f8646))) (q (q (w 0x1840a249218462 0xaf408781429247 0x11c41f08550924b 0x24a62bd85aa924f) (w 0x24ae21582fd07a9 0x24b62b4840b0801 0x24be025804306c5 0x1462498c5330b4d)) (q (w 0xde42744933844a 0x15a4365447388e6 0x24de1b784e8926b 0x24e628b82310a3d) (w 0xd6249dc1110285 0x51a49ec06106e2 0xf941e8493f80c2 0x250e115855c9283)))) (q (q (q (w 0x1b624a2c5ad0db1 0x56421889478816 0x252e2d886d89293 0x1b624a6c40d0861) (w 0x25462d3894f8ad2 0x254e2bc81bd11dd 0x11044aac52b0a2d 0x25661b6843492af)) (q (w 0x256e36082bb0f45 0x10c24aec3e10861 0x56432c495f8816 0x258e205858692c3) (w 0xf424b2c4150861 0x259e21588f9060a 0x25a636784d90b4d 0x107436589490d19))) (q (q (w 0x250c1eb83ef0cb2 0x25262bc85270a36 0x15e4112852b0a35 0x14cc20e86cb12b6) (w 0x25424adc6c909b2 0xb0426c8533083a 0x1a34365895b0d7e 0x17ec170495b8d92)) (q (w 0x25ae2b585a68bf7 0x256a4b6c02b0201 0x1b3c4a486d70856 0x255e2bc89569293) (w 0x25264ab894b1291 0x25244abc5790b55 0x231616088c49293 0xa8c4adc16b0595))))))) (q (q (q (q (q (q (w 0x25c61b4843292df 0x169a4b9c40b085d 0x6f43e949758ad2 0x25e616085a692ef) (w 0x961e68025079d 0x24024bdc16b0861 0x841af497d823a 0xda4217497f86c6)) (q (w 0x260e00e83669303 0x1a324c2c2a30b19 0xc141e6497992f2 0x14842c34025804a) (w 0xdbc27649878a36 0x107c3c589789313 0x25e636786bf0a76 0x1b5a4c5c3d7085d))) (q (q (w 0x16bc4bc488d911a 0x86c36c85690da6 0x1b1c4a482ef0986 0x12c42bc840b130e) (w 0x15a426186d30b5e 0x1b1c4a482ef0db2 0x97401181969293 0x2524365497984b6)) (q (w 0x261e22089389293 0x24da4a4c5791292 0x107c1fe498d8b76 0x264618f83fc931f) (w 0x161c29088e31119 0xdbc36c840b126a 0x10ac1dc86c90d96 0x255c36789490962)))) (q (q (q (w 0x223636985bb0f16 0x1b0a49ac5af0db1 0xe64177499382be 0x22344cbc4c3132b) (w 0x972446c9490d8e 0x11bc49b4999817a 0xf1421584670d92 0x14a410d8518926f)) (q (w 0x17d62fa82e09337 0x10ac49b84cf0d91 0x1b4c44684410962 0x13a2446c94912ae) (w 0xc0423649378a8a 0x267e2468466933b 0x22324d0c4810ab1 0x252c4a486c7132e))) (q (q (w 0x2526205898e911b 0x25ca4cbc10d07fd 0x25843464973883e 0x1b1c00880e512c3) (w 0x146c2aa825c9347 0x269608e82888aab 0x155410789770d82 0x15e4363830507a2)) (q (w 0x167c365868d0856 0x1b3c29d86bf0b2a 0x9c1e84977834e 0x269e11288ed0aaa) (w 0xa1c4d4c2a30d85 0x25dc4d386c1023a 0x167c365868d0af2 0x1b3c29d86bf0b2a))))) (q (q (q (q (w 0x14a44714977834e 0x15e425689770782 0x89c2aa49ab911a 0x155647c89670022) (w 0x15544d389190d81 0x26ac18f832911f2 0x10742bc86c70816 0x1afc2ca86cb0d1a)) (q (w 0x155636c86cf0a76 0x254247cc0db0285 0x1074365855510aa 0x1e2c36382ef12ae) (w 0x25463c585a68aab 0x259e294821b0a35 0x155636989350aa9 0xf341ea80eb07e5))) (q (q (w 0x17e62fc82e0926b 0x169a4d3c40b0d95 0x152a4d5c569084e 0x26b623885330b6a) (w 0x26be29985b51355 0x146c4d8c23712f1 0xaec16086bf044a 0x1b3c2bc868d135e)) (q (w 0x1e2c36986d90dae 0x10c22aac6cb0aaa 0x250a4d7c68d02b2 0x14a428d843107ae) (w 0x10742bc868d1326 0x1b6420585b112ae 0x26d620584329367 0xd624dbc6d70b6e)))) (q (q (q (w 0x26dc36c43f987f2 0x18dc20e868d02ba 0x26cc46c83690712 0x1b1c177888d12ae) (w 0xf5c21845558aaa 0x17c62f882e09367 0xcb22aac5550d95 0x25dc18284ad000a)) (q (w 0x14ec35f82551282 0xbb444686c712ea 0xf942ae8855083a 0x15e42aa85270a36) (w 0x255c21586c909b2 0x15dc48c45558d9e 0x1b642d885549233 0x15dc08984008aab))) (q (q (w 0x15562aa86ca9283 0x10c21dbc0d3076d 0x134196497782be 0x26aa4dbc4a9094e) (w 0x215436784d90a66 0x1b2436586d90d1a 0x1b5c4a289570856 0xbf41e645558aaa)) (q (w 0x1e124dcc42b128b 0x15e44c3478585e2 0x13da2aac555130f 0x9c448549bb8902) (w 0x26fe13482ce937b 0x270612e802304b5 0x23f2222c2df0889 0xb741cf48fd85b2)))))) (q (q (q (q (q (w 0xcb616d832c873f 0xcba182c2d90609 0xb6c198432f85b6 0x1ece16d87b28663) (w 0x20c2401c42b1005 0x5dc0d948318af2 0x11ee225847a8367 0xbd23cfc5bf0f3d)) (q (w 0x5dc0da42d185a2 0xbd6225847c836b 0x149223ec44b08fd 0x5e410a447f889e) (w 0x84e0bc8212842b 0xe5a25fc44d097d 0x5dc0d8439785aa 0x62e0ba818a8363))) (q (q (w 0x10f20c4c1750311 0x5ec21d443d82f6 0x5ee0bd843e8877 0x21b221fc4230fc9) (w 0x10ac46d452581ca 0x21b621389168fcb 0x1f7246dc41f1259 0x16ec20d47dd8562)) (q (w 0x1f2e21187ca8837 0x241a0bcc1790fad 0xadc3f447d78ad2 0x231e16088c68fd3) (w 0xff2483c2c1049d 0x16fc21849178ad2 0x24062b58900925b 0x257a491c4291245)))) (q (q (q (w 0x108c0a149c3883e 0x271e2dd84e8938b 0x1f8a4e4c41f07fd 0x16dc49347e385b2) (w 0x25be158896e924f 0xa49bc59b126d 0x172400145c78b8e 0xe2e280028b93)) (q (w 0x5fa2e2c5d302fd 0x175c0bf45d38baa 0x175e2ec817e8bab 0xb820bfc5db02fd) (w 0x17dc17045d98be6 0x137e31084de85c3 0x183a29ec6270a79 0x18ac2fe45db8c56))) (q (q (w 0x173e31585ce8be7 0x178a2efc62b0bbd 0x18ac29e45e38c56 0x17de31686108a7b) (w 0x17622e9c62d0ba5 0x18a400145d98c5a 0x175631485d48007 0x175a2fac6290be9)) (q (w 0x188c17045d78c46 0x171e30685c685c3 0x17822fcc60d0bf1 0x17bc2e445e18bde) (w 0x10f616b843c8b93 0x5ea21dc2d70875 0x112421e417b85ae 0x10ee224843a85af))))) (q (q (q (q (w 0x110a0bdc44902f5 0xb7c008443d85be 0x17be34b80108893 0x422fec7290021) (w 0x1cb4008460d8e62 0x184633d80108c1f 0x42310c7350021 0x190400846238e56)) (q (w 0x18a62d987dc8c4f 0x1f2a315c5350f55 0x1084488462d857a 0x19ee21389188c83) (w 0x270a3d5c15d1245 0x16c44d547cb8b62 0x244629989268fbb 0x15522dac5b5126d))) (q (q (w 0x217248cc6c7132a 0x42493c363008a 0x169a49bc0c30606 0x122c27e499589a6) (w 0x1b2c213868c9357 0x27362b985a69397 0x13ea4e7c32307f9 0x11e440049d18692)) (q (w 0x1240e1447988ee 0x275613f849693a7 0x100a4ebc2a30fe1 0xea447a49d98646) (w 0x14641d5851e91eb 0x2776191891293b7 0x169a4e6c4d51399 0x11c19749df89aa)))) (q (q (q (w 0x278e1b2835f13c3 0x172a4f2c4c709ed 0x149c4d049e78552 0x246e207891a93d3) (w 0x9824f5c4370a3d 0x200c36449ed8326 0x13ea4f7c31f0646 0x14d42d349f19146)) (q (w 0x27d61c9851a93e7 0x27ae107839313d5 0x1eb24fbc4811239 0x1f2434649f9841e) (w 0x120445084fc93f7 0x3b4077885c93fb 0x280618183d493ff 0x1532501c4390a05))) (q (q (w 0x237446c4a0584da 0x245a46ec5230ade 0x12c427d49178646 0x15bc2d34a078b1a) (w 0x103c155858a9413 0x169a505c5230ade 0x3541e94a0d899e 0x284600f8010941f)) (q (w 0x187a509c56f1205 0x73430fc4bf0bf2 0x174c30b847a942b 0x285e023885c88f7) (w 0xb3a4d6c5231359 0x14c45064a1984ca 0x135419183569437 0x287648186d686af)))))))) (q (q (q (q (q (q (q (w 0xf3a50fca0d0da5 0x14842ae4a218726 0x14c42b78a0c9447 0x289e2b783fc944b) (w 0xe5a514c02107a9 0x264425345f18be2 0x289651286d69457 0x1a3250ec56f1439)) (q (w 0x28be2188a2d9326 0x28aa518c39307f9 0x28ae2aa84410726 0x161a519c3b90b55) (w 0x15a450f4a358a46 0x28e61e2899e946f 0x14cc36784410b56 0x286c36a8555146e))) (q (q (w 0x1b4c2b486d70da2 0xbc41c983cc9437 0x2f41cf4a3787fa 0x12fa51dc3d3079a) (w 0x7362c38813039a 0x12fe17d848308cd 0xffa51ec231052d 0x28b42194a3f8726)) (q (w 0x17d430e81cc9483 0x135436286cd06d6 0x289436c85231482 0x1b5c50e83d907ba) (w 0x290e07581949483 0x18742fa839507f9 0xd4c1b6836b039a 0x1b64217852309aa)))) (q (q (q (w 0x289436b86c50d9a 0x7364a38a41143a 0x26da30ec2fb08cd 0x15e42208a1b05d2) (w 0x1b3c25884b30da2 0x1b6450f85330b6a 0x1b5436b83510d8e 0x16d6369836f039a)) (q (w 0xe5a50dc441097d 0x286c4b440af815e 0x277c36886d5111a 0x8dc11e810692d3) (w 0x6fc00d821f0a32 0x217418180e908da 0x26dc2aa8329073a 0x20c42208a1b094e))) (q (q (w 0x25a42d384d90d9e 0x1b1c4ef86d10af2 0x73436a83d706a2 0x16d436b83e10cb2) (w 0x12c42c386d892d3 0xc0c0c9846c943b 0x1554194839d10ba 0x110450d84a7136e)) (q (w 0xff2194c6c70af2 0xb8430188db015e 0x1b1436685870972 0xca436886d90646) (w 0x150436786bf143a 0xd444b485330a6a 0x73436a83d907ba 0x2be51785b50dae))))) (q (q (q (q (w 0xf4a0e6c441094d 0x251c057432981d6 0x268c0748960815f 0xce419a84928973) (w 0x124e2e5861a866b 0x1b2a2a0c15f0595 0x158c2d540af815e 0x11b418984688b6b)) (q (w 0x1b161b784348c07 0x26da366c2650595 0x251e22081cd067a 0xa624b0c30307a5) (w 0xa624b4c29b045a 0x26de0de89a3824a 0x286e07480e510b9 0x2be057894f0d95))) (q (q (w 0x162a4a7c57d0b55 0x132447345498a92 0xbac17d8a3a943b 0x289621d8502943f) (w 0xd62517c22504b5 0x25c44fe4a418646 0x17542f281b293fb 0x17561b784328367)) (q (w 0x11a423380270329 0x98c1158260948b 0x29261eb855c948f 0x1eca525c10d0289) (w 0x130c2534a4d874e 0xfa41f282ee949f 0x294e1eb879e94a3 0x187252ac48508cd)))) (q (q (q (w 0x3bc4b0461d890a 0xfc41f782ee94af 0xfc624088e087df 0x1e261d783430f11) (w 0x98252cc48711c1 0x1b5252dc3d308c6 0x88c1314a5d9412 0x1b3c1f886d294bf)) (q (w 0x2ba530c4d9099e 0x9dc2ae4a6387e2 0xabc10b829694cb 0x1b4c1b789b494cf) (w 0x298c4c986d90d96 0x14dc4ba49938d1a 0x2bc53089930d9e 0x264e36586d90daa))) (q (q (w 0x248a513c31f144d 0xdbc4724a61823a 0x5ac1eb892c91cb 0x298e1f686590d86) (w 0x2bc4c986cb0816 0x15e451949938db2 0x264c05783e90aaa 0x12144468a2a94d3)) (q (w 0x1b6420585790b2a 0x15e41e38966890b 0x155418983d09457 0x145413b825c94d7) (w 0x15e42d58a2b14d6 0x1b044a989fe9457 0xe4c086811d14d6 0x165434683fd0802)))))) (q (q (q (q (q (w 0x29962948a6494d7 0x29ac18f8a2b094d 0x16541fe4a2b8af2 0xba424384c894d7) (w 0x1b642058a2b111a 0x1214367853b0d7e 0x1216057899314d2 0x1214515c5290ab1)) (q (w 0x1b2c5348993015e 0x271e25989c6890b 0xef412e4a6986de 0x28ce519851694db) (w 0x298e2058a63015d 0x1b62537c2a313f9 0xe4c5354a7194c6 0x1a3408e88da94d7))) (q (q (w 0x29ac47d86c114e7 0x1b3c29d86bf0816 0x239436984810886 0x166c05789930d8e) (w 0x28ac23786d10646 0x29c405789930db2 0x3544e24485890a 0x27b607389ec91cb)) (q (w 0x1b2a535c225052d 0x298c3654485890a 0x29c610f851a94c7 0x298c36c4a758a52) (w 0x15a424285a694c7 0x29de29489a0890b 0x136426786cf0da6 0x298c0578993090a)))) (q (q (q (w 0x25e2057c6cb0db2 0x110430e4485844a 0x264e29d85a68c3b 0x239c2558045037d) (w 0xd8c222878b0986 0x1b3a473c3251006 0x1b44269887d0902 0x29e626182ee94c7)) (q (w 0x196253dc2fd08cd 0x29f61f689af935e 0x1cc4404a7f87ae 0x111c195835f06ce) (w 0x15744d0825708da 0x28ec1e983ab13fe 0x1b3c35f894505fa 0x1b5436385370a72))) (q (q (w 0xd8c02d89fa93ff 0x1b0451680af0d92 0x29ca4fdca630afa 0x15f436089fb063e) (w 0xf4a4fdca630db2 0x16aa3d8c2ff0f62 0x27ee4708a5d13f6 0xbba516c07306cd)) (q (w 0x27fc52e4a638756 0x297653f80af0d92 0x29ce03b807310b9 0x2204539899106cd) (w 0x28ec1d5839b1342 0x15bc4a282fd0726 0x5b436149918daa 0x25c61c3863712e2))))) (q (q (q (q (w 0x27fc4fd89910f16 0x297453f80af0d92 0x27ee24081969323 0x27fe2b082791489) (w 0x1b2a52ec56d1329 0x285c1b249919322 0x29fe17e88030f62 0xa5a4a8c56f12a1)) (q (w 0x2a0e1188a818476 0x26ba542c9950da1 0x200c19289af8f36 0xf5c05786c90d8e) (w 0x29fc05e83d2950f 0x2a1c53fc94505fa 0x262a544c0af0d92 0x289c1b3498b86d2))) (q (q (w 0x28ec440839b14e6 0x1b544a282fd0726 0x1b24544898b0d96 0x284c36a498b815e) (w 0x14c44c58950944f 0x1b2c36a89910dae 0xf5c4c08a8692a3 0x137c2fb8a249317)) (q (w 0xe4c36c85231426 0x14c4228898b128a 0x15bc05786c9091e 0x137e27086d50d96) (w 0xf5c36388e7135d 0x1b5c1eb8a271302 0x28ea2fbc0af0d92 0x1b62473c2eb05ee)))) (q (q (q (w 0x25c436a86d711ba 0xd8a46ec0af0d92 0x239c46e4971808a 0x1b2436b84df0bee) (w 0x26444a886cb015e 0x17de2b28a3489bf 0xf841e98a1b0cb1 0xc9452748dd87ae)) (q (w 0xbb4518893492a3 0x11c00f832f032a 0x200c1b289ef0636 0x1b442b6899114fe) (w 0x29ec17e846d0daa 0x1b2436384df088e 0x262e4c086cb015e 0xf4c32c80051485))) (q (q (w 0x262c1eb83e111ba 0x264436b82fd08da 0x1b2436384df088e 0x32c0624659815e) (w 0x204e29188128197 0xff425c839307a9 0xd7c1b2831f008e 0x23764ca86ce8973)) (q (w 0x137c368856d0cb2 0x1b544c886d70a62 0x7fc10185ca89bf 0x10bc271858683ff) (w 0xbdc2aa442f8a46 0x196600f819489c7 0x16342bd89a90d81 0x17e4312847e9317))))))) (q (q (q (q (q (q (w 0x189619e88d488ff 0x262a4c8ca2107fd 0x15e436884b30ac6 0xd7a369c6d90da6) (w 0xcac1b1498b8626 0xe7407683ce9353 0x138e27183cc93df 0x1b4e26f86d30b55)) (q (w 0x13da3cac3250f29 0xdfc2408803067e 0x158c2bc8a84944b 0x15541dd835e944f) (w 0xc941af4555864a 0x229e1bf88a6946b 0x26844a2850b14f5 0x95428e4a438902))) (q (q (w 0xe6429383cf0aba 0xe0c24389e4949f 0x5743e44a8585de 0x16c03986370d1a) (w 0x18de19383630d96 0x2a141bf87b110ba 0x1b044ab8443149e 0x14ec35f89ef1252)) (q (w 0x29f452186cf0d8e 0x2bc36484df0da6 0xdfc3d88926950f 0x1b1c44682ef095a) (w 0x138c1ce83990af2 0x1b442b38994911b 0x1b3c5438957124f 0x1b2436984df1486)))) (q (q (q (w 0x29f653e86d9015e 0x2174243832b1119 0x138c1ce87b11456 0x1b1c2718399114e) (w 0x1b0431b8a849457 0x27bc4948a4f10ba 0x28ac52186c70886 0x1b241eb87b10dae)) (q (w 0x290c46e4637815e 0xf5c51586d10ace 0x1b0605786c90dae 0x23762ae822b0a39) (w 0x18dc35f853b0d81 0xf5c52186cf0db2 0x18de05786c90dae 0x1afe1cc852711b9))) (q (q (w 0x110c31b837f150a 0x1b243638a431456 0x29f41eb86d7015e 0x18de36986d709be) (w 0x143c42e801f08d9 0x1f6c50d892b073a 0xbb436382fd0f6a 0x1b3c2998a268d83)) (q (w 0xba417683f30d82 0x14fc05786c90da6 0xd92360c4df0c6e 0x1f6e17e880313c2) (w 0xf5c36386c1135d 0x1b2c518892a8d83 0x200c18f83271436 0xeec25c86ca90bb))))) (q (q (q (q (w 0x217422189390862 0x15541f986d10ace 0x137c36382e905da 0x18dc29f80af0d92) (w 0x26bc36c86c107ae 0xf5c4c083d70d8e 0x29fc1cc88a68887 0x278a25cc6c7128a)) (q (w 0xc9448c455585ee 0x285c1af46c1911a 0xe0c17b87b106ca 0x249c271839d0d82) (w 0x1b2425c86cf0a66 0xa6a1c1c6d9015e 0x110c1c144b98452 0xe0e31b86d309be))) (q (q (w 0x27fa221c2210a35 0x138e22084df8902 0x2bc364842b0705 0xe0e0c9899c815f) (w 0x18de0c9830108d5 0x2be05789a70db1 0x2512360c3a7073d 0xbf421583d3017a)) (q (w 0x30405c892a8d8f 0x1b3e12b855c8d93 0x1b46233831b133d 0xf3217cc2f914a9) (w 0xa5a369c2f7073a 0x44449146d98fa6 0x217610888c48fa7 0x2236177834909ed)))) (q (q (q (w 0x119a057c94b015d 0x8ec2ad48dd8902 0x248e2c988129233 0x15a493c31b0919) (w 0x288c2c549458682 0x2606220899e9297 0x267601180bd0021 0x1bca4d3c2ff07a5)) (q (w 0x135437149af8816 0x102c49649e18dd6 0x286e4af86f2942f 0xa62511c2fd0f99) (w 0x69c0eb4a27836e 0x290e13886f09457 0x1f2a527c1b90535 0x11042574a5587c2))) (q (q (w 0xd9c1c0832e94fb 0xf4c1d387b494ff 0x1b92543c7e505fe 0x132c4674a898816) (w 0x170e2b385c2919f 0x7a2545c06d03ad 0x7e41664a8d9142 0x45408c85c8951f)) (q (w 0x7c40f985c49523 0x45c08d85c69527 0x7c40f9817e952b 0x1e5e1928796952f) (w 0x1bca54cc1510599 0x7840ca4a899512 0x16444af4a9b803e 0x57c36e4a9d8b42)))))) (q (q (q (q (q (w 0xf5c54e8a9f8d1e 0x1b8a54ec6f30dca 0xe9c28b4aa189b2 0x1d40f54aa38762) (w 0x2a9e10381e8954b 0x275a554c1b90531 0x13cc0f44aab83ee 0x2a8e2208aa289e7)) (q (w 0x7b2556c07b06cd 0x10ac2d54aaf8332 0x2ace01381ec9563 0x7aa55ac1c503d9) (w 0xcec1974ab7840e 0x12a419f832c9573 0x8a414b4abb895e 0x2afe091813a957b))) (q (q (w 0xadc560c5bf0b4d 0x2afe0668abe9587 0x2d609e80b50281 0x1462562c4c90399) (w 0x125a563c21f0a52 0x2fc14a43218642 0xd2446c4ac98532 0x2b3602b81389597)) (q (w 0x512567c3230801 0xd92568c111084e 0x762569c2ff00ee 0x12244704ad58302) (w 0xf344ce83d295af 0x946128846c95b3 0xb2a56dc46f09dd 0x1b041e94add84d2)))) (q (q (q (w 0x2b8605d801095bf 0xf4a55ccab906c9 0xc12526c365149a 0x2b8e1ea83cf0622) (w 0x25a2572ca510ab9 0x8144eb4ae7836e 0x2bae0c7826095d3 0x11b2576c18104a5)) (q (w 0xe9c1e94aef832a 0x12ba578c2ff0fca 0xbf42364af3837e 0x2bde178845c95eb) (w 0x291a57cc2fd15dd 0x2b7c1ea4afb832e 0x61c0c1889495fb 0x2344526892a8307))) (q (q (w 0xeec3da418785fa 0xc4c1e94895874e 0x6ac1414a4d8636 0x7c010846c95ff) (w 0x2c0e0c081da9603 0x155617487e10aa9 0x11a23f0c18103a9 0x127c1974b058902)) (q (w 0x29e643c8a78893f 0x2c1e254833f095d 0x18ca584c5af12d5 0x190a585c06300da) (w 0x2c2e585869900be 0x1b72421c843015d 0x51a3cec79d1052 0x1f2c388482980da))))) (q (q (q (q (w 0x1b162dd86c4961b 0x2c3e349815d0c79 0x2c4634c810f0cf9 0x250a4c6c4cf1319) (w 0x13a24a1c5191466 0x13242544a338b5e 0x1b434944c9960e 0xae43474b138e1e)) (q (w 0x79c0218a108573 0xaf436d4a1183d2 0x284215cc2b90582 0x207a58ac2991592) (w 0x11623e0c7c1056e 0x167c2be857b10c6 0x8dc28c481f8b46 0x2c6613a87c0962f))) (q (q (w 0x131a491c4151245 0x2c6e27c84fd068a 0x290258ec3710865 0x29062d285a306e2) (w 0xa5258fc32311b5 0xc8c1ae4b218466 0x2c861158b209647 0x2c961b8837b0e85)) (q (w 0x2c9e205840d0d15 0x2ca634483e10ca9 0x2cae3aa83e10cc9 0x2b8a526ca4d0915) (w 0x164c4a64b2d873a 0x6341314b2f8b4a 0x2cce2be8aba9663 0x2af259ac40b1391)))) (q (q (q (w 0x10543ab4abd8af6 0x1d1220acb270cfe 0x105421846018c02 0x167c2c9854e964f) (w 0x2bf62bd8afc966f 0x15a59cc37b1369 0x6e45994b3b8696 0x2cf60dc84ae9667)) (q (w 0x1c424fac52113e9 0x2cda59fc6e50566 0x164c2c44b419132 0x146a5a1c4b30b32) (w 0x2af655e857b0182 0x7aa5a2c4b30d41 0x111c2344b478322 0x7aa5a4c57d0af6))) (q (q (w 0x2b845a5c01d0046 0x2d3e130825b169b 0x12b425585790889 0x157418d848896a3) (w 0x13442774b538ab6 0xe3e176838e96ab 0xa5a5abc1dd04b5 0x8c411d89210092)) (q (w 0x1dc2f74b598b52 0x15a434d4b5b80e6 0xb40814b5d8d52 0x2d8624084f896bf) (w 0x1a824adc5bf12b5 0x16fc4df4b63932a 0x2d9e1c582ee96cb 0x1a7a5b4c8190b4d))))))))) (q (q (q (q (q (q (q (q (w 0x14dc22b4b6b8902 0x28ec003830488af 0x1f3c50b4b6d873e 0x249e2ab8926942f) (w 0x28d25b7c40b0d35 0x1a64351837f0856 0x1e625b8c4dd09a2 0x24e218dc31b0622)) (q (w 0x1a5c0268579126e 0xe742f749378882 0x147c5bac30316e7 0x11042bc804d126e) (w 0x25561cc8954926f 0x24dc58382fb05de 0x24de22085790d2e 0x2c1e220857912a9))) (q (q (w 0x86c5bbcb1704b9 0x24e41e4848d148a 0x6ec58382ef0986 0x24dc25781cd0d2e) (w 0x24e249bc4410af2 0x24dc2bc844116ea 0x2c2c0f7809e926f 0x24da04fc1db03aa)) (q (w 0x250c29482fb85f6 0xbee17d84410af2 0x24de261848305dd 0x24dc24682e91589) (w 0x14644ed8529158b 0x6ec0e68aef0436 0x15e434b8005009a 0x276e17d87990882)))) (q (q (q (w 0x6fc06181910bdd 0x14a456385170a32 0x17bc0c881be960f 0x145c28c80c3043e) (w 0x2dd42958ac496eb 0x15e434b849d160e 0xbec3cc844108da 0x2064502449d93b6)) (q (w 0x281635381930d1e 0xcec1a08b71013d 0x1a5c24182ef12a2 0x28140838656813f) (w 0x2c0400d809f0da2 0x11bc3468aef0f3a 0x7340d381810f32 0x16b411e8521093a))) (q (q (w 0x267412e86a70d52 0x8dc34b852b1272 0x276c5838b750462 0x15e422082fb08da) (w 0x27c0c88b72813f 0xbec220846d1272 0x132404fc57913b6 0x24da1a0c4410af2)) (q (w 0x1e6434b834112aa 0x110404f84a905f6 0x12c096409f8af2 0x1a442b586a885f7) (w 0x12760b58b648683 0x7a24aac3170919 0x276e18b848909ea 0x96a502c3230ee9))))) (q (q (q (q (w 0x3b42f74ac58462 0xf341898024960f 0x2dc602281e696cb 0x7aa5b9c0eb04c1) (w 0x14ec5b54b7196e2 0x1a925b5c68f1032 0x2de634f8b75813e 0x29e25bdc5330a62)) (q (w 0x158458d855b0762 0x250e2bc89428763 0x15820a6c14d11f1 0x18ca47cc3cd0626) (w 0x248253cc15f02da 0xdbc3714b7d8372 0x16ec5aa4b7f8dda 0x2e0e29682ee9703))) (q (q (w 0xa125c2c3450959 0x42a153c2a7021e 0x1b43714b8781a2 0x2e2e26b85a69713) (w 0xb323e8c4d70fa1 0x111a5c6c2a102ca 0xb744ce444785be 0x25160208944933b)) (q (w 0x732539c07914e5 0x15e455141cd8af2 0x234621588d09547 0x1892587ca79161d) (w 0x15f44db462585b6 0x275e2d989d6936f 0x12e2467c5af119d 0xabc55f44b98af6)))) (q (q (q (w 0x2b4e2158ad2957f 0x2bc2563c57b158d 0x16b44094af18856 0x170e2d785c29027) (w 0x11ca598c0ef1661 0x109448d4473899a 0x109e21387c89237 0x239a3d8c42b0f61)) (q (w 0x108c56147c98856 0x239e2d48afc8847 0x23e22eac5bb0ba9 0x243e148f987d2) (w 0x25be2d8896e8f87 0x1f6a2f8c2d50be1 0x113c23f47db8856 0x2ba62de8ae888ff))) (q (q (w 0x61a2aac42b0aa9 0xb7444a41878856 0x2bf62d68902912b 0x2832505c5ad1415) (w 0x15e44a34a0d8b76 0x2e3e2d9858a928f 0x75a5c8c41f0865 0xacc4df4b93856a)) (q (w 0x2a1e0048a86937f 0x60a4b5c2b112d5 0x112c23c418382ea 0x271e26589c688f3) (w 0x12725cac5b70869 0xad43de449d8566 0x10be2d0842e8f7b 0x9422d0c5b913e1)))))) (q (q (q (q (q (w 0xac453742518a6a 0x20c00280848563 0x2162dd84728107 0x1b4a15ec2bd084d) (w 0xfa43e444738856 0x175621085d48da7 0x29a24f8c2291579 0x10843624a6f89aa)) (q (w 0x2aae2d98aaa8d8b 0x2bf244ac3b91129 0x135448f4abd8aca 0x28362108a0c95fb) (w 0x26f24e6c4251399 0x10ac5434b9782d6 0x25ae2d9896a950f 0x1ef252ec53714b9))) (q (q (w 0x164421747bd8b7a 0xac62df82b0885f 0x1ba4fec5bf13f9 0x28a2037c0030b9a) (w 0x63452345cd803a 0x2e6615b85a69453 0x6625cdc2ab171d 0x194a5cec02708c6)) (q (w 0x19f25cfc74906e2 0x7125d0c63106e2 0x131a5d1c1e716e2 0xe4c5714ba585d2) (w 0x2ea618283d2974f 0x122a5d5c01d04c1 0x63c5a94ba5974a 0x2ebe060851e975b)))) (q (q (q (w 0x111a5d8c0491421 0x180c24644a18942 0x1340df460388d2 0xbd2254c4a9094e) (w 0x12042ad44938926 0x1f403d85ee9767 0x2ede10c825a976b 0x2ee62ad823104b9)) (q (w 0x13de27b834d13c9 0x1c434c8a410c65 0x16c404869110ce 0x2eee19184969483) (w 0xc25dec0b901e1 0x3ac12e4031863a 0x2f062078812977f 0x2c5a5e1c57b0529))) (q (q (w 0x63c3014bc5844a 0x1dec2918776978f 0x175e2eb85ec9793 0x17b624483171315) (w 0x262e2be81b91629 0x17225e5c40b0b85 0x5943494bcd81b2 0x2f46215894e979f)) (q (w 0x9725e9cb19177d 0x2f5e0758bd5842e 0x1a440db8a4103d1 0x211c2224a419012) (w 0x2f6e10b829a97b3 0x2f7615782170525 0x15f43508a410d35 0x2f7e07782609483))))) (q (q (q (q (w 0x9725e1c2251785 0x8c12e4be181da 0x2f525f1c225145e 0x17ba5f2cbdf0046) (w 0x17940d84be7831a 0x85c13b825a8363 0x2fa60768a5e8bcb 0x9dc35382651681)) (q (w 0x9dc35383e10f82 0x2d063e08b190cae 0xf54413831111a9 0xa7414a4311879e) (w 0x2fae21c849491ab 0x2fb618280c107a1 0x98c05c8b310bdd 0x2f145a086a497df))) (q (q (w 0x202434881b9087a 0x63c5f74b4190aa 0xa5414b81b71682 0x2d0642a88090d22) (w 0x164c0c7889708d1 0xa4a44bc2650b3e 0x3b42f781b70bba 0x2cc4404869104ae)) (q (w 0xf540c08af68bbb 0x140c1c985dd04c6 0x16a42d1859f0b32 0x15ec2be88630d4a) (w 0x225c34f88090d22 0x15ec35284471132 0x9dc3538b410afa 0x20243488233042e)))) (q (q (q (w 0x2cc458345dd90aa 0x10f4181846a912f 0x17762ee87c095ef 0x2c1e004800d0bdd) (w 0x2cba5a0c01f1755 0x1a6c0928673179e 0x156c10b823b0526 0x17743e085ef07ae)) (q (w 0x7b25d5c8090d22 0x2f945d54bcf831a 0x1f042ee88090d22 0x2f7c0c688549757) (w 0x96a5efc7c10bba 0x1f042ee8be5842e 0x1a425f7c8090d22 0x1f042ee880917aa))) (q (q (w 0x2844520829a97e3 0x290658388090d22 0x19ca5eec12517b9 0x81c53c8bdd12ca) (w 0x1a442d285931482 0x1a4c1eb86a91012 0x17745d68bf104b2 0x2f7c2f788550aa6)) (q (w 0x25965f787c11756 0x1064025803d069d 0xa4c17784f509e2 0x8ec2968a4117ba) (w 0x202434885ef042e 0x15842ae8487160e 0x29063e085dd12ca 0x290453ccb41179d))))))) (q (q (q (q (q (q (w 0x29e2520c7c10bba 0x157253cc7c10bba 0xe7c47c4b078bba 0x14b42948b5915ae) (w 0x17bc2f2818f160e 0x20243488a4114f2 0x21544b287c10bba 0x23e61118be08bcb)) (q (w 0x177440486910bca 0x17745f045e58f82 0x202434887c10446 0xa4c05c825c92cb) (w 0x2f9c42a4a418446 0x1f044048691024a 0x2eae5e0869a960f 0x1a925d6ca3f0a35))) (q (q (w 0x103c4908bad1026 0x179435385a50b32 0x2c1c339810d053a 0x1a4414d89650d36) (w 0x17743e0825b1012 0x3ac32b45a58d52 0x1f0410b85a4960f 0x2d0a2d2c8090d22)) (q (w 0x60440f4b438a46 0x1a442ee87c104b6 0x6c424c481f9012 0xcd41fa84bb0bea) (w 0x16642c988130b12 0xe5429188090b46 0x1a6c350869d0d2a 0x218c15a86a50d52)))) (q (q (q (w 0x2024348857d0af6 0x218c40f84770a06 0x1a4c42a818f0d3e 0x8c29185ef0066) (w 0x96c12e86a90d4a 0x16942be857b0516 0x1a442cf8599053a 0x1a9c3e085dd1012)) (q (w 0x21520d8c9650bca 0xaac5d5433594f2 0x17943538bdd0ce6 0x1f040d88bc30d4a) (w 0x17bc34988090d22 0x6c63548965066a 0x2f9219ac1fb0c65 0x225c12e43f5831a))) (q (q (w 0x17741fa85ef0446 0x1a4442a81b70f82 0x2c6a0d8c1b11012 0x63c12d43f5974a) (w 0x162621583628977 0x162a2d2c7cb0d35 0x25d21ffc3ff13ea 0x27c35045dd8f9e)) (q (w 0x159c34ac6a50bcb 0x170c350481f8aca 0x158411b89a090c7 0x24ca44bc4810782) (w 0x2e6a4b2c57b1502 0x18415e49f58a46 0x2a06215873a94f3 0x1d925d2c809050d))))) (q (q (q (q (w 0x2ba5d5c4db09ae 0x43c33f48419082 0x2f7e0a282bd175b 0x29123e8c8090fa1) (w 0x135c24b4be78902 0xa1a5f7c5750356 0x15c44444bf18aea 0x2eb608e8bac9113)) (q (w 0x79a5f9c3230cf5 0x1ffa5fac181034e 0x18c3a24bf796e2 0x15c42b6870297f3) (w 0x2ff629d876897f7 0x2ffe1088539049d 0x300636d81ab0dd5 0x2572601c5b70b4d))) (q (q (w 0x25763e7865d0b6e 0x22f640485391179 0x3016089811d0ce5 0x1fda603c1110ced) (w 0x20240eb4c09857a 0x272e4e588409817 0x169a606c05f1815 0x6ac6064c0f8f9e)) (q (w 0x10a41ae4c0d89ae 0x34007812c8853 0x2c264048b089823 0xa12609c2a30b85) (w 0x69c0ea42859012 0x9a40ab82ca982b 0x11540d082f4982f 0x39407480108343)))) (q (q (q (w 0x9ec13b80f09833 0x21a260dc00b000a 0x307e26e8c1d80da 0x4ec09b8055082d) (w 0x308e26d85a69843 0x1e92612c7cf1051 0xadc0d84c2780be 0x30ae16181b09853)) (q (w 0x1e0e46587830e31 0x232e3ba86290e2d 0x30b626e84d70e81 0x24e2105c20b0141) (w 0x146a617c2df05ba 0x15dc2004c31844a 0x47402f81449867 0x30de02d82bc986b))) (q (q (w 0x13aa61cc16d13ad 0x10442fd445388a6 0xf744ac4c3b8826 0x30f610e829692b3) (w 0xde4274830d0869 0x622274c59d0b36 0xc7c33d4189802a 0x221603b88848b3b)) (q (w 0x7a219cc3390981 0x22be45784c18376 0x7a261fc07110c9 0x11bc4c64c4180f6) (w 0x190618f8640931b 0x7aa621c07d1569 0xb2a622c07d031a 0x16542c54c478a86)))))) (q (q (q (q (q (w 0x4642e04c47988e 0x31260f789d68233 0xb2a625c1ef0c51 0x313615185b31012) (w 0x15ac627c8090b4d 0x314e01682ee98a3 0x313262ac11d0509 0x202444f4c5784d6)) (q (w 0x2ce62d78b38913f 0x170262cc30f09f9 0x9141654c5b81be 0xfbc4f482ee98bb) (w 0x317e48a83890716 0xa9e2b58809054d 0xc6618e831909f9 0x66218ec5bf0599))) (q (q (w 0x20243d14c61803e 0x31962de82ce98c7 0x17125c6c5bf1719 0x202444445df8bbe) (w 0x319e2ba8c4e9113 0x275a634c53b1845 0x91c1414c6b83f2 0x11f2123c80903aa)) (q (w 0xc1e22c845d060e 0x91a22cc32506c5 0xbba123c2a30ad6 0x117627d88790692) (w 0x46223ec57914f9 0x37462d4115822a 0x29f60bd83068233 0x233a5c5c8091715)))) (q (q (q (w 0x1b40ed4c5b86d2 0x1a403285c698db 0x11761d7845c98df 0xffa638c29d1111) (w 0x31ce2b5840b023a 0x204a63ac5bf0a81 0x31240f54c778816 0x169a63ccc37031e)) (q (w 0xa8c63b4c7b988e 0x4740958c7298fb 0xf8a639c56b1012 0x2d9a304c5d90c12) (w 0x35443643898712 0x96c5b88b4c96cf 0x2d4a5a6c18f15d6 0x2dc45a74c7f8462))) (q (q (w 0x51400b8114969f 0x60460a4c81828e 0x120c1c584fc9907 0x321640487a68907) (w 0x321e116823304b5 0x2e4a644c06d0579 0x202461a406380c6 0xec61d884f8986b)) (q (w 0x13e63e388710ec9 0x1d123e3c26b0595 0x1d3a438c77109aa 0x1c7a645c5670ad2) (w 0x15943a94b0d961a 0x1e042058754991b 0x1e043e58754991f 0x324e3e586e49923))))) (q (q (q (q (w 0x1bca64ac1f71161 0x6345a74c979162 0x6dc4d14b4f8012 0x48264cc5a91347) (w 0xffa001c0030ba2 0x29743b941218ad2 0x174603e81ea87ff 0x2d1a64dc1f70fdd)) (q (w 0x175c1564b4780fa 0x175e01f813e855b 0x327620585690b15 0x19f2646c5691919) (w 0x17543b74c9f8556 0x212c04f88489943 0x32962908b8e9947 0x1cfa653c33305dd))) (q (q (w 0x18e2654c7430902 0x15bc3ab4cab963a 0x15a43884cad8efe 0x2bc5898146995f) (w 0x1f40f64cb18d26 0x32d626587509967 0x11aa65bc2310ab9 0x132c3a14cb9906a)) (q (w 0x13e42d34cbb89aa 0x1ba424086ec997b 0x190c1b7864c997f 0x32346564b25964a) (w 0x1cfa660c225195b 0x208a661c4dd09b6 0x1a454a48238b52 0x4d40988296998b)))) (q (q (q (w 0x135421141318b52 0x331e1b8873a826b 0x332621884350816 0x196a5c4cb890d1d) (w 0x197a521c8a51486 0x169a452c8a5119a 0x12042b048cd985a 0x3336137817e9997)) (q (w 0x333e2b785730ee1 0x230a668cbab0b4d 0x9d412e4cd389b6 0x26260fc898899ab) (w 0x18a66bca090e21 0x3254321406383ee 0x13443a14cd98e8e 0x14ec3ee4cdb89ba))) (q (q (w 0x337e4e686a099bb 0x2e6a5c8c40b1721 0x1d24387867d0ad2 0x334c6544ce19502) (w 0x1c3c32181f71672 0x2c2c54087490dc6 0x194c20586449953 0x338e0368ad099a7)) (q (w 0x17543a886a30d0a 0x339e568867899cb 0x33a634987111626 0x28f25b7cb6f0d51) (w 0x51408685a9055e 0x2dac2d34a3d8f3a 0x1a6c351856919d7 0x2c2c2ea8a3d0d52)))))))) (q (q (q (q (q (q (q (w 0x1e740578ca909ba 0x292e0a58a4a947b 0x292c14c829d1935 0x7dc515814b0b52) (w 0x2c2c51e8cd316de 0x32a426e83ed0aba 0x1e74057814b0fda 0x14e4294871a9457)) (q (w 0x1c4436e85690b4e 0x32a426e8a2b0e3e 0x2bc0a587ed0aba 0x10ac13d83ed0f3a) (w 0x3382515c17111e6 0xfb413d855d0a42 0x27c43186a2947b 0x14e434f86a513fa))) (q (q (w 0x15a415585a70a76 0x1aa4347869b0ce6 0xc141e8409f89ba 0x1c0728bec90c7) (w 0x12045ac8a83024e 0x1fb42ae8ce5090e 0x28f413d83ed0b52 0x28ac0b78a3d882a)) (q (w 0x1e74057842b0296 0x1b8c66c870e9457 0xf642fc8a969497 0x194432287cb1162) (w 0xdac31f86350c8e 0x1f7231ac37106da 0x18d4219463f8a6a 0x325432946359956)))) (q (q (q (w 0x18d631a87810de6 0x1a4c388882f0fb9 0x325437246478e3e 0x1e02541c40b0eaa) (w 0x334c0fb8a83192e 0x292c26e86470c6a 0x221a31ac8f30296 0x1d1c33e864784d6)) (q (w 0x292e3a486e30e1e 0x191e3aa86470cfd 0x18fc0368ad10d11 0x31ea31fc4dd0c8e) (w 0x2a0e2b486478556 0x18fc37286750de2 0x2b44345463f89ba 0x18fe036863f0eae))) (q (q (w 0x1a9c34d8a830ce5 0x137431f868b8d52 0x1c4441789748c7f 0x292c26e863f0e3e) (w 0x5bc31fc8f3082a 0x10ac0a58a2b0c6a 0x169a31ac79d015e 0x2b443aa43f987f2)) (q (w 0x5dc0ba81da9457 0x28ae515868882eb 0x292e34787c70d4d 0x2a0e31a827917ad) (w 0x2f5e231839f07a1 0x16a4112844116ed 0x140c058821297db 0x2fb43a285230a0a))))) (q (q (q (q (w 0x136c26b873f0876 0x90413e859b185a 0xb3a058c7490e8e 0x2c42d385038a8e) (w 0xddc40a85db0bce 0x332421983d907ba 0x1d240fb85690816 0x1c8439e86431502)) (q (w 0xdc44da40b18e8e 0xdde3c086510eaa 0x10c465685470b4d 0xb3c1328bbf044a) (w 0x23b40d38b02992b 0x240c3274b039786 0x15a463d829d1606 0x32540fb86450ca6))) (q (q (w 0x2bc26e8b0b01d6 0x2efc66085a69207 0x10d416782650a8e 0x240c669837103ee) (w 0x2c41bb80af09ba 0x2c0a058c0af01d6 0x52c058437781d6 0x10ac541883b0c6a)) (q (w 0x52c4da40b190aa 0x1c6a4dac7111207 0x26d438f4b039426 0x2c4387863d06e2) (w 0x2c6541883b0856 0x1cfc5f68a0b0e89 0x15a463d8c2d09b6 0x2a0433e87490556)))) (q (q (q (w 0x1b324dac4150e8e 0x8941bb8bbf053a 0x19fc3238756992b 0x1a1c29887dc8c8f) (w 0x325e26e8c7b0556 0x191c64b8a130efd 0x28ac64a8cad09ba 0x137420a883b00da)) (q (w 0x10544da84dd0d16 0x3352323c0eb1076 0x52c323468b842e 0x2a0c42a80af0856) (w 0x33a4058816f0c6a 0x215405780b102de 0x1d4a058c14b0856 0x83c1424635857a))) (q (q (w 0x1cfc62f87448c8f 0x2a0e3e5870a9457 0x275a64ac56b0ead 0x169c64bc2bd03a6) (w 0xa040a24c9b8aee 0x32a6205870a8503 0x240a655cad504c1 0x18ec1b8870b0b7e)) (q (w 0x240e21586fb0dfa 0x1374660c62d1501 0x10ac5858cc099b3 0x7dc4eb87569983) (w 0x32243224ce19912 0x21046608ce119cb 0x10ac5858cd899c3 0x1fc413f81d699b3)))))) (q (q (q (q (q (w 0x33940fb85bf028a 0x52c4818cd91982 0x21042158b0b0576 0x338c33b427f8162) (w 0x1d22481c6fb0dfa 0x10ac26e8a81192e 0x1fc40e88286992f 0x19f42bb82a1050f)) (q (w 0x10ac0368a811622 0xac0834b118b7e 0x2f7a4fdc22f13f6 0x14d43444b119622) (w 0x83c5df4cc18cea 0x2c444814cd984ca 0x2c415d88410296 0x9fe13f816f0856))) (q (q (w 0x21040fb89d70d51 0x9fc0a586330d22 0x16fc04f49038162 0x2c4634d8673081a) (w 0x2efc13089fb0d45 0x3ac13c8a8f0fda 0x1a642df83ed1622 0x27ee33982a10856)) (q (w 0xb2c132812b177d 0x301415089fb1496 0x15dc481816f0ce6 0x9fc348869b0b7e) (w 0x2c415d88410296 0x2c4c15e87108257 0xa8637a869304ff 0x2c4420842b0256)))) (q (q (q (w 0x1b9c40840b18296 0x20462b486f28257 0x1fba481ccad0b4d 0x28523f7c15f0b7e) (w 0x27ee2c3858b066e 0x285616f82d908cd 0xb3a588c15f0f49 0x338e0af85bf056e)) (q (w 0x1d4a672c5690f01 0x333e667874f0ada 0x105a533c5a914cd 0x16042a74ce985ca) (w 0x4b2163c5bf058e 0x15722c0c005000e 0x47436d4ced9706 0x33c602a813899df))) (q (q (w 0x3252679cc6b0e85 0xadc1404cf58aee 0x9ec3f6428182be 0x1cfc66d8cf78902) (w 0x10ac05784dd09b6 0x2a5c54a814499f3 0x37c67dc15f056e 0xb3c0e98b119622)) (q (w 0x16fc15b86e304d6 0x1ac43908a8102be 0x137421587470e7a 0x21dc4f6886099fb) (w 0x26d44db82cf04ca 0x136c39f8c2d0b7e 0x3ac05784dd0856 0xadc0af85bf1192))))) (q (q (q (q (w 0x410985049193 0x2a4c2f3852319f6 0x1d1454985db0876 0x23240e9874917da) (w 0x1d1c67e824101d6 0x1ac439e873f19f2 0x135c6168a810e42 0x165c2cd84dd09b6)) (q (w 0x9f421582b7015e 0x1a454a81428003 0x90c122817f10d2 0x1c840af82b704ce) (w 0x1b8c540873d0d62 0xaa421182cf0856 0x16fc15b80af0e92 0xb34000842b02be))) (q (q (w 0x84e0af85bf056e 0x28aa21dc5690e91 0x2b0c391853b0a72 0x7e40fb87430c86) (w 0x2bc371821303de 0x2a0421d8001056e 0x49453342138856 0x8bc082450590c2)) (q (w 0x84c075827904ba 0x307a109c3ed0162 0xadc16782438486 0x179e0af85db8b7e) (w 0xb3c095819f183d 0x16fc15b80f30552 0x108c2f386ab02be 0x57c2df82b7059a)))) (q (q (q (w 0x5ec0c28306833f 0x138c30a861b0e9a 0x2624133875113ce 0x57c2df8583059e) (w 0x15942ca82b7015e 0x1d3c359874b191a 0x1b9416685690ace 0x57c2df819f0ad2)) (q (w 0x1bca0bdc2b7015e 0x61460f419f8bce 0x175230dc74d060f 0x16fc15b836f07f2) (w 0x20d21fcc06d02be 0x1fb41fc86f31186 0x16fc15b82cf04ca 0x67c3ab806d02be))) (q (q (w 0xadc05783ed02f6 0x137c16f8c5e82f7 0x14e43a68753033f 0x191421183f98a76) (w 0xfb400086e50ea2 0x43444882988e43 0x16a40a381450492 0x1b4211815f056e)) (q (w 0x544484249853a 0x5140868a950532 0x1b7c448ca97028e 0xa7412486e70d56) (w 0x1b40af82b70b52 0xadc62e81468493 0x230e036815f0b7e 0x35416e82d907a1))))))) (q (q (q (q (q (q (w 0x1aac09582ca9193 0x3cc21182491186 0x7c40af85bf056e 0x7e40f7872103e6) (w 0x4109817b03ee 0xa5a095c2b7015e 0xe40ed4249843e 0x28f2001c1850006)) (q (w 0x37406f8003025e 0x138c3a68147028a 0x57c2b38c8d0e9e 0x1b41f6827d0856) (w 0x1b9439286b30256 0x84c0bd81f90ea2 0x1d5c15b80af0002 0x184c30c8a7c8007))) (q (q (w 0x51c0a280df152a 0x1dd4271876d030a 0x1bcc35e8737195a 0x2bc0f981f907da) (w 0x15cc2b48595056e 0xc2b4877b0ade 0x57c0bd81f90256 0x2bc109806d0002)) (q (w 0x2f5c0cb4003856e 0x41400d8225076a 0x21dc3f6855d0212 0x4ae13c826104ba) (w 0x2c41f6800301d6 0x5ee2f384228007 0x1aec3b087331621 0x40bd874700da)))) (q (q (q (w 0x2bc21587470eaa 0x339400186f1056e 0x299a0bdc0030eaa 0x2b443448145021a) (w 0x1d54215874700da 0x2bc0bd815f056e 0x2b0a001c003056e 0x9ac671417b8a6a)) (q (w 0xed621d817a8427 0x138e5e18c8311d9 0x2a02309c5310e89 0x335221dc42b0876) (w 0x14c43a28721844a 0x10ec21180eb0856 0x10ac54083b50dc6 0x17e41b58432876b))) (q (q (w 0xb1c54b83dd07b2 0x1d2c0af85bf0b0a 0x84c29a87250d66 0x1b9429a8ac30eae) (w 0xc15b80af076a 0x16fc37287c70002 0x84e15b800302be 0x9ac21185471435)) (q (w 0x16fc0af82b7059e 0x16fc167826b1022 0xab2163c2b702be 0xadc31f8763025e) (w 0x14fc13e842b02be 0x7c40f9817b0ad2 0xadc0578213058e 0x1b40ba80010006))))) (q (q (q (q (w 0x2bc0008003076a 0x16a44484175856e 0xa74036815f056e 0x2416c8aee82f7) (w 0x1b9c0bd42ad85be 0xb1c0ba86df0d56 0x400183b50426 0x1f1a0bac2b7015e)) (q (w 0xb1e0af85bf056e 0x151e2df840b18f5 0x5d4163815f0de6 0xadc00080030426) (w 0x84c0ba82c71022 0x32b421141758006 0x2f52109c7530a62 0x16fc15b82cf04ca))) (q (q (w 0x1d7c0bd458582be 0x161421185310e5e 0x3ac14e83770426 0x5ee15b80af00da) (w 0x5ec35c85310845 0x2bc036829d06ee 0xa741bb8cad056e 0x5ee15b80af00da)) (q (w 0x108c29887210ea5 0x4001817501d6 0x3ac3908cac8427 0x1dfa109c1750426) (w 0x14c41bbc0eb0e42 0x5ec0af85470846 0xc15b83b502ea 0xdda000c2130002)))) (q (q (q (w 0x84c00085690ade 0x325c37d400182ea 0x57c15b80af09ba 0xfe43a840038856) (w 0x108c2f381ef03f2 0x57c15b80af19c2 0x32541f68a810dfa 0x2efa0bac6fd0dca)) (q (w 0x5d40bdc279196e 0x5d6001875507da 0xa1a109c2a30e91 0x15dc0af85bf056e) (w 0x1bec109862d023a 0xa1e21582b7015e 0xdde0af8ce10c75 0x1c04383819f0e09))) (q (q (w 0x7e40fb83771912 0x179c29d853903de 0xfb40af82b7015e 0xdde64486da833f) (w 0xa1c0af8423033e 0x2bc000800302ea 0x32243844003856e 0x5d4143815f0006)) (q (w 0xe15b80af0002 0x5ea0cfc5770fe5 0x86c5df417b87da 0x32243a3428784ea) (w 0x67c001817b0e12 0x57c15b80af02ea 0x108a001c0010856 0x1b9426e81758a6a)))))) (q (q (q (q (q (w 0x84c37d43b59502 0x5d436d43f98856 0xfe40bacc8909ba 0x15021fcc3b502be) (w 0x16fc15b86e304d6 0x57c1da83f902ea 0x1b414041758856 0x1bf437287c71502)) (q (w 0x2bc0ba815f0b7e 0x2bc0ba819f056e 0xa8c3ab4175856e 0xdb4640835a833f) (w 0x16fc15b8c7b1876 0x1d5c03684dd02be 0x7cc0f88a930b96 0x1d2c35987250fde))) (q (q (w 0xa0637e8a81033e 0x137407582651955 0xadc167842b0df6 0x1bec036815f0b7e) (w 0x2c8c0da43b58856 0x5c00a84dd03b6 0x51c2f18a950236 0xadc5498a97028a)) (q (w 0xed40f8806d02be 0x1ab437b86ff0df6 0x2bc0ba82810856 0x10ac3a44017856e) (w 0x57c00b8c890546 0x2bc00080030502 0x151c3854017856e 0x10ac0af86fb09ba)))) (q (q (q (w 0x6d615b80af0502 0xadc2a08cd90509 0x5c0da811d0b7e 0x5d415b80af0502) (w 0x1fd2001c0010006 0x4001801799ea 0x208c4e080108003 0xadc2d98c9a8007)) (q (w 0x6d6028809c82eb 0x2b02140c0eb0d15 0x25d21dac4dd056a 0x16a455d43f98b7e) (w 0x39c07185ee8a83 0x2f0c11281bd19aa 0x16162b983b48a8f 0x11bc5b58a690d45))) (q (q (w 0x9ec21586990fda 0x2064215869909ba 0x10ac34c86a90b0a 0x1a622f1c6a10d36) (w 0x1aa42b4842b076a 0x14e45bc43b58d36 0x178c1da85e78a76 0x161434d45e38d1e)) (q (w 0x4aa2c2c42b0d32 0x1a92095c0eb07da 0x4ac353853109c6 0x137434882b50b0a) (w 0x1a84215869901d6 0x4ac50986a689c7 0x1a6426e82b50b7e 0x1a6c2a386a50856))))) (q (q (q (q (w 0x1a3434885e309c6 0x2082271c0b10002 0x102c3b6454784f6 0x1d5c2b987748b0b) (w 0x15a43a845e39916 0x2dac58d463f8ef6 0x1aa434d81ef07f2 0xfe42f38ac087f3)) (q (w 0x1a8c15a86a90ad2 0x1a6426e869b03f2 0x1a44140868f0856 0xa06000868d09c6) (w 0xfe63a084b30e85 0x1d1a271c2af0cf9 0x1752345c6e304d6 0xed434646f7881a))) (q (q (w 0x103404f43b58002 0x2064157867302ca 0x1a4434c869b076a 0x1a3415a85bf0856) (w 0x1a9204fc2810002 0x2dbc35388130e42 0x3ac14e812b0d52 0xa0405880010d22)) (q (w 0xad4166409f813e 0x1a9c299869e8163 0x1acc39288008257 0x102c3a742818e96) (w 0x8ac28c47218eea 0x2eca3e3c5a90e67 0x317c31947ef8a52 0x7bc0fc81f70d46)))) (q (q (q (w 0x1a940d586a9048e 0x14ec29c86a10d3e 0x166c34788190bce 0x1f8413042478d2e) (w 0x7cc0bc82828fc3 0x6ac12082b503e2 0x150c2c542838546 0x30cc08f82830592)) (q (w 0xc8c3548b6f0546 0x1a9c5bd85310d42 0x1a6434d824702f6 0xed42ca842b0d3a) (w 0x16fc34682b5013e 0x1e742d340018002 0x47e2b4871e813f 0x91e36e8c690e29))) (q (q (w 0x91c141ccaf0e3d 0x23cc00086c30f3a 0x11bc5378718848f 0x1c3c1f689ff09be) (w 0x169a164c001048e 0x1e7416483b5905e 0x159c00086c309ae 0x143446a858a8593)) (q (w 0x6ac4d086f50a42 0x244c24c8719034e 0x159c26b85a907da 0xed42058323086e) (w 0x1c442b3870f09ae 0x1e7438f82c9088e 0x43618717048e 0x214c04f42c98856)))))))))) (q (q (q (q (q (w 0x12c432081cc8a87 0x14e438d871f1466 0xdbc42986dd0a86 0x11bc38c811f0e1e) (w 0x91c1f689ff09be 0x43618b130592 0x150a26fc0010e22 0x137c220871b0a72)) (q (w 0x436e82c9048e 0x19042b787108c83 0x91c26f84410e36 0x150a123c0010592) (w 0x41238283105e 0x169a123c8f30856 0x136c49842838576 0x137e0bd82468593))) (q (q (w 0x47c36182c90e29 0x426f871d0e22 0x54c33c411f90aa 0x19060d589a48a87) (w 0x1bd208fc8f3023d 0x1c72346c2250c82 0x83c34684d71606 0x1c443498567177e)) (q (w 0x137c41d824704ea 0x438b871f0d86 0x214c66b456790aa 0x137c416871b1076) (w 0x15c437a44df8002 0x11f418f88da8d1b 0x1a740d382888d3b 0x15a437a820f023a)))) (q (q (q (w 0x1c4438f8bed16ee 0x137c22080eb0d26 0x159c08f82470b52 0x4943fe40018002) (w 0x21542158000823f 0x91e29c868e8003 0x14dc37444df8d4a 0x2ff437745678a72)) (q (w 0x15b43ba469d8ace 0x1f342d3456d8aca 0x1d5429a86e48fe7 0x1c242ba87728feb) (w 0x1a842ba86909003 0x1dcc2b987549023 0xcd619a86a29043 0x22461e383b90209))) (q (q (w 0x23604b808d069d 0x230e2dd85b10ef5 0x235636d85750dd5 0x269638281ab0edd) (w 0x26d638582bd0d51 0x26de37985350f01 0x1a424e0c36f119d 0x1d924ffc6fb00da)) (q (w 0x15c43524a1b8a6e 0x28f656886fc9457 0x19da2f3c5e70d1d 0x15ac3bf4a3d947a) (w 0x15943834a698ae2 0x169a534ca690e16 0x14d43844a7d8fea 0x1bdc34d4a938db6))))) (q (q (q (q (w 0x1bde34c86a30ce6 0x2aee34f89310d4d 0x2b0614b8823024d 0x197a561c15d1869) (w 0x195a581c15f02b2 0x1de2588c15f02d6 0x199a591c6ed0a6a 0x19525b5c65b0a76)) (q (w 0x19ca32ac15902a6 0x58632a865702c2 0x195633183e10e8d 0x1c22567c573159d) (w 0xf843174b7987c2 0x10cc32a83710ca2 0xaf437a4bd78862 0x5140868a670e22))) (q (q (w 0x2ff621586fa97db 0x30d633883e10f01 0x2e7a5bccb790cb9 0x317e21a84310816) (w 0x317c5eb840b1869 0x31ee2ea875098d3 0x32060ae81690cad 0x320431981590c5d)) (q (w 0x320e1fc87488c5f 0x1632645c4410e05 0x339a1fcc74907f2 0x1c442158b1317da) (w 0x43498b031856 0x21b439d4bed839e 0x325666785a6991b 0x233a64bc37b119d)))) (q (q (q (w 0x17520fdc37b03f6 0x21b45954cab8816 0x2cac6644caf96f2 0x2f5c6348cd30eae) (w 0x31a608e89c897af 0x21b24dac9b50ead 0x4743ab4cc982b2 0xcfc27d4cd78e16)) (q (w 0x105a3edc7db1006 0x14cc3844cd98686 0x47431d4ce18e02 0x51c0a1805f0c8a) (w 0x3b407784488287 0x14c4299876899c7 0x33d62bf85aa99cf 0x4267cc5370ef9))) (q (w 0x14c43284cfb8656 0x33fe061892a99fb 0x1c243c082a70d11 0x1dec55e8776854f) (w 0x1c2c0d587749a03 0x1a07 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,122607224692830),(1,552179897360348958132444479634),(11,1523835),(18,69521425955102886645530818),(24,128103306305670),(49,4058639516323945988113),(55,1582191371073917348503010435743750),(65,113261375783055),(66,62129655570505),(70,71334740848004539675189385),(79,55012544835931108805558366),(87,95663820357678),(88,4722659249833994739744),(90,8117414157133615882380),(101,64383048328715367900954771),(138,117570471193471488694116358),(140,117570471175457090184601610),(143,6899789433930819616832),(144,41543303934557652608089443189505097754),(148,12483526811),(149,136354877857822),(152,8228243255208392794269),(154,4501537037570334531615),(161,460557219411934723787727298582),(166,28412044404923949471973401),(176,10470228001),(186,2535593382718844513869897874538527),(188,34458075451054093767082002),(189,16711606425),(191,1819509227992186914),(193,255045873673460613462607675402),(195,127007485771918),(196,10847144907794660253719),(197,10847144912192706764806),(207,49482385825851),(208,13282196230454150496295),(216,516126),(217,262473513171289620815049670666),(218,62870046285209169762017416),(230,1094504467595583690),(253,563012083009314833),(255,15089945614032249954338),(261,72543223806126719480479884),(265,927784408554381371),(266,1378164161762451474),(289,35968457975834282608156703),(291,100063545024542),(292,1126033510123397274),(296,571996609764109536384279568406),(319,7600346821183234375711),(320,3320792277422692466728),(321,56221470655545737980264542),(322,549472143847866394),(323,16308953241),(336,927843782115057696),(339,9150422815860588953631),(342,127006680727726),(344,5050916748228279681007576045543456),(348,12483739711),(349,12483674175),(350,409860003831472142),(355,544971293066715167),(356,38690127778214304790593583),(360,1468229558448218118),(363,194621209362531),(368,14794739153262386675778),(378,13282196222757367775272),(380,1121523315976560841),(381,111612913737874),(386,1035941177416278150),(387,3800385093794521276447),(392,999920627405652118),(396,132504641470601),(397,1094503917571219657),(398,292768064666468384),(400,36876296268389994860224554),(404,999917877821104281),(406,113263389532298),(407,128656552321162),(408,128656686538890),(410,1080943078694838302),(412,2515288693821595332952751874785324),(416,12483256350),(427,3948026620171965292614),(443,460568704096617163365592334367),(449,1040455772629557383),(452,1085484072456175761),(455,959381633421082768),(459,1522279351851835410),(463,133055135768722),(472,9187564043773922443440),(474,614073270333257064481047445566),(475,73752592536779443454320793),(503,1121515617918664857),(504,136905372786904),(506,9150670558377967141040),(508,594281948618065073955322576956),(511,614088986368903050210447179838),(522,1278045),(524,1810588),(525,508958440845213713),(529,549504033107746847),(531,3357586677029776121870),(532,4058639521273291726862),(535,309521886523473356839325499480),(541,14966284366),(542,15705358563),(543,30238650343438),(545,1126034063570387091),(546,16242229475),(547,16242262243),(548,124804368777350),(553,316948619769650501590033653808),(555,4243246590093725286470),(556,8670969628123868012686),(557,4464621031426389229606),(558,8892326058356624605360),(569,1094493470600011923),(572,299613227610234533880162254882),(573,277330306866276256178097160226),(574,1094503917571096746),(575,36272091640008665385730114),(577,1085494517279621265),(578,8966153550553824026798),(585,297137347494842340576483147810),(590,35737819283481),(591,1130528314731618442),(592,138004951490731),(596,9224435015574619635886),(604,1094477525197996179),(605,1040432681274720431),(607,132506655146185),(608,1058442681200525451),(612,1126031864010391722),(623,133053121749022),(625,927845439637143580),(628,4722902473354957627424),(633,8892398111550401233038),(635,1085496168627699853),(636,131957100691567),(641,316949224453826638554708967456),(642,552183524100896284628149649486),(658,122060086124691),(670,14352107386729908715574),(672,8670987650768647307402),(673,85766202204191),(675,136905506881689),(676,316950433490470847659435851833),(682,128656753631382),(691,126456051982451),(694,15704481907),(704,12483518599),(706,126450683060315),(708,114363102478478),(718,914281307998478367),(720,596758433233301061579059953696),(722,68725382578206),(730,1818747),(736,14351864145614343323654),(737,563012083009683516),(738,1747451633954258978),(739,14942159955973048975366),(740,15089733908562725388294),(741,1842027226129039394),(742,122059884716167),(743,3186967),(744,932341891634348167),(745,1769969632091111458),(746,62128581632032),(747,66497856824778177679360139),(748,14499591248083033849922),(749,294653608033182348305372545055),(750,4722929497701635285054),(751,1328616868608802850),(752,3350823),(753,1917051),(754,133606165790750),(755,129204831051806),(758,8855486620552499159242),(759,80273610948638),(760,34458075586179676921987090),(761,3187015),(762,14647165200672710262850),(763,4722929499351238410332),(764,14942313105852063088706),(765,15052993570294320398402),(766,1035908187906162790),(768,1089984367642452046),(769,1117024664487215270),(772,297135835857880420980431011864),(774,1089951383434608754),(775,1080944184179867760),(776,702641815480746012),(777,1089984367642468430),(781,69516555397589055618539551),(782,1121529913650503881),(783,2271899778577775247328590166507564),(784,1116972981198831736),(785,1053922586415644778),(786,121510599155912),(787,657604719695413264),(788,562985691509096496),(789,544971292731129894),(790,409863304178294798),(791,10201727009),(794,8928737574470683975694),(795,1044962121035997319),(799,16107135088),(800,302089711708894155436793913375),(803,806211407535628314),(810,1117005967486820430),(812,100067236438159),(829,414381198463688735),(837,9150512902143969075257),(838,102262836715584),(842,127001244287006),(846,133056343490679),(863,1121529913046401237),(864,133055471313042),(866,62128313196576),(867,127008090218643),(868,127007485812883),(870,6825871803763126665248),(871,9187577545775973195927),(872,9150666051479267909830),(873,136905439699145),(876,619043469044415206315850285190),(891,1080977170735824926),(912,15704342621),(921,1126034063570518201),(961,1080959577744613423),(962,109408990912586),(963,126457662546031),(964,121510599205058),(965,131956831797359),(966,38688024583651682209234961),(967,1117019161626460249),(968,1116994970222862358),(969,1117024659184681049),(970,8670969627573977489550),(971,8670969627573977735313),(972,1094503917638443206),(973,119310703411353),(974,12215238719),(975,48383880863775),(976,1035930175721955355),(977,38689980154717171209453627),(978,3468280637427441385486),(979,38690127764709004070862910),(980,38690127778219802952974398),(981,355818457503318033),(982,100617260548153),(983,4722911482203211235383),(984,118761216139399),(985,119311240405195),(986,67103389830416842886758542),(987,954878033860771985),(988,1058448728514674830),(989,828762948495417479),(990,508942495779250208),(991,8855139778499468304443),(992,1491007),(993,999911280751091847),(994,12483256427),(995,1099011914909606073),(996,133055404171465),(997,68725584363552),(998,136354878374007),(999,95),(1000,481917598943272974),(1001,27505977261037230997348369),(1002,1058470715122966618),(1003,563014831990071358),(1004,136355079839911),(1005,8892384612848361922736),(1006,4612217503662664564767),(1007,34156212980577554080808998),(1008,455617248347785962607578832938),(1009,72846340956976084891861126),(1010,115462613680263),(1011,38690238206454625577926688),(1012,562985691509096479),(1013,68308736531263476317208622),(1014,136904768422041),(1015,1121529914053157048),(1016,4722659249834732945440),(1017,614087779435367828187683471422),(1018,136351656632410),(1019,80273610948698),(1020,707150362641645626),(1021,80273610948732),(1022,80273610948672),(1023,837749804301860922),(1024,1117021362931589240),(1025,127007553347786),(1026,1040432131049119914),(1027,1117005969500332110),(1028,516155),(1029,819735405792378934),(1030,1040432131183337622),(1031,136905573728409),(1032,128655343706142),(1033,563016481593065532),(1034,14315123807345938333762),(1035,136347428249630),(1036,136351656632350),(1037,131955220668446),(1038,131955220668480),(1039,127001982623774),(1040,136355146326136),(1041,1004406083547447435),(1042,1058448728581857446),(1043,14899765398),(1044,28412671625756449282711574),(1045,1062978718233223343),(1046,136355683164224),(1047,136351656632384),(1048,1094504467595583658),(1049,9224466540772346970290),(1050,1121524408642306150),(1051,1040453573673607310),(1052,16644055070),(1053,2031745),(1054,67103057766500568564629638),(1055,15704998011),(1056,102266259095598),(1057,113261375111214),(1058,131957099716638),(1059,1040432130981970062),(1060,126457662529566),(1061,128656685785118),(1062,85766269542459),(1063,1053928081825734717),(1064,113257147269167),(1065,113261375512640),(1066,1425471),(1067,15503745190),(1068,1121524414145224734),(1069,8228094636420488282251),(1070,35667554695511681882382361),(1071,999881590447358086),(1072,927821796849270862),(1073,69521204567150204940370054),(1074,842269899086741643),(1075,932347939015483531),(1076,4058499894839288782862),(1077,999917878827466899),(1078,409860003831472150),(1079,1117025214578606256),(1080,1089999766509469807),(1081,16644964481),(1082,1126003273486491818),(1083,842274297670213779),(1084,132505715417264),(1085,72543740508641409404895374),(1086,131957100232815),(1087,16108069073),(1088,131955691233424),(1089,38690238458686994794610744),(1090,8523395675534191108231),(1091,4611978786491785805853),(1092,517946946456313882),(1093,6494024117452704669832),(1094,72846340916443688849703106),(1095,137451504345242),(1096,8228198217561643622548),(1097,33249407921889691792883726),(1098,119311173279886),(1099,1121528813870375063),(1100,136347294523422),(1101,8191291231259122057351),(1102,37783433413511580656222258),(1103,53199193063047703353057306),(1104,6530723898583773839392),(1105,6530723898583773806624),(1106,136349642858551),(1107,1085484072456282306),(1108,33249260347934903093248014),(1109,1126029114626760843),(1110,8744333220418295660604),(1111,9224430507023834407051),(1112,38690090632502035633012768),(1113,38689795687281930933755921),(1114,96218408665131),(1115,96216797241383),(1116,1058448728581857422),(1117,38689795687284129957158959),(1118,517946396499173414),(1119,66524279136286),(1120,136352528539703),(1121,1966209),(1122,4353683833214512390169),(1123,4464643520833666670617),(1124,14497112087),(1125,1053900590880849968),(1126,579418202788184108956966699055),(1127,563012083009585200),(1128,127007486197902),(1129,702630265642000443),(1130,1053944579600900150),(1131,999917875740459143),(1132,9150670557827942711496),(1133,68725584248858),(1134,1121528813870399686),(1135,837728358858350635),(1136,16712007896),(1137,9187577558973267247304),(1138,680077630741143578),(1139,1130512370671730834),(1140,8486326530506415587462),(1141,684627416971264024),(1142,1094477526070509718),(1143,9224466514380846350490),(1144,9039481125597648486460),(1145,129),(1146,1126033512673812693),(1147,131949650640955),(1148,102816686727315),(1149,1094498968359362743),(1150,133056142303399),(1151,101167351906451),(1152,4611978784842115702810),(1153,8928800657306295189566),(1154,4612235522460495888446),(1155,4353683833214512390166),(1156,127007620407462),(1157,4464404833902378024992),(1158,15906717917),(1159,9003002016999626956948),(1160,544997684231471129),(1161,563012083009732682),(1162,1121528813870252208),(1163,37782879889577884168896591),(1164,136904768463032),(1165,4612167953620597465117),(1166,1085496168627806416),(1167,36876296263881448235851818),(1168,137455396675754),(1169,4612231017208446681117),(1170,3468253615829677219862),(1171,131957033476281),(1172,16309272763),(1173,127007687565462),(1174,423388948413816864),(1175,999913480378343563),(1176,38690127778218153685532734),(1177,9224471048769685119159),(1178,74961592125354319019557047),(1179,72846525446946367144100034),(1180,137455262777554),(1181,28413114347605971907616790),(1182,4058707078016749789201),(1183,28412671625748202878320657),(1184,3468402267055859392541),(1185,1121530463943221474),(1186,13624279181),(1187,73450951463264434129584322),(1188,563017029738184778),(1189,616559428347356915480281186364),(1190,4722789871268302946333),(1191,15772401851),(1192,9224457533572756660429),(1193,8966176068551893532811),(1194,136355549880529),(1195,16309379294),(1196,4722911470106905747488),(1197,292768064666533913),(1198,6862873409089941487648),(1199,4722929484506220658720),(1200,1040453574210011271),(1201,4722929499901061333083),(1202,8966135536155247394970),(1203,1126036812349456567),(1204,137451504222362),(1205,4612217503662865915963),(1206,55616491349509745386070151),(1207,562985691509096473),(1208,8191291231262544846987),(1209,576529477887787088),(1210,38690238445171796456726590),(1211,4722789871818059030559),(1212,1035929081647349934),(1213,4722789871818059030553),(1214,37783433278374451018612767),(1215,999913480378728583),(1216,74962367014719950362837190),(1217,8191286724913869807751),(1218,38690238463185095320150075),(1219,133606435250386),(1220,38689795687284129890050095),(1221,8670843516337842946223),(1222,128100688822351),(1223,549489738181656650),(1224,549710664971540744981271240730),(1225,38690127728674708889518135),(1226,38690127764705705535979582),(1227,5719040153687721467986),(1228,950360688727310483),(1229,1126036812349587639),(1230,116009685147786),(1231,9150666051479267770566),(1232,1121530463808970968),(1233,9224218816400803995787),(1234,8855491099955487432747),(1235,999917878424813703),(1236,8670969628123867496587),(1237,9150670554527931367600),(1238,4612231017211802476632),(1239,100061799997494),(1240,1103508364825346222),(1241,977351494192562208),(1242,102262903144462),(1243,136351656673399),(1244,127008090243279),(1245,1121528814205984976),(1246,4464404833902377828377),(1247,4722659247085215547417),(1248,563012083009577008),(1249,576529477887787040),(1250,279240771163602966),(1251,563012083009781840),(1252,549489738181656602),(1253,12483674158),(1254,4722897966455654572094),(1255,36876185524866912287866959),(1256,1085489020191482032),(1257,128654538793115),(1258,302090619030650835145106874395),(1259,562985691509030944),(1260,36876185524866361928048666),(1261,8597218681173656813710),(1262,4612194984015730270287),(1263,38690127764705704931876926),(1264,1053955574717079606),(1265,8634076139976448901318),(1266,1085496168627699916),(1267,123617277192009961460531234),(1268,9187573055923462799573),(1269,1126033504149856307),(1270,1040432681274515591),(1271,1094496769738727571),(1272,1099011912359174291),(1273,38690127778218153081290807),(1274,37783433413509929845137437),(1275,9187564044875917402320),(1276,100615380738099),(1277,1427417854162500322854617336213607913999630402),(1278,5050916748227135973852963190308896),(1279,927843781712404495),(1280,1040453573807358087),(1281,36876591452328371157786706),(1282,1053910488633172043),(1283,596749969572003696644192960572),(1284,38689980177243965640892478),(1285,4612231017210325770269),(1286,549504033309188158),(1287,122060287819799),(1288,7158129430352400441490),(1289,38690090857708407898202174),(1290,15571148995),(1291,562999987106488352),(1292,6825871803763126566944),(1293,1053968764628787306),(1294,8855495625551522644155),(1295,1089998118316605641),(1296,122060287426643),(1297,1117006520397512823),(1298,1121528813870244045),(1299,9224218816400803971211),(1300,100617059221639),(1301,133049161834526),(1302,8191286724913869758603),(1303,1094477526137757862),(1304,7785075489943191248970),(1305,4612194985665668907088),(1306,8670969628123868012742),(1307,549710663938396974964391100487),(1308,74962256293718163120087240),(1309,1089993170111594694),(1310,56220806275486318885855246),(1311,7785075489943191248922),(1312,6936818046012461760659),(1313,1116992773347090489),(1314,1044962122311057582),(1315,12282282134),(1316,136905573728345),(1317,614073270333000332911726297118),(1318,1117020816129376406),(1319,9224430485583491883162),(1320,136903761952962),(1321,119302380855327),(1322,563016479981961241),(1323,1040453574210281607),(1324,136905372664009),(1325,70428452388232080121061526),(1326,4722884455657577889854),(1327,842273746773524627),(1328,27505977261052074471448593),(1329,1103497920874348738),(1330,136905506881719),(1331,1004405533523026074),(1332,16241868923),(1333,9224466514930870706330),(1334,977397129965658290),(1335,563012083009781839),(1336,1126034063570387131),(1337,932325396946477102),(1338,1126036812349456571),(1339,1121529914053157080),(1340,3357663238223441420305),(1341,127558852821199),(1342,614073270333257064481047658558),(1343,579423041480217957366827696266),(1344,14966014030),(1345,837719564376031264),(1346,75264524655613069059784898),(1347,113809520967815),(1348,12214575158),(1349,33248374904215516744073247),(1350,433330398336668531378723717152),(1351,38689795484596856615723040),(1352,123615100291544634567647238),(1353,1116994974384054330),(1354,122407096840658888262115334),(1355,14905419607257471377442),(1356,38688024583653881299591197),(1357,100067437764751),(1358,119309226336310),(1359,12214255649),(1360,927841586246377526),(1361,1094503917571219669),(1362,792729752825897095),(1363,1085463728873414798),(1364,9224430486133851676826),(1365,4611978784841914384401),(1366,8191286724913870004363),(1367,8486322025257252274310),(1368,2048207),(1369,896312544523829383),(1370,8633913992245169733770),(1371,1085463728604979342),(1372,70730351734181270345859210),(1373,614087777443092440031143903262),(1374,4612231017211601076286),(1375,990894733097410707),(1376,75566091820550744108662930),(1377,3468397745862233808913),(1378,134702523932838),(1379,136905506963643),(1380,1126003273486385299),(1381,74962293182699961126068424),(1382,544755278406032920444406988938),(1383,3948026620722459303962),(1384,3357586662186302021646),(1385,114363102011527),(1386,6161707950666083065870),(1387,1121528264047395016),(1388,8191327255111224582282),(1389,8596759261230744076336),(1390,38688024583653881769361433),(1391,8929224046804464746642),(1392,873796744135131270),(1393,8486502188486216564870),(1394,1121530461325639864),(1395,1126002722925133963),(1396,4612194960923368357905),(1397,1040432681274695830),(1398,6161743979463571816470),(1399,8523413684433464967302),(1400,117111881121927),(1401,75566534713553545852207242),(1402,127008761307302),(1403,1053969871388590215),(1404,8523413689381267292294),(1405,1035928531287326854),(1406,4501487493027436552234),(1407,36876185380734129878220847),(1408,127008760782983),(1409,10200817695),(1410,1121528813870399654),(1411,100615447625752),(1412,4612217505313207337019),(1413,113259361722383),(1414,5906104352),(1415,1179681),(1416,10201079841),(1417,113253993013263),(1418,75565021909394468820607146),(1419,1126033512673517746),(1420,12416393279),(1421,132506856521904),(1422,4722789871817454780433),(1423,563008783400951834),(1424,137451504345258),(1425,1117024661198004336),(1426,131955220938833),(1427,702631916922929184),(1428,1116978479696125980),(1429,136349643128921),(1430,73450730043775005798588550),(1431,409875948830457885),(1432,100617260753031),(1433,8670987641421523443850),(1434,563017029738184730),(1435,544999332492337208),(1436,4612194976868434444305),(1437,121505699700874),(1438,9224430507025579335855),(1439,12214550591),(1440,101167351849095),(1441,37783396492999086156800060),(1442,1053911039865626654),(1443,1040445325188653191),(1444,9261310487122358526118),(1445,96768768532615),(1446,8523269561548874842287),(1447,828762948562706567),(1448,1062978720112394410),(1449,1121530463741853880),(1450,4722875446807511826479),(1451,6789226075725338370219),(1452,134705141211275),(1453,932325396946477086),(1454,1007646),(1455,65289410570967669760229521),(1456,1121528814205984944),(1457,579394628513322672158698618910),(1458,70428415494743934446977218),(1459,680093575471693855),(1460,614073270333257064481047429150),(1461,1035927980054863896),(1462,599232500440079157037668876488),(1463,761886),(1464,96768768655499),(1465,101167352037529),(1466,129208119345182),(1467,9224466535821323157654),(1468,1116994972370542650),(1469,129200737411102),(1470,1126034612789141679),(1471,1080977172481056822),(1472,508963937866612783),(1473,1121531011081502914),(1474,9224430497679931949226),(1475,7969822190145430036616),(1476,927841582420713487),(1477,38690127764705704931713071),(1478,292768064599359517),(1479,4612235521359776063548),(1480,576529477887721504),(1481,4058576456583313965070),(1482,544987237864570912),(1483,544971293200973849),(1484,38690127764707354199203871),(1485,4612235521359776063517),(1486,128106460790951),(1487,113259362353233),(1488,927827294809628700),(1489,1053944579198673062),(1490,549472143847800858),(1491,8486502186283435081811),(1492,69521425955100687219212422),(1493,128658296397871),(1494,85765866643483),(1495,9224466535820987424915),(1496,7158129430351393734795),(1497,1121530463808970936),(1498,932341339932188702),(1499,101167352037523),(1500,1121523862913605782),(1501,36876296268389995665547306),(1502,819740354534367366),(1503,101167352135833),(1504,4612231017210325729309),(1505,1094478076094898346),(1506,9224466535821591650487),(1507,9150666051479267631279),(1508,1090003059340124272),(1509,563012083009675324),(1510,1012654900665982928595003260938),(1511,824254950485901447),(1512,15772278971),(1513,100617260572735),(1514,102816686727318),(1515,74961001559291693955268640),(1516,8929246549407895470222),(1517,1126002723462135962),(1518,842273747042017419),(1519,47151575232112009846972430),(1520,101167352135827),(1521,1094477526137757831),(1522,102816686727334),(1523,9187564043226314096814),(1524,102816619479187),(1525,36876480744838482845556778),(1526,1004403328526319663),(1527,486447588594638895),(1528,3947882487940049616922),(1529,3948017612972643278879),(1530,96768767647783),(1531,56221544654215406439940154),(1532,8929151935873978343439),(1533,128655343706227),(1534,122608029384762),(1535,4243030392569445408790),(1536,8633913996085943459883),(1537,4501550554418611208254),(1538,85768014356507),(1539,6862891406993494630427),(1540,44130884320813096521424910),(1541,4058549434985549742094),(1542,3947868970543292342289),(1543,576527830432464958),(1544,13087752347),(1545,4612194984015327404091),(1546,6309281903255759478822),(1547,38688024583653881769353241),(1548,106662896787594),(1549,136901614035083),(1550,4058639506978097119263),(1551,355810761995763743),(1552,64080005136009323428872337),(1553,38690127764703505908482095),(1554,2914864812663677116438),(1555,28412155049360144600317969),(1556,532543),(1557,516143),(1558,128656685785135),(1559,16779206851),(1560,9224471048768611377335),(1561,3468402267055859392538),(1562,136349643407449),(1563,644064778452729887),(1564,562985691509030929),(1565,15053106169082238533698),(1566,1126003273486254227),(1567,842269899086766219),(1568,932341891634380939),(1569,70729798237268071574225031),(1570,932345739992227975),(1571,2596457950851631942132952361041952),(1572,797205857883873312),(1573,797205857883873336),(1574,562985691509096480),(1575,4722915986902753198139),(1576,4722929497701635309627),(1577,7822338328239730204809),(1578,4501415414540529975327),(1579,4612230989720387510304),(1580,1085495067035623600),(1581,941321049181347888),(1582,316948617998546871340302073879),(1583,62264992948959066305789984),(1584,126456052375695),(1585,4722897968105123438651),(1586,4169256928722756698144),(1587,4722897968105995878459),(1588,4501419935184131153951),(1589,4612194960923368480800),(1590,33248374904214966652682271),(1591,122406174417886809864421391),(1592,851243555451494426),(1593,5071204078462248637875371553284127),(1594,292768064666533919),(1595,563016481593057340),(1596,4685689757393031021134186086137887),(1597,1080914494144241696),(1598,4612231017210325770299),(1599,1121528264047132851),(1600,10200817681),(1601,1080992567254687822),(1602,38690127764709004070862907),(1603,12685074598),(1604,3357663238224448061471),(1605,8966158076143817539642),(1606,7600409871577010921494),(1607,16643981405),(1608,136347495628832),(1609,819723857564188704),(1610,73148645739437192012087358),(1611,563012083009323025),(1612,8228094636420488208523),(1613,174245343444511726067505434725850502397983),(1614,576529479565533244),(1615,7600761188634916823101),(1616,8855491055973680406560),(1617,133604488110110),(1618,9039467613147485446204),(1619,116561655906381),(1620,102260823253050),(1621,563012081935835168),(1622,1982587),(1623,74960263689498502560473110),(1624,62266099600464606927257622),(1625,932341341542989959),(1626,131948845293658),(1627,136903694680243),(1628,75264155558576713945186406),(1629,131955220668523),(1630,594281949503508789495126016062),(1631,9187527987483609186358),(1632,1116992773615968284),(1633,126457662529583),(1634,1002758937318736161087940681743),(1635,113255738122257),(1636,409860003764314134),(1637,1121528813870317752),(1638,122105197422657603369189401),(1639,16242262139),(1640,579425456343101796732014936111),(1641,9664438288),(1642,100617260572822),(1643,102262903136283),(1644,14832795857),(1645,131955220668463),(1646,37782990610574171370348575),(1647,70726883345413465476415518),(1648,1117019163908300858),(1649,124806851911818),(1650,136347697217627),(1651,133056342990967),(1652,14832795843),(1653,4888637649549207267827521633632286),(1654,9187451438390478127288),(1655,6863008500583537827867),(1656,66498483964537087903039633),(1657,594273483148730020290487509024),(1658,133056612253882),(1659,136905372786841),(1660,1117025756548882535),(1661,8670902071379805487238),(1662,1116971880411979792),(1663,1040445325389774995),(1664,73148867068837580600229950),(1665,1053944575707963435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577777,get4 s2577777 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577777 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x267a516c32b1459 0x341617e86d1143e 0x341e523802715f5 0x339e6738cf90ed5) (w 0x1de267cc5d50eed 0x339c2d34d019a02 0x184e30987469a13 0x1ddc685c5370ecd)) (q (w 0x1cfc29b87449a1b 0x258e25989629a1f 0xbf44dc83ab1475 0x344e17e83d29a23) (w 0x1c1268ac11d1389 0xb6c3da48f791ee 0x345e17e88d10f6b 0xd9a68cc5a50d51))) (q (q (w 0x38c47f47b58f6a 0x2efc28983ce9a37 0x9c0cb4d1d81d6 0x34865348d089a3f) (w 0x1a8a64bcc970c65 0x10343a94d238b86 0x2494436867e9a4b 0x349e4ab843c924b)) (q (w 0x1db2694c5c30ea1 0x25743844d2b9262 0x2fe65fc864e92bb 0x30c2000c41d0001) (w 0x73c3c1441d8af6 0xa2640482888f07 0x2fc2499c57b1265 0x15ec53a4bf19012)))) (q (q (q (w 0xd5e212835694eb 0x2ee257ec57315f9 0xb040a64bb984ee 0x259610b8964829b) (w 0x256260bc2b3182d 0x107c59c44218842 0x1e3615a878c92b3 0x345a57fc57515fd)) (q (w 0x15ec5e24b398856 0x124e2258492978b 0x13a230fc44d0c3d 0x20245ef44e98b76) (w 0x2e2e2ba8b8a8b77 0xce2561c41f1585 0x13744c44339889a 0x18e26e80629313))) (q (q (w 0x19025efc15b184d 0x10ac68846418ae6 0x153e2db854e984f 0x22c2618c5ad0a99) (w 0x107c49d42b38566 0x154629985509163 0x292a49dc58f188d 0x10ac6824a4b8362)) (q (w 0x107e20f8c72988f 0x31ce22085790a2d 0x10825ffc80917fd 0x16c464e44218b6e) (w 0x10962128ace993b 0x2622567c80915fd 0x202432049898b7a 0x10be2cb842e8c83))))) (q (q (q (q (w 0xaca57fc8091719 0xadc63a42b38b72 0x22c60a988b0971b 0x2b4263ac2c31849) (w 0x167c49d4d0582a6 0x107e2d8841e9277 0x2b7a1c7c2eb071d 0x197256fc5cd0042)) (q (w 0x145a688c63b02d2 0x5543324d1785ba 0x1c0a696c69b0c8a 0x1d0a697c70b0b86) (w 0x1e1e3c3876709b2 0xa9c3534d318b4e 0x15f40dc84c8854f 0x63c42b8b4c9a67))) (q (q (w 0x1dc426987689a6b 0x1dd4269876c9a6f 0x169c69b88831a73 0xfd61fa886e9107) (w 0xba437c4d90e91 0x255c27c43198632 0x2e8a69ec5a71a77 0x134c3804d3f831e)) (q (w 0x134c3414d418e06 0x134c3a74d438d02 0xb9c49a4d458e9a 0x316c1b14d4785b2) (w 0x283e1788a0e98b7 0x1d326a4c37b19a5 0x14cc6274d4b8816 0x353e4ac863a9a9b)))) (q (q (q (w 0x35465a881df06c5 0x10be3a6840b085d 0x354e26687690f1e 0x2ba6aac7cb0ea1) (w 0x35463a4d5799a2 0x1f460f787d09ab3 0x1cfa6adcb630d3d 0x13643ee4d5d89aa)) (q (w 0x21be437876c9abf 0x3416d807f06cd 0x1c026b0c00905b2 0x1a426b1c705099a) (w 0x95c5fb4a2b9456 0x10925fbc0ef01da 0xb746a341138226 0x13343b54d4785c6))) (q (q (w 0x26b43834d658ef2 0x359e38587050e02 0x13026b4c22717c1 0x13343c944c180e2) (w 0x2c4434947938f1e 0x26b438d4b039606 0x35ae38a87190e3e 0x32726b6c1b1056e)) (q (w 0x2f243a88d6f8546 0x5ac32e4d718ef6 0x10f44b24d738dea 0x65c476496592a6) (w 0x197413889109aeb 0x202437a87050e02 0x1c6c1f089ac9223 0x197c38a87190e3e)))))) (q (q (q (q (q (w 0x23a24d6c1b1056e 0x35e61118d7781da 0x253c67384f91929 0x49459349ad935a) (w 0x35ee2b48b2a992b 0x1bd24d6c9291359 0x35fe4048d7d9852 0x1ec5a8887f06c5)) (q (w 0x17f243fc1bb0656 0x1db26c0c60f099a 0x2e5a6a9c4cd1aa6 0x1dec3358d838546) (w 0x34246b38d6b1aa6 0x1f5c5954d5394d2 0x35fc6a98c350f26 0x360c333479399ce))) (q (q (w 0x3384299876d0e2a 0x1e4c48885b51a7a 0x30a438c4793935a 0x10e417884569223) (w 0x1c5c07583d308e2 0x6c415b87150e36 0xf5c48885a3129e 0x297a21cc7931ada)) (q (w 0x32f222bc0e3032e 0x3ac42f4911929e 0x24444a78cce935b 0x19e221ccce70872) (w 0x1ff40a98965024a 0x4944b249118d26 0x5940af85ef0ce6 0x30bc00849119222)))) (q (q (q (w 0x24a421c4a5f8af6 0x339c3c582828873 0x1da2141c43914d2 0x169c266876d085e) (w 0x10e46bf8a6919ce 0x10e46b38d6b1ae2 0x30c13a8bbe885f 0x13e43c3887f10be)) (q (w 0xf5c1e78d7f1a42 0x10e4217879301d6 0x24c438a42838506 0x2efe3e586fc885f) (w 0x169c2998d4b1275 0x1a7a5dfcbbf0546 0x34aa3d4c15f0f52 0x34ec21787a9177e))) (q (q (w 0x10e41418d7f0b6a 0x1ea60af86a2885f 0x10bc38c877b1aaa 0x1c0c0c0845a885f) (w 0x1c14380895704c2 0xf4c17888091632 0x14cc3eb445b81d6 0x2efe38a871f0e22)) (q (w 0x12cc49d842d1465 0xa8c3a687650816 0x169c67085330a8a 0x255c69d8bbf1a56) (w 0x10bc1eb845b002e 0x10b63c984390506 0x1d442998d3b0fad 0x116c216877b0ece))))) (q (q (q (q (w 0x10e4141842f07ae 0x2f4c32f42838f26 0x48c08f442d87c2 0x47e34981530cf2) (w 0xa5c217c2230021 0x1bec3d1873a8873 0x1e4e03989a888b7 0x7e42d3854516a9)) (q (w 0x1ffc2bb87f69353 0x2efe2bb871096ab 0xa222a1c5430d25 0x23a647481ab041e) (w 0x23aa5e9c3d7079d 0x195a65ec0b901d6 0x32be06a80eb195e 0x4da4d6c9ad11d5))) (q (q (w 0x88c14d4d2182de 0x16c3164d2b8372 0x10d427382ce9a77 0x34f66a3801089cf) (w 0x169a5dfcbbf0de9 0x57c33944e789ce 0x17ba0b2c54302ca 0x57c34c454382be)) (q (w 0x57c34f4d538e1e 0x27643874d558e2a 0x35524ecc7170e22 0x48c2a14d679262) (w 0x1ff208fc165023e 0x57c5df45438a86 0xb404e4d6b8682 0x1741be84349adb)))) (q (q (q (w 0x17d42fd85ff0b92 0x21b4009855108ee 0x101c20482710c5a 0x27bc3e4437d8862) (w 0x1494007879b05de 0x13344b28d0888ef 0x1b5c3bc82b50ed6 0x17d46bc86208beb)) (q (w 0x1c2463587808beb 0x17d43bc86d70e3a 0x1a9a2fac2830e3a 0x169c38e85ff856e) (w 0xa0c3bc876b099a 0x23be2bd88ee93df 0x6dc4f78d7199ce 0x15ec44745f58bea))) (q (q (w 0x17fc2d38ce711f2 0x133438e85f50c42 0x17d614187790ed6 0x10c41eb88e51321) (w 0x1c24353811d1012 0x102c3c045ff8eaa 0x17d44f7c5ff11cb 0x3122fac2830eaa)) (q (w 0x89c1ce8d69046a 0x33943aa4d8581da 0x17d62fa828319cb 0x15bc38489530ef9) (w 0x361e3aa88210aee 0x362638485770ea9 0x10f26c5ca3f11f5 0x169c6738d8b129e))))))) (q (q (q (q (q (q (w 0x1a243aa82b7081a 0x133438e81250d4e 0x43414187790ed6 0x239414185ff0bea) (w 0x339a472c2830eaa 0xadc2d38d8b9252 0x1dac266871d0d4e 0x14726c6c2830ef2)) (q (w 0x339c6938d8f846e 0x1dac3bc8c8517c2 0x239431080c1017e 0xa0c6c687090bea) (w 0x17d44a788208beb 0xa0c2fa8d890506 0x23960af86a68beb 0xa0e141871d0bea))) (q (q (w 0xe7c17583a71751 0x253c0d88b628beb 0x2f6a5b1c69f0256 0x355a5d4c57d037a) (w 0x102c69c4c8590aa 0x35142d34d278862 0x32166738c849aaf 0x2a9c02cc37f00b1)) (q (w 0x1c3c03d8363009e 0x10040db831f0646 0x19e438b840d0222 0x36262d38ba9056e) (w 0x363638a84d30e2d 0x36462698a0b0ee9 0xbc1d681710205 0x1ec3e4839f154e)))) (q (q (q (w 0x1354075873f079e 0x36346c887650f1e 0x34dc6a1894d07ae 0x2ea464281b71b12) (w 0x339c5b1800b0506 0x253602689708f93 0x2f724b8c071154d 0x253c3e48c85036e)) (q (w 0xadc61147c99252 0x1d342998b630e22 0x14cc5cc4ba98f92 0x12bc195873a9733) (w 0x2e646a284d90afa 0x11145d486cb036e 0x1f243a6871116c6 0x2e644a98d569733))) (q (q (w 0x1c443a682b70a66 0x10c215bcb630f92 0x35e469e47c9885a 0x102c3e44953856e) (w 0x30a43fe871f0446 0xb6c00847c9856e 0x15f469581b9095e 0x2e6669385a696c7)) (q (w 0x2ea62fe84d30c45 0x1c5438d8a5d0e2d 0xb3c0f787e29847 0xf3c1e9839b1846) (w 0x994076888307ae 0x34f40768a4d11f2 0x339c4a98b630f92 0x24a415b8283088a))))) (q (q (q (q (w 0x1f8e498874c8f93 0x11144a98b631aad 0xadc3a68c290a66 0xade49487c90e22) (w 0x1a7a2fac5f515c5 0x1c04420876d02ea 0x210468484db0e2a 0xadc6bf8ce70f93)) (q (w 0x254e6bf85a69107 0x34e2526c2b719ce 0x2934611cd8d142e 0xbc13a8106990b) (w 0x349a695c9711a4f 0xeb4695894d070e 0x15562aa8bd3073e 0x1364334874101d6))) (q (q (w 0xf841eb800b09a6 0x3ac2aa873e9a4f 0x349c3b2878f09aa 0x2c5268c8507ae) (w 0x12aa2aac2831106 0xcac03d836309e6 0x31f433644ab8376 0x2de41f08c350cbe)) (q (w 0x12ac2fa80eb18be 0x220c2aa81bb12e2 0x2c15b8283088a 0x4ac664866689e7) (w 0x24ea2aac0d501d6 0x293620588838546 0x32166a08d7d0b4d 0x2e62664cd390b4d)))) (q (q (q (w 0x134c3344b999012 0x4744c84d278f1e 0x34ae269869f1323 0x3ac69589910d41) (w 0xf5c2058c4f1a4e 0x20245cc8cc907c2 0x29343b64991990a 0x264467085330e2a)) (q (w 0x13ce2798957056e 0x2cda4c8c2271aed 0x1c2c2918c9d058a 0xb1640486f50e0e) (w 0x31f469c4b378b4e 0x183463e87fa9733 0x1c3a63ec7fd0ffe 0x32163a486011ade))) (q (q (w 0x363259bcce7166d 0x229c22c4b999732 0x16c338852508ee 0x29c27089b506fa) (w 0xdf639b86bd0ec6 0x1c7c26c8c8516de 0x2e64218840b0eda 0x116659b8a831a8e)) (q (w 0x116438d8a170efd 0x13cc69e8283056e 0x2a0e13a8b7888b3 0x148c59bc2a3171d) (w 0x9d432f4b998816 0x2e6413a8c34990b 0x1dfa642c3e1190a 0x994642871b0fce)))))) (q (q (q (q (q (w 0x30c5f08a831012 0x34f4076845917a6 0x1c7a22cc4f3056e 0x361469e47e792be) (w 0x1166279845912bf 0xb2640482c90e99 0x1cea279c8090fc5 0x1f8e6a284d90956)) (q (w 0xb2637e82c91081 0x1d343fb87e309e5 0x23fa279c283088a 0x3b4404890b04ca) (w 0x1c4437e87570546 0x116437e82c909e6 0x255c6a247e3856e 0x1f8c37e874d1a9a))) (q (q (w 0xade2da82b708b2 0x210221cca270871 0x36342d3445999a2 0x1c0426c86fa8fc7) (w 0x26660618998944f 0x1db24b2c96514bd 0x338429987151106 0x32166ae87649507)) (q (w 0x2c9a664c8a706bd 0x325415b4b278246 0x32545938d3c992b 0x282c32f4b27856e) (w 0x199461a866d1652 0xadc09283cf01d6 0x325659383e107ae 0xadc64a8cbd079d)))) (q (q (q (w 0x325659383e107ae 0x350a668cc290859 0x351469b8d391416 0x85c66887e30b4e) (w 0x325406089ad024a 0x339c15b8b2707c2 0xb1437e49ad999e 0x32bc2fa42c59012)) (q (w 0x26b64d68cf4964f 0x26b263ecc7d0fed 0x1f241644c95929e 0x32541628a6919ce) (w 0x317c27987f88f93 0x1f244b884ab0252 0x1240058c9514d2 0xadc22289ad0506))) (q (q (w 0x3ac26d878e89e7 0x29a44208afb1a12 0x1f2664a84f31afe 0xf843e484ab164d) (w 0x26b4222800b09e6 0x242a279cc950506 0x1d5c37e82a30f5a 0xdf435447ad8e22)) (q (w 0x1f9c50b876d0e16 0xd4400789ad0506 0x31f406080b915c6 0x1eb415b8c9509e6) (w 0xb1463e80bf0172 0xb162798c95056e 0x32f45e980c11a79 0xadc27982c507c2))))) (q (q (q (q (w 0x134c26c8740858b 0x331c322437d990a 0x1a7c26986a089e7 0x34f402489208f5b) (w 0x15ec47d89330182 0x1f2621e82c5056e 0x1f2415d883f08b1 0x1d942aa88e888b3)) (q (w 0x43422c8ce10a66 0x20fc1648841056e 0x308c6a242c98f92 0x1d3222cc83f0b4e) (w 0x15562998a830b0a 0x36323f3c2871869 0x1f9c2d38d4113ae 0x7a40f78d7f08b2))) (q (q (w 0xadc69e80430092 0xb141648555107e 0x363c5f042c98f92 0xb2405f80c108b3) (w 0xade21e82c5056e 0xada164c0bf175d 0x1a6215bc2c512ae 0x240a162c6a1084a)) (q (w 0x2bc6aa84db19ce 0x47a3e4c2b710aa 0x244208fc165024a 0x169a22bcb0308ae) (w 0x23a629987e79ad6 0x1f9a481c3870f25 0x355429984db08ae 0x1f2415b8855015e)))) (q (q (q (w 0x1f2647a841688af 0x222c016848b1635 0x2c0c0a589710982 0x21da245cb0f040e) (w 0x14cc3f147e79632 0x57c6ad47e3999e 0x2d8c66787e70fc6 0x2c0c2a18d550a66)) (q (w 0x35fc47447e3888a 0x1e43ca84768fcf 0x363426c870f08ef 0x2c0c2a18b0f0fce) (w 0x115c6aa848b0fc6 0x254a3cac283056e 0x14cc24587e31ad6 0xa0c15b84571aaa))) (q (q (w 0x1eb423b88488fc7 0x2c0c3ca815f0fc6 0x115c2458543161e 0x335223bc2b70506) (w 0x150c0718477044e 0x115c15b8b030916 0x2ec42a144778506 0x2fc05c8cd48917)) (q (w 0x47c1038c110916 0xadc23b8b03161e 0x342215bc28308ae 0x1c7415a86211b0e) (w 0xadc3b586d709b6 0x11de00b8c4e88af 0x1d54353815f13dd 0x1e56151841e8917)))))))) (q (q (q (q (q (q (q (w 0x1c746c389650915 0x115e22b82b70c42 0x122e25589950ee5 0x1e042458d5f0e8d) (w 0x30a43b58d870eaa 0x115c310871d0d4e 0xadc67384450506 0x1a9c0af85fe88af)) (q (w 0x1e042b587550816 0x24a415b871d0e12 0x28243aa445788ae 0x1b5c26d871d1852) (w 0xadc3be8ce70ed6 0xffa245c4571322 0xa121ffc00b16c6 0xa8c255c2cb13f2))) (q (q (w 0xffc384811d0f02 0x57c614876b01da 0x122c22b871d0d4e 0x1d543be856f088a) (w 0x115c005895f056e 0x115e138878c87ff 0x310a245cbc517c5 0xaac33b456f831a)) (q (w 0xe7c3f245ff8546 0x2b7a36bc00715e2 0x249c12f47e3800e 0x97e57a851508d6) (w 0xd923f3c05b1725 0xe7428f4877808e 0xb6416d835e9117 0xb7416c83cc91d3)))) (q (q (q (w 0x257e4eb86fa9223 0x2bd24c8c3130609 0xbf43638ad90892 0x265657486fc8d8f) (w 0x2ffa44ec2111139 0x3e407849ad81b6 0x200c19586c681f3 0xaac56e49ef8f62)) (q (w 0x2826652855893f3 0x2aba50bc52d1341 0x14d43754a83836e 0x27ce3e789f295bb) (w 0x1d5a452c8a50db9 0x2b7e3ba8749084a 0x19e438b81130e1d 0x1dba089c6f50e22))) (q (q (w 0x1d3a578ccbb099e 0x2e7456c4b279a52 0x8400e83d296c7 0x28262b18a08975f) (w 0x1572492c7cf1249 0xc1428483d301f2 0x15e42d489f7004a 0x1d245f9875681f3)) (q (w 0x98a5e2c6a90eea 0xf3c1e985130fb2 0x301421247d98b52 0x16b42d7877897a7) (w 0x1a641ab86a097c7 0x18c2608c5790d36 0x1afa611c15b02a2 0xea41e6855908be))))) (q (q (q (q (w 0x2ba4349445f8b52 0x51c03086448d7f 0x1a623d1c7cf0f46 0x194a621c69b19be) (w 0x14cc39f4c7d80c2 0xe4c6344c858e8e 0xd2462484fa992b 0x32be20b8343194b)) (q (w 0x28241588b650752 0x198c1518b970e8e 0x20242d484050e1e 0x295432f4a098f9e) (w 0x360c3344cbd8e3a 0x331e40487170ee6 0x334636e853b0e29 0x1c5a4e7c7cf139d))) (q (q (w 0x336266ac9cf13ae 0x1f3c1da438f871e 0x16a451b835699bf 0x28de3e783230ac6) (w 0x33d6151868b1719 0x27dc1be89930e7d 0x20242b186e319ea 0x9e43ec4cf58f9e)) (q (w 0x34262d480eb1a3a 0x23cc34c8cf50e1d 0xa8c33d8a4a99eb 0x158c26a8323076a) (w 0x192a68ec7cf1012 0x202468e86a114c2 0x1fd44ef874e9a3b 0x20242b18d1d13bf)))) (q (q (q (w 0x275c3884d1d8f9e 0x13ec0f78cd51a4f 0xe4c1d484170692 0x33d468e89f716ca) (w 0x24742b185a9080a 0x335658788f3071e 0x1a4c3538d830cad 0x220c3884d1d9012)) (q (w 0x34743d18bf30eaa 0x331c3ec84d501aa 0x2c3c47988090af2 0x275c34947a39a12) (w 0x282453287a28fb3 0x10145878cd51a12 0x1e8e2bc838f123a 0x1a643a08c0d0c85))) (q (q (w 0x302e0d58c0a9107 0x194c26a83231279 0x1aa43ba87490eae 0x1e8e3e785790f46) (w 0x337c1518a431719 0x158c6638d1d09aa 0xc1c3b24c0d9012 0x1b92183c6a10dd6)) (q (w 0xc1c4e7869b0c36 0x2a9c27d884303de 0x145d78349038a 0xe741d480f9082e) (w 0x27dc2438b650726 0x16a4202816f181a 0x202420c857b0ac6 0x247467a88f30f46)))))) (q (q (q (q (q (w 0xc404e40f98af2 0x30842c0812d0086 0x15741a582350466 0xe741d48509082e) (w 0x16a460689f716ca 0x23cc3d184190af6 0x3e42bc891d19ea 0x1a4c1518a4a8063)) (q (w 0x81c5b181e681f3 0x326c0d3884112e2 0x1dcc1518535174a 0x4745f986eb0e2e) (w 0x23cc40485630b52 0x9ac3f443078f9e 0x1b943aa87110c37 0x15ec2bc80f9060e))) (q (q (w 0x9ec2ae430791e6 0x27dc5b28509139f 0x247467a8031060e 0x1e8c2bc85a9080a) (w 0x323443689de8063 0xbc406a845f1822 0xecc1e683cf004a 0xd0c1c584170752)) (q (w 0x158c2d4803106d2 0x23cc3d188090af2 0x328c67540318f9e 0xc1e3e788090ac6) (w 0x1c4222fc15f0e2d 0x117c5f9850982be 0x23cc2bc830713bf 0x101448e83079aa6)))) (q (q (q (w 0x30425b1c0310af2 0xea41e682f113be 0x2d8c1b48343082e 0x16a420280311aa6) (w 0x299468e40318af2 0x277e2bc891d1a12 0x1d543888d830cc9 0x15e46638bf316c7)) (q (w 0x28245328d091012 0x15e448e8d09080a 0x3424581803113be 0x277e0188579123a) (w 0x28225b1c80916c5 0x34745b18bf31aa6 0x9407589a1198e 0x105c1d483b3079e))) (q (q (w 0xc44ef83430716 0x1e8c2bc85a9080a 0xc62bc8405178a 0x23cc38782a307f1) (w 0x1e8e1b78a368717 0xdbc4efcbf30d45 0xe2c6508c7b146e 0x1a8a504c5790ac6)) (q (w 0x1a4a5b1c15f0f46 0xc8c5b18b658cf6 0x1426284869a96c7 0x2d8c606c45f0d41) (w 0x10145048d530a12 0x1dea504c0310af2 0x1dd43a487570f46 0xc42bc84051412))))) (q (q (q (q (w 0x17c41ed84308063 0x140421283fd022e 0xdac19186ff0ac6 0x1a440af8a3706da) (w 0x16c437e86fb0e06 0x19742bc84050e16 0x1bd43e7857b0062 0x1c222f8c0310af6)) (q (w 0x14ec29a870113ee 0x1b6c68485f09413 0xda448e89cd1412 0x1bf42028d7f146e) (w 0x16c42bc87030df6 0x17c62bd80310e16 0x1c0c2f887a30e09 0x101401886fd0df6))) (q (q (w 0x2502018c57b0af2 0x202453e45f18f9e 0x25063e78b088f47 0x28de3ab8bf30d51) (w 0x2c265b5816b19a1 0x10c25b1c7cf1365 0xa8c5934c118f9e 0xa1c1834c218e22)) (q (w 0xf5c4798c111606 0xd0c2bc8405123a 0xc1e01883af082e 0x348a1c5c38b0e91) (w 0xc8c5b282a302be 0x2d966108c11181a 0xe2c5b28a370ee9 0x158c20288f3060e)))) (q (q (q (w 0xc1e01883d70af2 0x1d4251bcadd0ee5 0x275421249df93be 0x10144bb49d58646) (w 0x1bd42d9803107ae 0x15ec18386910e16 0x57c2ea40318f9e 0x25de0ab870c860f)) (q (w 0xc456ec2e719d1 0x1f3c40489748063 0x32360d5806292eb 0x326e3a787110c8a) (w 0x1e8e3e785b30f45 0x30cc031811d0c65 0x18e3e781ab0646 0x18e03182bd0d25))) (q (q (w 0x18c38b8aab0c95 0x21b2031cc9b1616 0x197c36e8aab81b6 0x326e01885aa9867) (w 0x328617482eb082d 0x2b3c24c89eb07f9 0xff63e783230356 0x169a24cc7cf1639)) (q (w 0x26dc4e649eb949a 0x32562028c94998f 0x1c3c32181f71105 0x1c5a031cb0f00c6) (w 0x1cea321c70f09aa 0x1d1a441c74f09aa 0x20bc6014cd59276 0x1e8a674c7cf0e3a))))))) (q (q (q (q (q (q (w 0x202407c8ce90f2a 0x337436e47a3961e 0x20244eb86930e2a 0x13ec0f78d27161e) (w 0x10f447a84170692 0x9f400b87a313ee 0x1e8e1c78b0f11e6 0x9f40c78c491745)) (q (w 0x329420b4cdd961e 0x2c3c66e843d11ea 0x10140318841071e 0x1f3c01887a304fa) (w 0x1a4c530863c80c7 0x2c3c40480630e1e 0x2a0458e864480c7 0x1e543214a618f9e))) (q (q (w 0x29840318ca59946 0xc42028b0f1936 0x7bc503406391e6 0x9f400b840513ae) (w 0x3152503c2a311e6 0x27a428d80f9041e 0xd0c20b83a90766 0x23cc13e8017140e)) (q (w 0x23d465740f98546 0x3e607c8a07887a 0x1f3c40489eb0d4d 0x5d46448cd493d7) (w 0x31563e782a313d6 0x315442082071a7d 0x1f3c13e840513ee 0xf440108010995f)))) (q (q (q (w 0x63c12a81eb16e2 0x89c4208207169a 0xecc4f4851b18aa 0x32bc1a184170752) (w 0x9f400b8031080a 0xc407c8a070f9e 0x2e3207cc06311e6 0x15263e784310a92)) (q (w 0x162c1b683a508fd 0x1f3c15184330862 0x10f447a84170666 0x1cec2a487550562) (w 0xa8c07c87250d36 0x5c0188501080a 0x3e63e788f304fa 0x1a4c1d2cbf30e2d))) (q (q (w 0x3e4388870f08ff 0x33ac48e40f9880a 0x27a45b4458b8f9e 0x20242c58343082e) (w 0x162e3e7827d002e 0x98c03a82270021 0x63c0f58b71140f 0x162e103858b01d6)) (q (w 0x2c0c2c583fd1085 0x202401884050d42 0x18c479827d002e 0xff615180f91aa6) (w 0x162e2028bf308bd 0x81c421c0010b55 0x105c1a1834909f6 0xff4581843d11ea))))) (q (q (q (q (w 0x354c03180310b16 0x354c202847f01f2 0x18e07c850901f2 0xc40318ca51105) (w 0x11041a487c880c7 0x191c28d40f9928e 0x5c20288ac87fb 0x23cc4f5447f84fa)) (q (w 0x303c53285e68b17 0x5c404858b0c8f 0xff22c5c8f304fa 0xd0c20b83a90766) (w 0x5c0188c4909f6 0x11fc08e82a304fa 0xa8c03188f30b16 0x1f3c4048aba87fb))) (q (q (w 0x9f400b88090c8e 0xc403180f911e6 0x313a1fec3fd02be 0x299436e447f8f9e) (w 0x11fc299853b0e3a 0x1c54479827d002e 0xff4018806301f2 0x11de13e847687fb)) (q (w 0x9944a5458b8f9e 0xd0c4e84647971a 0x152432387548f93 0x1a6c38885090546) (w 0x9f400b840507fa 0x136438a43fd91e6 0x13643a646478e1e 0x191c3ca894b8e76)))) (q (q (q (w 0x18c07c83fd1092 0x28c41e740638062 0x274621b893887fb 0x27ae4fb89e919b1) (w 0x218a518c3431595 0x105a431c0070176 0x14ec3724abb9462 0x24163e789049597)) (q (w 0x1bca62ac4051789 0x14cc29d878114ca 0x1db426c858b195f 0xc44798c5501f2) (w 0x245a031c0630e92 0x14cc38a458b8f9e 0x2bc43a049178e3a 0x2f8c23b4c559976))) (q (q (w 0x32ee3e78c5508ef 0x335613e80170715 0xdbc519c5451465 0x1a8435186a70966) (w 0x2f8c66a8b650f2a 0x10140188cbb18aa 0x12cc5198b6499ab 0x1c6438e871706de)) (q (w 0x101465d8cd50e1e 0x10146108c5517c6 0x12cc4ea4a3380c6 0x1f3c3c38c4e93ab) (w 0x14cc6aa85549977 0x2f8c13e80171976 0x1c743ca86a68aab 0xc407c85551977)))))) (q (q (q (q (q (w 0x11da2aaca3300c6 0xc451980f90f0e 0x313a23bc7cf00c6 0x313e3e7873b099e) (w 0x14cc3a688ad128d 0x5c20282a3189e 0x1d543a88be304fa 0x251e01880f8915b)) (q (w 0x251c3a6853308ed 0x11de51985550eaa 0x3e40318c5512e9 0x5c4048d310062) (w 0x15563e7806304fa 0x1c3c38c89d50e2d 0x170c4ef49478546 0x1c5c18386a092eb))) (q (q (w 0x251c1c589750ede 0x5c018840501f2 0x15542cd806304fa 0x1cfc29d86e28717) (w 0x1d9429d86ea928f 0x1c3c3ca86988ecb 0x9f400b88f092eb 0xe2c23b88e3080a)) (q (w 0xe924eac0631942 0xf42519c693080a 0x2cc40dd830519c6 0x12b425388410a1a) (w 0xcf464a802517da 0xc41d984170692 0x1f3c650827d002e 0x14ec36e8a3311c6)))) (q (q (q (w 0x275415186930e2a 0x15541c58ca112ea 0xe2e23b80630062 0xe2c2d785b30e31) (w 0x5642ea438b80c6 0x15565a286a28a1b 0x27563b3853b0dd9 0xc420280f91841)) (q (w 0x238a519c38b00c6 0xa8c5198ca111e2 0x9f400b84050e22 0xe2c3a885af08ee) (w 0x32bc2d3438b80c6 0x2b7c07c876d0f9e 0x133c35488c3023a 0xe2c3a487570ef6))) (q (q (w 0x2024018840500c6 0x1e1a031c27d002e 0x201c466438b91b2 0x20246b387ca88ef) (w 0x230e65d87cf11e6 0x10c2466c9750e75 0x7e43a848f19606 0x28ce40385a692eb)) (q (w 0x2b7e39d836f0ea1 0x303a5a2c9470b4d 0x32943d14c218a76 0x81c587828714c2) (w 0x10144668b6508ba 0x441d878907ae 0x326c0188ca107e6 0x1c423d1c063075e))))) (q (q (q (q (w 0x28c41c588c3115a 0x9f400b87a301f2 0x3284018878907ae 0x18c1d784170692) (w 0x1e8e4ef876e8717 0xf5c20288f311e1 0x1f3c031838b07da 0x22b6565874c8717)) (q (w 0x14cc50688d90ef5 0x1e045e280f90eda 0x5c4048031080a 0x32843c4874904fa) (w 0x18c1d784170692 0x25ec33848c38716 0x1c7c47988c307da 0x18c1c583d7080a))) (q (q (w 0x14ec37940638f9e 0x9f464488408717 0x2cac21848418f9e 0x81c24148c38f9e) (w 0x31c07281028907 0x23663e78c62919b 0x23c634c836f0d45 0x150a2bbc57718d1)) (q (w 0x1efc38c497b80e2 0x18e56e80628f7f 0x24ce49982251361 0x1fce499879d0fe5) (w 0x35d24efcc9f0e91 0x75a46bc8ed11ae 0x82e1058b0b0f06 0x265a506c2b5151d)))) (q (q (q (w 0x16cc3884a618f9e 0x246c3494a8f8eae 0x2c2e03688a89597 0x2c4c38a88a90db9) (w 0x27dc1f94b139856 0x1b625b2cca1075e 0x2de421846d99346 0x1f3c5b44bc58f9e)) (q (w 0x318e1eb87ca989f 0x281a49ec7cf1279 0x2d340f58b7117ee 0x4d2503c207031e) (w 0x1f2452841358a6a 0x1b6c09a870913d6 0x24f431d8207140e 0x135437a85e30d22))) (q (q (w 0x18c37d87030646 0x28ce3e78a32940f 0x28da5fbc4990c65 0x1f7649e87dd0646) (w 0x192c32881350c71 0x33a45198bf70fba 0x1f3c5eb41358f82 0x3a451f83d08fbb)) (q (w 0x49409188610606 0x28ce3e78405021a 0x1f7451984e30491 0x10642f1812f0062) (w 0x135458e864a9467 0xf5c62f4a3f8f9e 0x101409a8a3f1466 0x1f3c50388f30bc6))))))))) (q (q (q (q (q (q (q (q (w 0x297c0db8b20826b 0x2cc41318a2f01da 0x300a517c225031e 0x1dd43c089b709aa) (w 0x28bc3e081350e92 0x1f3c0188a070bc6 0x2a9209ac38f13ee 0x48c0084a338322)) (q (w 0x1b6252fc125147f 0x81c5198a5f055e 0x10645038135154b 0x2a9458741358062) (w 0xc420c8a07026a 0x27dc5178a7c826b 0x23cc2f18031071e 0x1d3c26a80630dfa))) (q (q (w 0x30a455287cf0e76 0xc409a86fd0e22 0x51209ac41900c6 0x210c5e241458f9e) (w 0x16cc09a8031080a 0xe3e03186f50e16 0x210e4fb878913d5 0x11dc057438f871e)) (q (w 0x313a23bc7cf10aa 0xa7412449f78bc6 0x178c0a2810d0a92 0x1f3c20280af00da) (w 0xff63e783fc940f 0x35433780011366 0x281c3788829087e 0x1b46078a370646)))) (q (q (q (w 0x2bc616847713ee 0xe3c479803110aa 0x1f3c20285e3026a 0x3541eb83fc9053) (w 0x32c400083230862 0x20a43878cbd0e2e 0x215447985e3080a 0x1dd2218c7cf026a)) (q (w 0x23cc2188749198e 0x23b2218c13510aa 0x28fa414c19301de 0x26ce5e18a6b0092) (w 0x10c44fbc829055e 0xe3e1c784190062 0xfb420b834316c9 0xe3c218c9eb075e))) (q (q (w 0x1f3c15a8a7c871f 0xa742a4869a93d7 0x1d544f588291366 0x1b2c3a784d50dfa) (w 0x1d5c3888a8f1086 0xc4202838f0e76 0x4d42f1841900c6 0x1bd40af8690871f)) (q (w 0x1f3c0af8b689087 0x1e740578c2d076a 0x4d41c785e311e6 0xc442189f70f9e) (w 0x10c40318419071e 0x23d46508aba826b 0xe3e09a843d0062 0x12621dac83b08ed))))) (q (q (q (q (w 0x1f24103863b02da 0x1c2c37a85b3082e 0x23d403184050df6 0x2b1c0188135087a) (w 0x10c61c78135087a 0x1c2c2d98a09181d 0x11dc4cd86da88ef 0x1bd415d84170686)) (q (w 0x23d41be85e300c6 0xe3c0188135087a 0x10f41c78ac70862 0xad44c94135826a) (w 0x277215dc7cf0e22 0x1c142c5839313a2 0x101437d87030e16 0x10c64cb8296871f))) (q (q (w 0x11de0c8848d15ed 0x1b64246c1230891 0xe3c15784771346 0x11dc51c893888ef) (w 0x2c8c60744778b56 0x178c1da8b030baa 0x2154000883b18aa 0x11dc2028c9b13ee)) (q (w 0x106409a838f1942 0x1dba1c7c03100c6 0x7fc46743b586de 0xdbc48982d70c2a) (w 0x1c2c37a87050646 0x1ab437d87030dfe 0x1f3c21841ff88a2 0x29d41c98515055e)))) (q (q (q (w 0xb5e28081ff080a 0x10c6181819108d9 0x11de4d18a3f0db1 0x14040ff82d7158d) (w 0xe3c09a85e300c6 0x12320ffc0310832 0xc8c1da42d7824a 0xd763e7835d06b6)) (q (w 0x21821c7c5551311 0x10ca1dac1250246 0x2634235448d8f9e 0xc0e23b83030322) (w 0x12cc181829d164d 0x1b2a181c7510e9e 0x1d4425983031312 0x1d5c37e87110e9e))) (q (q (w 0xc420281ff0e76 0x7fe09a841900c6 0x1c2a181c10d0289 0x101437d87030b16) (w 0x1f343e08c0e8aab 0x122e21e848b0c2b 0x11dc09989650c29 0xe744398c550916)) (q (w 0x4d449c83930aaa 0x10f403184190bc6 0x31543f9803103fe 0x24e41c9855510e6) (w 0x4d40ff843d0062 0x122e3e780630bc6 0x1d543a6847114dd 0x1cec3ab874f0ea2)))))) (q (q (q (q (q (w 0x11c60ff81350916 0x1b6c29d82b91399 0x1c14380899b0b5e 0x10f437d87030e16) (w 0x122e0db80108573 0x4d40318ac70571 0x11c401881ff087a 0x4d456386fc826b)) (q (w 0x7fc21e847100c6 0x289c6708952826b 0x5c09a803101f2 0x18c38587090b5a) (w 0xa7458a41ff8f9e 0x20aa15cc2cb03de 0x1aa2238c349067a 0x29c2183c71f060e))) (q (q (w 0x155620b83a90766 0x7fc09a803108e2 0xea41d780248c2b 0x155651885548db3) (w 0x4d407c8ca103fe 0x20ec04f47f38062 0x27e3e787cd0f0e 0x15a431f83070e91)) (q (w 0x4d407c8405013e 0x27e30a87f30062 0x18fc354850d0ce1 0xfca183c43b0ad2) (w 0x6f467188d7050e 0x24cc1a4833d095a 0x3e465086d9082e 0x1072286c031026a)))) (q (q (q (w 0x82a3f9c3a90766 0x69c6ba88ed003e 0x330c51884ad078e 0x143442a8131015e) (w 0xd241a18ca10832 0x107420b833d0696 0x4d407c87f31362 0x7e3e782250062)) (q (w 0x27e0ff8615013e 0x1f2425681ef1829 0x1a8a098c33d0692 0x7fe3b386ed1616) (w 0x82e6078a8b0bcd 0x7fc5898b110ba9 0x1a4429d842283ff 0xd2e38086db0dea))) (q (q (w 0x29d220cc017144e 0x185620b850d8752 0x1f045a2482b88e2 0x20ee3e78cc311e6) (w 0x12b40f781a70415 0x105c1a4833d0f92 0x23cc3e0883b0a1a 0x2c444df420b9986)) (q (w 0x1c7c379867103de 0x82c20b85690f92 0x20ac00080af0a1a 0x326c20c88f30f82) (w 0x4d404f803101f2 0x238a105c7cf00c6 0x328420b8a510766 0x1f040ff883a8a1b))))) (q (q (q (q (w 0x2bc0d383070f0e 0xcf42388b510002 0x1064105850d0692 0x3e404f8063080a) (w 0x326c3e08031026a 0xee44b341ff8f9e 0xc404f8c9b14ca 0x9dc242409f83fe)) (q (w 0x32842aa41ff88e2 0x10142848c7b01f2 0x1bf439d81350062 0x2c2105c09f00c6) (w 0x7e428489890b06 0x4c43a843078e22 0x1b2c0c282bb060e 0x185426c86fd08e2))) (q (q (w 0x2a3c59f80f90e9a 0x1d5c39d81350062 0x27c37280630dfa 0x7fc00f41318416) (w 0x105c238803101f2 0x18c37e81310fe6 0x53200fc09f026a 0x1b40a240318f9e)) (q (w 0x27e3e78c0280c7 0x3e63e788210b4d 0x308c33981630c65 0x4d615c82ce8263) (w 0x53653580491785 0x2db200fcadd003d 0x58e00f80250db2 0x1df20ffc6010e8d)))) (q (q (q (w 0x1bc2105c5350a72 0xae610586ef0a62 0xaee3a384d50ee5 0xc1e3a484d50ee9) (w 0x10043e783530865 0x3b400843538f9e 0x10ce1318b310833 0x10d20a3c7cf028d)) (q (w 0x1f3c0a444358f9e 0x10063e784008293 0xd62201c7cf0805 0x1f3c1ad43598f9e) (w 0x11c63e787a486b7 0x106a242c7cf1259 0x1f3c55e441b8f9e 0x15563e78a128a1b))) (q (q (w 0x27f2158c7cf0561 0x1f3c05745838f9e 0x169e3e7896a815f 0x2e52300c7cf14b9) (w 0x1f3c63346158f9e 0x16ee3e785ba8d97 0x48236cc7cf1715 0x1f3c62841218f9e)) (q (w 0x1fce3e78bde8f4b 0x5d2415c7cf127d 0x1f3c5f641758f9e 0x21ce3e789309077) (w 0x34023d3c7cf0f4d 0x1f3c0a148d78f9e 0xade3e782b68287 0xa0a476c7cf13b1))))))) (q (q (q (q (q (q (w 0x1f3c27342838f9e 0x116e3e7845a89cf 0xffa47ac7cf1351 0x2c8412e43ff8f9e) (w 0x2f3a3e7c5a9042e 0x134c6074913803a 0x24c62d8877e925b 0x345a499c31f0801)) (q (w 0x29b428e493f85be 0xc8c20785f092a7 0x259606a81468be3 0x1a6c3508bd30d21) (w 0x16ec51e496b8d32 0x7aa4b5c96b0b77 0x26360cc8b710102 0x264e0f38c6103d1))) (q (q (w 0x265e4e2886d180d 0x1b1a4d1c05f028d 0x10ac1c0807314a2 0x1dda4d4c8d11006) (w 0x11ac23784811166 0x166c2c786d5032a 0x193c401836905fa 0x82c120869d1352)) (q (w 0x25643bb48b38e62 0xf941f688a71902 0x193c4598aad0d8e 0x1dfc3a987311352) (w 0x200c17e842b0416 0x1f8a459c2410d3a 0x1a7446888b3003a 0x16aa3f1c42b0482)))) (q (q (q (w 0xd94236833b093e 0x10ac36b801d0046 0x14120869d05fa 0x256606d84709167) (w 0x19b402d816b09be 0x82c1f283ed1672 0x7a24d8c2410d3a 0x166c2c784ef03de)) (q (w 0x11bc5778047009a 0x26843bb844714f6 0x278c1b4820b184e 0x22cc39886c70656) (w 0x10ac4d88a3b05da 0x1c6c120869d05fa 0x2ebc36347e38fc6 0x60443448b38856))) (q (q (w 0x7e412187bc90d3 0x26c6507835a8487 0x4e24dfc27b0415 0x332c67c49d180a2) (w 0x26fc3f187450d3a 0x26fe120820b07da 0x26fc4ecc40b0ea5 0x27ae1788356937f)) (q (w 0x137a4dfc9bf0efd 0x90438d89bf02be 0x27de415864e937f 0x1f8c3a2859f1849) (w 0x26fc336815701b6 0x294450b82ee93fb 0x81c5b084fd068a 0x82c39884810906))))) (q (q (q (q (w 0x167c26f89fd015e 0x17ea105c2410d3a 0x10d2241c3db07be 0x279c3bf469d8b1e) (w 0x167c2c782ce93fb 0x1232504c157140f 0x1dfc2c789e71876 0x80c1b7858f182e)) (q (w 0x1ddc50486b902ae 0x1d144df866d04d2 0xf7c3af872f0fc6 0xdbc21a89bf0cda) (w 0x1d142c7820b0eee 0x26fc33681570fc6 0x55c4fb824109be 0x36c3f187450b3e))) (q (q (w 0x26fc336824109be 0x82e0aa81468407 0x1c6a018c1110061 0x276424642038406) (w 0x1f8e08689c489bf 0x9940f78b4d015d 0x27de02d8146937f 0xb3450689bf0595)) (q (w 0x282602d8470937f 0x283e13b8ac50ab9 0x1c1c509c9d70efd 0x28be1d5839e942f) (w 0x9e416781670cd9 0x1bbc2cf858f04ca 0x762518c2050406 0x2bac0c086d517f2)))) (q (q (q (w 0x167c1028a3104c2 0x193c10186ef0b36 0x28e610b82629463 0x1cc1b24a3d831e) (w 0x167c4d88146947f 0x7445d249b18b36 0x1b441b874483a3 0x2944676483780b6)) (q (w 0x29b610c8be094bb 0x3b44354a6f8022 0x29c60fc871a90d7 0x38253ec40b0efd) (w 0x7640a280150152 0x12242af40e1828e 0x1d1417b82ef0756 0x114419980e100da))) (q (q (w 0x182c2e7853d05c2 0xf8c1e783d30c0e 0x3cc13c80eb0002 0x167c397875f0e62) (w 0x57c0e783d70b36 0x1a9410186ef0e36 0x269a070c53f09c2 0x2bea29ec42b01de)) (q (w 0x14f402d81cf030e 0x1bbc352806d0e8a 0x12f43bf45cf8406 0x166c2c7837509da) (w 0x170408b8752897b 0x3544e284bd102a 0x1ae4397875f0b9e 0x1a438d815f0b3e)))))) (q (q (q (q (q (w 0xb3a25ec6a500ca 0x19b425e814701ea 0x57c1eb859f01c2 0x386352858f0e36) (w 0x1d1407580011a25 0x23d41f0836f0cda 0x167c0708ce70efa 0x73c1eb85950b36)) (q (w 0x80c377858f0e36 0x167c281877c81c3 0x1a942c7871b02be 0xeac65382e0897b) (w 0x15741e784870c16 0x3ac00087ed07c6 0x14fc1eb80f304f2 0x15742438a6285c3))) (q (q (w 0xccc50c83e38ac2 0x1c6c0af859f0e62 0xd6a199c3cf0b1e 0x9bc4fe450380da) (w 0x1ae43af82cf059a 0xccc2fd859f0b1e 0xf5c352871b02be 0x1ddc25e82e10cda)) (q (w 0x80c37781cf01c2 0xb86398875f0e5e 0xcce10182770ddd 0xe1c1b183271705) (w 0x1cc402d806d0e8a 0x167c0a385cf8d4a 0x1574352871b02be 0x193a243c561090e)))) (q (q (q (w 0x183419984870fe6 0xb8406a80ef01da 0x12f41eb86a50e36 0x80c37780e10eee) (w 0x4340d38bda81c3 0x18b40a281d70e0e 0x1c6c0af859b0b3e 0x1d4c03682030dde)) (q (w 0x3842d4842b0e8a 0x35423840e18d4a 0x121e63f825c85c3 0x181e352859f12c9) (w 0x5cc08781370d0d 0x1c1c2ae83ed0f56 0x8b410b8231045e 0x2c3c3a2860704ba))) (q (q (w 0x1ec01d86a50c9e 0x167c0088a1112e2 0x7a402d818d0e62 0x1bbc53682030dde) (w 0x3494608410f8406 0x29443e4813f0d0e 0x8c4117855d07ae 0x57c2c78731045a)) (q (w 0x34543a9460b8e36 0x1c6c0af87070b3e 0x1a94305825d01aa 0x440db803f0092) (w 0x1bbc0c6873114da 0xf3a087c10f0406 0x1832305c8630856 0x9845a0886381da))))) (q (q (q (q (w 0x1bbc08781eb16e2 0x167c4fb410f8406 0x17ec25a832092cb 0x51c4e2806b1522) (w 0xf7c2ca859b0b3e 0x17b42b0432187b6 0xf5c19087450856 0x1ddc35c872f0ebe)) (q (w 0x1582190c04d034e 0xd9c2f689a78786 0x25940f4804d0856 0x2c0c07780ed0c1a) (w 0x43c06a86a501d6 0x1cc410186ef169a 0x28661b7879e93fb 0x1dc419089fd0e8a))) (q (q (w 0x7a40db81bb0e0e 0x3bc076860d12ca 0x3ac336871b1606 0x80c3778b4d0d4a) (w 0x43c3bb80d50e62 0x80c24386ee8643 0x1cc45a68321021e 0x2342087c2030dde)) (q (w 0x1bbc4238321809a 0x1572243c07b0406 0x1341b382310786 0x10ac03d825b03da) (w 0xc9c3698a5c92cb 0x276c4d349fd8e62 0x1ec4fe836306ce 0x121c4b281dd0856)))) (q (q (q (w 0x121e08782030dde 0x121c431c0ef10c5 0x1582243c2030dde 0xdbc50c83d715b6) (w 0x43c0f7859b0b1e 0x121c3a2871b0d4a 0x193c030860692cb 0x1d144b28777040e)) (q (w 0x1a940af810f090e 0x284c38d44878e36 0x57c0f782170e0e 0x43c12e871b0d4a) (w 0x43e10186ef090e 0x43a243c0d70b91 0x43e10186ef04ee 0x3ac3528b0308e1))) (q (q (w 0x1c6c575860781aa 0x43c673884700b6 0x1bba4b2c2030dde 0x181e38d82030c0e) (w 0x2594303822b04c5 0x339c0c7884700b6 0x181e10186ef021e 0x339c4b2c18f148d)) (q (w 0x27f610186ef021e 0x193a509c15f0d49 0x2f1c3a28061040e 0x2c0c22388d108e2) (w 0x6ec5b8804d0d4a 0x35443180eb008a 0x339c0c7860713fa 0x1c6c10186ef021e)))))))) (q (q (q (q (q (q (q (w 0x9dc5628bb2821f 0x10d41ef80e08c0f 0x1ddc1778a710742 0x284c38d43a18702) (w 0xe1c1c283a093fb 0x27f42c7873106d2 0x80c37780eb0cda 0x43c36a806d0e8a)) (q (w 0xf6c07043a18d4a 0x38608786d507be 0x6a425b84530929 0x6a62ca859b0b1e) (w 0x1ae43978a950ea5 0x114c66687bc88a7 0x1a438d86b90ebe 0x3ac336810f0daa))) (q (q (w 0x27f435282030dde 0x167c53881a9138a 0x1e4c3b889fd01aa 0x1bbc431842b0742) (w 0x1b5403687450406 0x15720d4c6a5021e 0x1b4c1e185cf0666 0x339c0d4877706ca)) (q (w 0x80c37788630ed2 0x1b43a2842b00b6 0xe84352810f0daa 0x1d1421583a1106e) (w 0x1a9408786d500da 0x27f406a859f028e 0x268c32741a98d4a 0x3544fe86a50352)))) (q (q (q (w 0x6a608786d50b3e 0x166c2cf81cb0fc1 0x43c36a82030dde 0xe42e441cb8352) (w 0x7640eb80a9002a 0x560368c25028a 0x163c60889d90efd 0x2a62c78c108073)) (q (w 0x10ac1e982fd1a0d 0x6a408782030dde 0x9720ebc03907ae 0x339c0d48277196e) (w 0xe41eb82030dde 0xf5c1f884bc8667 0x1c1c64487528743 0x1d14352827517aa))) (q (q (w 0xf8433681a903ae 0x43c36a89150efa 0xccc01c83a103de 0x26c201cc2030dde) (w 0xf5c070866d0002 0x1a9408786d500da 0xe8626f877e8667 0xe62c7803906d2)) (q (w 0xf5c229c42b1a25 0x193c3bb81a90836 0x23d421a44958072 0x16542cd859f0b1e) (w 0x12540d48a30896f 0x193c1bd84b70efa 0x43c36a80390eee 0x101c60844958e36))))) (q (q (q (q (w 0x1dfa25ec5cb0bf6 0x43c987710966 0x1d7c25e826f0cda 0x1c6c2c786b90e5e) (w 0x12f608780390eee 0x13ac249c1a50925 0x88c3068753097a 0x72c130825d0326)) (q (w 0x166c2c786b904ca 0x43c36a8a710352 0xdd41bc8369092a 0x114434e836f0e8a) (w 0x80c37780390eee 0x43c36a871b0f7a 0x1dfa0e5c0390eee 0x1c6c0e587070546))) (q (q (w 0x1ddc38d858f141a 0x72e08786d50072 0x1e6c3368271140d 0xbf42298447146a) (w 0xdbc3a28c470856 0x72c29f843506d2 0x6a438d858f0e62 0x1b5401c877714e2)) (q (w 0xdbc19941cb821e 0x1b5401c877714e2 0x1d12199c1cb021e 0x72c1eb833308a6) (w 0xc4c24441cb8352 0xfb413c83d30ac2 0x38421a43338002 0xdbc36a8a710b1e)))) (q (q (q (w 0x19b43bb81d70e8a 0xe40e58ce70666 0x80c377810f0352 0x303a01cc71b1426) (w 0xe460740e189a2 0x6a626e8c0e821f 0x5220e5c11d0291 0x133c607414980da)) (q (w 0x80e6568c0e83af 0x6d2199c11d0ea5 0x2c5d841b580e6 0x4e407e80a486eb) (w 0x1b4214437980aa 0x12561f08c108853 0x1a4a25ec43f0d49 0x9dc47c44df80c2))) (q (q (w 0x1c3442a818d0022 0x173e40486f50f82 0x88c2e7842d0e39 0x1c3442a818d0022) (w 0x10b640486f50f82 0xe4c38b85231405 0x27c4062857d0e36 0x8d4119888f0e3a)) (q (w 0x167c2cc8277046e 0x202437a87c10446 0x23e40c787150e3e 0x1c3442a818d0022) (w 0x173e40486f50f82 0x1c4433c8161165d 0x173c47c81231632 0x1bd43868011085a)))))) (q (q (q (q (q (w 0x1f0442a818d1012 0x6dc00880ed085b 0x63440486f50e1a 0x1c7a2e7c8550f82) (w 0x1c7438d86791246 0x157420e829d055e 0x248414a83c1078e 0x85c2e787cf1642)) (q (w 0x16a43e088090dea 0x1ff4643885a883b 0x21543e781ed003a 0x1bd43e0841d17d2) (w 0x85c21945cf9012 0x1c3420e85cf036e 0x1f0442a88090dea 0x173e03d8010883b))) (q (q (w 0x55432f45fb9966 0x1a7655c836682ab 0x1c7a1b9c37306b5 0x19e235cc6791596) (w 0x2f7435c472f9236 0x202437a81b70f82 0x1bd235cc71110aa 0x22aa3afc80917ba)) (q (w 0x85c14d804317b2 0x1f0435c87170afa 0x215440486f5036e 0x1c4420781208d73) (w 0x1d7c08686790e3e 0x534112829b053a 0x164c0db86b90af6 0x1f0442a88090dea)))) (q (q (q (w 0x63447c87fc8243 0x1f0442a88090dea 0x3bc3fe414d8242 0x202437a88f90d73) (w 0x48609087e18f82 0x1f04090814d04c1 0x5360f1869c8243 0x2d0c38e823b16a5)) (q (w 0xa7438f871b0e32 0x216e20e85aa906f 0x20dc62d804b0525 0x1c7c40486f50e32) (w 0x218e15b871c906f 0xd9c4ed83c30ac2 0x142c9804b125e 0x6dc03d87c1108e))) (q (q (w 0x1f8442a88090dea 0x23d620e81210e1e 0x24cc1b18059009d 0x103c41b897111ea) (w 0x216c2bd87110222 0x1c7c33c894f0e2e 0x7b442382590ebe 0x6dc433807b03de)) (q (w 0x202437a85990fc2 0x10743e088550d26 0x1f045ea81210e1e 0x10ba02cc8090dea) (w 0x486130825d031a 0x10be3888bc10cf1 0x85c3e0842d04c5 0x10b640486f50f82))))) (q (q (q (q (w 0x202437a8a3d0be9 0x2c002841d0f82 0x23bc216885500f6 0x10b40db87c10086) (w 0x166642a88090dea 0x10742c9827710c5 0x16643e08847000a 0x1bd421681b700b2)) (q (w 0x2c8220ec8551012 0x202437a857d0372 0x1c3a216c05910aa 0x1d7c03d86791236) (w 0x1f0438f88550d26 0x166611982928b27 0x1c442c987fd0172 0x202437a891303da))) (q (q (w 0x107412a825710aa 0x10b438b80590f82 0x164e0db8432885b 0x202437a870d085a) (w 0x107412a825710aa 0x293a02cc0590f82 0x10dc57e441d8afa 0x1d7e0c7846c885b)) (q (w 0x18523e0c0270d39 0x2d8c2ae47e186d2 0x21561918402906f 0x2ba42dc36906ad) (w 0x120450a486383da 0x18f4159865091eb 0x290c45249238c72 0x24ce44486dc914b)))) (q (q (q (w 0x1ff24d8c06106b1 0x84414449d98172 0x281e1348bfe9407 0x284e006800f0c4d) (w 0x303a50ccc2900b1 0x23cc6074a318ac6 0x293e02d8ab4947b 0x249649289970df9)) (q (w 0x303a3cec79d015d 0x1a2c1674997856a 0x29c6345870e94c7 0x2a2e3a185af0e91) (w 0x23cc547ca19181d 0x2a966158a3c9523 0x16a411d822d0a35 0x29ae2bd8a6a9577))) (q (q (w 0x28e03a802b0145 0x24f255ec05b0289 0x4e249ec32309aa 0x23cc6084ac5818e) (w 0x246611989189597 0x11ea56dc1911965 0x6e44c941a38346 0x2b76135890a88f7)) (q (w 0x303a54dca9b06c9 0x274c14a4afb89ae 0x124420049d3852e 0xa8c5d244918b1a) (w 0x2c4e266809e9617 0x27222a0c4410a81 0x1dba510c5631442 0x8cc12e4b198c02))))))) (q (q (q (q (w 0x9dc46b4b1d842e 0x13e450c821704ba 0x1cb421c8a6b0afa 0x10e658e818f031a) (w 0x235e09181250c1d 0x1ddc2be88f31631 0x1d9c0248bc3052a 0x1de45e48b9a8ecf)) (q (w 0x8dc13b871913e2 0x103c09086850ef6 0x1d9c30787510c7e 0x1dec0c7872d042e) (w 0x10e446b8685163a 0x48651c8a19031a 0x83221ccb01108d 0x18fe5b881ed00e2))) (q (q (w 0x1cb42194767836e 0x1d9c090825504ae 0x51a3b3c12104ae 0x13e454848d782ae) (w 0x20aa535c8471473 0x19343518a1902b6 0x29ac03d80710e86 0x1d9c06a8a410c1e)) (q (w 0x244e38c81211226 0x183a3b3c76717c9 0x290609080ed01de 0x1d0c3268c231055) (w 0x1ec0388293055e 0x29040db80d50086 0x1d9c09082590d46 0x2902535ca190e32)))) (q (w 0x1a12432ca6b10ca 0x21940f78bdd1532 0x1a8c52081b7053a 0x1a1650c871911e6) (w 0x34342b1857d1225 0x6dc3428bc3052a 0x63c09082591482 0x1218ece))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14966702233),(1,552179897360348958132444479634),(10,67959012545174701456679958732821757983),(11,1523835),(15,16309264590),(18,69521425955102886645530818),(24,409857804741091353),(28,16241320050),(44,524351),(49,2914864812663677116442),(55,1582191371073917348503010435743750),(65,113261375783055),(66,62129655570505),(70,71334740848004539675189385),(79,549505682912428094),(81,62870636662092568835793031),(84,65427116589088),(87,11677450286),(88,4722659249833994739744),(90,8117414157133615882380),(101,64383048328715367900954771),(112,4722915986902954262575),(124,74962034468860235822776382),(135,8928800659505587011646),(137,8634004070284359598144),(138,117570471193471488694116358),(140,117570471175457090184601610),(143,102814740168737),(144,1080966727188471920),(148,12483526811),(149,136354877857822),(152,85771571175457),(154,41542310118784200922116060791016194080),(161,56220363553622502542663702),(162,279240771163602958),(163,279240771163570190),(164,2914864812663609966614),(166,579423041406390436032704471178),(170,684582329947250705),(176,10470228001),(177,69521425977624183317266626),(178,1277985),(186,309520676490623888115099762719),(188,34458075451054093767082002),(189,16711606425),(191,1819509227992186914),(193,255045873673460613462607675402),(195,127007485771918),(196,10847144907794660253719),(197,10847144912192706764806),(207,49482385825851),(208,13282196230454150496295),(209,277330306866276256178432737314),(212,4722915986900672561199),(216,516126),(217,262473513171289620815049670666),(218,62871780292669494613074056),(229,3357586677029708939278),(230,1094504467595583690),(232,36874451373274354178801679),(235,4722915986902954401854),(253,563012083009314833),(255,1117025762320228430),(257,1089941486487584830),(261,2287535890473804767246),(265,927784408554381371),(266,1378164161762451474),(289,294663884419202946561789394975),(291,100063545024542),(292,1126033510123397274),(296,571996609764109536384279568406),(303,40380168722265586201373020524677218454),(319,7600346821183234375711),(320,3320792277422692466728),(321,74962256289212361784475776),(322,549472143847866394),(323,16308953241),(324,549471593488007194),(336,927843782115057696),(339,1116994972639232050),(342,127006680727726),(344,616566985867709920896671506464),(345,544971292731113504),(347,74961887318280646809354361),(348,136355683680375),(349,1117021364273741935),(350,409860003831472142),(354,8634004018602950508570),(355,544971293066715167),(356,1126033512673271955),(360,1468229558448218118),(363,1022419930287661190),(368,680079280008585230),(378,13282196222757367775272),(380,1121523315976560841),(381,111612913737874),(385,698092029250625550),(386,1035941177416278150),(387,128656685891695),(392,999920627405652118),(396,1085464276884332678),(397,1094503917571219657),(398,292768064666468384),(400,1040445324852838539),(404,999917877821104281),(406,113263389532298),(407,128656552321162),(408,128656686538890),(409,1089933785946120219),(410,1080943078694838302),(412,307042076882487431396084695084),(416,12483256350),(421,8486340043500830965818),(425,316949526390147162126323810330),(427,481935193277063238),(428,495439944778072078),(429,495439944778039310),(430,72544182748550238644518926),(441,4169459600052776476686),(442,873795096478441611),(443,460568704096617163365592334367),(444,36558171682014199202284711022618157201),(446,128658297176175),(449,1040455772629557383),(452,1085484072456175761),(453,100063880601703),(455,594281945629624956378652467230),(459,1522279351851835410),(463,133055135768722),(464,1089941486218903584),(466,70725555058236370373271583),(472,9187564043773922443440),(474,7600900817820719300686),(475,73752592536779443454320793),(497,75264524574547725809893560),(503,1121515617918664857),(504,136905372786904),(506,1117025214444388528),(508,594281948618065073955322576956),(510,67103352657658782212120650),(511,74961887318280648151580800),(512,549489738181591066),(513,549489187821797402),(522,1278045),(524,873798943158386822),(525,62128312811537),(526,1058448728716075162),(527,75566829406534131488612383),(528,66525755678752),(529,549504033107746847),(530,481935743771074586),(531,3357586677029776121870),(532,4058639521273291857951),(534,1022375945392742442),(535,5755947167478972940348),(536,127008761045127),(537,7158160957199395111050),(538,70374650413088),(540,8523413676186657964167),(541,14966284366),(542,15705358563),(543,30238650343438),(545,1126034063570387091),(546,16242229475),(547,16242262243),(548,124804368777350),(553,127008090218646),(555,38690090632493787752112145),(556,8966135548799631114387),(557,62266542475474453322645566),(558,8892326058356624605360),(559,128649974259743),(568,292751570045681678),(569,1094493470600011923),(571,619043469044415206317259726982),(572,299613227610234533880162254882),(573,8671005645374336925871),(574,1094503917571096746),(575,576527830432464955),(577,15052993573043099418649),(578,50583440990240),(579,1012654900665982928595003195398),(581,7158178969948368552070),(582,70374918848544),(584,2596457951153568316700270065582106),(585,36271648864101102482980898),(586,576527278931181593),(588,576511335140163601),(590,35737819283481),(591,1130528314731618442),(592,138004951490731),(596,9224435015574619635886),(597,30409133081970023036149760904057323546),(603,36574396877382818128584736),(604,1094477525197996179),(605,1040432681274720431),(606,1089933785677635598),(607,132506655146185),(608,1058442681200550027),(612,1126031864010391722),(623,43435004403727),(625,927845439637143580),(627,2596450522304480486197048061132832),(628,535990485312413728),(633,113259362074705),(635,1085496168627699853),(636,131957100691567),(641,4058644027621698297887),(642,552183524100896284628149649486),(644,737313),(646,563016481593212990),(658,122060086124691),(670,118761148833927),(672,73450914551757489147560074),(673,80273610948641),(675,136905506881689),(676,2596457951153937184012904358477855),(679,545000433883217976),(680,4722911475606074622008),(682,4722911481653858361406),(691,126456051982451),(694,15704481907),(695,70729798237272470224715911),(699,414381199000559647),(704,12483518599),(705,616566985867561287265359986720),(706,126450683060315),(708,114363102478478),(709,4612167954171159003215),(713,58639802157849682434678950),(716,842274847090622618),(718,914281307998478367),(720,596758433233301061579059953696),(722,68725382578206),(723,563014831989858363),(730,1818747),(733,6862891391048831197198),(736,14351864145614343323654),(737,563012083009683516),(738,1747451633954258978),(739,14942159955973048975366),(740,15089733908562725388294),(741,1842027226129039394),(742,122059884716167),(743,7637825841060530741382),(744,932341891634348167),(745,1769969632091111458),(746,62128581632032),(747,66497856824778177679360139),(748,14499591248083033849922),(749,294653608033182348305372545055),(750,4722929497701635285054),(751,1328616868608802850),(752,3350823),(753,1917051),(754,133606165790750),(755,129204831051806),(758,8855486620552499159242),(759,80273610948638),(760,4612167953620597694493),(761,3187015),(762,73148498588871348504903814),(763,4722929499351238410332),(764,14942313105852063088706),(765,62569069289981063516536975),(766,1035908187906162790),(767,837755300987019325),(768,576523981403512894),(769,1117024664487215270),(771,1121528813870047398),(772,297135835857880420980431011864),(773,69521204567146904996200595),(774,1089951383434608754),(775,1080944184179867760),(776,702641815480746012),(777,1117025762320244814),(778,66526359715872),(781,4612230989720387510303),(782,1121529913650503881),(783,277331515939597768003812868140),(784,1116972981198831736),(785,1053922586415644778),(786,121510599155912),(787,657604719695413264),(788,562985691509096496),(789,544971292731129894),(790,409863304178294798),(791,10201727009),(794,8928737574470683975694),(795,1044962121035997319),(799,1080960129246216331),(800,3948013091778883608607),(801,128656685785152),(803,126457662529600),(810,1117005967486820430),(812,100067236438159),(829,414381198463688735),(837,9150512902143969075257),(838,102262836715584),(842,127001244287006),(846,8634076139426088599690),(860,824241754735722560),(863,4612194957623021518865),(864,133055471313042),(866,62128313196576),(867,69823657410004893865951366),(868,127007485812883),(869,576525630872313915),(870,6825871803763126665248),(871,9187577545775973195927),(872,9150666051479267909830),(873,136905439699145),(875,133054799724679),(876,576525630670594095),(891,1080977170735824926),(912,15704342621),(919,47152719132924158411276319),(921,1126034063570518201),(943,1040455772025577647),(946,1053968768856678506),(961,131951059410991),(962,109408990912586),(963,131956832059503),(964,121510599205058),(965,131956831797359),(966,4722659247634904252433),(967,1117019161626460249),(968,1116994970222862358),(969,8670969628123867521163),(970,75566829406534131824156703),(971,8670969627573977735313),(972,1094503917638443206),(973,119310703411353),(974,12215238702),(975,48383880863775),(976,1035930175721955355),(977,8855491059272215289915),(978,576529479699906619),(979,4722915986902954598462),(980,131948912058401),(981,355818457503318033),(982,128658296397854),(983,4722911482203211235383),(984,118761216139399),(985,119311240405195),(986,8191331766408306016398),(987,954878033860771985),(988,1058448728514674830),(989,828762948495417479),(990,508942495779250208),(991,1080949679992578107),(992,70730351734161475378430087),(993,999911280751091847),(994,12483256427),(995,1099011914909606073),(996,132505983885488),(997,68725584363552),(998,136354878374007),(999,1004405533523132566),(1000,797195961876471822),(1001,27505977261037230997348369),(1002,1058470715122966618),(1003,563014831990071358),(1004,562982392235819038),(1005,8892384612848361922736),(1006,9150512885655724359712),(1007,34156212980577554080808998),(1008,114907085996064),(1009,698092029250625558),(1010,115462613680263),(1011,5276264236777292029994),(1012,562985691509096479),(1013,68308736531263476317208622),(1014,136904768422041),(1015,1121529914053157048),(1016,4722659249834732945440),(1017,292759816382890001),(1018,136351656632410),(1019,80273610948698),(1020,707150362641645626),(1021,80273610948732),(1022,80273610948672),(1023,837749804301860922),(1024,1117021362931589240),(1025,127007553347786),(1026,1040432131049119914),(1027,1117005969500332110),(1028,516155),(1029,819735405792378934),(1030,1040432131183337622),(1031,136905573728409),(1032,128655343706142),(1033,563016481593065532),(1034,14315123807345938333762),(1035,136347428249630),(1036,136351656632350),(1037,131955220668446),(1038,131955220668480),(1039,127001982623774),(1040,136355146326136),(1041,1004406083547447435),(1042,1058448728581857446),(1043,14899765398),(1044,1094501715594895495),(1045,2914864804417272725521),(1046,136355683164224),(1047,136351656632384),(1048,1094504467595583658),(1049,9224466540772346970290),(1050,1121524408642306150),(1051,9187577528180095549472),(1052,16644055070),(1053,122607827943471),(1054,67103057766500568564629638),(1055,15704998011),(1056,6419876808651683659807),(1057,12482723873),(1058,131957099716638),(1059,1040432130981970062),(1060,126457662529566),(1061,128656685785118),(1062,85766269542459),(1063,1053928081825734717),(1064,113257147269167),(1065,113261375512640),(1066,4501487489178541875226),(1067,15503745190),(1068,1121524414145224734),(1069,941311152100073542),(1070,35667554695511681882382361),(1071,999881590447358086),(1072,927821796849270862),(1073,765703205648056366),(1075,932347939015483531),(1076,6161707942969434431502),(1077,999917878827737235),(1078,409860003831472150),(1079,126457662636143),(1080,1089999766509469807),(1081,4722915988552020713534),(1082,1126003273486491818),(1083,8191291231262612177035),(1084,132505715417264),(1085,72543740508641409404895374),(1086,131957100232815),(1087,72544220182542367950495883),(1088,131955691233424),(1089,128656685785178),(1090,8523395675534191108231),(1091,4611978786491785805853),(1092,517946946456313882),(1093,1126033512673460371),(1094,72846340916443688849703106),(1095,137451504345242),(1096,8228198217561643622548),(1097,33249407921889691792883726),(1098,119311173279886),(1099,1121528813870375063),(1100,136347294523422),(1101,8191291231259122057351),(1102,309521886523486868735772811319),(1103,53199193063047703353057306),(1104,6530723898583773839392),(1105,6530723898583773806624),(1106,136351656902713),(1107,1085484072456282306),(1108,33249260347934903093248014),(1109,1126029114626760843),(1110,126456051982426),(1111,9224430507023834407051),(1112,409861653031788566),(1113,8523368653385798639754),(1114,96218408665131),(1115,96216797241383),(1116,1058448728581857422),(1117,38689795687284129957158959),(1118,517946396499173414),(1119,66524279136286),(1120,136352528539703),(1121,9150269678078216847392),(1122,4353683833214512390169),(1123,4464643520833666670617),(1124,14497112087),(1125,1053900590880849968),(1126,7969714102104837218440),(1127,563012083009585200),(1128,127007486197902),(1129,702630265642000443),(1130,1053944579600900150),(1131,2398355969803246813198),(1132,576525630872182843),(1133,68725584248858),(1134,1121528813870399686),(1135,837728358858350635),(1136,16712007896),(1137,9187577558973267247304),(1138,136347495440417),(1139,1130512370671730834),(1140,122059751022787),(1141,684627416971264024),(1142,8634004035095021223962),(1143,1094477526070542490),(1144,131955220422686),(1145,129),(1146,136905372786883),(1147,131953878589552),(1148,102816686727315),(1149,1094498968359362743),(1150,133056142303399),(1151,101167351906451),(1152,4611978784842115702810),(1153,8892389111500119351435),(1154,563017031550353470),(1155,4353683833214512390166),(1156,127007620407462),(1157,4464404833902378024992),(1158,15906717917),(1159,9003002016999626956948),(1160,14899937475),(1162,1121528813870252208),(1163,136354877857856),(1164,16712007869),(1165,4612167953620597465117),(1166,1085496168627806416),(1167,36876296263881448235851818),(1168,137455396675754),(1169,9150404794860177719312),(1170,6862891391048831197206),(1171,131957033476281),(1172,16309272763),(1173,127007687565462),(1174,4722915986902551945278),(1175,999913480378343563),(1176,16241401970),(1177,6715132791975823499290),(1178,74961592125354319019557047),(1179,72846525446946367144100034),(1180,137455262777554),(1181,37783396511001936975593504),(1182,481935193209561105),(1183,137455330025667),(1184,563014832191553595),(1185,1121530463943221474),(1186,13624279181),(1187,1035941176207663182),(1188,563017029738184778),(1189,126457662529626),(1190,999913480378474635),(1191,15772401851),(1192,9224457533572756660429),(1193,73753441132045027646038194),(1194,136355549880529),(1195,16309379294),(1196,2398324445156013711374),(1197,292768064666533913),(1198,9150422813659686715424),(1199,62266542461941661187833888),(1200,1040453574210011271),(1201,38690238463189494776291419),(1202,127005875363990),(1203,1126036812349456567),(1204,137451504222362),(1205,579418204928159529598806392846),(1206,55616491349509745386070151),(1207,562985691509096473),(1208,1085463728873414795),(1209,576529477887787088),(1210,1080913392954646575),(1211,107204598554649),(1212,1035929081647349934),(1213,6457018031068129837089),(1214,37783433278374451018612767),(1215,999913480378728583),(1216,74962367014719950362837190),(1217,8191286724913869807751),(1218,38690238463185095320150075),(1219,133606435250386),(1220,508966136822898735),(1221,8670843516337842946223),(1222,69520835506151446830776454),(1223,549489738181656650),(1224,1049465170840576134),(1225,1035927981665935530),(1226,56219662807054924290195473),(1227,4722915986902752960559),(1228,116010826260627),(1229,1126036812349587639),(1230,116009685147786),(1231,9150666051479267770566),(1232,1121530463808970968),(1233,2287607951916737413137),(1234,8855491099955487432747),(1235,1121523863920246935),(1236,75264155599128906498711686),(1237,9150670554527931367600),(1238,4243016880121228550169),(1239,100061799997494),(1240,4058644027621966602257),(1241,619043469044415206317796597894),(1242,102262903144462),(1243,136351656673399),(1244,127008090243279),(1245,1121528814205984976),(1246,4464404833902377828377),(1247,4685716994491857718273126477299744),(1248,563012083009577008),(1249,576529477887787040),(1250,279240771163602966),(1251,563012083009781840),(1252,549489738181656602),(1253,12483674158),(1254,4722897966455654572094),(1255,136905573990553),(1256,66496823744058005491163275),(1257,9224425982534224330926),(1258,1080990366620901488),(1259,562985691509030944),(1260,698140964632444992),(1261,8597218681173656813710),(1262,4612194984015730270287),(1263,927827290380312637),(1264,1053955574717079606),(1265,8634076139976448901318),(1266,1085496168627699916),(1267,123617277192009961460531234),(1268,9187573055923462799573),(1269,896275155826376783),(1270,1040432681274515591),(1271,71032915298039396319224002),(1272,1099011912359174291),(1273,4722915988552020377655),(1274,37783433413509929845137437),(1275,644048833722179606),(1276,316950431387276290533741535257),(1277,1427417854162500322854617336213607913999630402),(1278,16241279009),(1279,927843781712404495),(1280,1040453573807358087),(1281,4501523500381562552346),(1282,1053910488633172043),(1283,4243043903368260165654),(1284,644050482989621270),(1285,4612231017210325770269),(1286,4722875425365692899360),(1287,136903694672038),(1288,7158129430352400441490),(1289,107212048482320),(1290,15571148995),(1291,8929061863882639147040),(1292,63),(1293,1053968764628787306),(1294,8855495625551522644155),(1295,1089998118316605641),(1296,75868286508046696812601370),(1297,1117006520397512823),(1298,1121528813870244045),(1299,1035941176476033082),(1300,100617059221639),(1301,133053390217246),(1302,8670969627573507727499),(1303,134706416476306),(1304,1130473883133919294),(1305,1040428282691068039),(1306,8670969628123868012742),(1307,1117021362663121002),(1308,1080992568865407094),(1309,1089993170111594694),(1310,67078129041470),(1311,8191291231262276198539),(1313,1116992773347090489),(1314,1044962122311057582),(1315,12282282134),(1316,136905573728345),(1317,74960116007446329566691358),(1318,37783396511001387219771424),(1319,8633913992245169700879),(1320,136903761952962),(1321,119302380855327),(1322,563016479981961241),(1323,1040453574210281607),(1324,136905372664009),(1325,70428452388232080121061526),(1326,1121508470824648888),(1327,873801142584434822),(1328,698125018626482258),(1329,5030547668012647352077183076401184),(1330,136905506881719),(1331,1004405533523026074),(1332,16241868923),(1334,12349530259),(1335,873799495061684358),(1336,1117005969499996217),(1337,932325396946477102),(1338,136905506832571),(1339,1121529914053157080),(1340,3357663238223441420305),(1341,127558852821199),(1342,133048558133339),(1343,579423041480217957366827696266),(1344,14966014030),(1345,69520134529876093897367686),(1346,75264524655613069059784898),(1347,113809520967815),(1348,12214575158),(1349,131955220815950),(1350,433330398336668531378723717152),(1351,70376932425838),(1352,8188248174),(1353,1116994974384054330),(1354,122407096840658888262115334),(1355,14905419607257471377442),(1357,67103057766500569101770919),(1358,119309226336310),(1359,12214255649),(1360,927841586246377526),(1361,1094503917571219669),(1362,67078129041455),(1363,1085463728873414798),(1364,9224430486133851676826),(1365,3357573164031870754841),(1366,8191286724913870004363),(1367,8486322025257252274310),(1368,2048207),(1369,896312544523829383),(1370,8633913992245169733770),(1371,1085463728604979342),(1372,70730351734181270345859210),(1373,133605629771965),(1374,644048833722179610),(1375,990894733097410707),(1376,75566091820550744108662930),(1377,409860004838105105),(1378,66496823744058005826723980),(1379,136905506963643),(1380,1126003273486385299),(1381,6174736416),(1382,544755278406032920444406988938),(1383,481918149437308975),(1384,3357586662186302021646),(1385,114363102011527),(1386,6161707950666083065870),(1387,1121528264047395016),(1388,8191327255111224582282),(1389,1040445325121503367),(1390,4464404833902378016800),(1391,131955220496465),(1392,873796744135131270),(1393,8486502188486216564870),(1394,1121530461325639864),(1395,1126002722925133963),(1396,4612194960923368357905),(1397,1040432681274695830),(1398,6161743979463571816470),(1399,8523413684433464967302),(1400,1080992567254704207),(1401,75566534713553545852207242),(1402,127008761307302),(1403,1053969871388590215),(1404,8523413689381267292294),(1405,4722915986902551609391),(1406,481939042305957930),(1407,35738087718941),(1408,127008760782983),(1409,1245217),(1410,1121528813870399654),(1411,100615447625752),(1412,1035927980054863905),(1413,4612235493320014774298),(1414,5906104352),(1415,1179681),(1416,10201079841),(1417,4501550554418812608574),(1418,75565021909394468820607146),(1419,1126033512673517746),(1421,132506856521904),(1423,563008783400951834),(1424,137451504345258),(1425,1117024661198004336),(1426,131955220938833),(1428,1116978479696125980),(1429,136349643128921),(1430,73450730043775005798588550),(1432,100617260753031),(1433,8670987641421523443850),(1434,563017029738184730),(1435,4612235521359776063547),(1437,121505699700874),(1438,9224430507025579335855),(1440,101167351849095),(1443,1040445325188653191),(1444,9261310487122358526118),(1445,96768768532615),(1447,828762948562706567),(1450,837749804301860987),(1451,6789226075725338370219),(1452,134705141211275),(1453,932325396946477086),(1454,1007646),(1455,65289410570967669760229521),(1456,1121528814205984944),(1459,680093575471693855),(1461,1035927980054863896),(1462,599232500440079157037668876488),(1463,761886),(1464,96768768655499),(1465,101167352037529),(1466,129208119345182),(1467,9224466535821323157654),(1468,1116994972370542650),(1469,129200737411102),(1470,1126034612789141679),(1471,1080977172481056822),(1472,508963937866612783),(1474,9224430497679931949226),(1475,7969822190145430036616),(1476,927841582420713487),(1478,35738154893343),(1479,4612235521359776063548),(1480,576529477887721504),(1481,4058576456583313965070),(1483,544971293200973849),(1484,37783433413509929778028603),(1485,4612235521359776063517),(1486,128106460790951),(1487,113259362353233),(1488,927827294809628700),(1489,1053944579198673062),(1490,549472143847800858),(1491,8486502186283435081811),(1492,8634112134683976319087),(1493,128658296397871),(1494,85765866643483),(1497,1121530463808970936),(1498,932341339932188702),(1499,101167352037523),(1500,136904768413846),(1501,36876296268389995665547306),(1502,819740354534367366),(1503,12483256384),(1505,1094478076094898346),(1507,9150666051479267631279),(1509,563012083009675324),(1510,1012654900665982928595003260938),(1512,15772278971),(1514,102816686727318),(1518,842273747042017419),(1521,136355549028477),(1522,102816686727334),(1523,9187564043226314096814),(1524,102816619479187),(1525,36876480744838482845556778),(1527,486447588594638895),(1528,481918149437243418),(1529,3948017612972643278879),(1530,96768767647783),(1533,128655343706227),(1534,122608029384762),(1536,8633913996085943459883),(1538,85768014356507),(1540,44130884320813096521424910),(1541,4058765613815044628494),(1542,15704342561),(1543,576527830432464958),(1544,70374918914080),(1545,4612194984015327404091),(1547,4722659249834464370713),(1548,106662896787594),(1549,136901614035083),(1550,4058639506978097119263),(1551,355810761995763743),(1552,4722915982504236662839),(1558,128656685785135),(1559,16779206851),(1560,4612231018861271253048),(1561,55011733012526789575311391),(1562,136349643407449),(1563,644064778452729887),(1564,562985691509030929),(1565,15053106169082238533698),(1566,1126003273486254227),(1567,842269899086766219),(1568,932341891634380939),(1569,8634004038395972010014),(1570,932345739992227975),(1571,9150675063626660593871),(1572,797205857883873312),(1573,797205857883873336),(1574,562985691509096480),(1575,74960116007477669003771934),(1577,7822338328239730204809),(1578,131957100494959),(1579,4612230989720387510304),(1580,1085495067035623600),(1582,316948617998546871340302073879),(1585,119305400967200),(1586,4169256928722756698144),(1589,4612194960923368480800),(1590,33248374904214966652682271),(1591,122406174417886809864421391),(1592,851243555451494426),(1593,1099011915513651410),(1594,355810211233259542),(1595,563016481593057340),(1596,4685689757393031021134186086137887),(1598,648586521364127759),(1601,1080992567254687822),(1602,1117019165250478158),(1603,12685074598),(1604,3357663238224448061471),(1605,8966158076143817539642),(1606,3947959051882494025745),(1607,16643981405),(1608,136347495628832),(1609,819723857564188704),(1611,5313225305311360188446),(1612,8228094636420488208523),(1614,68727262109756),(1617,133604488110110),(1620,102260823253050),(1621,563012081935835168),(1622,1982587),(1625,932341341542989959),(1626,131948845293658),(1627,136903694680243),(1628,75264155558576713945186406),(1630,9150269676428882083872),(1631,9187527987483609186358),(1632,1116992773615968284),(1633,126457662529583),(1634,1002758937318736161087940681743),(1636,72845971941027068830597314),(1637,1121528813870317752),(1639,16242262139),(1640,126456051982400),(1641,9664438288),(1643,102262903136283),(1645,131955220668463),(1647,74960116007477669003788350),(1648,1117019163908300858),(1649,124806851911818),(1650,16644006008),(1651,136355684073591),(1652,9150404782769710825534),(1655,6863008500583537827867),(1656,66498483964537087903039633),(1657,594273483148730020290487509024),(1659,136905372786841),(1661,8670902071379805487238),(1662,1116971880411979792),(1663,1040445325389774995),(1665,1053944575707963435),(1666,409861653031788558),(1669,1080990362393010288),(1671,1089997567486255182),(1672,837753103238774817),(1674,3357586677029776121878),(1676,5905842206),(1677,101167351931027),(1679,126457193283751),(1680,56825306493165181198278796),(1686,83572548124705),(1687,8633913958155342544954),(1689,1080993118353318063),(1690,1040432681274704047),(1691,1089999768120082543),(1692,128658296504431),(1693,644064778855604255),(1696,1053968769125048378),(1697,1053968767111782428),(1698,128658296397914),(1700,79172421263441),(1701,126452226637917),(1703,56220363837385566910365728),(1704,4787230567801684267853193982386351),(1705,13825064993),(1706,15435874337),(1708,680086977596620831),(1712,999912929817378960),(1713,1080990366889271354),(1714,1117024664419237999),(1716,133603012305043),(1717,12483256353),(1718,62871558931738411075223692),(1720,74961887160654662267519095),(1721,102264782405665),(1725,1116976278861209689),(1728,8855473063568490938479),(1733,1117019166324777079),(1734,128658296397888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577777 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9663ba840f0d05 0x1a16384826b0de9 0x1a223b3c1110d05 0x1c12432c71d02a2) (w 0x11fa489c751023a 0x16bc3d34a418a72 0xc5618a83908b5f 0x61a3d3c0390351)) (q (w 0x21c46074a6b81aa 0x2c6616081b09533 0x231258ec16f16bd 0x22c08248c584d2) (w 0x229c041408b820e 0x41e940838712 0x11763c4845c964f 0x303a597c2c3028d))) (q (q (w 0x5643334b398f16 0x7e446741598d3e 0x2cfe19d8b84919f 0x15721e5c3cb08d9) (w 0x1aa25a1c6c1145e 0x1a8c34c8693071e 0x52c04d8b0e871f 0x23441958446968b)) (q (w 0x14c46074b4d95ea 0x16a4558801e96a3 0x2d7e4e286a696a7 0x303a589c5331625) (w 0x353c37e4b63802e 0x1c3a5b2c7050e16 0x32ac3714b69927a 0xc2e18584929707)))) (q (q (q (w 0x2992249c2770fdd 0x9dc10d852912a6 0x254e47a872c8fdf 0xd9a5c2c43d0fdd) (w 0xd925c5c2d905b6 0x12225cac3670676 0x21dc6644baf88c6 0x26e41cc8877914e)) (q (w 0x2e6c3444bb185fa 0xe7407683d49737 0xb7447d4bc185fa 0x18f25e2c0110892) (w 0x28fc41e49a39346 0x2f260fc89a4907b 0x18f2504ca0903d9 0x4c433c8693029e))) (q (q (w 0x53e1a88af08263 0x2cf2554c57d1551 0x9d468d4af18afa 0x28362de8a0c967b) (w 0xdd2281c4dd0a05 0x13742144375801a 0xdce26783728853 0xada56cc91115b1)) (q (w 0x15ec23b42b78b6e 0x16de2bd89b288ef 0x2562124c57b0491 0xad43ef415782ae) (w 0x964888024856b 0x1b1a0a1c2c30285 0x24444f746c78856 0xa162b882848fbf))))) (q (q (q (q (w 0x2712454c4db1151 0x53c1ae42c18582 0x5de0bb81b2829f 0xf8a061c0c30c15) (w 0x112c0d141b385ba 0xd76002883c8347 0x58a1f1ca8b07f1 0x6c462141639222)) (q (w 0x112e2de89be87f3 0x139a1bcc16f06f1 0x97c49544e78b7e 0xd4e2c8835284bf) (w 0x2ec200ac4dd0029 0x16fc2a445bd8856 0x12ae40484aa8a93 0xada2dcc5b9181d))) (q (q (w 0x134415a42b78a7e 0x16fe21587de856b 0x30a15fc2bf1151 0x16b42fb40bb8176) (w 0x97e17e825e8187 0x522fbc05919d1 0x342de40158586 0x8140108cb88587)) (q (w 0x644519865303d6 0xec2010c45103de 0x15cc39545bd8902 0x22fc34745738e4e) (w 0x1f7e3db8ad28c17 0x40a41ec05b0d39 0xf32454c0550f36 0x1b421f450b8a16)))) (q (q (q (w 0x1dcc48d8754887f 0x1d5245fc7810d12 0x1a2634486510fa6 0x2eba3e9cad5015d) (w 0x31f435443138626 0x16f647a85bc92b3 0x2864215841512d5 0x1254353496b82ca)) (q (w 0x295435344959072 0x16941eb8a649073 0x1a6c0b086a91072 0x6c44fc45a58cae) (w 0x1694349868f0b62 0x195c33981610d52 0xd4c26a87668363 0x30422d2c5971106))) (q (q (w 0x4441a9476782c2 0x24dc26449b38b2e 0x1e6400881bb1062 0xf141cc84310993) (w 0x24fc6398441073a 0x4741a949bf8b52 0x165c10f8d55144e 0x289a4f7c4d91946)) (q (w 0x27e6086811d083a 0x27e4545cd5506a5 0x1d343b6840b13de 0x10ac6518597137e) (w 0x168c26e80af09b2 0x13642cb8a8a93df 0x2b5411889f895ab 0x328c3a6876d0816)))))) (q (q (q (q (q (w 0x137405784d90856 0x13224fcc9ef0b46 0x261c617839d078a 0x110421885a90a56) (w 0x2bc4f789f90993 0x9224c3c5a309ba 0x43408e8703055e 0x220c2cb83530b4a)) (q (w 0x261c390845f09aa 0x117e2158ca309aa 0x223a2d2c6550f95 0x79c5b881c514c2) (w 0x146c28c839308c2 0x261e2d482370456 0x43408884e30491 0x64444580108493))) (q (q (w 0x7a40f581b708c2 0x87c124814500b6 0x354c39d8ca30b52 0x168c61680af0e46) (w 0x926215837d08be 0x1a2c1248c4d0df5 0x2c6c24089871a6a 0x1c3c183840b0b2e)) (q (w 0x2bc62a837d1aa6 0x10ac39d85a3185a 0x1204531424988be 0x774219843115ee) (w 0x277c14a882308ee 0x1bec10f82cd053a 0x1c3c12481ef13ae 0x354c2c885a9060e)))) (q (q (q (w 0x30b4057872306fa 0x10ac22f8c550b46 0x12c44c2870e8493 0x102c246836909f6) (w 0x208e4eb870e8d17 0x354c3a4868b03de 0x1cec2cb85910df6 0x2842345c42b08be)) (q (w 0xa741ce870f1142 0x248420e82950a36 0x168c2c88d53043e 0x16a4215845f0e46) (w 0x1646124868b0372 0x16443c384c9137d 0x1b8a2c8c2490856 0x153c1e3826d16ee))) (q (q (w 0x8c43a386551272 0x166c2d485210a52 0x330c22080010cc6 0x9242d18591015e) (w 0x12a2136c42b08be 0xe6410f8799126e 0x9b46398519078a 0x336c22f87230b52)) (q (w 0x16440578cc30882 0x926124842b0b46 0x5860a5813b02c1 0x195c34d88390d51) (w 0x199406d86e484db 0x12a62058bf288bf 0x16464db847f0e15 0x16442ffc5ff0a91))))) (q (q (q (q (w 0x4a401e81408d17 0x1b44b5403d825a 0x109a094c1b1015e 0x1aa43ab870b00da) (w 0x9c438444278e92 0x152432f47998cba 0x153a41cc6710cde 0x222e5cb83e1105e)) (q (w 0x222c3c08b8f0e39 0x1aa241cc8a51072 0x1bea3ecc6910fb2 0x222e34c873b023a) (w 0x198a42ac11d10a9 0x4a441d8747172e 0x28642158001015e 0x25ae5bc86c4926f))) (q (q (w 0x1d44382862d0e31 0xe74114851e930b 0x1d246a98cf28453 0x7624c3c06d13fe) (w 0x10c09641d99432 0x116e642845a93df 0x1d3c381862d0e2d 0x36c16049f98d42)) (q (w 0x51a530ccd70583 0x2c0404a6388be 0x15243444ad5800e 0x1f3454846898556) (w 0x2816502875695ef 0x303c1c5c38b0ed9 0x52c09e816496ef 0x2396472871c975f)))) (q (q (q (w 0x1de2342c6850db5 0x2ec6376871904d6 0xd625e7c45f1389 0x16a45604bd386de) (w 0x201c4ee8a369583 0x277659187f5136e 0x26c46694bd7981e 0x2f66191848d16de)) (q (w 0x2f5a3b3ca490ecd 0x18ea524c5e311e6 0x1c0a5ebc64b17e6 0x2f5c3d5893d023a) (w 0xc8c5cf89b097af 0x2f5c390840b19a6 0x2e7e22f8c749363 0x2f5e36d853b0e01))) (q (q (w 0x1c3a2ddca190b75 0x1dd24afc74912be 0x1d525ecc75717b2 0x1d445b082c7858e) (w 0x1c443228ae90546 0x1c3a5edc6e50dfa 0x2f6a3cac6fb0f2a 0x1d225edc8f31722)) (q (w 0x2f664798bdb17b2 0xdbc3828bf30edd 0x1e543a44bdb8f2a 0x1c0c49e863a8f2b) (w 0x26143514bdf857a 0x195c134896e97c3 0x1aa4348896f8d26 0x28145e94bed8d1e))))))) (q (q (q (q (q (q (w 0x18b43874bd38e92 0x298c20585d50df6 0x305a5e9ca1917a6 0x1bec38786630546) (w 0x1baa5fbc8f30dc6 0x197a5fcc6e51796 0x1dd2555c7111556 0x2ffe3a4875715fa)) (q (w 0x303c5eb862d19a1 0x28645fb806d173e 0x2ddc00b8b0311e6 0x2e7e00b88f31432) (w 0x19ba21fc43f1395 0x10fe41f843f13e6 0x2e5c35182b10d4d 0x195c2f282a31796))) (q (q (w 0x1aa45b786910d26 0x272e5818a190d36 0x26140fc89c112bd 0x1f2a4c3c98713f2) (w 0x270629f86fd16f2 0x1a4c35182050c65 0x23324fcc7d9040b 0x29e437a4b798f36)) (q (w 0x1a4c388870f0c7a 0x300e3168b2a94f3 0x169639d85a50e91 0x301e37981570ce1) (w 0x28641c78987084d 0x1a3c1bb86e4871f 0x36c32f43778dc6 0x1792213c1470dba)))) (q (q (q (w 0x247e34c869b123e 0x1a4a4c3c36f06b5 0x1d22213ca19084e 0x35ec61a4c158816) (w 0x2f2c3544c239822 0x179634d85e50d46 0x11dc0a0802b1151 0x3440008b53055e)) (q (w 0xf1c28d447782de 0x16a425d880d046e 0x1f8c09f48a98436 0x5c5be85e28fc7) (w 0x27c64f88ac096fb 0x2f6c1b789bf13a9 0x286420a85dd0b52 0x1776215824911e6))) (q (q (w 0x1232046c08d0f35 0x410388f30bba 0x7bc0b2895f082a 0x2bfc37e45dd8856) (w 0x1f642ee87110cfe 0x22422eec1ef02ca 0x1dea3ecc2330472 0x17743a484150baa)) (q (w 0x410381650856 0x1f3422089dc8bbb 0x2bfe60789dd886e 0x2df44488bdb9272) (w 0x17742948237047a 0x23cc124842b0b52 0x177600082071432 0x40426283310119))))) (q (q (q (q (w 0x30bc60c81b9020a 0x8dc11e8b591242 0x81c5a9842b0b52 0x1f64560408d8002) (w 0x87c046851b073a 0x41a046c5a90bba 0xe7456082330472 0x87c28d83b9078e)) (q (w 0xf1c08345dd8b52 0x27745b147d98772 0x10ac2d4851713bb 0x309650c88f30492) (w 0x1f6411789dd0a31 0x10ac2d4880f184a 0x177450c88f30492 0x9ec4ee87c6984b))) (q (q (w 0x92421585dd184a 0x2f6a2eeca1911e6 0x8dc11e8b7d0fb2 0x23404a85dd0a52) (w 0x92421585a9040e 0x2360008a1911e6 0x25608083c10215 0x146c1dc83c70211)) (q (w 0x16a404a823d045e 0x20bc3448cc0812b 0x5c51e89b71032 0x2864124842b12be) (w 0x2b02085c41502ca 0x8e61ce88910472 0x203c085821f0a36 0x2340b881ef0b52)))) (q (q (q (w 0x4141f5802e8bbb 0x2d645608c19000e 0xbe11d823d0462 0x20bc66082ab0639) (w 0x14a45be8a3d136e 0x286412485a90bba 0x17760f7800102ca 0x146c085839d1581)) (q (w 0x8dc119822b04f6 0x16a40f7808d0bba 0x8dc11989f0811b 0x87c11c410b843e) (w 0x30bc01742398216 0x42c04a82390a36 0x2922017c5a9043e 0x2d2c4c683190882))) (q (q (w 0x10dc56583d7020a 0x8c411e88910a3e 0x92421585a90a52 0x23400081651432) (w 0x42e0b88095082a 0x263418c89bf1491 0x8e650c82490856 0x6600d801903d5)) (q (w 0x2c9437b84c517b1 0x644c68319137e 0x92421580950216 0xbc046800102ca) (w 0x6411c401b82e2 0x10dc1dc83c70206 0x8d413d8b170a36 0x16a400d82370456)))))) (q (q (q (q (q (w 0x660b8808d0002 0x2dc42308b1b15fd 0x178c21e8a330022 0x2d8a00dca1911e6) (w 0x26fc3e689930372 0x450c88f30492 0xe74221402f811a 0xbc00d410b8b52)) (q (w 0x23400082490856 0x42c2d4893f0032 0x16442ff81128037 0x440cc891f0982) (w 0x7a40f5802b034e 0xa9c00b808b0fb2 0x8bc11583b9078e 0x146428b820f043e))) (q (q (w 0x23cc124842b0036 0x64046800102ca 0x42c20a85a9127e 0xbe00b868a8037) (w 0x44c017881907f1 0x1f6401580110982 0x87c117822b054e 0x10dc28c8517041e)) (q (w 0x23cc124842b0036 0x64046800102ca 0x42c20a85a9127e 0x8e613d880e8037) (w 0xbc5cd401b8036 0x23cc0898c4f0b22 0x11940f5402f9432 0x39421e83d10116)))) (q (q (q (w 0xbc560839d0452 0x8c400c808d0856 0xf5c11d823d046e 0x2df429484151596) (w 0x6c29085a90002 0x7aa017c24902ca 0x22c01581138332 0x13242608c19020e)) (q (w 0x105456583d7005e 0x6c11b823d185e 0x16a4000808d0032 0xaac66f401982ca) (w 0x20e45658c351652 0xe4c4e4401b91e6 0x1f346608c730222 0x230c00d85211522))) (q (q (w 0x59450c88f30492 0x308c20a80190362 0x105400c816511e6 0x20bc4438cc08037) (w 0x6c2f18a91136e 0x22940b28a190492 0x1b342ae401b8032 0x23cc2d4851b0772)) (q (w 0x6c29481651432 0xbc1158766805f 0x1054294801911e6 0xaac385402f8036) (w 0x2b02045c84d0cee 0xbc14e808b043e 0x6e00d85290216 0x1c4432f80310cf1))))) (q (q (q (q (w 0x640d8801b0dba 0x2c0c0318b5c8033 0x4340dc80010f3a 0x10ec1578297052a) (w 0x6450c85a9002e 0x6e00b821f0bc6 0x110463983c508d9 0x2f4c5d98be0805f)) (q (w 0x23cc0178377087e 0x1b411582311432 0x87c0e78001173e 0x303a017c42b0492) (w 0x13ec21389850486 0x1540498377098e 0x4fc2a081730122 0x142c081bf0276))) (q (q (w 0x45cf802f032a 0x92421581cf00da 0x2d4c00c8a1911e6 0x8b4117821f0036) (w 0x20bc3168708805f 0x18e4798c0f0a6a 0x18c417862d0db5 0x2f845d98a63181e)) (q (w 0x18e50c88f317a6 0x23636e89d70db5 0x275c15988370e11 0xe9437a40918816) (w 0x23cc205808d0122 0xacc5728780811b 0xd3c04686f30e3e 0x7bc1038099098a)))) (q (q (q (w 0x50409f837505f6 0x92421589b100a2 0x8bc10f8b530032 0x24fc110822d0456) (w 0xbc05785a90462 0x9a4125408d9432 0x1b94388866508be 0x440c88ab48123)) (q (w 0x18c02d8091011a 0x83c00d82490856 0x24fc110822b043e 0xbc05789bf0b52) (w 0x2f7a049c2311432 0x6440b78ab500b6 0x87c09680110276 0x24fc110822d045e))) (q (q (w 0x27bc09f40998462 0x5bc5ef403b8076 0x41e50c83030276 0xf40f7816f1245) (w 0xa8c2a4410b86ea 0x18ec328865319a6 0x42c09d816f0c7a 0x87c04c810700c2)) (q (w 0x266110822d045e 0x1d5c37e861b0ea9 0x203c04c86e50e22 0x2d4c00c89bf0126) (w 0x87c118801b0b52 0x286401780af0456 0xa8c40782c68127 0x1c443ab86fd0122)))))))) (q (q (q (q (q (q (q (w 0x2dda048ca190dca 0x2bdc2ae83d70f96 0x23cc12480930122 0x8c4107801b1432) (w 0x2a3a048c22b043e 0x24e12488f30036 0x1f341c58c630ab9 0x41e11582310126)) (q (w 0x10ac031808d149d 0x8ac10f801b0492 0x41c4df80910302 0x8c450c802f015e) (w 0x18c407809880c7 0x2d4c00c8107137e 0x8ac118801b0b52 0xbe50c802f015e))) (q (q (w 0x2e32031c2c70dc9 0x203c332808d84d2 0x1d5c37e82a300c6 0x8c401786e50e22) (w 0x1cea017c22b043e 0x87c2d4842b0f2a 0xf601e813a8123 0xf40a5802f0121)) (q (w 0x87c117822d0442 0x2fb2017cb530032 0x8ac0178c4f101e 0x23cc1248231043e) (w 0x1792017c01b1432 0xa8c29d869f0562 0x1a3c3488c4f181e 0x1a82048cb6f0d52)))) (q (q (q (w 0x10dc57e8c0f0bce 0x6e41624099958e 0x69c04c826d0002 0xabc14b8295021a) (w 0x1a6c3498b6f0122 0x286447985a90d32 0x26660a873a8123 0x10941c98833146d)) (q (w 0x102c083c7cd1392 0x24c40387f5136e 0xa5c086842b0036 0x16a40178019055e) (w 0xe4c4e48bce8217 0x84632419594ea 0x14ec220883513a6 0x86379871f0716))) (q (q (w 0x654010840b179d 0x9945638297021a 0x14a42ac855d04f6 0x29d416b83b9181e) (w 0xabc14b810b158e 0xbc0488a1911e6 0x92400c85a90036 0x203c33240218856)) (q (w 0x18c60b82650a52 0x1d5c37e82a3189a 0x24447986e50e22 0x92400c801b005e) (w 0x322a031c0210856 0x15dc4c78bd70646 0x201c4e78bf68217 0xe4c1dc810b0e92))))) (q (q (q (q (w 0xbc04885190a36 0x92400c85a90036 0x42e04980210856 0x201c549811d020d) (w 0xbc048810b0a52 0x92400c85a90036 0x18c04980210856 0x2bc45a8bfe820f)) (q (w 0x156402d806d08c2 0x10dc22083b9136a 0x26dc29485190a36 0x264031840b0716) (w 0x2440108093020e 0x6450c82490856 0x6e017801b0b52 0x8dc02a8c530129))) (q (q (w 0x2aec28d81410a56 0x344587814b005e 0x6400d8b03185e 0xf2010c5a916a6) (w 0x224423b802f8466 0x30bc01083c7073a 0x52c5878b0301a2 0x2d4c2d480190036)) (q (w 0x76c03685a48033 0x69c0c680af04da 0x92421587cf0b6e 0xb741438b031432) (w 0x98c0c083b914ca 0x86c1e3825d0466 0x300c608401b8032 0x4445184c08043)))) (q (q (q (w 0x8403680af1662 0xb741438b0312ba 0x146421e8265073a 0xf1c12e823708b6) (w 0xee453285a90436 0x92400c88f31432 0x16143ea40218856 0x323c607843d0a66)) (q (w 0x8dc00b85190042 0x16a410d83c704ba 0x23cc50c83b914ca 0x1c7a010c2490032) (w 0x2c0c0108711197a 0x641dc8a65050e 0x7bc60e895e8043 0x20ec1c7838909fa))) (q (q (w 0x22a42208461015e 0x2864124842b0042 0xe6416e82871606 0x8dc28c82630302) (w 0x86c2d483c704ba 0x9b2031c01b0032 0x18c0b940919606 0xa1c00d803d0122)) (q (w 0x8d41dc8a65073a 0x86c1e3825d0466 0x20ea00dcb530032 0x2bc49b812913be) (w 0xa1c21588a90882 0x14641dc8a651432 0x6c56085a9046e 0x86c1e3825d0466)))))) (q (q (q (q (q (w 0x1f72031c39d0032 0x6c456080630042 0x299412e82330036 0x10ac1dc83c7073a) (w 0xa1c581821b11e6 0x2c0c3ee401b8032 0x249402887e28043 0x35467180910042)) (q (w 0x30bc6b4825d0006 0x259c28f8237047a 0x2c0c00d8abb0a36 0x23cc10d82871432) (w 0x16a42158b530032 0x1d1c26c876a8007 0x6e2bd8ab08033 0x1912010c5fb03d9))) (q (q (w 0x15409e406383ee 0xdbc641409182de 0x82049c4ef09d6 0x63c0718ae10376) (w 0xafa010caeb0976 0x5a421a409580b6 0x1c642668714820f 0x2cf43dd80108217)) (q (w 0x13343b6412984ea 0x1dfa0cac77b02d3 0x2e9414482a30422 0x1be42b887308363) (w 0xebc3c4888c837f 0x8be1b787048443 0x18fa121c5291285 0xdb461d42498376)))) (q (q (q (w 0x5da125cc11086a 0x9c4353426d8392 0x333c5a842878cae 0xa9e62486a8852b) (w 0xe745e0843d08b1 0xfc215fc003044e 0x296a110c4810442 0x1a42162c0eb04f2)) (q (w 0x198a163c6930546 0x132c38142d789b2 0x8d408142fb8e0a 0x135434143038212) (w 0x444602867686db 0x19f21bbcbad0dfa 0x2864492436d86da 0xe9667786e4871f))) (q (q (w 0x200c1b280470d8d 0xc59643af8f62 0x103427943b999ce 0xf1660884351742) (w 0x15ec1e3c0030b55 0x2d841a2891487f3 0x6862a281a0884f 0x10ee11380b91019)) (q (w 0xb2622085790591 0xc1cc83e7079d 0x1c7c0368c06887f 0x35ca221c6a90e92) (w 0x116647982cf0c52 0x161a22dc7330ab9 0x3a43fe445f8b62 0xc4ab447781ca))))) (q (q (q (q (w 0x13ce0018cac8993 0xbba28bc32b1559 0x41a18dcaa30636 0x5540a3410786e2) (w 0x1466205871e82ab 0x14ae3b682ab0d01 0x1db2061c40b0185 0x120431b454198d6)) (q (w 0x258412f86d68a8b 0x64c002842b19c6 0x194a12fc5450706 0x7444d405f80be) (w 0x1d5c26d88d88707 0x5d43a645458eda 0x2e1436045718d3e 0xbfc3f28a51146a))) (q (q (w 0x1c215853d01de 0x10d212fc25f0012 0x14f41eb83ed1606 0x97e12f836911e6) (w 0x2a1a2c2c9291959 0xc2da458781de 0x142b74591995a 0x16960fc8b808adf)) (q (w 0x16d6002807b1505 0x18422dbcd1f164d 0x2534027415182a2 0x1cc497832700a6) (w 0x14e0a887fc809f 0x2a20a8c4dd1549 0x8b455440a987ae 0x1264318422d883a)))) (q (q (q (w 0x17962668c208bbb 0x28a22f3c4b7132d 0x13942c645fb81ce 0x271c35144e58b62) (w 0x1afc35145b18d52 0x14c406c82728bff 0x174c0bc85c70bd6 0x6bc48080ab02fe)) (q (w 0x80436f86ab0dce 0xa8c2ba8ba503fa 0x202416582a30fe2 0x27142d986cb0546) (w 0x31744e241799012 0x16cc40486cb02f2 0x34443e541798546 0x23d45128a50835f))) (q (q (w 0xc3c28584be83fb 0x187400189e505de 0x29444f489a105de 0x9ce24088f5084e) (w 0x1b42ed8c0b0e2d 0x2c0c22189cb17ee 0x14e401c82410b36 0x11042cf80af04fa)) (q (w 0x29dc0fe83ed03de 0x291429c803904e6 0x1472221c2410902 0x18f225fc4670776) (w 0x232c285c71116d2 0x272c2cf858f059e 0x99411584bf0882 0x81c31785291766))))))) (q (q (q (q (q (q (w 0x29dc1f681fd0886 0xe4240827303de 0x2a6a0fec27d0a72 0xbf453d8af509ea) (w 0xc8c46d89b68887 0x9043fa85350ee6 0x16ce0d38288897f 0xe40018957097d)) (q (w 0x9043fa811d0a72 0x12fe29a81fd0d4e 0x1d1a2e9c53511c9 0x12fe29a81fd097e) (w 0x19642edc023150d 0x61a2f5caf515f2 0x14d40fe86a716ce 0x1a9c12087f5186e))) (q (q (w 0x7f60fe85d30a6a 0x12fa2e9cb9505dd 0x30dc1b241fd83fa 0xa8c4ad8b6a897f) (w 0x157438a826504f6 0xe43b6859f0a52 0x14ec12087cd0a72 0x2a230ec1fd0c37)) (q (w 0x18743b688ad0816 0x2c2429d81fd0482 0x9043e6861d07da 0x25cc45640a983fa) (w 0x2a44ea836f07ae 0x90430d858f0e7e 0x14ec0ac41fd8a76 0x56612087cd07da)))) (q (q (q (w 0x7f612081fd0715 0x10f42f687b119f5 0x116c2ac8473062e 0x14e401c800311c6) (w 0x1ca412087cd0152 0x304222dc1fd0a76 0x102c22d83d702b2 0x1db412088ad0b1e)) (q (w 0x5644e1445b8a76 0x1db4456858f07ae 0x278a0acc2410a76 0x156417482f7062e) (w 0x116c2bc815911c6 0x2a429c80390006 0x5660fe82410f9a 0x27542ca858f12c5))) (q (q (w 0x1db412088ad0152 0x1d9429d81590a42 0x14e401c82410af2 0x14e41e3803882b3) (w 0x31ac3fe415982b2 0x174a0fec7fb0c1e 0x32ac38842f785fa 0x26e41cc82f6878f)) (q (w 0x8d409f445b8006 0x15661e188e088e7 0x53657a82fd0299 0x20242708be3181d) (w 0x1c243b984cb1002 0x12ae47984aa8b1f 0x3543b985750e3a 0x15d650c86a7138a))))) (q (q (q (q (w 0x174e38e82a30f01 0x15d22f6c11d0ea9 0x15d635385ed0ba6 0x80a087ca19021d) (w 0x174e50c80391262 0x43a2f6c3010c19 0x1dc230dc6d509a2 0x286401c8ccf15f6)) (q (w 0x1b5450c87a68c3b 0x186e479861a8c63 0x1876479861d0da9 0x16fa318c8f30c61) (w 0x1dc43b48c1107ae 0xe1c2e984d709b6 0x1ddc53e86310e8a 0x1b5450c803901c2))) (q (q (w 0x1c6c336816b11e6 0x25e22dfc753195a 0x186a318cccb196e 0x82448a461b8b22) (w 0x1da438d82710efa 0xda43c686d509b6 0x1c6c336816b11e6 0x186c3bb85bf0c9e)) (q (w 0x5ac22b42098daa 0x23cc10483a088af 0x174c38d866d02d6 0x1374401874482d7) (w 0x32b460784db0ed2 0x1b5401c8a1911e6 0xbf43cd83ae8413 0x43988209064a)))) (q (q (q (w 0x136c3b4861d02d6 0x32b460784dd0e8a 0x1b5401c8a1911e6 0xda45c8877e82d7) (w 0x27f4479875302d6 0x8261f084e682d7 0x5aa083c3e1020d 0x1d121d0c57d15ce)) (q (w 0x23f42068aad1366 0x1d4c3dc8687181e 0x12c0218125195a 0xe42be83a11156) (w 0x24c44fe816b1432 0x110c3bb43a18d4a 0x5ac69b84cb108e 0x1ec6078771088e))) (q (q (w 0x24c450c80391882 0xe84667816b036e 0x24c450c80391532 0x19b21d0c3a1199e) (w 0x160c3be8b9701ca 0x1dfc3a9871b0816 0x2b8405c8293053a 0x132c56d87770c1a)) (q (w 0x1cc408788711a6e 0x333c498816b1432 0x77458d410f8ee2 0x21c40a68d368b07) (w 0x5ac4fe810f088e 0x286401c8c0f0742 0x1ee201ccccf1262 0x1072087c023003a)))))) (q (q (q (q (q (w 0x43c3068ae10172 0x5ac39883a10072 0x26ec0ee8b3e8073 0x241205cc4c3084e) (w 0x15f449043a1899e 0x2c2c38d441d8372 0x1c6a2dfc77f0ad6 0xabc383461b82be)) (q (w 0x1876088811d0d0e 0x34dc5a3821d0c19 0x219c398898b052e 0x174c2d4861d02d6) (w 0x18de08e8707021a 0x18dc438861d1551 0x174c0b5811d0e0e 0x11a230ec753021a))) (q (q (w 0x2aa414c844703ba 0x17b423646378b52 0x77410e844710e2 0xa6414b8ae71552) (w 0x4743438707055e 0x174c2d4816b0222 0x17b63a9861d021a 0x1a1c38382af1551)) (q (w 0x34dc3a98111023a 0x174c0b5810d0bda 0x1d4c53e83528bdb 0x1d142f685970c36) (w 0x17b635285d30856 0x186e1b3804d0d39 0x2c6a243c4870905 0x2e741b2461d8902)))) (q (q (q (w 0x16fa27ec4fd03d6 0xe438383338666 0xe60d386a50bda 0x34dc22385ed0299) (w 0x16fe0b585d310e2 0xe42df807b030d 0x174c69b887102d6 0x1cc429288a68073)) (q (w 0x12f433687db0bda 0x18340f4805b0dde 0x79c0c78b471882 0x132c3bb8d3702d6) (w 0xe42e988710ee2 0x7a40d383328073 0x18d2199c6a502d6 0x27f4383833300b6))) (q (q (w 0xe42f6894f0d4a 0x16ac2be8a168073 0x7bc2f689fd0e36 0x78457a43338072) (w 0x1d7c22141e1830e 0x34dc265877705fa 0xccc223877110e2 0x17b40b585d30072)) (q (w 0x85c59084ba8073 0x27620b5c1b90afa 0x72c38843338086 0x5ac37a80590d26) (w 0x2034423805b01aa 0x5ac0dd843282d7 0x18f20b5c18f0e1a 0x3ac038865f0416))))) (q (q (q (q (w 0x2d0434980d515c2 0x1c3402c822b148e 0x211c02d816b031e 0x86435c8a468397) (w 0x5ac0c781cb0376 0x77c5d1416b8d86 0x72e361816b031e 0x1d7c0c783c3141d)) (q (w 0x82e361816b088e 0x1c443498b0f1a29 0x180c10cc20700b2 0x7ac52380d50416) (w 0x111c0c786f50396 0x72e10b86c302d6 0x2dc2105c70d0b25 0x35430181c50432))) (q (q (w 0x72c406820b0dea 0x1b0c0c7816b088e 0x72c13b84ba8417 0x18ba0e5c20b0d86) (w 0x1c3c349882b01d6 0x354423805900f6 0x111c30182070c7a 0x63c0e581e702d6)) (q (w 0x10e438684190d86 0x1b0c0e5816b088e 0x1c3c1b9863c8417 0x3b43fe807b00e2) (w 0x904105853f0fd6 0x10e43af82f108a2 0x211c02d816b088e 0x1b0c4b286c30396)))) (q (q (q (w 0x35407181548397 0x1a4c3fe8227101a 0x1b0c02c807d00f6 0xec39740e38396) (w 0x8d400f871f0e22 0x20402288ef190e 0xccc387869315aa 0x86c406403b803a)) (q (w 0x38c0b587170076 0x1b0c0c781cb0c7a 0x20610d84ba8077 0xee0e586c30076) (w 0xec071c20d03d5 0x41a0aac6c3031e 0x18f4190870f11e6 0x9d432f84930e3a))) (q (q (w 0xec42381550102 0x86c21986c30396 0x72c361818f0e1a 0xc8426f870e8077) (w 0x16c423821b0866 0x63c386863d0076 0x1c3a01dc1cb0d86 0x134468871115fa)) (q (w 0x338c0388847034e 0x10dc406816b0e2e 0x12ec13b818f0c06 0x1b0c10381cb0436) (w 0x89c21941078076 0x41c5b88a330ffa 0x1b0c0c781cb0076 0x3b43fe403b8e1a))))))))) (q (q (q (q (q (q (q (q (w 0xec085410781de 0x152a0aac4e109a2 0xe2105c5230b5a 0x255c01c4219852a) (w 0xa5617e83ae844f 0x141a190c0c1079d 0x844409888907ee 0xcce2b585350a46)) (q (w 0xdce20384091029 0x199a1fbc5390b4d 0x107c01c42d785ae 0x18e403086e28833) (w 0x19440308746883f 0xb7c16d8af0886f 0x52608e81488873 0xe225ec57b0071))) (q (q (w 0x147c01c44df9252 0x132626480388a0f 0xbf4310804b1559 0x186a28fc6c90856) (w 0x10ac17f807d0372 0x15ac2ed8cb28ad7 0x1dca2b5c58100fa 0x286455e4581925a)) (q (w 0x1c722d3c6a70b27 0x169c0f481ef059a 0x2b2414e88f31432 0x286408685810afa) (w 0x21942c28d8b11e6 0xb3622881230d4e 0x10ac16686c90ed5 0x147e56d851e859b)))) (q (q (q (w 0x11143008af10ee5 0x286402589290072 0x18822c2c8f30ed6 0x147e28f85850ad6) (w 0x286402d81470d4d 0xa7450c8a8c8ad7 0x16162b588f30e3a 0x134c3b9857d10e9)) (q (w 0x286460788470ed6 0x169e47985850b22 0x188416682230525 0x16142d3807b00fa) (w 0x15ac57681ec8b4f 0x83c2d386f11432 0x32ca2b5c5850526 0x2d7a2c2c07d0f82))) (q (q (w 0x15ae2b5810d1432 0x16022d3ca191461 0x23cc2b18a190afa 0x169e47985a68b03) (w 0x15f42d482fd0d39 0x149445387da8b5b 0x35406d866f03c2 0x132c0ad87790ad6)) (q (w 0x16b403c85a70ca2 0xa2c38e84bb0de2 0x1dcc2d4800b0e6a 0xb3425c857d088e) (w 0x33fa0f0c5810ed6 0x1dac0f0829315c2 0x2c00387350b02 0x8742cc41e1859a))))) (q (q (q (q (w 0x25a435382cd03c2 0x10ac28f41e1859a 0x147e4b481e10517 0x1daa2b5c5850c41) (w 0x16064798a190c02 0x119c1b284f512a9 0x16042238c4105fa 0x1dcc0f0856b00f6)) (q (w 0x16a42bd80390afa 0x211c67341e18a3e 0x15ec4b4451f91de 0x1ec28f856b8572) (w 0x12e4310458183c2 0x7843e682b915b6 0x2fa431044b98b02 0x147c673807d031e))) (q (q (w 0x7842c084b911de 0x784166828a83c3 0xae423e88be83c3 0x10c0f08747108e) (w 0x10e353804b024a 0x1c7414e88a106e9 0x1f346738bc311ca 0x10e479859f0086)) (q (w 0x2cc431080ed0771 0x3b63e68ce7044a 0x2fa431082171661 0x78402180ed031e) (w 0x10c1fc82b88087 0x85c64382928087 0x10c2b58043031e 0x8946b887cc844b)))) (q (q (q (w 0x178c54740438086 0x133c6728c0e844b 0x6e40f087470086 0x2a9a145c8f31432) (w 0x21941458779157a 0x43435381b91432 0x1c740ad81448517 0x1d452f828a82b7)) (q (w 0x1942145c22d0e6a 0x43402d828b02b6 0x56e50c822d0d4e 0xa2e03a80710c41) (w 0x10c207cc8f301f1 0x6dc00880ed085a 0x1d5439a8043034e 0x2b543a3815b0ee6))) (q (q (w 0xaec50c80f90112 0x2fa415c40ed82b6 0x15ec216822881f3 0x10c0d381e301f2) (w 0x56c3b987550e8e 0x303c07686510516 0x56c41082bb1432 0x6c07c404391e6)) (q (w 0x1f431081e103c6 0x10a076c04300f6 0x24b43b540f98036 0x78c50c877315ea) (w 0x3b402185e303c2 0x23cc0ad80f9088e 0x4dc59d8abe8087 0x4c409182af019a)))))) (q (q (q (q (q (w 0xec38a40ed8296 0x23cc24840f99076 0xa2e0dd81288263 0x1bea0d4c8f30351) (w 0x6a43a4873b02ea 0x2c4432f41a9802e 0x8964798224859b 0x18cc34881670bfd)) (q (w 0x59e32b86930d52 0x34b432289950ea1 0x75a1dcc7110eae 0xa8c44441d79432) (w 0x75e47981d687f3 0xe2216c8f31481 0x110412144919062 0x1a5c03687228487))) (q (q (w 0x7fe0ff854e8973 0xe228fc8f313e5 0x87c01c421b8436 0x14a62948038843f) (w 0xe228dc51b0071 0x15e401c451d8a3a 0x110622080388ad7 0x111a297c5010a5d)) (q (w 0x145401c44478a02 0x143e28780388a2b 0xb3a288c5110071 0x14041cf42cf91e6) (w 0x10d64798434873f 0x15322a5c8f30a95 0xe6401c454d91e6 0xe761ce80388733)))) (q (q (q (w 0x13b2289c5130071 0x23cc2c644ed91e6 0x13ae47984ea8af3 0x15fa246c8f30919) (w 0x149c01c457b8a02 0xb2e47982ca8a4f 0x1fc2277c8f309dd 0x1404416457f91e6)) (q (w 0x111628084448b03 0x28ea2c2c8fb0071 0x27a401c458d8a02 0x167e47989cc8b33) (w 0x155223fc8f308fd 0x73401c455591e6 0x16b62808a1e839b 0xe22dfca650071))) (q (q (w 0x140436945d39302 0x128628084a08bb7 0xe22f6cc2f0071 0x23cc36c45ff9272) (w 0x18364cd80388c03 0x2362310c8f30f49 0x11f401c463591e6 0x18fe651803888fb)) (q (w 0x27ea327c8f31495 0x23cc058465991e6 0x154647985508163 0x339a336c8f310e5) (w 0x140462346778a02 0x1a262808d0e8d0f 0x29a2309c5010c25 0x23cc3ee468b8a02))))) (q (q (q (q (w 0xa0e47982828d4b 0x17d2355c5010dad 0x140451545f58a02 0xffe47983fe8d73) (w 0x126215cc5010571 0x7c01c449991e6 0x1afe4148038803f 0xe209ac8f30269)) (q (w 0x23bc01c46c394ee 0x1b362808b6c8d97 0xe2369c8f30f5d 0x140465644938926) (w 0x1b5e2808b428dab 0xe2161c2c30071 0x140436046d9978a 0x1b7e2808b4c8d83))) (q (q (w 0xe2373c501145d 0x2f0401c46ef8fde 0x6e00d80388def 0x6c21e2c8f30789) (w 0xc01c41b18a02 0x92e479824a8007 0xe215fc2bf0071 0x23cc04942298452)) (q (w 0x6fe28081be8127 0x2e422a2c8f30a89 0xb2401c470791e6 0xc6e18d80388593) (w 0x179222bc8f308ad 0x23cc07045e591e6 0x1c6e4798b3881c3 0x17722f3c8f30bcd)))) (q (q (q (w 0x116c01c45dd91e6 0x10fe21f803888b7 0x22ea21dc43b0071 0x9cc01c472f91e6) (w 0x23cc280820284e7 0x18de28086368407 0xe20e5c5010395 0x23cc10c40818102)) (q (w 0x151c01c42198a02 0xe612180388a8f 0xa0ffc50103fd 0x1efc38242438cee) (w 0x1cc629b8a3c8a03 0x28f2399c37d1479 0x135454847458a72 0x1d9e2b38a3c8ea7))) (q (q (w 0x17f43b4c53b1479 0x1dde25885788ee3 0xf44182899118b1 0x3154240837c8efb) (w 0x1e363238a3c8eff 0x1c0a3cac3690919 0x28f23cec6fb09aa 0x167c37147a58572)) (q (w 0x175e02485d68f4f 0x1a243d7c37d1521 0x2eec5f5874c8f73 0xdf40d385630962) (w 0x1ee62b1849b0f72 0x158c1be8a1b1521 0x28642b1851e8f7f 0x126c3dc87be8f83))))))) (q (q (q (q (q (q (w 0x2f9c3e087728f73 0x31d23dfc4470dd6 0x3ac11a86a102c2 0x1d04131825b01aa) (w 0x60463686a082c3 0x2bc61687bf02c2 0x2864146828f036e 0x1242bd890d098a)) (q (w 0x126c3a087b9034e 0x96e0c7843282c3 0x30c2131c0cd027d 0x1dcc291871704d6) (w 0x111c2348b0508de 0x1bac29c8775098a 0x70c0e2828f04b6 0x126c3dc872b02c2))) (q (q (w 0x98c12c845e8f7f 0x4430e87730a46 0xd343df81dd0322 0x243426384c50eea) (w 0x7140e18291051a 0x12c42b1874f02c2 0x58624d872b0f72 0x1efe58281dd0c39)) (q (w 0x15ea2c1c58308d1 0x167c37e47c18936 0xfb407847c78df6 0xae42b18a3c8f9f) (w 0x2bc6168a3c8fab 0x158c5f382b91432 0x13140db87b9088e 0x2ee23ecc49b0f82)))) (q (q (q (w 0x237413b86310786 0x135c05747dd8902 0x286405745a38b46 0x169e2d185a68fc7) (w 0x14c43098bbb0ea9 0x1f643ee85a30b4e 0x158c3e081b7098a 0x126c22381a70962)) (q (w 0x1f522d3c1610f72 0xb94147825b0f7e 0x13143dc84470386 0x126c2d381c5098e) (w 0x148c5388c308f83 0x1f0418384d50576 0x96c3df82b902c2 0x160c172846f051e))) (q (q (w 0x13143dc84470386 0x126c2d381c5098e 0x1e745dd41619432 0x2e8a12dc7030df6) (w 0x73c0c7803b1896 0x5944eb8a788b07 0x160c1fa81ef040e 0x8d42eb825b098a)) (q (w 0x7140e08233121a 0x69c24d8161097a 0x19e22d3c5630962 0x19e638b870f0be2) (w 0x96433e8cc10b3d 0x19e40458579081e 0x8d42eb825b0b4e 0x71450c8233121a))))) (q (q (q (q (w 0x69c24d8161097a 0x125a12dc5630962 0xc1c3ba8749140a 0x69c258856304b6) (w 0x19b43a6425b8936 0x220c50c85630b06 0x70412d86fd0eae 0x125e0b084bd0936)) (q (w 0x125c2c1c7f51479 0x126c2b1825b1106 0x86c5ab44979432 0x12f40e0808107ea) (w 0x160a10dc49b098a 0x286424d85631106 0x160e0b084970436 0x1c3a2d3c7a70dd5))) (q (q (w 0x232c2cf87490c52 0x175c3e387028baf 0x2eec40345d79432 0x190a314c59b146e) (w 0x158c4458ba50546 0x28642cf879d034e 0x126c0b08307097a 0x2e9415187168cf3)) (q (w 0xc1c33c884b023a 0x158c3148a3d0f3a 0x286424d81a70962 0x58424b821b097a) (w 0x167c38b44978b06 0x126c2d3826b14e2 0x125c132821b1432 0x12c42b1862902c2)))) (q (q (q (w 0x99410d849b034e 0x11fa2c1c161092e 0x160c44186fd0fea 0x158c24b82650436) (w 0x125e24d8161097a 0x1bc410d826504b5 0x1c243aa859f0152 0x131424b87470ee6)) (q (w 0x58425e8a190936 0x96e21e86ee8437 0x246423944978926 0x18e2239c4811766) (w 0x2e8c55b81ef1872 0x19d423981990dba 0x1bcc37586e30be2 0x124002890d0152))) (q (q (w 0x14a40e28045007e 0x86c25e81c1092e 0x11ce24d8161098a 0xf5c103827b035d) (w 0x1c2c361861d1766 0x125c294847317ae 0x131410d84bd0382 0x175a0d7c49b02c2)) (q (w 0x18745d981ef04ca 0x131410d81af0a52 0x1ccc24d8161097a 0x126c50c8563035e) (w 0x1b940548a3c835f 0x125c0d788830dfa 0x12f42628a190436 0x58624d856302c2)))))) (q (q (q (q (q (w 0x6be50c8d451479 0x28f46a18ad10f59 0x243450c826301da 0x4403c805b069a) (w 0x159c0d7828d0522 0x25fc14781e30866 0x71425e81c306c6 0x16a419f837f129a)) (q (w 0x126c0b084c705ca 0x12f4223814d0ac6 0xdfc4a681c50386 0x58424d85a9098e) (w 0x1d3a076c49b098a 0x4b409e414d996a 0x132c37640b5816a 0xc2c275413d8dd6))) (q (q (w 0x14dc31a416189da 0x1c1436286fa835f 0x86e1eb8aca8383 0x1bca147c0fd0139) (w 0xc2e6658265189a 0xdb21a6c0a91525 0x28f21b1c883081a 0x2eac51e436d802e)) (q (w 0x34007854288e7 0x136c51e449b8012 0x93c0c4824c898f 0x2400685428313) (w 0x158e0078b78849b 0x1d122c1c15d0c4d 0x38405745a79632 0x17c61b484348baf)))) (q (q (q (w 0x2a7c1eb8c930de5 0x189e10384268c3b 0x1bb2314c4cf0e09 0x20ec01d4679899e) (w 0x1d1621c898a8e67 0x1c7a217c42f0e3d 0x28f23d3c08b11a6 0x14dc26347b98a62)) (q (w 0x12f400185aa8f83 0x1f562b782b68f8f 0x1aaa3ecc0ef1451 0x9e43f640ef81de) (w 0x2c3c03985428fbb 0xe6466489f88fcb 0xb741e487c109be 0x2bc2f780470b22))) (q (q (w 0x1a4c319816d1432 0x2f45da842b0d3e 0x22042c647c1803a 0x115c35382fd07e2) (w 0x11c4018633160e 0x286405786930bde 0x1f0400e842b077a 0x27e222bc0bd176a)) (q (w 0xef422b84df0586 0x18cc349816d0f82 0x2f400e842b0bde 0xb0e2c88a9082db) (w 0x1cc22bc6cf0dbd 0x1a9c14a89a10722 0x10ac29b85310d3e 0x115e22b88e28723))))) (q (q (q (q (w 0xa1c10446cf80e6 0x5b422b42098d4e 0x286435182090d9e 0x2c0c58386930b22) (w 0xe641d5839101d6 0x14f42f782eb05da 0x82616e83bd017a 0x4e4339840d0919)) (q (w 0xd94020804b06d2 0x10ac0b6817306ce 0xef429e85ef0792 0xeb40758b03017a) (w 0x28fa1c8c69b0752 0xf242158391070e 0x2f41de853d0bde 0x10ac43b42098412))) (q (q (w 0x10ac3db8a3e8723 0x12c1cf86cb02ce 0x8241c880eb009a 0x2f41de853d0bde) (w 0xd9a0b3c2dd0792 0xf24215816702da 0x1cc3db836082db 0x8240b3816d0d97)) (q (w 0xef429e83c90bde 0xd9a0b3c0bd05ba 0x235c475416d8856 0x5b402d80730ffa) (w 0x14f405e80d51432 0x173a104c0eb077a 0xef429e80bd05ba 0x2bc5878b2e8b9f)))) (q (q (q (w 0x82406a8a190b9e 0x10ac1b3805b02ce 0x50c39884de8413 0x164450c864909b6) (w 0x28644d1842b0fe6 0x2c3c50c89a28b9f 0x116a367c0d502ce 0x28f222dc6df1212)) (q (w 0x137c2d186d719fa 0x1fcc12b81430c96 0x1b1c19586cf08b6 0xb7450c81cf0b9e) (w 0x8241b28b0f0b22 0x2f40b383bd0a7a 0xee22e7c42b01aa 0x14dc26f8399114e))) (q (q (w 0xb7450c874d147a 0xee6075842b0b22 0x1c0429b86ef19c1 0x1644587886d1522) (w 0x157e2af83fe8d8f 0xee436384df0dce 0x95c21e836513b6 0x134025884703da)) (q (w 0x14f416e80110656 0x173c05780bd077a 0x59c21582091432 0x6cc1ff43b981aa) (w 0x211c12b83b909f2 0xcac026804b03da 0x2e542e780af0022 0x14f410482dd1432)))))))) (q (q (q (q (q (q (q (w 0x6ce05e842b077a 0x16c02384710ff9 0x2f406a8b0f0366 0x8241de853d02ce) (w 0x6ce29b80e082cf 0xef429e82dd0021 0x6cc38043b9817a 0x238c1ff41b38e0a)) (q (w 0xe1c1c2845b0756 0x10ac16e83650f6e 0x1cc12b83bd0a7a 0x8241dc804b02ce) (w 0xee6244855e84af 0x10ac1dc84570d0d 0x111c1d583bd0a7a 0x1edc1c383850732))) (q (q (w 0x95c21582dd06ca 0x12c195816700e6 0xef429e80110412 0x2ba0b3c0bd05ba) (w 0x2864263420988e6 0x15c42a242578b22 0x1040258138870b 0xee60b789d08757)) (q (w 0x1bd20b3c3c902cd 0x1d32045c7a70116 0x1c7222bc751099a 0x1e541c1445b8f22) (w 0x1a42239c40b0707 0x1a4c3478657140e 0x4b40b98acd124a 0x1431780d5021e)))) (q (q (q (w 0xe0a244c0bd01e2 0x3540a1438396de 0x59c078862f0706 0x2bc4a7842b017a) (w 0xbb40b38a190912 0x13242c683a9075a 0x122621583bd0792 0x2bc28b8d150ffd)) (q (w 0x10ac50c8bd10286 0xcac4fb83668287 0x10ac50c81430fee 0xcac3ca835e8287) (w 0x10ac0a18b6f0bde 0x35424480e9161e 0x30620a1c3c9017a 0x21b43a8448985ba))) (q (q (w 0x3545488d63099a 0x131c087871a898f 0x131e2b386d51432 0x131c3a684730ed9) (w 0xe0c0a18ad3070e 0x2f40b3848901e2 0x175a263c42b0992 0x1bcc3858539021e)) (q (w 0x21b450c84730ef6 0x218a087c6d501aa 0x1d4429c8a3d09a2 0x2bd4251810f0dca) (w 0x1b5450c8383098e 0x2b4c1c3899d0992 0x3c400e83670286 0xf2405e81670912))))) (q (q (q (q (w 0x2bd438d410f8856 0x286424f84a51966 0xd9c2d585390daa 0x3c45698387003a) (w 0x2a7c05e81430912 0xbb44ce810f02ce 0x10ac1de83c90b1a 0x10ac0a18a2d0992)) (q (w 0x2ea451e410f8792 0x1a3c3b4869e8287 0x43c2f187ad02ce 0x242417b43839432) (w 0xef41d7899d1166 0x11ce21582dd0792 0x1454587829b13f1 0x12c18b8a7b0a1e))) (q (q (w 0x10ac46882f7009a 0xb741cc87b7114e 0x11ac23784ee809b 0x2ed405783350fa6) (w 0x1a8c239804d00b6 0xe6445387b7108a 0xda408780bd1432 0xe0c1e483bd075e)) (q (w 0x1a82026c42b05ba 0x310214dc3690b62 0x2ed430d829b0886 0x2b64011846f15f2) (w 0x1342238af508ce 0x2f416e8383075e 0xf241de842b02ce 0x148c369404d821e)))) (q (q (q (w 0x1ec30d8c408537 0x111c2158af90886 0x1ec30d8aae862f 0x10ac56c83170336) (w 0x66e57c819a862f 0x16d43438c1b101d 0x24920cdc0230336 0x12c1dc819b02ca)) (q (w 0xc5c440807306ce 0x2b6401180f113c6 0x1340b380d51432 0x43c22380bd0dce) (w 0x16341d483ad05da 0x12e21583bd0792 0x66e0a583ab02c9 0x82403d861b03d9))) (q (q (w 0x10ac1e485e31432 0x111c0258af50ace 0x50a104c167021e 0x159c2f18a191306) (w 0x59c223804b15ea 0xf242c682ed065e 0x824087842b077a 0x6e00d804b817a)) (q (w 0x50e5eb886d1159 0x8260a6886d05f5 0x10ac0a18795075d 0x2ba4388414385ba) (w 0xebc3db875719a6 0x10ac37e88ad0ea2 0x50c16e83990722 0xf24026804b0036)))))) (q (q (q (q (q (w 0xc5e06a8167077a 0x50c18b886d1951 0xef41e4804d0036 0x28f20a1c0d502ce) (w 0xb741c88a190412 0x6c0a185e30732 0x12c026810f01aa 0x35b4177401b8792)) (q (w 0x1cc36583270082 0x5645eb40418f6e 0x52c0208b0e8287 0xb7400280f10036) (w 0xe641e48167017a 0x3a4317401b8096 0x20f40a340418b06 0x2f406a80411432))) (q (q (w 0x13408783c90856 0xe6416e87df0036 0x2ea43b840418096 0x2f450c80411016) (w 0x11cc08785e302ce 0x6e02583990036 0x1ed2020c64f0d25 0x12e21583c307ce)) (q (w 0x1472026c6d50ecd 0x7a05ec56b087a 0x59e176810f873e 0x12c4104c40b08bd) (w 0xcd6054847e862f 0x1e6a05ec0bd0a35 0xa5440184fb067e 0x26e400d8452852b)))) (q (q (q (w 0xcfe29c80028037 0x28941c1ca510035 0x55e02d81568723 0x1d120e9c1d3059d) (w 0x102c2bb43ab855e 0xb541698948875b 0xb562158d5085a7 0x1cda1d7c07d150d)) (q (w 0x1522169c72505a6 0x1e2440143bd8816 0x164416943c38036 0x117e02c878c85a7) (w 0xfe024803f1a41 0x1e32239cb031865 0x16423987330856 0x1665df86f50e22))) (q (q (w 0xc36e853701f1 0x46c0a240f9867e 0x35c5e6433f80ce 0xabc61e447385a6) (w 0x12f42be84468913 0x128e22e877c893f 0x2b4a065c39b0195 0x125432b44a5870e)) (q (w 0x131e3dc86a6892b 0xc4620b83a90621 0xea634b89770cc1 0x143e50c8d631479) (w 0x1c6a28acb350e21 0x17c451a451b839e 0x114c17e83d70f36 0x35406d866b0002))))) (q (q (q (q (w 0x51c376872d039e 0x73c51e887d03a6 0x27120e9c51b1762 0x114e1698147198a) (w 0x146e14c84890915 0x1f5a28ec6431521 0x22ac573453d9432 0x1a022a2c5a91666)) (q (w 0x474088870114ce 0x4342b3869f0e9a 0xdf42a280ae8abf 0x2864222835109ba) (w 0x1a7c08e8a8a815f 0x2bc380886f0816 0x2be36a874d06a2 0x93a026ca190099))) (q (q (w 0x2ae4468424f9432 0x173e17e86d08b63 0x1a1a2ebc7a90e31 0x26b2317c01b07da) (w 0x342c548466184d2 0x1b1e50c8adc8d03 0x232365c4c918a9 0x93a367c7050546)) (q (w 0x1b4e29c87050422 0x271236fc57b0b55 0x28640ea46e79432 0x76e50c81da83ab) (w 0xc72167ca19059d 0x28640a3431d9432 0x51650c8144828f 0x94a165ca190595)))) (q (q (q (w 0x286448542539432 0x143650c850c8ddf 0x167a38dca190f55 0x28642d0459f9432) (w 0x171e16985c68b43 0x17e22e4c2d30b91 0xb4c40a45f985a6 0x176616985d88e4b)) (q (w 0x15522e0c2d30b81 0x28645cb45559432 0x1d9e1698a948e6f 0x11e20c1c2d30305) (w 0x2864128447985a6 0x187e169861e84a3 0x31ba04fca19013d 0xb4c08c476985a6))) (q (q (w 0x45616981148233 0x22c219cc2d30671 0xb4c32c47719432 0x1df650c882a8cb3) (w 0x19b23c6ca191a09 0x2864589466d9432 0x139e50c84e68f23 0x4d22dcca190b71)) (q (w 0x286422541359432 0x120e16984828897 0x182200ac2d30029 0x28642d7460985a6) (w 0x1be169806e8b5f 0x92a28fca190a3d 0x28642f2424b85a6 0x38650c80e08bcb))))))) (q (q (q (q (q (w 0x26f222cca1908b1 0x286410147a79432 0xe8650c83a08407 0x5220d4ca190351) (w 0xb4c1b941499432 0xb4e169848686e7 0x1e9210cca190431 0x286439844879432)) (q (w 0x1e9650c88928e63 0x6ca0c4ca190311 0x286419f41b39432 0x131e50c84c6867f) (w 0x74a1b6ca1906d9 0x286422941d39432 0x1ea662a8a9088a7 0x1f8a3d5c0d50dcd))) (q (q (w 0x183c03d86a303a6 0x2c8c0c3892b073a 0x50e1208142873b 0xd32114c4bd0451) (w 0x127c590434d8482 0x1bde21586f68f73 0x26ca0aec15d0ef9 0x10ac221415382a6)) (q (w 0x1df62d48a208887 0x1f0600d86c11255 0x2a423e9cd2f0e09 0x9dc4d347d79756) (w 0x19dc54847df9772 0x1fbe49986f48fd7 0x1fc65b88b9d1635 0x1dca3f9c5671521)))) (q (q (q (w 0x1bac38b870318ae 0x20fc54848018eea 0x205606a81469013 0x2066354815f0e3d) (w 0x20863b6886f0e61 0x2982414c6d50e61 0xfb433886a91032 0x1bcc1c589b712c2)) (q (w 0x142e68ab49057 0x144c2d5482d8006 0xc598818d105a 0x2ad20c6c0031056) (w 0x140c6801d0046 0x181a00ec003044e 0x125c1c54023831e 0x6363b685330f02))) (q (q (w 0xb2a289c10d0289 0x1eac12e460784ca 0x18662fc86189057 0x133c3bd482d85ea) (w 0x20ce0f782ce9063 0x20d6338897d0cc9 0x2a4241bc4d91521 0x30b454848399092)) (q (w 0x21160a88748907b 0x21ba426c6d502a1 0x1a2c548486393ae 0x31c015860e90cb) (w 0x4260b781050212 0x1b4a0b7c0d504a5 0x1b4a129c26901b6 0x222438246d394d6))))) (q (w 0x42432648719226 0x4641f6803300ba 0x1adc0a286e701aa 0x9941338bb10b8a) (w 0x244c12086b70eba 0x140414f82530cd6 0x84c70510e2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14966702233),(1,1826930),(10,123615579857358102141861919),(11,1523835),(12,1117019165250486383),(13,15503917263),(14,6862976999580100386930),(15,14832746610),(16,4766938247725361725835215040094342),(17,1121528813870047407),(18,8486502191785020342472),(23,66497783100853927093108882),(24,409857804741091353),(28,136904970133618),(29,127005874454574),(30,66497856892333821558685842),(31,56825823015510043947835531),(32,1116992767172804638),(33,1116995523670302840),(37,977394928861765774),(38,126456051949678),(39,8191291231262745960587),(41,5756041752418271371295),(44,8228085609975954014239),(47,648586519216644111),(49,648567828727078959),(55,193132550029904561722414415878),(64,1040432681274695794),(65,8892285521560992071823),(66,62129655570505),(69,12483526717),(70,292766964819157017),(72,66498484090637877469454481),(73,72544183180907899580645424),(74,644071375254183978),(76,13825187918),(79,67078330433646),(81,62870636662092568835793031),(84,132499137585207),(87,8486506639852665880655),(88,292766964349526048),(90,66497856892333821558620298),(92,619045284167350264563475275943),(93,1035946674974253203),(94,1099004767009914994),(97,563016481593196635),(101,7859114700806605160595),(112,67078129066031),(113,1080960128977600654),(118,16846266539),(119,113811735502963),(124,14966251584),(131,100615448510528),(132,4868238853331764740568018046943263),(133,131956831281216),(135,995412080043081874),(137,8486322025807343632518),(138,14351832620417824284678),(143,102814740168737),(144,1080966727188471920),(148,873798944769122442),(149,136354877857822),(152,309521886154502435021900972058),(154,619028659444811953929548398624),(158,1080992565644091446),(161,126456320417847),(162,17594266632206),(163,17594266599438),(164,3357663238224448053270),(166,131957099716698),(167,8855491047726470709262),(168,67078128787503),(169,4095591565562319462429),(170,100612898152512),(171,644050484533125145),(172,126451823632439),(173,9150643509288452087928),(174,43432789852177),(176,2434168960136523942336522218733602),(177,8486502194534202065096),(178,1277985),(179,995411529951715474),(180,126452159619183),(181,1058472918306521134),(182,113813011087502),(183,680108418610380838),(186,309520676490623888115099762719),(187,32040223775792190040899594),(188,30242472477686442374165415390542512145),(189,16711606425),(191,1819509227992186914),(193,31133529415584817518624778),(195,127007485771918),(196,727944410174870256057145737256),(197,10847144912192706764806),(198,8892384612292968243314),(202,131956831387759),(205,990903528384978977),(207,49482385825851),(208,13282191719156867989543),(209,33853797224871843596697634),(212,62266542430409315762569247),(215,517974437200093243),(216,36876480542149558088843290),(217,72544035516888265494315055),(218,62871780292669494613074056),(223,107214866964595),(224,8855364999164310536224),(229,1040432126954569774),(230,1062978720179503218),(232,36874451373274354178801679),(233,337599989024353938238641815247747604021279),(234,495422350444281894),(235,67078129066063),(236,495422350444249102),(237,495421800352890894),(240,9150517408498885935224),(253,563012083009314833),(254,72540936247717693487439904),(255,614080523629902323574029008952),(257,7919788142),(258,131951059410974),(260,563017031416119387),(261,4612231018861204144216),(265,927784408554381371),(266,1378164161762451474),(268,128650981564526),(269,14563377184),(271,12550824050),(272,9187564043225978699970),(274,15704440942),(275,15772401778),(276,124257364500594),(278,129205167055002),(279,1080966170586767418),(284,16712106137),(289,136354878709879),(291,100063545024542),(292,1080993114930593931),(293,15053106169081903046688),(294,13087424545),(295,531455546046693398),(296,69823804902845401987997718),(299,7919689775),(300,1053928081825964123),(301,1121524965512241266),(303,136903090692231),(305,8117414155484147114124),(310,32040223789304088434638858),(313,1121528813869990002),(319,7600346821183234375711),(320,3320792277422692466728),(321,9150666050929243381894),(322,517946946456272922),(323,1116976274834137118),(324,549471593488007194),(325,8670843513588258529433),(327,537328847096122236276697055372),(330,596756922592927268598225174681),(333,4612231017211198111799),(336,927843782115057696),(339,797172872132165662),(342,127006680727726),(344,616566985867709920896671506464),(345,544971292731113504),(346,508942495175229478),(347,1035949972367917177),(348,136351656632435),(349,1117021364273741935),(350,409860003831472142),(351,1053956124540297330),(352,247715573772009497),(353,966766),(354,75264229494202588986794137),(355,102262970490910),(356,1058472916428152946),(357,35738154893344),(358,10200817688),(359,35737886392352),(360,1468229558448218118),(361,2028461336663004930983957629059078),(362,584378731421040985658298343599),(363,1035941174194331672),(368,680079280008585230),(378,13282196222757367775272),(379,69823657391990495759581326),(380,1121523315976560841),(381,1080992565912526906),(385,972865490711134344),(386,1035941177416278150),(387,128656685891695),(389,5050916748231637384730914582872096),(392,122060623413398),(393,131957033328807),(394,1080983221607956624),(395,1067421839351775323),(396,1085464276884332678),(397,8671010165468115255410),(398,35738154827808),(400,999917874935152787),(404,999917877821104281),(406,113263389532298),(407,128656552321162),(408,128656686538890),(409,37783396492986988374745143),(410,1085434587788042295),(412,37480722275694266527842348),(415,409870998947749899),(416,12483256350),(421,8486340043500830965818),(422,1117025211222253623),(425,36876333089811752148008986),(427,481935193277063238),(428,495439944778072078),(429,495439944778039310),(430,8191291231262276436107),(433,1053955572972249181),(438,12483215470),(441,1747451637243011144),(442,96768768565387),(443,102265050619931),(444,4462667441652123926058495919726737),(446,128658297176175),(449,1121523314701467842),(450,69517588518845473079287840),(452,1085484072456175761),(453,126456052023415),(455,837755294745616406),(456,1121528813870244034),(459,1522279351851835410),(460,14295916658),(462,2765619114075698658208269593697599516546965536),(463,116562393710707),(464,563017031550378063),(466,837769589873172507),(468,13087473697),(469,1058448728581857437),(470,562999986703786015),(471,113811198754951),(472,9187564043773922443440),(474,7600900817820719300686),(475,73752592536779443454320793),(476,66496713050082214595928203),(478,309521886523365244056566497311),(481,1040453023850643650),(482,927827294809686048),(483,563012081130405920),(485,1040455773703159959),(497,72544183180912846174797884),(503,1121515617918664857),(504,136905372786904),(506,1117025214444388528),(507,4612203992862037598263),(508,4612203968122623287322),(510,67103352657658782212120650),(511,9150621010532305682566),(512,549489738181591066),(513,549489187821797402),(522,1278045),(524,75562475925393140133355551),(525,62128312811537),(526,134705946517679),(527,7600878292668978028559),(528,66525755678752),(529,549504033107746847),(530,481935743771074586),(531,1121528813870227632),(532,355825057190502431),(534,549502383840256055),(535,702628070041321532),(536,127008761045127),(537,7158160957199395111050),(538,5906235424),(539,9150512881256066441231),(540,129205704024239),(541,8523220017003292156018),(542,15705358563),(543,117108257243250),(544,129208120270962),(545,8892371099300633428145),(546,15436898419),(547,15705333875),(548,124804368777350),(549,69822624243666292723646496),(553,122407096755090495409217558),(555,131956831281242),(556,6862873411287152787504),(557,136351925075990),(558,1085489020795371696),(559,1035941172181123136),(568,292751570045681678),(569,15089589791725851959306),(571,84122774093888),(572,36573880323514957748863010),(573,8671005645374336925871),(574,1058472919582457970),(575,67078129041467),(577,1837523629521862681),(578,50583440990240),(579,1116992771334234222),(580,1126002721717174419),(581,7158178969948368552070),(582,6174670880),(584,1062978720179241074),(585,1121528813870047346),(586,1116976276645871646),(587,1121528814071373938),(588,50582836740113),(589,1597473),(590,35737819283481),(591,16846184635),(592,138003944398963),(593,4888630233699023941165148749873286),(594,132505043869831),(596,4612167953620597694495),(597,453131393597983050157349142554),(603,36574396877382818128584736),(604,113262784274447),(605,1040432681274720431),(606,16845856882),(607,549708249223172612046008352799),(608,1058442681200550027),(611,1116959785515597854),(612,1925234),(623,14899699826),(625,927845439637143580),(626,37783433377478933802876977),(627,36876591438802726049742880),(628,535990485312413728),(629,508967238281003056),(630,508967238280806448),(631,508967238012370992),(633,1826939),(635,1085496168627699853),(636,131957100691567),(638,596754201993319784273983955086),(641,360331405596942367),(642,552183524100896284628149649486),(643,1126024165750882418),(644,737313),(645,927820695256694815),(646,68727597850734),(647,8855473085557649621050),(648,138003944464498),(649,85214298890254),(650,563017029134057498),(651,8670969627573507973259),(652,6241869888),(653,619028659481759488027449835654),(654,1053955570690605120),(655,67078330368055),(658,122060086124691),(659,136905641074802),(660,16712114290),(661,1035913683047817277),(663,136355885252723),(670,68727396483163),(672,69517404051404735983771680),(673,80273610948641),(674,8670987650768647446703),(675,136903694426226),(676,309521886523369747656193867807),(677,545000433883349080),(678,545000433883349048),(679,545000433883217976),(680,544992736429408312),(682,66528171901019),(684,136904768544919),(687,8486506642051957571611),(689,7526992244335807979656),(691,126456051982451),(693,16846250098),(694,15704481907),(695,8634008573885799587975),(696,569490201357028887910840393760),(697,15705071739),(698,9150639003486109786144),(699,414381199000559647),(700,563017030879117372),(701,138004414283891),(703,292766965087731744),(704,136347428741184),(705,5387097863744825597983),(706,1017928977057505394),(707,113811735560327),(708,114363102478478),(709,4612167954171159003215),(710,999917878760751219),(711,74962034730071763123617905),(712,123),(713,78617229123610),(716,9187564043225643262066),(718,914281307998478367),(719,64878367432783),(720,72846488431799445993488416),(721,11677851755),(722,508963937866752047),(723,67077927714871),(726,1040453574210429043),(727,563017031550378087),(728,70730683843130790551601290),(729,770182610449481754),(730,8486434621845811880075),(731,8486475147094625820822),(732,549505682912428097),(733,837755294745616398),(734,1121528813870055600),(735,136903694671986),(736,1751918947952836614),(737,563012083009683516),(739,1823976541990764550),(740,1841990940500246534),(741,1842027226129039394),(742,122059884716167),(743,9150666051479267909839),(744,932341891634348167),(745,74962256311735308865028210),(746,62128581632032),(747,16107044897),(748,1769969634775760968),(749,136903090839667),(750,5756032719926558195740),(751,1328616868608802850),(752,3350823),(753,1917051),(754,67077793439799),(755,302093943761135730210118164512),(757,1040455772629549230),(758,16778813554),(759,80273610948638),(760,14026473504),(761,3187015),(762,69521425910033900995919987),(763,1116992771334193216),(764,1824012830304206920),(765,100617059246215),(766,1035908187906162790),(767,137454121795698),(768,64878367170607),(769,1117024664487215270),(771,101709188136992),(772,36271464338120168576712728),(773,100063678767134),(774,1126036811208384626),(775,1080944184179867760),(776,702641815480746012),(777,1117005965272440910),(778,66526359715872),(780,1625854446699905096),(781,8634076139426088837262),(782,14564114486),(783,33853944816845430664527916),(784,68727396483131),(785,1053922586415644778),(786,121510599155912),(787,9187564043224904753297),(788,1080966172600033338),(789,544971292731129894),(790,409863304178294798),(791,8855477611153214087283),(792,9187564034977158324398),(794,64878568759355),(795,4706091023749888645600505817677939),(799,113257348980766),(800,3948013091778883608607),(801,128656685785152),(803,126457662529600),(807,9150404751430273728542),(810,1117005967486820430),(812,20771662175346898966231294447360548936),(816,4243043903368260214809),(822,67078330368103),(827,136354877857907),(828,1080963973576777782),(829,414381198463688735),(832,8855473050372807721070),(834,1116994974383554617),(835,9150666051479267827827),(836,1035941171979771982),(837,12483256435),(838,102262836715584),(842,127001244287006),(846,8634076139426088599690),(850,1117005967487270944),(853,113809520910451),(860,102262836715550),(863,1040434330541809778),(864,119311172780147),(865,1121528813870317682),(866,62128313196576),(867,544971293066715168),(868,127007485812883),(869,131955220693103),(870,569519521424211857348624973939),(871,594267438519785069531676008473),(872,9150666051479267909830),(873,4868350295743324740861199970140215),(874,1007731),(875,1121512318041210995),(876,6899906522572792053874),(879,128657760141427),(883,17594266632214),(887,544971293066723360),(891,1040445325658185842),(899,68725584298016),(909,43432789884945),(912,15704342621),(914,1747451636638908488),(919,4169459615996366561327),(920,67077927714919),(921,127008559784000),(923,66524816048153),(930,1058449279075877039),(937,67078129016911),(943,1040455772025577647),(946,1053968768856678506),(947,14942272545964605792262),(948,14942074387581001416719),(952,50029859676182),(955,1067421839351578684),(958,9261238384991253782554),(959,1121524965713756271),(961,131951059410991),(962,109408990912586),(963,131956832059503),(964,121510599205058),(965,131956831797359),(966,50029859676174),(967,1117019161626460249),(968,67078330392679),(969,8670969628123867521163),(970,14026506272),(971,8670969627573977735313),(972,9150422813657874776121),(973,119310703411353),(974,1053955574985515066),(975,48383880863775),(976,1035930175721955355),(977,8855491059272215289915),(978,4058765613814977445902),(979,544971293066526745),(980,1080992567254794358),(981,83015275634714),(982,128658296397854),(983,1053968770467315830),(984,118761216139399),(985,119311240405195),(986,8191331766408306016398),(987,954878033860771985),(988,124807120625834),(989,828762948495417479),(990,508942495779250208),(991,75264524655623515695079595),(992,1040445323443585139),(993,999911280751091847),(994,12483256427),(995,1532018),(996,132505983885488),(997,68725584363552),(998,136354878374007),(999,9187455929892188864646),(1000,797195961876471822),(1001,8855491099954145361978),(1002,579425459811472525947106091129),(1003,1053968764830138415),(1004,12282355847),(1005,8892384612848361922736),(1006,136904768413849),(1007,136904768544951),(1008,114907085996064),(1009,1425454),(1010,932325396812185633),(1011,5276264236777292029994),(1012,562985691509096479),(1013,1117019159613300846),(1014,136904768422041),(1015,6863008513778348687386),(1016,72846414604324297063653515),(1017,1035927978041565294),(1018,136351656632410),(1019,80273610948698),(1020,707150362641645626),(1021,80273610948732),(1022,80273610948672),(1023,837749804301860922),(1024,9150639005139538362400),(1025,127007553347786),(1026,1040432131049119914),(1027,1117005969500332110),(1028,128655343665262),(1029,819735405792378934),(1030,1040432131183337622),(1031,136905573728409),(1032,128655343706142),(1033,563016481593065532),(1034,83015275634702),(1035,136347428249630),(1036,1015841),(1037,131955220668446),(1038,131955220668480),(1039,127001982623774),(1040,1035941172315373683),(1041,7600621551206669877280),(1042,1058448728581857446),(1043,14899765398),(1044,7718420583),(1045,6789226075715606405146),(1046,297137347494842347175700660264),(1047,136351656632384),(1048,131949717741647),(1049,97311141593120),(1050,45943682443676308497227800),(1051,67078128984143),(1052,1035941172181123102),(1053,122607827943471),(1054,1053955570690605103),(1055,15704998011),(1056,6419876808651683659807),(1057,12482723873),(1058,927809701147492399),(1059,1040432130981970062),(1060,126457662529566),(1061,128656685785118),(1062,64878904205359),(1063,1053928081825734717),(1064,113257147269167),(1065,113261375512640),(1066,36876185511350615042121759),(1067,15503745190),(1068,1121524414145224734),(1069,941311152100073542),(1070,35667554695511681882382361),(1071,999881590447358086),(1072,927821796849270862),(1073,69520835186334842606714912),(1074,102262501171310),(1075,932347939015483531),(1076,6161707942969434431502),(1077,999917878827737235),(1078,409860003831472150),(1079,126457662636143),(1080,72542411883648704261316639),(1084,132505715417264),(1085,72543740508641409404895374),(1086,131957100232815),(1087,72544220182542367950495883),(1089,128656685785178),(1090,8523395675534191108231),(1092,517946946456313882),(1093,113262180548635),(1095,137451504345242),(1098,119311173279886),(1099,1121528813870375063),(1100,136347294523422),(1102,309521886523486868735772811319),(1103,53199193063047703353057306),(1106,136351656902713),(1107,1085484072456282306),(1109,1126029114626760843),(1110,126456051982426),(1111,9224430507023834407051),(1115,96216797241383),(1116,1058448728581857422),(1118,517946396499173414),(1120,136352528539703),(1122,4353724365611158724633),(1123,4464643520833666670617),(1124,14497112087),(1126,7969714102104837218440),(1127,4612194984014522097711),(1128,127007486197902),(1130,1053944579600900150),(1133,68725584248858),(1134,1121528813870399686),(1135,837728358858350635),(1136,16712007896),(1138,16643981345),(1139,1130512370671730834),(1140,122059751022787),(1141,684627416971264024),(1142,8634004035095021223962),(1144,131955220422686),(1146,136905372786883),(1147,131953878589552),(1148,102816686727315),(1151,101167351906451),(1153,8892389111500119351435),(1155,4353683833214512390166),(1159,9003002016999626956948),(1160,14899937475),(1161,1080966172666748955),(1162,1121528813870252208),(1163,136354877857856),(1164,16712007869),(1165,4612167953620597465117),(1166,1085496168627806416),(1171,131957033476281),(1173,127007687565462),(1178,74961592125354319019557047),(1181,37783396511001936975593504),(1182,481935193209561105),(1184,563014832191553595),(1186,13624279181),(1187,1035941176207663182),(1189,126457662529626),(1191,15772401851),(1192,9224457533572756660429),(1193,136904701403248),(1196,79173159346191),(1202,127005875363990),(1204,137451504222362),(1205,74960263689511699854344224),(1206,55616491349509745386070151),(1207,684615866796924958),(1208,1085463728873414795),(1210,1080913392954646575),(1213,6457018031068129837089),(1214,37783433278374451018612767),(1219,508967236334567438),(1220,508966136822898735),(1224,1049465170840576134),(1225,1035927981665935530),(1228,116010826260627),(1231,9150666051479267770566),(1232,1121530463808970968),(1234,8855491099955487432747),(1235,1121523863920246935),(1236,75264155599128906498711686),(1237,9150670554527931367600),(1239,100061799997494),(1243,136351656673399),(1245,1121528814205984976),(1248,6862873411290910900256),(1251,563012083009781840),(1252,549489738181656602),(1259,562985691509030944),(1263,927827290380312637),(1264,1053955574717079606),(1267,123617277192009961460531234),(1269,896275155826376783),(1270,1040432681274515591),(1271,102264984453263),(1274,37783433413509929845137437),(1276,1080966174814240798),(1279,927843781712404495),(1280,1040453573807358087),(1281,4501523500381562552346),(1284,52896777248758362060087318),(1285,4612231017210325770269),(1286,508942496047685664),(1287,136903694672038),(1288,7158129430352400441490),(1289,107212048482320),(1290,15571148995),(1293,1053968764628787306),(1294,8855495625551522644155),(1297,1117006520397512823),(1299,1035941176476033082),(1305,1040428282691068039),(1306,8670969628123868012742),(1308,1080992568865407094),(1313,1116992773347090489),(1315,12282282134),(1318,37783396511001387219771424),(1320,136903761952962),(1321,119302380855327),(1322,563016479981961241),(1323,1040453574210281607),(1324,136905372664009),(1326,1121508470824648888),(1327,873801142584434822),(1334,12349530259),(1335,873799495061684358),(1336,1117005969499996217),(1337,932325396946477102),(1341,127558852821199),(1343,579423041480217957366827696266),(1344,14966014030),(1346,75264524655613069059784898),(1348,12214575158),(1352,8188248174),(1353,1116994974384054330),(1355,14905419607257471377442),(1358,119309226336310),(1359,12214255649),(1360,927841586246377526),(1363,1085463728873414798),(1365,5608098461223139672095),(1367,8486322025257252274310),(1369,896312544523829383),(1371,1085463728604979342),(1377,409860004838105105),(1378,66496823744058005826723980),(1381,6174736416),(1383,481918149437308975),(1387,1121528264047395016),(1388,999917877820973194),(1389,1040445325121503367),(1391,131955220496465),(1392,873796744135131270),(1393,8486502188486216564870),(1397,1040432681274695830),(1399,8523413684433464967302),(1401,75566534713553545852207242),(1402,127008761307302),(1403,1117019163639890030),(1408,127008760782983),(1409,1245217),(1414,5906104352),(1415,1179681),(1418,75565021909394468820607146),(1421,132506856521904),(1422,65289410557456870878118033),(1423,563008783400951834),(1424,137451504345258),(1425,1117024661198004336),(1429,136349643128921),(1432,100617260753031),(1433,8670987641421523443850),(1435,4612235521359776063547),(1442,792711609139134497),(1444,9261310487122358526118),(1447,828762948562706567),(1450,837749804301860987),(1452,134705141211275),(1453,932325396946477086),(1458,1080966174814453792),(1463,761886),(1465,101167352037529),(1466,129208119345182),(1469,129200737411102),(1471,1080977172481056822),(1472,508963937866612783),(1473,62266394888008314709786656),(1475,7969822190145430036616),(1476,927841582420713487),(1477,122059683815566),(1479,4612235521359776063548),(1481,4058576456583313965070),(1482,999912930488664206),(1484,37783433413509929778028603),(1489,1053944579198673062),(1490,549472143847800858),(1491,8486502186283435081811),(1492,8634112134683976319087),(1493,128658296397871),(1495,990895282450432033),(1496,1117024661197946937),(1497,1121530463808970936),(1498,932341339932188702),(1499,101167352037523),(1500,136904768413846),(1502,819740354534367366),(1503,12483256384),(1507,9150666051479267631279),(1508,72544183090809514660061227),(1509,563012083009675324),(1514,102816686727318),(1515,1035930181091385402),(1518,842273747042017419),(1522,102816686727334),(1523,9187564043226314096814),(1527,486447588594638895),(1528,481918149437243418),(1529,3948017612972643278879),(1530,96768767647783),(1532,8633895950355312115766),(1533,128655343706227),(1534,122608029384762),(1536,8633913996085943459883),(1540,44130884320813096521424910),(1542,15704342561),(1545,4612194984015327404091),(1548,106662896787594),(1549,136901614035083),(1551,355810761995763743),(1558,128656685785135),(1563,644064778452729887),(1567,842269899086766219),(1570,932345739992227975),(1574,562985691509096480),(1578,131957100494959),(1579,4612230989720387510304),(1585,119305400967200),(1589,4612194960923368480800),(1592,851243555451494426),(1594,355810211233259542),(1595,563016481593057340),(1596,4685689757393031021134186086137887),(1604,3357663238224448061471),(1606,3947959051882494025745),(1607,16643981405),(1608,136347495628832),(1611,5313225305311360188446),(1612,8228094636420488208523),(1614,68727262109756),(1620,102260823253050),(1621,563012081935835168),(1631,9187527987483609186358),(1633,126457662529583),(1637,1121528813870317752),(1641,9664438288),(1643,102262903136283),(1645,131955220668463),(1648,1117019163908300858),(1649,124806851911818),(1656,66498483964537087903039633),(1659,136905372786841),(1665,1053944575707963435),(1669,1080990362393010288),(1676,5905842206),(1689,1080993118353318063),(1690,1040432681274704047),(1692,128658296504431),(1693,644064778855604255),(1696,1053968769125048378),(1697,1053968767111782428),(1698,128658296397914),(1700,79172421263441),(1701,126452226637917),(1705,13825064993),(1706,15435874337),(1708,680086977596620831),(1712,999912929817378960),(1713,1080990366889271354),(1714,1117024664419237999),(1717,12483256353),(1728,8855473063568490938479),(1734,128658296397888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577777 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c0a08cc8df0e2d 0x133c30740f381e6 0x11042ff425390c2 0xe1c442854284cf) (w 0x3a401445019206 0x145c2a1802b0322 0x1f8c07982cd05fa 0x2c3c28085d709a2)) (q (w 0x14042eb84d114e6 0x1d44bd40f3961e 0x81c260854280eb 0x1f8c58784cf0bae) (w 0x28cc0798d5309ba 0x133c3f185d7040e 0x2c3c0798d5309ba 0xb362168a9e81e7))) (q (q (w 0x1494280c0f91521 0x2c0c28488190ad2 0x12bc23281e68b8b 0x149410885a90b66) (w 0xf9c1cd83d1087e 0x81c6068b0301ca 0x47454f8b0f0bae 0x2064151869302d6)) (q (w 0x13746aa8c0d0fc6 0x142426c84cf09aa 0xbb40058351065a 0x150a196cd6b1086) (w 0x52c05080a300a2 0x2c3c03a81651606 0x16ce0dc8aee88cb 0x442f6856b0389)))) (q (q (q (w 0x1ffc0df842c838b 0x2344391442d8022 0x11b40f1842d09aa 0x4416d82d90892) (w 0x209a326c1c70c46 0xc5c3fb416f82de 0x148c0b785a9094e 0x94c47a87350ff6)) (q (w 0x19340c081e311a2 0x844577846d085a 0xb6422482410a72 0x440df87ff05b6) (w 0x3ac1d4886c82df 0x6fe42f85ef01aa 0x71c57985a90fee 0x11240b786e10ebe))) (q (q (w 0x1ffc00882db05b2 0x12e40ed416f838a 0x444447882a838b 0x17bc02987f7024e) (w 0x70c0b782170afa 0x4422482d90ebe 0x9d411f40538c22 0x2954475412781a2)) (q (w 0x14bc3fd81270752 0x287417388f50e6a 0x14c15782970ff2 0x1d7c0e1857d042e) (w 0xb6c16c84490db2 0x5bc13e801105ca 0x49e1b0872280a7 0x70e39a88c10535))))) (q (q (q (q (w 0x271c2cf8369024d 0xc29c81c312a6 0x49e31182db05b2 0x70e25e821f0a0d) (w 0x21840e185390b3d 0x11bc0f181271716 0x2bbc50a846d0c46 0xb6416e84490b66)) (q (w 0x14c405816f0022 0x71a029c7fb0fee 0x1594548412795e6 0x1f8c26d820282df) (w 0x70e02985fd0a6e 0x71e2b584bd038d 0x202c0c284db0389 0x1b640d383510fc6))) (q (q (w 0x4416d81c7024e 0x14c2fe81c30892 0x69c04a8b8a830b 0x71c09386d91016) (w 0x17f40e1844905b6 0x61439187e300a6 0x2560e180030022 0x18d40ac81bf0dc1)) (q (w 0xc02987ff0fee 0x49e00184df0022 0x4416e84490bfd 0x14c0938ba90ad6) (w 0x56615e8726824f 0x5b402d8079161e 0xb645d481b90ffe 0x1c8c2f7805305b6)))) (q (q (q (w 0x49a0c2c0950022 0x61402985fd1052 0x61626c8828824f 0x6fe02985fd024e) (w 0x14c2fe8837024d 0x2d5421c8572824f 0x2560088095024e 0x1b6406a886d0ffd)) (q (w 0x25429d86e1104e 0x14c2fe81bf0006 0x4434b80110fee 0x2cc400780538a86) (w 0x99416740958866 0x6fe0f78693024f 0x18c20e1c49d0d1d 0x195c24a81c3037e))) (q (q (w 0x18cc10380010d26 0x12341eb837111e2 0x7bc21586991596 0x70e57587e2837f) (w 0x2a420dfcb6f037d 0x8ac04a41c5848e 0x63c69a81bb038f 0x14dc29e421f900a)) (q (w 0x109c52889a08537 0x226459b869285cb 0x8dc3a2869105ca 0x6fc34b84f30466) (w 0xc5e00186a916de 0xb1e14e8745058d 0xd8635488991939 0xb1c1b088590761)))))) (q (q (q (q (q (w 0x14c404f42c7862e 0xc5e5b7848c813f 0xc5c1b4891511e1 0x27c35385370d3e) (w 0x10ac00184f3037e 0x27e354869b0a7a 0x206c26e82c70fc5 0x1aa404f88491096)) (q (w 0x1a5c34d8699037e 0x16204fc42b0006 0x107464e81c10546 0x156c3f683d70a42) (w 0x10ac2de809f0ac2 0x4741a9870e80b3 0x18a45fe41bf8546 0xa743a281bf0383))) (q (q (w 0xb1e66d87e318aa 0xc5e2a284611049 0x1d0c272831d0e1d 0xc5c0e0811d06a6) (w 0x336c3f18059058e 0x13cc21585bd18aa 0x280a02cc59b013e 0x4744c986e3034e)) (q (w 0xc5e2d488ae858f 0x1c8c1638b4f14dd 0x2ccc513811d06a6 0x111466187e3062e) (w 0x10ac001805906fa 0x1d3202cc09f09e6 0x133c26c87510b7a 0x16621580590e76)))) (q (q (q (w 0xb1e39d84cf0ea1 0x1641b0c8310e91 0x164437842b0b7a 0x1fa451340598856) (w 0x21bc18b8b330c8e 0xdf42228cc30fc6 0x1e5448a43a984ca 0xc04f80590752)) (q (w 0x217433143a98856 0x70408e83530dc6 0x9dc119827b0e8a 0x1f8c62a82650b36) (w 0x1641d482c719b6 0x27c279842b0006 0x20c4215809880b3 0xea621582c70816))) (q (q (w 0x13646a543b180b2 0xb92213c09910de 0x109c2de88f5046e 0x16602c842b0762) (w 0x2621d8c4dd0131 0x10b6163840b1062 0x6e4590821b0ab9 0xea462a85a9083a)) (q (w 0x10ce2158cdb0fc6 0xd4c38789d70e91 0x70221cc1ef023a 0xb1c1d484390866) (w 0x16404f84f30856 0x157420e837c8753 0x10ac1d4821b07e2 0x10ac3878127083b))))) (q (q (q (q (w 0x1b8a093c05903de 0x330c2408bb90582 0x330c33188970fc6 0xd4c09387e30002) (w 0xea404f84f30856 0x2ecc66187e2824f 0x138c14b8231083a 0x16a421583a9111e)) (q (w 0xdf415786368583 0x81c0dc85dd0efe 0xb044b484dd0fc6 0x16a4093810d0222) (w 0xea404f842b0006 0x2e4235412780b2 0xfc2160c3bf14a2 0x208a10dc3a90436))) (q (q (w 0x289c08e886f06a6 0x13cc21581270436 0x16602c81ef013e 0x1d341f884810581) (w 0x1cec26e84d90fc6 0x10ac2d487271106 0x119c05c8446824f 0xfc41df8a5108d6)) (q (w 0x120447a80030b52 0x86e21583b08173 0x86c3f180b9084d 0x10ac1d4812700b2) (w 0x259407586a480b3 0x1b92093c0590856 0x4743aa87110566 0x18ac45b82888437)))) (q (q (q (w 0x16c21b841f0422 0x14641a942c1828a 0xb0438787110753 0x218c323421b8436) (w 0x10ac001821b024e 0x49e02c809f09e6 0x86e0c783cb12c9 0x49e0f78207024d)) (q (w 0xb063878a71059d 0x7bc160842d06a5 0x16409382c7023a 0xec621584f3013e) (w 0x2594124c24919c5 0x31541d8818f178e 0x16421581270f0e 0x9f42cd81a8824f))) (q (q (w 0xf2e10888c68763 0x1d1c1d887330dc6 0x426e8cc30cc6 0xc09383b18fc6) (w 0x1642cd809f0856 0x166c1d88002824f 0x195413881fe8763 0x1d1c2cd841d8cc6)) (q (w 0xa2c1be441f8e1e 0x34ec0f581e9031e 0x1c8c540870f083e 0x16409383b10006) (w 0xd4a145c42b013e 0x107e26c874d084e 0x107c0c7859303d5 0x16409383b10516))))))) (q (q (q (q (q (q (w 0xa2e21584f3013e 0x220c26c821f0e99 0x9f4145811d1116 0x27c02c81270762) (w 0xa8c377428b8856 0x1c441358cd7083f 0x9f408e87550dca 0x1c440cf888884fb)) (q (w 0x2fd4144419f8dca 0x84438f82898c56 0x9f40cf83530816 0x49c27983b10516) (w 0x10ac001809f00b2 0xd4c20586f3191e 0x164145827d033e 0x67e00184f3013e))) (q (q (w 0x8443a382890e1d 0xa2c13e819f0dc6 0x10ac00181270762 0x49e02c809f09e6) (w 0x138c33e83b5052d 0x29c41eb81fe833f 0x1d1c18c81710206 0x1bc01b84008207)) (q (w 0x198c06481030112 0x514373803101aa 0x166c04f84f30006 0x9040e786b100b2) (w 0x29c540840d025e 0x37c3b840318856 0x1c8c04f848b0062 0x10ac0938bfd1502)))) (q (q (q (w 0xde363842e8063 0xc458a406f853a 0x10c42a28c5500de 0x1d1c39180030b52) (w 0x4bc0938bfd00b2 0x1b1c38740318856 0xc42238745053a 0x10ac02c87470006)) (q (w 0xdf2018c12717fa 0x2ff4120803108f6 0x67a018c42b024e 0xdf4218848b043a) (w 0x138c3a28b15088e 0x2ff439185a90062 0xc62158003024e 0xa5c218821d0915))) (q (q (w 0xabc223837d162a 0x434088867d0756 0xc54087230b52 0x85c04a406f8856) (w 0x226402818f036e 0xdf422283171665 0xc43718089014f 0x27c215800300de)) (q (w 0x1c3a018c12717fa 0x198c32a81ff04e2 0xc3a380310002 0xc602c859b0856) (w 0x1f8c1a9810d0459 0x27d43ab406f89ba 0x1054037867f0e22 0x1f8c45c815b0756))))) (q (q (q (q (w 0x54c341406f89ba 0x22626a82af04b2 0x43452f836306a5 0x2c54245821d052e) (w 0x220c39584310112 0x13cc2d4806f088e 0x1f8c26a8059013e 0x10ac001803109ba)) (q (w 0x1f8c2158003014e 0x1532037c03109ba 0xaa4053c2cf0346 0x153c38583dd171e) (w 0x133c2cd86f50d0a 0x32638486ad09b2 0xd4c064852319ad 0x87c65487090dfa))) (q (q (w 0x1bc37e8a270f3a 0xc01884dd0fc6 0x16404f84f30856 0x32a424c4031824e) (w 0x13743f182070c76 0x1be0e086fd0df6 0x177404484310a35 0x25a40dc84470e56)) (q (w 0x135400185a9040e 0x43426e87e302a6 0x49c03784f306a6 0x226018842b013e) (w 0x2bc044822d18a9 0x49c018806f0006 0x13743f184d90856 0x2262798353021a)))) (q (q (q (w 0x2cc40cf8a0b0e91 0x1bc00185a9042e 0x1643a381270062 0x1072057c42b0e1e) (w 0x166c00180af0002 0x22438780590e8e 0x7bc16040af8856 0x10ac02c80890062)) (q (w 0x43438d4059815e 0x81c0dc864512d2 0x1cec16384dd0fc6 0x1bc2d480591106) (w 0x10ac04f81270062 0x25a4030851280b3 0x1f8c10381b90c8a 0x220c39d82c709ba))) (q (q (w 0x25a44ac85128113 0x13743f1840b0372 0x22402c82070e42 0x27c018812700de) (w 0x1f8c26a85a90856 0x164215842d09ba 0xc621580590132 0x1d2202cc6131521)) (q (w 0x2e4309406f8a7a 0xc4001806f0d12 0x2a42037c42b1502 0x111c10d408989e6) (w 0xc34485390dc6 0x92457540af8856 0x63c057821b04ee 0x1a2429c86130dc6)))))) (q (q (q (q (q (w 0x1bc548842b0006 0xb3a037c03109e6 0xa7c54b817f04de 0x1b8c41d86b10e7a) (w 0x198c37d8a910a72 0xc27980310002 0x12ac215806f0fc6 0x1ac406a80d70ed2)) (q (w 0x2a4429c86e31076 0x433186fb1116 0x10ac00184f30062 0x1b9c03787e3013e) (w 0xaf4215809f1116 0x10ac540809f0df6 0x23e40c98504815f 0x2bc215827717ca))) (q (q (w 0x2d641e0855c8173 0x23e40c9886117aa 0x2be21580af17ca 0x2bc13289df0595) (w 0x1bc3f1883b0172 0x20a439f40af8856 0xc400180af0173 0x16e43a340af8856)) (q (w 0xc41d80af0c26 0x1bc3f1803109e6 0x169c371406f8856 0x13cc215800300de) (w 0xf04507406f8062 0x32608b85c0815f 0x2ee2044c0310111 0x1e04081c481112e)))) (q (q (q (w 0xc29885370eda 0x1b1404487cb0ef6 0xfec0a2412780de 0x4be1b78359091a) (w 0x54e1ab833909d9 0x54c0be82f509dd 0x17642f9861705a2 0xf6c205840906e6)) (q (w 0x4bc035836f07be 0x1b9a0a9c36f091a 0x1234204815b85a6 0x7ac0c786b50abe) (w 0x1ac3f1815303de 0x4bc02d806d00ce 0x4be298853706de 0xd6c204806702b5))) (q (q (w 0x54c08d80c882a7 0xf7c1b985f305a2 0x1ac06c81468193 0x1bc04485370192) (w 0x49c001809f0062 0x326246840b0d7a 0x120c19f84730dcd 0x1bc09380c906d6)) (q (w 0x34d43f14153813e 0x1724035814682b7 0x54c08d811708e6 0x3241b58483013e) (w 0x1aea064c12700de 0x32435b86b50206 0xc404f8127025e 0x224298853700de))))) (q (q (q (q (w 0x32fc47040c98006 0x1bc4d785d4822f 0x32415c861d022e 0xc04485370a72) (w 0x63c0578aea8193 0x2be0578260822f 0x12041518a0d0ea1 0x9dc5ea8bb90dfa)) (q (w 0x225c4ba8c1e8237 0x1ccc05781810236 0x1bc13b81170fc6 0x1d343aa8757013e) (w 0x14e429b80c90dca 0x27e00180890a62 0x11343a582090ec5 0x27e279809f089e))) (q (q (w 0x2be0008279022d 0x19c465581030cd5 0x27c03780af0cca 0x3264148666815f) (w 0x26441e889990dad 0x9e43dd87ed07da 0x2bc064800101d6 0x27c018842b0006)) (q (w 0x53c56f835a815f 0x1c4408e86f48193 0x13cc1218a908207 0x259208bc0af0062) (w 0x45c000811b81d6 0x19942aa866e822f 0xc400180af022e 0x169c32d40af813e)))) (q (q (q (w 0xc29c8a88822f 0x2260578089091a 0x203c37985210411 0x12c437284f304f6) (w 0x81c24386ed09f6 0xc404f81170002 0xdc431c800309e6 0x2241b786ed06d2)) (q (w 0xc2d380af00de 0xa5a018c03109e6 0x1c2d4821d023e 0x7745a2406f8062) (w 0xefc3cd802900aa 0xac08083031642 0x150c12680d101d2 0x16a4587807502ca))) (q (q (w 0x1bc00080310296 0xa464c81648053 0xc0a014c0010062 0x712037c0e90056) (w 0x133c27980030252 0x354c58782070bae 0x1a5c018842b0002 0x1a7c29b81d680eb)) (q (w 0x7b42d3868f031e 0xc03a803f00e2 0x133c0b280d109e6 0x354c58782070bae) (w 0xfe018842b0002 0x133c01f815f0a01 0x354c27982070bae 0xc40008b0f0856)))))))) (q (q (q (q (q (q (q (w 0x8dc1db82ee807f 0x3043cd8105163a 0xf409d805500eb 0x2c3c014814b016a) (w 0x11dc386816501a2 0xcb42e240898062 0x1f241d085d6813f 0x2064142809f05de)) (q (w 0x13cc0378b1d0a86 0xfc5878d530296 0x142408e816501a2 0x2a7c108847701f2) (w 0x10ac001870d0252 0x22401480011086 0x175a04fc03102be 0x27c22e80af83ae))) (q (q (w 0x57c07c870d0112 0xc42158d5309e6 0x204c4724089807e 0xecc07284a305ca) (w 0x105c15185ef0736 0x11743e4881900de 0x210c587814b0006 0x1a4c34b803f0052)) (q (w 0x10ac20280310112 0xc46a984f3015e 0x434b8129048e 0x27e21580030112) (w 0x4ec02a80e500e9 0x1a5c04f80b5007a 0xa40a580d10112 0xa60188b0f02ca)))) (q (q (q (w 0xd0c01680d305dd 0x11945a28137175e 0x2c028807106ea 0x2c3c01f8029001a) (w 0x4018814b02ca 0xa640988188003 0x222454f403f91ca 0x206463b88e480eb)) (q (w 0xa7411d8233101e 0xc400180010a12 0x2a42000c0311606 0x14e410140038682) (w 0x22607087e28063 0x169a04fc031153d 0x205c54840af8ad2 0x3e629c8864816b))) (q (q (w 0x16aa080c0011221 0x3a44b641178002 0x61c025801a823f 0x3c2c186968097) (w 0x2a7a093c009001a 0x338454841298a3e 0x4ee0a18a90825f 0x52c581806f161d)) (q (w 0x47c119814080df 0x1e6c02a814b01a2 0x1bc58781650012 0x1c00085cd02ce) (w 0x52c015809d00ee 0x594004879b00aa 0xae581806f161e 0x4e208fc6d50f51))))) (q (q (q (q (w 0x5940a5812d01a2 0xac3c48005068e 0x24037879b000e 0x1afc094412d9606) (w 0xfb447287911aaa 0x354c1c485d7099e 0xf9c0048b0f0f6e 0x4b4581802b00de)) (q (w 0x35543608a00825b 0x14242b48791025a 0x239407480071032 0xf9c1c485d707da) (w 0x245878b0300de 0xee2003c0010056 0xf5c00d402b81a2 0x3a6151833280df))) (q (q (w 0xe7a096c58f0f01 0xbb41a18347158a 0x34c1dc8542829f 0x53c177831110d6) (w 0x594003814b0002 0x54e58180eb161e 0x2394409850316dd 0x211c1c687e307e2)) (q (w 0xe7c4f7804905da 0x13240a980c10a86 0xda41518357181a 0xbc46a985091086) (w 0xc3c003830505b2 0xd5c60641538776 0x54e0a9881882cf 0xbc46a9885b0a11)))) (q (q (q (w 0x5f6267855482e3 0x5c460684c90bae 0xf9c1f6838911ca 0x40758153079e) (w 0x354c2848b0f1606 0xccc264415385b2 0xfb44728357181a 0xbc46a98b0306d2)) (q (w 0xe4c44e41719032 0x14d400083cf0992 0x67e2b582668327 0x210c0c983c901d2) (w 0x3a640c8a9f0a12 0x12042eb84cf0405 0xf240cf853911c2 0x5c407488e51aa6))) (q (q (w 0x54c54f88190546 0x1c18288430a12 0x3041cf4193861e 0xe34176814f829e) (w 0x64c1e784c907e2 0x52c00080e911ca 0x1c18281651606 0x20641518171061e)) (q (w 0x210c2848153153e 0x354c284836902ce 0x133c2eb40e985e2 0x5c600083d482a7) (w 0x2c0c1f6851f11c9 0x67e4b287e28327 0x303419184b317de 0x2a7c40c85090992)))))) (q (q (q (q (q (w 0x175c3c88d550326 0x53c58183ed11ca 0xe240b2814b02e2 0x2c0c3cd83e7161e) (w 0x53c0758128829f 0x23940748d531086 0xe240a98b0307da 0x2c0c1f38d53161e)) (q (w 0x35540798c0c829f 0x354c00084d909aa 0x41cc83cc82a7 0x70600083288347) (w 0x2a7a018c0310345 0x71658181c1066a 0x25e04b8c1b170d 0xc8c0cc84911819))) (q (q (w 0x434024840303ca 0x3dc1c68139068a 0x1c404b809b005a 0x1446a98b030296) (w 0x2a4204bcb0f02ca 0x162c34a409b82a6 0x25c3f140f796de 0x239440c80f70292)) (q (w 0x43c04d85350286 0x2a7c6a985090b1a 0x54c0e28b030382 0x35442180070a86) (w 0x53c1e6839307a6 0xc407480010936 0x53c0e08a9f02a6 0xc658180e90936)))) (q (q (q (w 0x53c01880e507a5 0x126c581800101d2 0xd0c19081388063 0x233458e808f05de) (w 0x31c072814b0002 0x1fbc281803a811f 0x25c1648166812f 0xda400382f1060a)) (q (w 0x1a4c0818d530a12 0xa7409c83eb0062 0x1e6c1a387890282 0x2c0c063814b0936) (w 0x4e406083d502ca 0x23c3cd8789068e 0x52c00080e5018e 0x126c58781651606))) (q (q (w 0x25e2c081d6811f 0x23b204dcb0307da 0x1e446aa40e98ba6 0x20bc0eb40f791ca) (w 0x3dc0748393126a 0x1a4c08180010136 0x354c01883890e32 0x2c0c1f683eb161e)) (q (w 0x7340b3409b8936 0x25c6a9850901d3 0xd1404d82f1060a 0xfac1f687b30f36) (w 0x1c646a98b0306d2 0xc424d8b0f0712 0x3ac1664097800e 0x133c000839f079e))))) (q (q (q (q (w 0xcec1a280e90e32 0xbc4187830505de 0x14244218b0306d2 0x2c3c1c480311aa6) (w 0x25c003808f0936 0x210c1d68818811f 0xe4c01886930a12 0x23c0008097079a)) (q (w 0x35543238730811f 0xf3c07587ee812f 0x2c0c00085770726 0x206204dc6931086) (w 0xf414e809b0816 0x1a4c08185090296 0x3cc2aa409b82ca 0xfc421288e5181a))) (q (q (w 0x1424000809b080a 0x190a04dc6930206 0x149404d40e981e6 0xf9c6a98001012e) (w 0x25e0b28b0301a6 0x3a4293882f0a79 0x20641db802501d6 0x7c1cc843f0a4a)) (q (w 0xbb41f3838d012e 0x1424018808f05d6 0x960008b0302ca 0x10fa018c4cd1521) (w 0x14ec29b8a9f01d6 0x25e01885d6811f 0x2c0c00d8d55011e 0xe6429380bc811f)))) (q (q (q (w 0x1edc3cd808e8137 0x2c3c24d8381070e 0x1f8a012c0251606 0x81c4d5408f80f2) (w 0x133426d85d70fc6 0x14cc0128b0f1522 0x150a05ecd5511ca 0xba401681b50ac6)) (q (w 0x1c0a58165017a 0x2a4205ec025161e 0x2c0a07bcc0d09a6 0x6146aa40bd817a) (w 0x14cc41b410f9aa6 0x2f46a988e51aaa 0x2c0c1f68546817b 0x31c13d81048293))) (q (q (w 0x8e20a7c3ed01ca 0x1e4c0278a850a5a 0x176c56b814f0a86 0x2c3c0b280070002) (w 0x52c58183ed0936 0x3ac04f414f8292 0xb42b1809f8bea 0x354c0b184d905d2)) (q (w 0x1c0008149029e 0xfb46aa8b0f02ca 0x27a0a4c14b1606 0x1b3204fc0070002) (w 0x31c2928ae3163a 0x354c26c809f01ca 0x2c3c0b280070002 0x27e58183ed1aaa))))))) (q (q (q (q (q (q (w 0xf3c17780c119e1 0x407280c70a4a 0x150c3c980f6829f 0x14dc04f85db029e) (w 0x2c3c0b280070002 0x2c0c1f68d550936 0x9405e814b0292 0x2f458183ed0a8e)) (q (w 0x3041198136813f 0x52c00083cf020a 0x175a05ec0c701ca 0x2742678087040e) (w 0x52c07f8a91014a 0x11bc2a540879aa6 0x29629883d709fe 0x292060c4cf0325))) (q (q (w 0x2a7c06085d7040e 0x148c1e18d5315d6 0x1432052c8e51032 0x21c05287e309ba) (w 0x2f41f688e50a62 0xcf41e18d53003e 0xbbc40c80550692 0x2c0078025000e)) (q (w 0x404f852501ca 0x2f61f58b1c810f 0x2fbc3f1843b0251 0x1354191834f0962) (w 0x2c1648c0d0662 0x1552060cd530a12 0x203403a40f789ba 0x354c06080f70fc6)))) (q (q (q (w 0xa74421850911ca 0xfb408680bf0d92 0x1540a781390282 0x52c05e82ef010e) (w 0x1494072800f004a 0x2c3c0638001013e 0x25c43f1407582ca 0x15841898a46810f)) (q (w 0x2a7c07581c104f2 0xfc1108889017b 0x7c2d684051086 0x27c00089110036) (w 0x210c1518509023a 0x3cc425403f9032 0x8841fb80bc817f 0xfc05f881311ca))) (q (q (w 0x101403a88430546 0x6c00f85ad1032 0xfe04f80011222 0xb3205ec55511c9) (w 0x3a405e88e1058a 0x403a801f007e 0x27c00d85091086 0x34c0178104807f)) (q (w 0x407583cf073e 0xfc03a81650296 0xf40868c70805f 0x210c0a580d10272) (w 0x1c03a854300a2 0x2a7c01f8b0f02ca 0x243c0d1402f805e 0x2fe10387e2817b))))) (q (q (q (q (w 0x30625884c517de 0x41405e82ef069e 0x3034191823b0466 0x274050847d005a) (w 0x66c01e89ef0092 0x2444012814b0272 0x354c28488430002 0x150c028809f0036)) (q (w 0x2c3c0b2800700ea 0x594068802f007e 0x5044f7828e805b 0x2c3c0b2814b175e) (w 0xf607b87e2805f 0x2c3c07d80ff014a 0x354c1f382ef0692 0x126c1f586250786))) (q (q (w 0xf201fc3ed11ca 0x7c01f809d00e2 0xbc31283c31aa6 0xfac04f80250296) (w 0xfb4472849b0a12 0x1c03a854300a2 0xbe0168b0f02ca 0x59401584050051)) (q (w 0x1f446064029961e 0xa400f847d06f2 0x11403889ef0fc6 0x9402d87e5008e) (w 0xfac1778843013e 0xfb4472849b07ce 0x59400380750a86 0xbc14e802d161e)))) (q (q (q (w 0xd3c19180c08057 0x7c264819b181a 0x2c3c0b280510a12 0x12c4061403d9aa6) (w 0x1440cd834e807f 0xa2022cb0f02ca 0xf401f80450266 0x27405080fd1032)) (q (w 0xbc14e802b05ee 0x150c17788e500a2 0x2c3c42185090936 0xf9c1f583ed02ca) (w 0x52c0008075005a 0x2c0c04f8025000e 0xabc09b4025802e 0x52c092802981a2))) (q (q (w 0xae0b28b03004a 0xac2a181230051 0x2c0c01280070296 0x874065402982ca) (w 0x3940638b1d05de 0x1542a1879b0246 0x2c3c24d802900a2 0x940038b0302ca)) (q (w 0xf4c44a83d4800f 0xc0453f40258002 0x12a014c005110a 0x15b4398402b986e) (w 0xbe20f86a8805b 0x1aa201ec1350fc5 0x2a4201fc84b0a1a 0x6a4429404593c2)))))) (q (q (q (q (q (w 0x3132023c59b0fc6 0xa8c225404984d2 0x15623785a480a3 0x1c6371891b0ce9) (w 0x1d606a81bb1411 0xc7204ecc570ead 0x48c244409f89ca 0x29655086e88143)) (q (w 0x2f634f80310d45 0x3063b584d30ee5 0x2a42061c4d30dd5 0x133437440c7829a) (w 0xbec54840cb8dda 0x34e06a84aa81a3 0x1dd2072c53d0e15 0x2a42074c77b0996))) (q (q (w 0xa8c32740f38216 0x177c0c440f78d26 0x3f60f487e281f7 0x3fe0ed8bc903b1) (w 0x1b9c082c0d512c9 0x1524378412586ee 0x22c092882f0de6 0xd340b28595082a)) (q (w 0x1f8c03685ba8117 0x22e1b681650116 0xaf402d8ab7086d 0x1c244208351031e) (w 0x14c415c875511ca 0x2e8a092c6d51522 0x1c0c49e863b040e 0x4741d2818f0992)))) (q (q (q (w 0x16c55b4129869a 0x63c38d863b028a 0x29344db41339526 0x2fca09ac82f0de2) (w 0x18455b864b19a6 0x63c264814500b6 0x4940948133026a 0x2443cd4129869a)) (q (w 0xc8c49e83fd0c76 0xa7407584c90e06 0x102c49d89c1003e 0xe9466b86f90e12) (w 0xd440868103023a 0x1b40a280010b2a 0x22c1a681290fc6 0x7e003836d024a))) (q (q (w 0x1bf415186070101 0x1084140408b8eae 0x6ac5c981f303e2 0x1f8c03684c90e9e) (w 0x24ec20884130116 0x1bf43fa87570546 0x1424388836d0eaa 0x1c2200fc125003e)) (q (w 0xfe43c040918aaa 0x79a092c71d0de2 0x81c2608d35038e 0x4140ae4129831e) (w 0x4a638181290c76 0xd4a099c0d5148d 0x4a209ac597191e 0x135426e87e310da))))) (q (q (q (q (w 0x41626e87e3020a 0x153c15483dd014d 0x1c2c291840b171e 0x1ab437a87090d0a) (w 0x166c2cb84e108a2 0x22f40ce80fa814f 0x9ac444829f059e 0x1af43b186f30422)) (q (w 0x166c2cb83530816 0xd4a07dc11d09ba 0x3ec1d441298816 0x414053811d026a) (w 0x1c00f859708a2 0x41608e8124814f 0x13243ce8c79060d 0x2002092c7e30076))) (q (q (w 0x13541a881250992 0x1c053801f09ba 0x1d543d38664814f 0x2edc03a8010824b) (w 0x1c9c13a85fb15d6 0x9c46264075831e 0x1bf43ab80750cca 0x27437240758eaa)) (q (w 0x1d5437e8075013b 0xa8c36386e4826b 0x220c28481348273 0x13743f180a70e22) (w 0x16400fc351003e 0x318c00d40598daa 0x4d62988781014f 0x16409a863501c9)))) (q (q (q (w 0x1b8c62b874880b3 0x39638786fb0e8e 0x1b9c3cd80db0cdd 0x222437141358e6a) (w 0x1d2402382a318f2 0x50638786fb1116 0x504053c0a70e15 0x1f8a0a4c01f00b2)) (q (w 0x5120a7c17518f2 0x259202fc38700be 0xbf43af851719c6 0x17c25f41538002) (w 0x4740a987e302ea 0x24aa02fc00105fa 0x18f41c98903020e 0x72c38f8ac30a2a))) (q (q (w 0x408e86d500be 0x5040a486df0b36 0x17e000801f00b2 0xf9c3cd88a71469) (w 0x439c867102a7 0x1c340a9865e82bb 0x2a741e5815d07f2 0x42cd801b05fa)) (q (w 0x18ac105871e82a7 0x2bd453d818108de 0xf5c54e84470422 0x474082801b02a6) (w 0x166c0a0805f0292 0x358202cc01f00b2 0x17e00088e9070e 0x53c3a480991275))))))))) (q (q (q (q (q (q (q (q (w 0x1c3c3a482a30e8e 0x39600f86fb01ca 0x25442f6831b0035 0x211a0a4c4410ad6) (w 0x3920a9c07b0c36 0x54c22440a7814e 0x54e000856f0ebe 0x57600082fd097d)) (q (w 0x229c1cc87ab1255 0x164072811d02ba 0x30dc5c54059814e 0x407280590df2) (w 0x403a86de80b3 0xf9c0418a3480eb 0xbf4092804b0f36 0xa8c00087270036))) (q (q (w 0x18043a740838dfa 0x14c403a87e30106 0x1d637e87570eaa 0x20e17e86f702a5) (w 0x22e39d80750115 0x1fdc5c984a500c5 0x1f8c1b2835d00b6 0x1bdc1eb87e10002)) (q (w 0x1d54388801b05fa 0x6ac0a4874f0b46 0x5243a7808b0fc6 0x1bf400f873b00ea) (w 0x1d5404e80590e22 0x1c02c86fd0e22 0x1c240be8704803f 0x179a02cc6fd0df6)))) (q (q (q (w 0x14c40eb406399b6 0x22e08d87e280eb 0xdbc36280631656 0x1cec3aa8751013b) (w 0x1d43bd40a78daa 0x32243f18c790f02 0x50454840758daa 0x1b5400f80750c26)) (q (w 0x16600f8059014e 0xae437d81d70e09 0x1de4267847e80eb 0x3ec2aa40a78572) (w 0x1b5400f8451014e 0x1b8c1fc8748814f 0x16403a811d014e 0x2a4203ac01f0daa))) (q (q (w 0x16415c8075058e 0x8202cc6d5003e 0x139c132879913da 0x134417d87e300de) (w 0x14c438286f90122 0x83469a40758e12 0x7c03a86fc8123 0x21ea03ac0590daa)) (q (w 0x338a053c0010b26 0x30dc0c388d10656 0x14c43aa8687088e 0x39603a8059003e) (w 0x139a07dc14f0ef5 0x994048411b80de 0x12842d540918236 0x244092c079108e))))) (q (q (q (q (w 0x80c26887e3178e 0x16436a801f01f6 0x1d600080e500ea 0x11c2048c0e50405) (w 0x63c071805b0266 0x13443f18bc7024a 0x7c03a87510122 0x1b4a03ac00100b2)) (q (w 0x1bb43828bb1186e 0x24603a8059003e 0x414037868509cd 0x16403a82b90122) (w 0x187400d40e38daa 0xae408d826b01cb 0x16436a809101c6 0x9ac08d409180ea))) (q (q (w 0x2443aa87510dca 0xae402c86d5003e 0x1cc307405980ea 0x166003805880eb) (w 0x24636a81d70e1d 0x12a071c1550c69 0x1b741e5865f0b26 0x1bd4081871101c6)) (q (w 0x160438c80070122 0x16600f80590e3a 0x4548822718a9 0x1f8c63c877a8123) (w 0x2a4459180e39912 0x1c1447b87510d96 0x41602c801f0e86 0x203430185110b55)))) (q (q (q (w 0x25aa092c001031e 0x18c3f1812501d6 0x165437d870906de 0x354644819e80c7) (w 0x18a099c86d024b 0x496031812510da 0x2ac10a85c70bd1 0x25943f180650c82)) (q (w 0x4c06a84c90e82 0x49435882bd10da 0x2a4a009c24100c6 0xe5c42a406390da) (w 0x101c03385c90c0a 0x1dcc191867b06b2 0x18c26480df01ba 0x16542cd86bb0de2))) (q (q (w 0x18e549880706de 0x3541eb878507a5 0xc8c362800110da 0x18c29a84c90dd6) (w 0x4e00988071526 0x1cec3aa809d0fe9 0x20fa009c5950026 0x4c04880638992)) (q (w 0x4e00f8059020a 0x1c8c37d82130895 0x16c06a802480cb 0x9617e82bd0dce) (w 0x1ffa033c7051226 0xd941ae863b00ee 0x1f8c2f3836906f6 0x1bdc36884410106)))))) (q (q (q (q (q (w 0x1644384801b05fa 0x1322048c0010b36 0x173c00d409d80b2 0x35402d81868157) (w 0x19c048845b0c5a 0x37600f80590026 0x5743f18369096d 0x24404e80dd0106)) (q (w 0x4c02c801f00ce 0x191403b87f680cf 0xda41bd835d06ca 0x20c00087e30bce) (w 0xbf437b86d10882 0x19c3aa87510036 0x164402c801f0b36 0x3ec38240678026))) (q (q (w 0x1324041808880ef 0x164402c801f00ee 0x2a4203bc0670026 0x1324063408981d2) (w 0x1dc033859100b2 0x2c0784067803e 0xa40c3804b0b62 0x29a014c00100f2)) (q (w 0x4d4378404b9446 0x5741b48381096e 0x2c8c02580290fc6 0x1fd408e801b1446) (w 0x288c00d86d10882 0x4c02c801f1526 0x7c068404b80ce 0x1de04e883f0096)))) (q (q (q (w 0x21ec06a807d0739 0x6c17e802910da 0x7c00081d30fc6 0x12c033801300b2) (w 0x24603b809d107e 0xf5c273802b1485 0x19c00980910036 0x1dc04e883f0096)) (q (w 0x19e22080aa8057 0xac033883f018d 0x16400f80130096 0x1c44644803a8027) (w 0x1c3c26785f70dea 0x7c0098719177e 0x40c0128710803f 0x7c00980258dea))) (q (q (w 0x1ddc2564013800e 0xdac209848c803f 0x12e241824a8057 0x1f8a02cc02b0b96) (w 0x19e43714067978e 0x2463af87e280ef 0x2760c78bb70021 0x29e5d8826b0259)) (q (w 0x31e3848d410431 0x1f5206ec0130fd5 0x30c37440df8002 0x3a633b850e8187) (w 0x3ee00087d9056d 0x6206ec6d501b9 0x289c43782a31026 0x6600980dd084e))))) (q (q (q (q (w 0xa8c4eb81ef113d 0x1d5408e82bd00b6 0x1f8c38487810d16 0x416009876b09b6) (w 0xf6427086590919 0x1a14205854f07ba 0x148c37f867701f6 0x1bf438084db0fc6)) (q (w 0x123c34580130e16 0x6c2092c0dd020a 0xf5c3be84af034e 0x4b633d8acb063e) (w 0x194c03c84a50225 0xf742fc817f0402 0x102420384790aa2 0x35415981ef025a))) (q (q (w 0x9ac444824f053e 0x1f8c07d86f30422 0x335c3b186bd09b6 0x19dc22287570eda) (w 0x374082868b0026 0xada089c1250032 0x4e2077c00101de 0x4c08980ef1732)) (q (w 0x6406e81050d16 0x1a2c0744019824a 0x1db4018877a81bb 0x2a42018c68b0cee) (w 0x2a42074c6771aca 0x19dc5cc80ef88ae 0x374018801301d2 0x6600c868b0026)))) (q (q (q (w 0x643c08d390431 0x30401640318026 0xb600980190ed6 0xdf45d580df0fc5) (w 0x30a06fca9101bb 0x37c54880e998ae 0x1a2c33b8031005a 0x660098019018e)) (q (w 0x1faa016c03504d9 0xc600c80130d1a 0x40a01ac0190e3d 0xc2430f40c78032) (w 0x8242468acb066e 0xa144e482a5072a 0x102c07d86dd0422 0x134c291868d0dea))) (q (q (w 0x1c5426d87e3099a 0x1c7401a80c70e22 0x6600980190062 0x1d32018c013025d) (w 0x6426440358cda 0xc6018883f018f 0x2bdc00082270ae9 0xc601880190026)) (q (w 0x1db206fc3af0fc5 0x18c00980310cda 0x15bc3f140318032 0x3ee069886c80c7) (w 0x47401882a3002e 0x5c57b87090eaa 0x5c09741058026 0x44c08e80348227))))))) (q (q (q (q (q (q (w 0xa8c07d4035802e 0x44c54885330e9a 0xc40828035002e 0x5c0098af70026) (w 0xd662287e28063 0x4c6a08019044d 0x34e207dc0010062 0x4c00c80310992)) (q (w 0x41615184188033 0x136c2b841138ad6 0x106437241258b36 0x30406e80e8825b) (w 0x640188013018e 0x363431a401981f6 0x245c37a8711018e 0x6600380130032))) (q (q (w 0x26ec2618a5107e1 0x335c38d403191ea 0x2382063c7490ca6 0x1204018836914a6) (w 0xc600086df0032 0x116206ec4150909 0x7bc294855b04ca 0x31c1f68481122a)) (q (w 0x9ca074c0190d86 0xc466582651066 0x3a41b48a530032 0x2a45c440e98062) (w 0x4fc086814513fe 0x247427b80dd1522 0x14a448c855b046a 0x81c1eb87e30926)))) (q (q (q (w 0x120400b89150d86 0x3a400c80310072 0xe241f285988073 0x23d401880e90072) (w 0x169c30e40318032 0x3762d38b7e8073 0x1dec3828c791081 0x1943a140e986de)) (q (w 0x3a656f80e900cb 0x1bf407dc7070e15 0x38e0718750825f 0x4cc39380510ead) (w 0x3a4032812f01c6 0x1c2c05786da80a3 0x169c37940658dfa 0x1c1c2d386e4815f))) (q (q (w 0x5c02880dd015e 0x8bc37d40af8062 0x146018805081bb 0x1dec316835511b5) (w 0xf8a071c11d06de 0x2643a482a30992 0x37656f80dd01c6 0x102c2e184c90dd5)) (q (w 0x38e37986ed0546 0x14f4626824510d9 0xfb44f583d281d3 0x132406d87750ce2) (w 0x4074886d01aa 0x3ec07180e90e92 0x1822071c01701ba 0x1e7c151808d09d2))))) (q (q (q (q (w 0x12cc24684130822 0x14fc0eb84c90e9e 0x1d443a58019002e 0x1cec3ab86e50dfa) (w 0x2bc00b80dd01c6 0xc602880190062 0x1c02028c6891521 0x29b2046c0170e62)) (q (w 0x6bc3b640af84ee 0x130453740dd811a 0x1f8c2d587d90af6 0x1b40f782650c92) (w 0x275c62687290e36 0xaf431085370d12 0x4046811d01ba 0x1c2c63185be811b))) (q (q (w 0x4113818c81bb 0x44c24b40e38c6a 0xc404680dd01c6 0x20a43a6408d8032) (w 0x236046803101bb 0x23426484970031 0x38e00b8820811b 0x102c54885d51a15)) (q (w 0x2e605c801701c6 0x21b442a80d5174d 0xc405c40e38002 0x2e601880dd011a) (w 0x132206eccab0e15 0x37438240e98172 0x7454840dd8df6 0x1e8a00ec77501c6)))) (q (q (q (w 0x5c00e840b0baa 0x7606e884101ba 0x1d0c3a480991825 0x3a406e801d0e82) (w 0x7605c808d0062 0x1c92069c0d30dcd 0x322042c115010a 0x34a035c06b05e6)) (q (w 0x104c208806b010a 0x1d5c151848d0966 0x2b7c39d87510dfa 0x5c3a686b30e96) (w 0x2e400e84c90e9e 0x13ea00ec031011a 0x5c3f9406b81da 0xd2a042c01d0062))) (q (q (w 0x22b4548408d802e 0x18d4082838a8173 0x21405c808d0ad6 0x21600e8031002e) (w 0x1d944a384a90715 0x21405c808d0c6a 0x7600e8031002e 0xc2a018c3e914b1)) (q (w 0x1f3c48840858c3a 0x4004800f104e 0x6c1f282f6811b 0x1bea05cc0011716) (w 0x1e418a40c98c52 0x34e00d88d11006 0xe9c453829507e5 0x6c43c892b104e)))))) (q (q (q (q (q (w 0xb644cf40dd8002 0x1b7a071c2df05c6 0x23d41c840e98002 0xd9c5598aae81f7) (w 0x1e427e41058002 0x1fca03cc001070e 0x1bea089c6e909b6 0x32c548411582a2)) (q (w 0x4ce41f813a825f 0x2dbc2ea413589f2 0x4fe0fd863a8273 0x1e3a0a0c53d0dc9) (w 0x2e20a4c3d70036 0x5c09d41538bb6 0x55600083d28277 0xf3a0aec00106bd))) (q (q (w 0x429241638002 0x59e000885e82cb 0x1f0a0bec001104d 0x449a41858002) (w 0x62600087b4830f 0x295a0c6c0010b19 0x43cb41938002 0x676000894e8337)) (q (w 0xada0cfc00115b1 0x414141a38002 0x6a6000887e834f 0x1a720d8c00107fd) (w 0x443541b58002 0x7160008b8a8383 0x13a0e3c0011729 0x430d404f8002)))) (q (q (q (w 0x13340a180028003 0x1f8a001c6a30d3e 0x6e43f141bb8376 0x1f603e87e28373) (w 0x1fa0c8c1910fc5 0x79c3f1407f839e 0x7360f587e28397 0x1f8a0e9c1ed0fc5)) (q (w 0x63c3f141b7836e 0x75e0e7878a831f 0x1f8a0eec1e30fc5 0x77c3f1407b80f6) (w 0x78e43387e283bf 0x65a0f2c1cf10f9 0x66c3f14197839e 0x79e50887e28337))) (q (q (w 0x1f8a0f4cb330fc5 0x2ed43f141eb9662 0x7ee55387e283db 0x1f8a0ffc8470fc5) (w 0x6a43f1420785aa 0x8260e78be68353 0x1f8a105c4310fc5 0x264c3f14095812a)) (q (w 0x28e05187e2841b 0x1f8a090c1210fc5 0x12ec3f1421395b6 0x86e61f87e2842b) (w 0x17aa010c0210fc5 0x2adc3f1421f839e 0x89e0e785b68443 0x1f8a116c5b50fc5))))) (q (q (q (q (w 0x17443f1422f9a66 0x10e02187e2846f 0x1f8a0f0c1e10fc5 0x122c3f140818102) (w 0x90e31387e28473 0x1f8a122c7bf0fc5 0x8c3f142498fe2 0x11e0e780468047)) (q (w 0xab202fc1cf00bd 0x1e43f141cf839e 0xa601487e280f3 0x1f8a04ec09d0fc5) (w 0x4143f140d381a6 0x20e04187e2820b 0x1792001c0190005 0xccc34d424f8682))) (q (q (w 0x66212cc6a90546 0x23c05f82210146 0x2c3c1c38a9109b6 0x1cdc32b80f70296) (w 0xa8c1a0869f0d4e 0x1a8c34986910d52 0xd0412788390032 0x640a182410d3e)) (q (w 0x1a7c26686a28147 0x25e04b8d5481ef 0x1c0400b85af0e15 0x1db20a5c7050286) (w 0x1dea127c10b189a 0x52c12784cd0fd2 0x93e09d80f70216 0x50c077840b013d)))) (q (q (q (w 0x4240b4810b0546 0x4ec08580f7049e 0x1aa2077c14b002e 0x25a07bc6a318d6) (w 0x132407780170286 0x3be17f8184812f 0x412084c1650ffe 0x416195807b0376)) (q (w 0x8820a5c3690e0d 0x5cc09b4169811e 0x8cc5de816900ae 0x14b41cd855d02c6) (w 0x1ec40cc87ff019a 0x197406d838f0296 0x90452882ef0212 0x1bf4348870b0df2))) (q (q (w 0xc9410384fa80af 0x15a066c4c306fe 0x3341208031020a 0x25c09d870109b6) (w 0x3bc3fd40578146 0x231433840db82ca 0x36e38f86a901b6 0x42084c6611069)) (q (w 0x2aaa077c16501de 0x25bc10880170212 0xc417780db01de 0x15c1088143011a) (w 0x4140518097019a 0xe1438a40978482 0x50c02b809709b6 0x1e202bc4c90276)))))))) (q (q (q (q (q (q (w 0x1c02b4079817e 0x136c092871480af 0x1a44513801c812f 0x25f443740a38dea) (w 0x117c54888491296 0x5c0a180a30422 0x132402b810f00ae 0x1a4412c86a680af)) (q (w 0x28e02b80130d26 0x904353860b005d 0x4c5ba40db8d26 0x1a42009c0570146) (w 0x42637a80a3803a 0xb6c069410f9086 0x34e02b80130706 0x21c2032c0c900c9))) (q (q (w 0x206c21681bf013e 0x3e41638361103a 0x1961208065002e 0x57c40d409f81a6) (w 0x34c04f80f9103a 0x200c1eb85f0813f 0x27c19280570036 0x27e04f819b161e)) (q (w 0x19604f800700c9 0x27e38284d101f1 0x1dec3a881750d45 0x27c07c84d10e32) (w 0x13442eb409f8a72 0x19404f80170b4e 0x15c00980fb00cb 0x120463188e0813f)))) (q (q (q (w 0x1c2c032801300ae 0x40c09440d38dfa 0x1a4c38f87110e1e 0xfbc12180c6824b) (w 0x1aa4462867107e2 0x15c03288f50a72 0x3e409280d30422 0x31e0098017013e)) (q (w 0x1a6c3308cf70cc9 0x4de20582b08253 0x3e409280c70252 0x4c02b8065002e) (w 0xfc2063c0d3013e 0x2c3c581824307de 0x15c03280c711ea 0x5c42240c78026))) (q (q (w 0x34e04f80c70a72 0x3e638888510a79 0x43e37d84dd021d 0xac208ac0170229) (w 0x45454884dd0132 0x15c04f80d301f2 0x19429c8013002e 0x72009c007018e)) (q (w 0x132202bc6f50192 0xbc40aa40138026 0x132c38b406587ae 0xaa40b040998e32) (w 0x4c068409f8966 0x4c3e28702818f 0x55c32e40c7818e 0xbf41f683e50312))))) (q (q (q (q (w 0x2a4c37a80570036 0x1a4412080c717ae 0x6405a4057800e 0x31e62a801c816b) (w 0x2c32068c3ed0035 0x20fc08d40d380de 0x3e600c88170026 0x2d403787cb0299)) (q (w 0x34c05380f90ef6 0x205c009883f0482 0x20fc3d480030032 0x1c00c88170026) (w 0x4c04c81328007 0x29e0688aaa8133 0x1c3c3888103163d 0x15c04c8693014e))) (q (q (w 0x1c7c00987170006 0x4c09a4099800e 0x4c41f8088814f 0x34e00988088113) (w 0x315406880490cd1 0x29c04480d30996 0x4c02b80030132 0x29c06880028093)) (q (w 0x3e600980d318aa 0x3e408ac6cf0cd5 0x1a8c02480890132 0x167432240498092) (w 0xda41bd8d491006 0x6c01483d7086a 0x264009801d05fa 0x124120859b014e)))) (q (q (q (w 0xa44fc408980ae 0x904053801305fa 0xa409c86988053 0x34408a40298112) (w 0xa43bd86a3003a 0xc05380490b36 0x79409940298132 0x2022044c0130052)) (q (w 0x55c0e340a783ca 0xe0c17e86710d52 0x68207cc73901a2 0xc341d182b50c32) (w 0x262436285d5096a 0x340c07c87490126 0x79400187750ec6 0x2640fc80890026))) (q (q (w 0x7e44eb80490052 0xa6014809900ae 0x34433586cf0d45 0xe3bd80990006) (w 0xa400180c70d45 0x1c00980990112 0x4c41f80b48007 0x12600c86908053)) (q (w 0x18b202bc06b0419 0x724100817700ba 0x351408e8ba513ae 0xa8c41f875b0c96) (w 0x1e46c68d411a72 0x4ec5d5824106fa 0x4c202ec0030026 0x134c6a287a10816)))))) (q (q (q (q (w 0x34e4151883f00ba 0x4c09d8d8d1a82 0x2c3c009813b0f5a 0x4ec5d5837d00f2) (w 0x17600180130482 0x20fc00183350de9 0x3ec051406b8026 0xc03580d30152)) (q (w 0xa6003802900ba 0x36a035cc4d0d51 0x12600380490032 0x22635481370d35) (w 0x17400180fb0091 0x1e7409b88828127 0x4c04983070c86 0x124014805d0006))) (q (q (w 0x4e0978003800e 0x19dc00c868b0179 0x235400940298992 0x69a009c0030f9a) (w 0x4e014801300c6 0xa1c0e180e70041 0x2dec08d802184ca 0x1a9c34b86930d72)) (q (w 0x64001868f0d46 0xc07240298026 0x19c09e84868093 0xc0148bfb088e) (w 0x20c34740298026 0x6400980290992 0x159c21140138006 0xc36e868f0196)))) (q (w 0x2bc2fe4029802e 0x23fa031c53700bb 0x3134436826501aa 0x42c0ca84571b02) (w 0x18c05e836d1ac6 0x4c0d4825f002e 0x298052 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1053956125547126926),(1,1523767),(3,33),(9,9150666038282442620960),(10,123615579857358102141861919),(11,1523835),(12,16644522015),(13,15503917263),(14,7600896288376528044063),(15,619041051487842783356552708156),(16,41210834807580117421739285604997644318),(17,1121528813870047278),(18,8523328109435555151903),(20,594282251735319512707152330784),(21,68724778967072),(22,32040223789304088434638863),(23,4464404832252841951262),(24,16712081609),(26,932345739991900206),(27,5755929149778237513760),(28,977381182885748846),(29,127005874454574),(30,619028659444789378206447026208),(31,1053955570623471646),(32,1116992767172804638),(33,1116995521522630702),(34,8634004068083054854198),(35,7600896288925075898399),(36,127007486066870),(37,123315045737114001754816537),(38,126456051949678),(39,936862535705043083),(40,8486430082507559780430),(41,94018043199622),(42,1049400840953536559),(43,75868987547403784436449326),(44,309515235881619178476376686617),(46,9187514477236227981414),(47,132505044279343),(50,10067058759),(51,9150666051479267631150),(53,292766415130460190),(55,15503843417),(56,510086308066316298666669162527),(58,72543186786529536023511152),(59,1080977172481302582),(60,1085481321864765486),(61,113809051181102),(62,113809051148334),(63,648596970684858415),(64,1040432681274196014),(65,70730683775565250262089774),(66,616566985867966611231621955616),(67,1085460978416574510),(68,75264524642021446139510814),(69,127005875183662),(70,16711704758),(71,113809185431598),(72,1040455772025577518),(74,6752310065730753216558),(75,8486065284886670204960),(77,1121522765348094066),(78,69822624248208380157542446),(79,170161124172590669833591505638187394793506),(80,137451504115859),(82,1035941176207597622),(83,1080992565912584239),(85,1117024664487215311),(87,16711606419),(88,292766964349526048),(92,1121523314701435022),(93,1035946674974253203),(95,132503030603822),(96,1117021365884354671),(97,1053968768856612918),(100,1080977172749738042),(102,8892389115898166353966),(110,9150670555077619875990),(111,113809520910382),(112,67078129066031),(113,136355549864131),(116,15704998003),(118,16846266539),(119,7859245332686341087370),(121,1080990362594361408),(123,8854729921795111256094),(125,136905372786895),(126,96768432914478),(127,594281947880114214874546225166),(128,1769667),(129,102258876604443),(130,8671005656369452900398),(131,100615448510528),(132,927843785202155552),(135,113262180384815),(137,8486321996116502429743),(139,250),(140,1053944571681431595),(143,1080992567254761587),(144,1080966727187955758),(147,13087408161),(149,136354877857822),(150,619025030379682064851228082207),(159,56220363837385567984107567),(160,819723859577913398),(162,17594266632206),(163,17594266599438),(164,1117006517242740825),(167,4685689742281200021534289468588063),(168,67078128787503),(169,1121523314700959859),(170,14497136790),(172,878234365078003726),(173,1040432681274703918),(174,114363102478534),(177,14497235094),(179,82473171107974),(181,1058472918306521134),(182,113813011087502),(183,68727396524142),(184,14094483606),(188,30242472477686442374165415390542512145),(189,16711606425),(190,1597590),(191,1819509227992186914),(193,31133529415584817518624778),(195,9150539939143084458167),(197,10847144912192706764806),(198,118761484501107),(199,127005875298350),(200,127004801294382),(201,127008090022023),(203,126455045472303),(206,1925307),(207,118760544723082),(209,126456119214201),(215,517974437200093243),(216,1117019163707261062),(217,72544035516888265494315055),(218,1053956125546889354),(219,102815813951534),(220,129205167022126),(221,129204093018158),(224,118761551487123),(226,13893132430),(229,96768433111086),(230,96768164479022),(231,127006680727599),(232,36874451373274354178801679),(233,93469629595694),(234,495422350444281894),(235,131956831281199),(236,495422350444249102),(237,495421800352890894),(238,94019452526638),(239,97318255845422),(240,9150517408498549981230),(241,932347939015188526),(242,131957099716655),(243,7158129427602614665262),(244,8670987641421523140654),(245,100617260425262),(246,932325396811464734),(253,1085460978416599086),(254,72540936247717693487439904),(255,1040432130646196270),(257,7919788142),(258,131951059410974),(260,9187564043226314096687),(261,127008760717358),(262,1035927981665894446),(265,1040445324785672238),(266,1040432681274720302),(268,128650981564526),(269,842269897073451054),(271,1040455772629549103),(274,15704440942),(275,8486475143245395574831),(276,124257364500594),(278,8486434621845811585070),(279,1080993118353317934),(283,932341891030114350),(284,7158178967747667476526),(290,75264524655623515695046702),(291,100063545024542),(292,72846414604324297063358510),(293,15053106169081903046688),(294,13087424545),(296,69823804902845401987997718),(297,8855364977177434046575),(299,7919689775),(301,1121524965512241266),(303,136903090692231),(305,8117414155484147114124),(319,7600346821183234375711),(323,1116976274834137118),(333,563013182722728027),(336,927843782115057696),(339,797172872132165662),(345,544971292731113504),(346,508942495175229478),(348,136351656632435),(349,1117021364273741935),(350,409860003831472142),(351,1053956124540297330),(353,966766),(355,131955220668506),(357,35738154893344),(363,1035941174194331672),(368,680079280008585230),(380,1121523315976560841),(387,128656685891695),(398,35738154827808),(407,128656552321162),(416,12483256350),(425,36876333089811752148008986),(432,131955220775023),(438,12483215470),(446,128658297176175),(449,1121523314701467842),(460,14295916658),(466,837769589873172507),(478,309521886523365244056566497311),(482,927827294809686048),(483,563012081130405920),(504,136905372786904),(506,1117025214444388528),(522,1278045),(525,62128312811537),(531,126457662529629),(532,355825057190502431),(538,5906235424),(542,15705358563),(544,129208120270962),(545,8892371099300633428145),(546,15436898419),(547,15705333875),(549,69822624243666292723646496),(553,122407096755090495409217558),(559,1035941172181123136),(569,15089589791725851959306),(577,1837523629521862681),(578,50583440990240),(582,6174670880),(587,1121528814071373938),(591,16846184635),(606,16845856882),(611,1116959785515597854),(612,1925234),(629,508967238281003056),(636,131957100691567),(641,360331405596942367),(645,927820695256694815),(654,1053955570690605120),(659,136905641074802),(661,1035913683047817277),(670,68727396483163),(672,69517404051404735983771680),(677,545000433883349080),(679,545000433883217976),(684,136904768544919),(691,126456051982451),(693,16846250098),(694,15704481907),(699,414381199000559647),(700,563017030879117372),(703,292766965087731744),(706,1017928977057505394),(707,113811735560327),(708,114363102478478),(712,123),(713,78617229123610),(720,72846488431799445993488416),(749,136903090839667),(752,3350823),(753,1917051),(759,80273610948638),(766,1035908187906162790),(774,1126036811208384626),(775,1080944184179867760),(777,1117005965272440910),(778,66526359715872),(782,14564114486),(791,8855477611153214087283),(799,113257348980766),(827,136354877857907),(832,8855473050372807721070),(835,9150666051479267827827),(836,1035941171979771982),(837,12483256435),(842,127001244287006),(853,113809520910451),(860,102262836715550),(866,62128313196576),(867,544971293066715168),(868,127007485812883),(874,1007731),(883,17594266632214),(891,1040445325658185842),(899,68725584298016),(919,4169459615996366561327),(920,67077927714919),(937,67078129016911),(947,14942272545964605792262),(948,14942074387581001416719),(961,131951059410991),(963,131956832059503),(966,50029859676174),(970,14026506272),(973,119310703411353),(976,1035930175721955355),(978,4058765613814977445902),(980,1080992567254794358),(982,128658296397854),(983,1053968770467315830),(984,118761216139399),(988,124807120625834),(990,508942495779250208),(992,1040445323443585139),(995,1532018),(997,68725584363552),(998,136354878374007),(1001,8855491099954145361978),(1003,1053968764830138415),(1005,8892384612848361922736),(1006,136904768413849),(1007,136904768544951),(1011,5276264236777292029994),(1013,1117019159613300846),(1022,80273610948672),(1023,837749804301860922),(1025,127007553347786),(1032,128655343706142),(1034,83015275634702),(1037,131955220668446),(1039,127001982623774),(1046,297137347494842347175700660264),(1049,97311141593120),(1052,1035941172181123102),(1054,1053955570690605103),(1060,126457662529566),(1062,64878904205359),(1063,1053928081825734717),(1067,15503745190),(1076,6161707942969434431502),(1078,409860003831472150),(1079,126457662636143),(1089,128656685785178),(1095,137451504345242),(1100,136347294523422),(1106,136351656902713),(1107,1085484072456282306),(1109,1126029114626760843),(1124,14497112087),(1127,4612194984014522097711),(1133,68725584248858),(1134,1121528813870399686),(1136,16712007896),(1139,1130512370671730834),(1144,131955220422686),(1146,136905372786883),(1155,4353683833214512390166),(1161,1080966172666748955),(1164,16712007869),(1171,131957033476281),(1181,37783396511001936975593504),(1182,481935193209561105),(1184,563014832191553595),(1186,13624279181),(1189,126457662529626),(1204,137451504222362),(1219,508967236334567438),(1234,8855491099955487432747),(1235,1121523863920246935),(1236,75264155599128906498711686),(1252,549489738181656602),(1259,562985691509030944),(1263,927827290380312637),(1264,1053955574717079606),(1267,123617277192009961460531234),(1274,37783433413509929845137437),(1289,107212048482320),(1293,1053968764628787306),(1299,1035941176476033082),(1308,1080992568865407094),(1320,136903761952962),(1326,1121508470824648888),(1327,873801142584434822),(1334,12349530259),(1341,127558852821199),(1346,75264524655613069059784898),(1352,8188248174),(1381,6174736416),(1383,481918149437308975),(1392,873796744135131270),(1402,127008761307302),(1408,127008760782983),(1415,1179681),(1421,132506856521904),(1444,9261310487122358526118),(1453,932325396946477086),(1458,1080966174814453792),(1463,761886),(1465,101167352037529),(1466,129208119345182),(1472,508963937866612783),(1473,62266394888008314709786656),(1479,4612235521359776063548),(1490,549472143847800858),(1492,8634112134683976319087),(1493,128658296397871),(1497,1121530463808970936),(1509,563012083009675324),(1518,842273747042017419),(1522,102816686727334),(1528,481918149437243418),(1532,8633895950355312115766),(1536,8633913996085943459883),(1540,44130884320813096521424910),(1548,106662896787594),(1558,128656685785135),(1563,644064778452729887),(1574,562985691509096480),(1578,131957100494959),(1589,4612194960923368480800),(1594,355810211233259542),(1595,563016481593057340),(1606,3947959051882494025745),(1607,16643981405),(1608,136347495628832),(1611,5313225305311360188446),(1621,563012081935835168),(1633,126457662529583),(1643,102262903136283),(1645,131955220668463),(1669,1080990362393010288),(1676,5905842206),(1692,128658296504431),(1697,1053968767111782428),(1698,128658296397914),(1708,680086977596620831),(1734,128658296397888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577777 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x18e01484f906d9 0x5c3a6840b0af1 0x1c043b682a30966 0x286c68585370e2a) (w 0x4b2014c02900c6 0xa8c34780290ad6 0xc36e86db0de6 0x1bcc15186ed17f2)) (q (w 0x18e00186dd0db6 0xa412d80290991 0x124014c0630026 0x24e13b809c80c7) (w 0x63c42b81ff0376 0x26403d80928133 0x18c0c7885704be 0x4e07480130052))) (q (q (w 0x24e1c182e90171 0xa403184c90105 0x1cc2009c0070026 0x3d46264029802e) (w 0x102c07784850cb6 0xc437282ef10da 0x4c34780190de6 0xc36e86db0dc2)) (q (w 0x1240828013019a 0x1bcc1d281788093 0x1b7400980790c72 0xc06186eb0db6) (w 0x126001868f0092 0x1b6c04280190d1d 0x12400180130dba 0x68c15380348093)))) (q (q (q (w 0x1a4434986a70092 0xc452e40358032 0x334041c27700c7 0x26602480130df2) (w 0xc452881c105dd 0x26604c80348063 0x20e06681c50105 0x97c0188c0903d9)) (q (w 0x1a5a018c07b00b6 0xc4009409d82b2 0x16c066809d0092 0x4c02480350106) (w 0x125a018c0e90132 0xc401a80838992 0xba018c0490026 0xec35386910042))) (q (q (w 0xc400c818f10ae 0x111c57a40218092 0x124018818f0042 0x12401880130046) (w 0xec03586908027 0x4c00c808104ca 0x20413b80310092 0x1c02480310026)) (q (w 0x4ac12b869e8027 0x3462010c0190026 0x1c00c802100de 0x187400d81128043) (w 0xc00b80130992 0xa8c1d28bf08063 0x300436d86dd0de6 0xc01886eb0026))))) (q (q (q (q (w 0x6ca018c0030d1e 0x1c5201ac013002e 0x75c00b80498e62 0x75c1b6406b8026) (w 0x14dc2a0406f8026 0x1ac009806f1a16 0x1cc5b24035806a 0x1be01a84c880d7)) (q (w 0x1a4c3888c3702a5 0x20603780210dea 0xc9403589a900fd 0x4c37c838302a6) (w 0x1bc010803104be 0x2c17087c080d7 0xe0c19289a900fe 0x4c0a9805b013a))) (q (q (w 0x1bc010803104be 0x1ac07b806b0102 0x1832005c0130102 0x1bc005856b0882) (w 0x2e00380210062 0x1a7a035c0a70025 0x14dc079406f8e62 0x7d40bf407f8e2a)) (q (w 0x60c3d281d50ed2 0x1bd405685768103 0x20408186e70e22 0x12cc2058579054a) (w 0xafc3fe80330e3e 0x1c5438b81190e22 0x1bd435787130e32 0x794010825f002e)))) (q (q (q (w 0xc400580350026 0x114c05689c88133 0x3fc03487670ed2 0x13ac22a847502fe) (w 0x12cc20587d30552 0x1c0437e81f90e16 0x1ab437f87030e0a 0x1ac00981e5002e)) (q (w 0x1ae4eb877480d3 0x1b9a04ec27916e5 0x60404e867101ae 0x1af401982b50102) (w 0x15fc14f81ab0ec6 0x4c0fc802119ae 0x8412f81fd18d6 0x150415f801303ca))) (q (q (w 0x1a400981f900d6 0xc400580350132 0x1dec1518bf08067 0xcc4d2876f1226) (w 0x2c009809900d2 0x1a4407b86928067 0xce0098033006b 0xca034c05b0125)) (q (w 0x16c07f4025804a 0xbe457a80b90302 0x4c0f28021088e 0x1ae0058033004a) (w 0x1bdc04980730ffd 0x1be4381870b027e 0x2c010803104be 0x2e009806b0066)))))) (q (q (q (q (q (w 0x335a040c5930125 0x7f4006808118d6 0x2c009802104be 0x1bdc0188033004a) (w 0x2e03580330062 0x1cb401089130101 0x4c01a80330016 0x136c14d400b800e)) (q (w 0x4c38086fd0e16 0x1db426d81ae804b 0x275a019c0130eae 0x1e843a682bd03a2) (w 0x124151836d0a6e 0x4c0128033012e 0x2c01080fb002e 0x58a019c4c9004b))) (q (q (w 0x157404d839904aa 0xd65428a510a4e 0x840188033092d 0xa2012c0250016) (w 0x4c012869f09b6 0x1f9a019c4c90053 0xc9c319858903ee 0xd445385ef009e)) (q (w 0x2b3c107809b057e 0x6ac01486a90546 0x1a7c26d80330d42 0x4c02f803104be) (w 0x1a4c34880210016 0x1a443498089004a 0x1c0058021004a 0x4e19385888017)))) (q (q (q (w 0x1b7434780770039 0x1fa010c00b0006 0x96010868b02d6 0x250429b844b0d3d) (w 0x1a5c35186a90546 0x840058109003a 0x53c1634029804a 0xd84064881b0f0e)) (q (w 0x8401280290b36 0xa84010c4c90016 0x7407b40258016 0x8466d810f004a) (w 0xf1c38f40218016 0x7438c870f004b 0xa6005802118aa 0x1aa41518bcb0d35))) (q (q (w 0x8435086930d22 0x117a010c0290d46 0x640954029802e 0xce00582a08063) (w 0xd635c8b751021 0x762010c0070041 0xc441c404f8302 0x641a0800b0032)) (q (w 0x2fc13a815a8063 0x8400180190d1e 0x1a64353853102a2 0x1ae00c80310016) (w 0x2a441518b6f1275 0x1a4c34886a70d52 0x1ac00580190c7e 0x1ae00c8031006a))))) (q (q (q (q (w 0xa1c348802f0d4d 0x1ac00c8693005f 0xc045868e80d7 0x1a4c01780310032) (w 0x323434a402f8032 0x1a443538a910a62 0x1a6426e8031006a 0x18cc349802f0016)) (q (w 0x66003801900d6 0xbe001817b0db9 0x29200ec00b0039 0x740bd800b0006) (w 0x982017c019005e 0xc613c83ed044e 0x20a014c00b0051 0x1c5401480358a6e))) (q (q (w 0x8400c80030dba 0x1cf4137802c8053 0xd4c62689d7174a 0x252c21382bd023a) (w 0xb5c247886f0546 0xa400e837d144e 0x5e01780170016 0x5c661801d0065)) (q (w 0x21241b640178016 0x1a7c01a80170016 0x64001868f0042 0x8c36d4017802e) (w 0x1b72014c0210006 0x212016c0030076 0xc014802d0046 0xac02540038042)))) (q (q (q (w 0xc13f810e8047 0xa60058019002e 0xc01480470039 0xe00b80190016) (w 0x6400b80890041 0x1c00186930d22 0xa005c21d0007 0x15f40014017855e)) (q (w 0x760de80028033 0xa010c1b90005 0x48c00140298522 0xbe14c8002805b) (w 0xa019c2930005 0xa340014035897a 0x12e0db8002808f 0xa035c2230005))) (q (q (w 0x1614001407783c6 0x2063e3800280ff 0xa041c19d0005 0x7a4001408591ce) (w 0x22e44780028113 0xa04bcb490005 0x1ee40014099842e 0x2765ee80028137)) (q (w 0xa051ca5f0005 0x484001403d807a 0x29e5f28002814b 0xa054c9690005) (w 0x8a400140ad8436 0x2e61168002816b 0xa05ec22f0005 0x78400140438086))))))) (q (q (q (q (q (q (w 0x32611c8002818f 0xa050c0a10005 0x1f42c34003893e 0x3360d180c08197) (w 0x1f411b80270369 0x1f605e8a38804f 0x306405a80df0191 0x644558088816b)) (q (w 0x11142b3807c817b 0x52203ec0810daa 0x2ea2068c66909a6 0x6d405080d385fe) (w 0x229a050c3f503be 0x58c2d080c90736 0x306405080ed0d56 0x20cc10640a18182))) (q (q (w 0xf5c1f080d10142 0x9ac4fa854f1a86 0x34e4291840b1b1a 0x178c05c80c11a8a) (w 0x178c03e8a910f9a 0x14f2050c7cd0106 0x30e37286f30186 0x2863e680830142)) (q (w 0x34206bc7cd0585 0x30421e83e1016a 0x3463e58d44816b 0x9ac06880b50079) (w 0x35c0608d391b1a 0x28401a80b90106 0xd604187cd0186 0xca01ec057022d)))) (q (q (q (w 0x1e5401e4057805a 0x2866a28d390816 0x350c00b826301a5 0x236c19e810d0222) (w 0x162418f832f128a 0x2d66a281df036a 0x1ec45d480bb00ad 0x20cc05040578bb6)) (q (w 0x5c6a140a19b1a 0x33c02d823f0f1a 0x2c45381cd0a5a 0x9c01e8ba90332) (w 0x2d2013cd450172 0x15c6a1403d8172 0xf418e829d0556 0x9c0f7848d06d2))) (q (q (w 0x2e41eb80a104ca 0x102c6c6808100f2 0x34e43e58d451a72 0x20402687ad1a8a) (w 0x2c3c041807d006a 0x80a013c07d00f2 0x134040403586fa 0x9e041802706fa)) (q (w 0xf606581a3018d 0x22405e80050361 0x9c2228021007a 0x33454840058102) (w 0x9c00285e30196 0x2640f5403d8cee 0x19dc01e87ae809b 0x1604080050bc6))))) (q (q (q (q (w 0x2740f7852b0639 0x2bc00880c900ee 0x2a4429b871504be 0xf604184f90daa) (w 0x9dc031837f0025 0x2bc5d4801380f6 0x1b54548825f0106 0x9c0028007007a)) (q (w 0x97c00985fc80af 0xf402b8537015e 0x4e0138005000e 0x1db201ac0830069) (w 0x14dc344874d1956 0xdf436a80a51522 0xf601380830026 0x192405f80ad00b9))) (q (q (w 0x13434f874d127a 0xd429b86891436 0x9c0028083007a 0x1604080070026) (w 0x892009c029022d 0x1a1c00240278572 0x840134029888e 0x1ea40418028804f)) (q (w 0xa615c80830ada 0x77400040358102 0x111c01082fd15ea 0x2a42000c0050042) (w 0x31dc388403d8576 0x15e363804d8e3e 0x15c37983bd0dc9 0x2a42026c56d009a)))) (q (q (q (w 0x842b682b9060e 0x9c383888280af 0x15c01085a106d2 0x45c076851d04d6) (w 0x842b68001006a 0x27840a040278572 0x15e01082b90de6 0x1e0415d853d0ea9)) (q (w 0x415c8057004e 0x1d4c4ef40278042 0x9a01bc037109e 0x640544027800e) (w 0x22941284057804e 0xdfc06e879b01aa 0x6c22187db0c3a 0x1422380c705fa))) (q (q (w 0xf414e804c80bb 0x15b415c805d0082 0x103c5c74041853a 0x1a6c35488990ce6) (w 0x104019404d8d26 0x10602b8027006a 0x110c03b8ae101b9 0x1c5a02ec0050416)) (q (w 0x35448340638a16 0x9ac4198249010a 0x1b9449e863880ef 0x18c03b86eb0dc6) (w 0x24f43284063810e 0x18c3b987550e8e 0x1a9a031c0870572 0x2c0088063007e)))))) (q (q (q (q (q (w 0x45c02e820b041e 0x111c0208005004e 0x132008c03500ae 0x1a4c35486730556) (w 0x2040038010804f 0x9a01ac0130023 0x3f4051805b028a 0x84c041856d021a)) (q (w 0x110c0088035000a 0x20c22380050052 0x15b401b851c804f 0x10c02281e7005a) (w 0xae401a801101fa 0x4601380830ada 0x11428e82b30079 0x440f7856d0572))) (q (q (w 0x2040038083004e 0x9e00181168023 0xa6002801100ce 0x63c02580990129) (w 0x1682016c0050022 0x26c23484f509e2 0x2fc10a8b0f04ca 0x7fc0e580990086)) (q (w 0xa40c7803b005a 0x8fa008c0050022 0x5540b88553016e 0x8422384670016) (w 0x140088117008e 0x8f41dd80c48053 0xa4231855b0ac2 0xa600280110016)))) (q (q (q (w 0x14b423385530319 0x440028021088e 0xb423189a6805b 0x2c01480b3047e) (w 0x440028117008e 0x119c49381548053 0x118c1dd88e0805b 0x67a016c0c5005a)) (q (w 0x156201ac467124e 0x8d4016803508c6 0x111c005804b0052 0xa600880050042) (w 0x15b4016c0210f51 0x1c437240358042 0x14e412386eb0de6 0x1bb44c386e2806f))) (q (q (w 0xbc402d802d0a72 0x3154014846d039a 0x111c064856d0002 0x42000c0050042) (w 0x1400081df0126 0x1bcc5c186e48003 0xd429c80298dda 0x82c00240018002)) (q (w 0x2010c021088e 0x60098021000e 0x4e3e0862f01e1 0x400280a90006) (w 0x81464b86a08007 0x2b2a010c6a30d52 0x8ec2ae83d7082a 0x2c01980170466))))) (q (q (q (q (w 0xe00080110006 0x1572005c0371521 0xcc118822b0072 0x315436a8011002e) (w 0xc00080a90032 0x2a400c811e802f 0x2a400c8017006e 0x4a001c0010006)) (q (w 0x1404184470d92 0x28c00540138006 0x1b54009808318aa 0x9c58040038006) (w 0xa005c19103a6 0x14000800b000e 0x8ac5d940018102 0x2c3c1e240038462))) (q (q (w 0xc01980a301f6 0x2c6c1f880bf07ae 0x25c12281911232 0x12040418117088e) (w 0x1400880010102 0x4413b80a68003 0x60028001031e 0x159c00080830fad)) (q (w 0x24c34340038daa 0x2e63a8000800b 0x15b429c883d0001 0x111c10f40118106) (w 0xc00880010106 0x82415c81508023 0x1b8c04184470052 0x1bcc2b280030002)))) (q (q (q (w 0x4430e801b0022 0x184c07040038006 0x140c06a80648023 0x4e1b78c750d8a) (w 0x1ef4132804f014d 0x64045825c802f 0x4e009870e8053 0xc34416402d8e32)) (q (w 0x2e041d184b5034a 0x1ef421a848d0e5e 0x14c43b9876106de 0x11440fc856d1522) (w 0x1b400b40118022 0x27c3de401783f2 0x92019c1f90162 0xca012ccdb002e))) (q (q (w 0x1c3c3a0803399b6 0x14fc22886b10e92 0x400180250002 0xcc3b640258106) (w 0x2a4450d85370d6a 0x94016856d19b6 0x9604180010a7e 0x15b466d80110025)) (q (w 0x466d80250fd6 0x29a008c0830ada 0x55413c87dd08c6 0x92c24183d70cd6) (w 0xb2c38c40138eba 0x4c075866a804b 0xac3ae824b0906 0x4c4f380248027)))))))) (q (q (q (q (q (w 0x7cc3bd86b70eba 0x963a180010e32 0x1f74075846302a9 0x164335402b87da) (w 0x9413280a70056 0x1d7400081f103e6 0x1c643bd87430d6e 0x9400a8012804b)) (q (w 0x1dec3a186b70002 0x15b40008cdb0d02 0x4c10c87788027 0x466d80030022) (w 0x233c35440118106 0x1a4c04186a111e2 0x4600080110d46 0x111c24087df11b9))) (q (q (w 0x4600880030106 0x4e616856d0091 0x11cc0c581ad03b5 0x7cc01180d90bc2) (w 0x8a012c06d18ea 0xc43338025002a 0x1ad43ac876d1ab2 0x9041018a1b0a6e)) (q (w 0x15b400980510106 0x40088083185a 0x213400040138006 0xc7c14e801e802b) (w 0xbc400e8429005e 0xf5c0c9815502ce 0xa40358c8f1596 0x31d40a280d5021a)))) (q (q (q (w 0x1654000806d0032 0x10a200cc5310f02 0x55417887550646 0x3546478acb07ae) (w 0x14c400c87730016 0x40018013002a 0x20c61682188017 0x2c00987470002)) (q (w 0x433b884c8017 0x5bc00580130e92 0x4c0058cc30cee 0x44263400b8002) (w 0x1a6426e86a9103e 0x1a62008c0010016 0x1a7c29b8001109a 0x18f2005c00b0022))) (q (q (w 0x29b420d87fd00e6 0x29ec38c83d7124e 0x1c5407d801b0126 0x2bd2008c53704be) (w 0x7e4009c00110d2 0x4622380110002 0x249c3c18a6d00e9 0x6c0498a7b0026)) (q (w 0x111c12f80010022 0x2c04182c300d2 0x4600580fb0006 0x4413b8197014d) (w 0xc005825f0002 0x404181e48023 0x4e00580fb0022 0x4400980831755))))) (q (q (q (q (w 0xf5c64840118002 0x4416185310036 0x164400887eb0016 0x11bc1eb854a8027) (w 0x1dd453d801b0a46 0x20c2238bab0ee6 0x135c2cd80110016 0x2d6a008c0010026)) (q (w 0x14010855714da 0x4400d80ab14f6 0x2c0018083088e 0x1a9c29882c28007) (w 0x1a8426b800b01f6 0xc00080110106 0x20c35084d700de 0x1c00085910022))) (q (q (w 0xf5c30a40018102 0x1600480008007 0x2004c2e30001 0xb64000400b85ba) (w 0x4e17380008023 0x2006c00d0001 0xb6c000400f801e 0x140078052802b)) (q (w 0x2340714019801a 0x4401380010122 0x40400187348037 0xdbc1208007011a) (w 0x5c38640038002 0x1c8c00186e1049a 0x434b82530c1e 0x6c002800d001e)))) (q (q (q (w 0x14ec03f86e08007 0x4013800b0a6e 0x5c12982c2802f 0x1400680030e52) (w 0x73a001c001001e 0x4400088f5030e 0x2600580130012 0x542005c1fb1425)) (q (w 0x1c8c0048729002e 0x2600085910006 0x1c34b881502f9 0x18400540078002) (w 0x4001872300b6 0x240038019000a 0x2001c0010d2e 0x41a003c00300be))) (q (q (w 0x87c53d836900aa 0x5c0be87291006 0x1c307859101c2 0x540138003001a) (w 0x16002800f0002 0x54008816d0005 0xc008815c800f 0x1a5c0004009802a)) (q (w 0x3602d80068017 0x1c0018005011d 0x161b480088007 0x10d40a383d71191) (w 0x340058001024e 0x3000a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h48 h79 h84 h86 h90 h95 h96 h107 h109 h112 h119 h123 h126 h128 h136
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577777 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1199,(R Z2300 u173 173),Z3697⟩,⟨(R Z348 u79 79),Z1457,Z2678,Z3955⟩,⟨Z612,Z1791,Z2912,Z4059⟩,⟨Z917,Z2041,Z3184,(R Z4167 u126 126)⟩⟩,⟨⟨(R u65 Z127 65),(R u90 Z1271 90),(R u63 (R u48 Z2390 48) 63),Z3820⟩,⟨Z403,Z1503,Z2744,(R Z3976 u79 79)⟩,⟨Z643,Z1855,Z2965,Z4079⟩,⟨(R u18 Z974 18),Z2117,(R u63 Z3244 63),(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1341,Z2525,Z3905⟩,⟨(R u65 Z450 65),(R u63 Z1572 63),Z2778,Z4018⟩,⟨Z723,(R u98 Z1938 98),Z3074,Z4109⟩,⟨(R (R Z1071 u81 81) u86 86),(R u107 Z2203 107),Z3317,(R (R Z1071 u81 81) u86 86)⟩⟩,⟨⟨Z309,(R (R Z1392 u95 95) u123 123),Z2624,Z3927⟩,⟨(R Z536 u43 43),(R u34 (R Z1729 u2 2) 34),Z2859,Z4037⟩,⟨(R u48 Z790 48),(R Z2007 u119 119),(R (R Z3122 u123 123) u128 128),Z4149⟩,⟨Z1161,(R u48 Z2242 48),Z3506,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1229 u84 84) u86 86) u96 96),(R u48 Z2331 48),Z3726⟩,⟨Z353,(R Z1473 u157 157),(R (R Z2696 u84 84) u114 114),Z3959⟩,⟨Z616,(R u34 Z1810 34),Z2944,Z4063⟩,⟨Z940,Z2053,(R Z3199 u190 190),Z940⟩⟩,⟨⟨Z139,Z1280,(R u63 Z2402 63),Z3854⟩,⟨(R u1 Z417 1),Z1515,(R Z2748 u119 119),(R (R Z3980 u79 79) u126 126)⟩,⟨(R (R Z667 u79 79) u109 109),Z1888,(R u90 Z2995 90),Z4092⟩,⟨Z1027,(R u98 Z2148 98),(R u127 Z3255 127),Z1027⟩⟩,⟨⟨(R u65 Z237 65),Z1361,(R u34 (R u18 Z2551 18) 34),Z3912⟩,⟨(R u90 Z488 90),(R Z1628 u160 160),(R (R (R Z2805 u86 86) u114 114) u126 126),Z4022⟩,⟨(R Z750 u143 143),(R u98 Z1948 98),Z3087,(R Z4113 u126 126)⟩,⟨(R u18 Z1077 18),(R u107 Z2211 107),Z3327,(R u18 Z1077 18)⟩⟩,⟨⟨Z317,Z1400,(R (R Z2642 u119 119) u123 123),Z3935⟩,⟨(R u107 Z547 107),(R u98 Z1735 98),(R Z2880 u184 184),Z4044⟩,⟨(R u48 Z795 48),Z2011,(R u63 Z3127 63),Z4155⟩,⟨(R (R Z1179 u95 95) u119 119),(R u107 Z2257 107),Z3560,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1248,(R u48 Z2341 48),Z3767⟩,⟨Z393,Z1493,Z2703,(R Z3965 u79 79)⟩,⟨Z622,(R u98 Z1827 98),Z2956,(R (R Z4069 u96 96) u109 109)⟩,⟨Z962,(R Z2063 u112 112),(R u63 Z3234 63),Z962⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u90 (R u82 Z1323 82) 90),(R (R u48 Z2458 48) u176 176),Z3896⟩,⟨(R u1 Z426 1),(R u63 Z1557 63),Z2753,Z3993⟩,⟨Z701,(R Z1904 u109 109),(R u63 Z3019 63),Z4098⟩,⟨Z1044,(R u98 Z2157 98),(R u63 (R u48 Z3267 48) 63),Z1044⟩⟩,⟨⟨Z275,(R Z1366 u155 155),Z2594,Z3916⟩,⟨(R u90 Z497 90),(R u34 (R u1 Z1663 1) 34),(R u63 Z2815 63),Z4029⟩,⟨Z780,Z1958,(R Z3096 u188 188),(R Z4129 u109 109)⟩,⟨Z1132,(R (R u107 Z2220 107) u123 123),Z3445,Z1132⟩⟩,⟨⟨Z329,Z1413,Z2652,(R Z3939 u126 126)⟩,⟨(R Z559 u79 79),Z1746,Z2898,Z4048⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u48 Z2020 48),(R u63 Z3137 63),Z4159⟩,⟨Z1184,Z2269,Z3632,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u90 Z1264 90),(R (R (R Z2378 u109 109) u112 112) u126 126),Z3799⟩,⟨Z399,(R Z1497 u95 95),(R Z2726 u181 181),(R Z3969 u79 79)⟩,⟨Z632,(R u98 Z1838 98),(R Z2960 u123 123),(R Z4075 u96 96)⟩,⟨(R (R Z967 u81 81) u84 84),(R u107 Z2093 107),(R u63 Z3240 63),(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨(R u1 Z211 1),(R u90 (R u82 Z1331 82) 90),Z2499,Z3901⟩,⟨(R u65 Z443 65),(R u63 Z1566 63),Z2761,Z4011⟩,⟨Z719,(R u34 Z1922 34),(R u63 Z3031 63),(R Z4102 u126 126)⟩,⟨Z1064,(R u107 Z2197 107),(R u63 Z3271 63),Z1064⟩⟩,⟨⟨(R (R Z299 u66 66) u86 86),Z1381,(R Z2616 u179 179),Z3922⟩,⟨Z517,(R u98 (R u65 Z1689 65) 98),(R u63 Z2823 63),(R Z4033 u126 126)⟩,⟨(R u48 Z784 48),(R Z1982 u167 167),(R (R Z3118 u123 123) u128 128),Z4141⟩,⟨(R Z1154 u151 151),(R u48 Z2235 48),Z3493,(R Z1154 u151 151)⟩⟩,⟨⟨Z336,Z1430,Z2656,(R Z3946 u96 96)⟩,⟨Z597,Z1778,(R (R Z2907 u119 119) u128 128),Z4052⟩,⟨(R u18 (R u1 Z838 1) 18),(R u48 Z2028 48),(R u127 Z3161 127),Z4163⟩,⟨Z1191,Z2284,Z3639,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1200,(R Z2302 u173 173),Z3703⟩,⟨(R Z350 u79 79),(R Z1469 u157 157),Z2679,Z3956⟩,⟨Z613,(R u107 Z1792 107),(R Z2933 u185 185),Z4060⟩,⟨Z924,Z2043,Z3186,Z924⟩⟩,⟨⟨(R u65 Z128 65),Z1273,(R u63 (R u48 Z2392 48) 63),Z3823⟩,⟨Z404,Z1504,Z2745,(R Z3977 u79 79)⟩,⟨Z650,Z1866,Z2966,Z4080⟩,⟨(R u18 Z983 18),(R u34 Z2128 34),(R u63 Z3245 63),(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1350,(R (R Z2537 u81 81) u114 114),Z3906⟩,⟨(R u65 Z452 65),(R u63 Z1573 63),Z2782,(R Z4019 u96 96)⟩,⟨(R Z747 u143 143),(R u98 Z1942 98),Z3075,Z4110⟩,⟨(R (R Z1072 u81 81) u86 86),(R u107 Z2205 107),Z3318,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨Z310,(R (R Z1393 u95 95) u123 123),Z2630,Z3928⟩,⟨Z541,(R u98 Z1730 98),Z2862,Z4038⟩,⟨Z791,(R Z2008 u119 119),Z3124,(R Z4151 u126 126)⟩,⟨Z1167,(R Z2247 u43 43),Z3517,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1230 u84 84) u86 86) u96 96),(R u48 Z2332 48),Z3729⟩,⟨Z384,Z1480,(R (R Z2697 u84 84) u114 114),(R Z3960 u126 126)⟩,⟨Z617,(R u34 Z1811 34),Z2946,(R Z4064 u126 126)⟩,⟨Z941,Z2056,(R Z3200 u190 190),Z941⟩⟩,⟨⟨Z172,(R u90 (R u82 Z1316 82) 90),(R u127 (R u107 Z2425 107) 127),Z3866⟩,⟨(R u1 Z420 1),Z1516,(R Z2749 u119 119),Z3983⟩,⟨(R (R Z668 u79 79) u109 109),Z1894,(R u90 Z3001 90),Z4094⟩,⟨Z1038,(R u98 Z2151 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z1038⟩⟩,⟨⟨(R u65 Z238 65),(R Z1362 u155 155),(R u34 (R u18 Z2557 18) 34),Z3913⟩,⟨Z489,(R Z1629 u160 160),(R u63 Z2808 63),(R Z4024 u109 109)⟩,⟨Z777,(R u98 Z1949 98),(R Z3092 u188 188),(R Z4125 u109 109)⟩,⟨(R u18 Z1081 18),(R u107 Z2214 107),Z3328,(R u18 Z1081 18)⟩⟩,⟨⟨Z318,Z1401,(R (R Z2645 u119 119) u123 123),Z3936⟩,⟨(R u107 Z548 107),(R u98 Z1736 98),(R Z2881 u184 184),Z4045⟩,⟨(R u48 Z796 48),(R u48 Z2013 48),(R u63 Z3128 63),Z4156⟩,⟨(R (R Z1180 u95 95) u119 119),(R u107 Z2258 107),Z3582,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1256 u26 26),(R u48 Z2343 48),Z3773⟩,⟨Z394,(R Z1494 u95 95),(R Z2721 u181 181),(R (R Z3966 u79 79) u96 96)⟩,⟨Z628,(R u98 Z1828 98),Z2957,(R Z4071 u96 96)⟩,⟨Z963,Z2064,(R u63 Z3236 63),Z963⟩⟩,⟨⟨Z194,(R u90 (R u82 Z1325 82) 90),(R (R u48 Z2459 48) u176 176),(R Z3897 u79 79)⟩,⟨(R u65 Z434 65),(R u63 Z1560 63),Z2755,(R Z3997 u109 109)⟩,⟨Z707,Z1905,(R u63 Z3023 63),Z4099⟩,⟨Z1046,(R u98 Z2160 98),(R u63 Z3268 63),Z1046⟩⟩,⟨⟨Z277,(R Z1367 u155 155),Z2596,(R Z3917 u126 126)⟩,⟨Z498,(R u34 (R u1 Z1666 1) 34),(R u63 Z2817 63),Z4030⟩,⟨(R u48 Z781 48),Z1961,Z3111,(R Z4130 u109 109)⟩,⟨Z1139,(R (R u107 Z2221 107) u123 123),Z3488,Z1139⟩⟩,⟨⟨Z330,(R Z1418 u26 26),Z2653,(R Z3940 u79 79)⟩,⟨Z565,Z1765,Z2901,(R Z4049 u126 126)⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z2021,(R u63 Z3138 63),Z4160⟩,⟨Z1187,(R Z2275 u112 112),Z3633,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u90 Z1265 90),(R (R (R Z2379 u109 109) u112 112) u126 126),Z3800⟩,⟨Z400,(R Z1499 u95 95),Z2735,(R (R Z3971 u79 79) u109 109)⟩,⟨Z633,(R u98 Z1839 98),(R Z2961 u123 123),(R Z4076 u96 96)⟩,⟨(R Z969 u81 81),(R u107 Z2094 107),(R u63 Z3241 63),(R Z969 u81 81)⟩⟩,⟨⟨(R u65 Z221 65),(R u90 (R u82 Z1332 82) 90),Z2511,Z3902⟩,⟨(R u65 Z446 65),(R u63 Z1568 63),Z2762,Z4013⟩,⟨Z720,(R u98 Z1932 98),(R u63 Z3036 63),(R Z4104 u109 109)⟩,⟨Z1065,(R u107 Z2198 107),(R u63 (R u48 Z3272 48) 63),Z1065⟩⟩,⟨⟨Z300,(R (R Z1389 u95 95) u123 123),(R Z2619 u179 179),Z3923⟩,⟨Z518,(R u98 (R u65 Z1692 65) 98),(R u63 Z2824 63),Z4034⟩,⟨Z785,(R Z1983 u167 167),(R (R Z3119 u123 123) u128 128),Z4143⟩,⟨(R Z1155 u151 151),(R u48 Z2236 48),Z3495,(R Z1155 u151 151)⟩⟩,⟨⟨Z342,(R u90 Z1436 90),Z2670,Z3948⟩,⟨Z600,(R u107 Z1780 107),(R (R Z2909 u119 119) u128 128),Z4053⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2031 48),(R u127 Z3163 127),(R Z4164 u126 126)⟩,⟨Z1192,Z2285,Z3641,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1202,Z2329,Z3706⟩,⟨(R Z351 u79 79),(R Z1470 u157 157),Z2681,Z3957⟩,⟨Z614,Z1795,(R Z2934 u185 185),Z4061⟩,⟨Z935,Z2044,Z3187,Z935⟩⟩,⟨⟨(R u65 Z129 65),Z1274,(R u63 Z2396 63),Z3848⟩,⟨Z405,Z1509,Z2746,(R Z3978 u79 79)⟩,⟨Z652,Z1881,(R Z2989 u26 26),(R Z4083 u109 109)⟩,⟨(R u18 Z985 18),(R u34 Z2131 34),(R u63 Z3246 63),(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1351,(R (R Z2538 u81 81) u114 114),(R Z3908 u109 109)⟩,⟨Z455,Z1607,(R (R (R Z2801 u86 86) u114 114) u126 126),Z4020⟩,⟨(R Z748 u143 143),(R u98 Z1943 98),Z3079,Z4111⟩,⟨(R (R Z1074 u81 81) u86 86),(R u107 Z2207 107),Z3321,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z314,Z1394,Z2636,(R Z3930 u109 109)⟩,⟨(R u107 Z542 107),(R u98 Z1731 98),Z2863,(R Z4040 u109 109)⟩,⟨(R u48 Z793 48),(R Z2009 u119 119),(R u63 Z3125 63),Z4153⟩,⟨(R Z1176 u95 95),(R u107 Z2252 107),Z3521,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z1234 u84 84) u86 86) u96 96),(R u48 Z2333 48),Z3756⟩,⟨Z391,Z1482,(R (R Z2699 u84 84) u114 114),(R Z3963 u79 79)⟩,⟨Z618,(R u34 Z1813 34),Z2947,(R Z4066 u96 96)⟩,⟨Z960,(R Z2058 u112 112),(R Z3201 u190 190),Z960⟩⟩,⟨⟨Z185,(R u90 (R u82 Z1319 82) 90),(R u48 Z2453 48),Z3868⟩,⟨(R u1 Z421 1),(R Z1525 u26 26),(R Z2750 u119 119),Z3985⟩,⟨(R (R Z670 u79 79) u109 109),(R Z1900 u109 109),(R u90 Z3007 90),Z4096⟩,⟨Z1039,(R u98 Z2152 98),(R u63 Z3265 63),Z1039⟩⟩,⟨⟨(R u65 Z239 65),(R Z1363 u155 155),(R u34 (R u18 Z2560 18) 34),Z3914⟩,⟨(R u90 Z491 90),(R Z1630 u160 160),(R u63 Z2811 63),Z4026⟩,⟨Z778,(R u98 Z1950 98),(R Z3093 u188 188),(R Z4127 u109 109)⟩,⟨(R u18 Z1094 18),(R (R u107 Z2217 107) u123 123),Z3385,(R u18 Z1094 18)⟩⟩,⟨⟨Z320,Z1404,(R (R Z2646 u119 119) u123 123),Z3937⟩,⟨(R u107 Z554 107),(R u98 Z1739 98),(R Z2883 u184 184),Z4046⟩,⟨(R u48 Z797 48),(R u48 Z2016 48),(R u63 Z3135 63),(R Z4157 u126 126)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u107 Z2259 107),Z3602,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1259 u26 26),(R u48 Z2345 48),Z3774⟩,⟨Z396,(R Z1495 u95 95),(R Z2722 u181 181),(R Z3967 u79 79)⟩,⟨Z630,(R u98 Z1836 98),Z2958,(R Z4073 u96 96)⟩,⟨(R (R Z964 u81 81) u84 84),Z2070,(R u63 Z3237 63),(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨(R u1 Z206 1),(R u90 (R u82 Z1328 82) 90),(R (R u48 Z2460 48) u176 176),Z3898⟩,⟨(R u65 Z437 65),(R u63 Z1562 63),Z2756,Z4005⟩,⟨Z713,(R u34 Z1910 34),(R u63 Z3025 63),Z4100⟩,⟨Z1048,(R u98 Z2163 98),(R u63 Z3269 63),Z1048⟩⟩,⟨⟨Z288,Z1370,Z2603,Z3918⟩,⟨Z512,(R u34 (R u1 Z1668 1) 34),(R u63 Z2820 63),Z4031⟩,⟨Z782,Z1962,Z3113,(R Z4131 u109 109)⟩,⟨(R Z1151 u151 151),(R (R u107 Z2222 107) u123 123),Z3489,(R Z1151 u151 151)⟩⟩,⟨⟨Z332,(R u90 Z1423 90),Z2654,Z3944⟩,⟨Z575,(R Z1770 u43 43),Z2904,(R Z4050 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u48 Z2025 48),(R u63 Z3139 63),(R Z4161 u126 126)⟩,⟨Z1189,Z2281,Z3635,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u90 Z1267 90),Z2382,Z3813⟩,⟨Z401,Z1500,Z2736,(R Z3973 u79 79)⟩,⟨Z634,(R u98 Z1841 98),(R Z2962 u123 123),(R Z4077 u96 96)⟩,⟨(R u18 Z971 18),(R u107 Z2106 107),(R u63 Z3242 63),(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u90 (R u82 Z1334 82) 90),Z2512,(R Z3903 u96 96)⟩,⟨(R u65 Z447 65),(R u63 Z1569 63),Z2767,(R Z4015 u126 126)⟩,⟨Z721,(R u98 Z1936 98),(R Z3042 u43 43),Z4106⟩,⟨Z1069,(R u107 Z2200 107),(R u63 Z3273 63),Z1069⟩⟩,⟨⟨Z302,(R (R Z1390 u95 95) u123 123),(R Z2620 u179 179),Z3924⟩,⟨Z524,(R u98 (R u65 Z1694 65) 98),(R u63 Z2826 63),(R Z4035 u96 96)⟩,⟨(R u48 Z786 48),(R Z1984 u167 167),(R (R Z3120 u123 123) u128 128),Z4145⟩,⟨Z1156,(R u48 Z2240 48),Z3496,Z1156⟩⟩,⟨⟨Z345,Z1447,Z2671,Z3949⟩,⟨Z606,(R u107 Z1789 107),(R (R Z2910 u119 119) u128 128),(R Z4055 u109 109)⟩,⟨(R u18 Z890 18),Z2034,(R u127 Z3165 127),Z4165⟩,⟨Z1196,(R Z2297 u173 173),Z3642,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1218,(R u48 Z2330 48),Z3725⟩,⟨(R Z352 u79 79),(R Z1471 u157 157),Z2690,Z3958⟩,⟨Z615,(R u34 Z1802 34),(R Z2935 u185 185),Z4062⟩,⟨Z936,Z2047,(R Z3198 u190 190),Z936⟩⟩,⟨⟨(R u65 Z130 65),Z1277,(R u63 Z2398 63),Z3850⟩,⟨Z406,Z1510,(R Z2747 u119 119),(R Z3979 u79 79)⟩,⟨(R (R Z666 u79 79) u109 109),Z1882,Z2994,(R Z4084 u109 109)⟩,⟨Z1023,(R u98 Z2145 98),(R (R u63 Z3247 63) u191 191),Z1023⟩⟩,⟨⟨(R u65 Z233 65),Z1356,(R (R Z2539 u81 81) u114 114),Z3910⟩,⟨Z486,Z1617,(R (R (R Z2804 u86 86) u114 114) u126 126),Z4021⟩,⟨(R Z749 u143 143),(R u98 Z1944 98),Z3081,Z4112⟩,⟨(R Z1075 u81 81),(R u107 Z2209 107),Z3325,(R Z1075 u81 81)⟩⟩,⟨⟨Z315,Z1399,(R (R Z2641 u119 119) u123 123),Z3934⟩,⟨Z546,(R u98 Z1732 98),Z2869,Z4042⟩,⟨Z794,(R Z2010 u119 119),(R u63 Z3126 63),Z4154⟩,⟨(R (R Z1177 u95 95) u119 119),(R u107 Z2253 107),Z3553,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1235,Z2339,Z3765⟩,⟨Z392,Z1491,Z2700,(R Z3964 u79 79)⟩,⟨Z621,(R u98 Z1826 98),Z2955,(R Z4067 u96 96)⟩,⟨Z961,(R Z2059 u112 112),(R u63 Z3233 63),Z961⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u90 (R u82 Z1322 82) 90),(R (R u48 Z2456 48) u176 176),Z3895⟩,⟨(R u1 Z424 1),(R u90 Z1532 90),(R Z2752 u119 119),(R Z3987 u96 96)⟩,⟨Z671,(R Z1903 u109 109),(R (R Z3012 u114 114) u126 126),Z4097⟩,⟨Z1043,(R u98 Z2154 98),(R u63 Z3266 63),Z1043⟩⟩,⟨⟨Z244,(R Z1364 u155 155),(R u34 (R u18 Z2561 18) 34),Z3915⟩,⟨(R u90 Z495 90),(R Z1631 u160 160),(R u63 Z2814 63),Z4028⟩,⟨Z779,Z1955,(R Z3094 u188 188),(R Z4128 u109 109)⟩,⟨Z1129,(R (R u107 Z2219 107) u123 123),Z3422,Z1129⟩⟩,⟨⟨Z323,Z1411,Z2647,Z3938⟩,⟨(R u107 Z558 107),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2884 u184 184),Z4047⟩,⟨Z814,(R u48 Z2019 48),(R u63 Z3136 63),Z4158⟩,⟨Z1182,Z2265,Z3613,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u90 Z1262 90),(R (R (R Z2376 u109 109) u112 112) u126 126),Z3794⟩,⟨Z398,(R Z1496 u95 95),(R Z2724 u181 181),(R Z3968 u79 79)⟩,⟨Z631,(R u98 Z1837 98),(R Z2959 u123 123),(R Z4074 u96 96)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z2088 u43 43),(R u63 Z3238 63),(R (R Z966 u81 81) u84 84)⟩⟩,⟨⟨(R u1 Z207 1),(R u90 (R u82 Z1329 82) 90),Z2488,Z3900⟩,⟨(R u65 Z441 65),(R u63 Z1563 63),Z2757,Z4009⟩,⟨Z718,(R u34 Z1917 34),(R u63 Z3029 63),(R Z4101 u126 126)⟩,⟨Z1063,Z2166,(R u63 (R u48 Z3270 48) 63),Z1063⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1375,(R Z2615 u179 179),(R Z3919 u79 79)⟩,⟨Z513,(R u34 (R u1 Z1669 1) 34),(R u63 Z2821 63),Z4032⟩,⟨Z783,(R Z1979 u167 167),Z3117,(R (R Z4132 u109 109) u126 126)⟩,⟨(R Z1153 u151 151),Z2223,Z3491,(R Z1153 u151 151)⟩⟩,⟨⟨Z333,(R u90 Z1424 90),Z2655,Z3945⟩,⟨Z593,(R u107 Z1777 107),(R (R Z2906 u119 119) u128 128),Z4051⟩,⟨(R u18 (R u1 Z836 1) 18),(R u48 Z2026 48),(R u63 Z3140 63),Z4162⟩,⟨Z1190,Z2283,Z3637,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u90 Z1268 90),(R u63 (R u48 Z2385 48) 63),Z3816⟩,⟨Z402,Z1502,Z2743,(R Z3975 u79 79)⟩,⟨Z637,Z1852,(R Z2964 u123 123),(R (R Z4078 u96 96) u126 126)⟩,⟨(R u18 Z972 18),(R Z2115 u109 109),(R u63 Z3243 63),(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u90 Z1337 90),Z2513,Z3904⟩,⟨(R u65 Z449 65),(R u63 Z1571 63),Z2776,Z4017⟩,⟨Z722,(R u98 Z1937 98),Z3071,Z4108⟩,⟨(R (R Z1070 u81 81) u86 86),(R u107 Z2201 107),(R u63 (R u48 Z3274 48) 63),(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨Z308,(R Z1391 u123 123),Z2623,(R Z3925 u96 96)⟩,⟨Z529,(R u98 (R u65 Z1695 65) 98),Z2829,Z4036⟩,⟨(R u48 Z787 48),(R Z2005 u119 119),(R Z3121 u123 123),Z4147⟩,⟨Z1158,(R u48 Z2241 48),Z3498,Z1158⟩⟩,⟨⟨(R Z347 u79 79),Z1455,Z2673,(R Z3951 u109 109)⟩,⟨Z611,(R u107 Z1790 107),(R Z2911 u128 128),Z4057⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2040,(R (R Z3175 u109 109) u126 126),(R Z4166 u126 126)⟩,⟨Z1197,(R Z2299 u173 173),Z3691,Z1197⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
