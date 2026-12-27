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
private def s2577777 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1548349) (lf 7449927727) (lf 136353267253326)) (node (lf 12013756563) (lf 1053954476615417994) (lf 136905573990584) (lf 12013756563)) (node (lf 18144022437905) (lf 14967054487) (lf 3162439) (lf 18144022437905)) (node (lf 131953275027600) (lf 860261) (lf 737310) (lf 131953275027600))) (node (node (lf 13356032135) (lf 12416589985) (lf 1085497268139327664) (lf 136354877866086)) (node (lf 30238650327059) (lf 4058707078566841499718) (lf 138004951548090) (lf 30238650327059)) (node (lf 30239724216359) (lf 8120901657) (lf 3219847) (lf 30239724216359)) (node (lf 1548467) (lf 66528037642343) (lf 11677491246) (lf 1548467))) (node (node (lf 112159850864778) (lf 1679555) (lf 133605898215603) (lf 112159850864778)) (node (lf 7969822186296669536392) (lf 101553901283135817486237712) (lf 909375) (lf 7969822186296669536392)) (node (lf 90067113590792198824411146) (lf 6241869901) (lf 85772107743256) (lf 90067113590792198824411146)) (node (lf 101717107859607) (lf 4501501009324950503466) (lf 128655075131446) (lf 101717107859607))) (node (node (lf 97317584773263) (lf 7047028745) (lf 8121147447) (lf 97317584773263)) (node (lf 121506840682651) (lf 14295916691) (lf 3277077) (lf 121506840682651)) (node (lf 4058562945784431820814) (lf 6375989279) (lf 100066027552796) (lf 4058562945784431820814)) (node (lf 16711622809) (lf 68727060930667) (lf 737347) (lf 16711622809)))) (node (node (node (lf 1204363) (lf 12685107357) (lf 62129856946257) (lf 15704342618)) (node (lf 1220629) (lf 14832738507) (lf 8389615723) (lf 1220629)) (node (lf 2214830097) (lf 14161600663) (lf 3318163) (lf 2214830097)) (node (lf 11289920813158002606098) (lf 4353927054535982596166) (lf 16241279006) (lf 11289920813158002606098))) (node (node (lf 1138699) (lf 12617908384) (lf 4501537042520553046098) (lf 136355146301546)) (node (lf 10268893319) (lf 936862535504150670) (lf 4722929499901061201980) (lf 10268893319)) (node (lf 127005875364007) (lf 14564270233) (lf 95667175669776) (lf 127005875364007)) (node (lf 1515669) (lf 108807751488355205353373736) (lf 11677769774) (lf 1515669))) (node (node (lf 43432789811215) (lf 1745101) (lf 1099011914909499570) (lf 43432789811215)) (node (lf 50031738724379) (lf 114912858284177) (lf 2048222) (lf 50031738724379)) (node (lf 129205167022219) (lf 8389369941) (lf 102264782405656) (lf 129205167022219)) (node (lf 101167352037526) (lf 138004616011947) (lf 12214829110) (lf 101167352037526))) (node (node (lf 7674638256168252850316) (lf 13490512009) (lf 2039929) (lf 7674638256168252850316)) (node (lf 8117288054694580748428) (lf 7852433429) (lf 3326245) (lf 8117288054694580748428)) (node (lf 97318524477583) (lf 576512435524665376) (lf 10469720092) (lf 97318524477583)) (node (lf 4501284810151336230938) (lf 132507057873101) (lf 15705071722) (lf 4501284810151336230938)))) (node (node (node (lf 2617319431) (lf 4228341807) (lf 4722875450107657584688) (lf 1015898)) (node (lf 10537345173) (lf 15906513101) (lf 8255332443) (lf 10537345173)) (node (lf 10805780625) (lf 118761350283414) (lf 3342697) (lf 10805780625)) (node (lf 16308953267) (lf 128108608643239) (lf 13825064995) (lf 16308953267))) (node (node (lf 13624254603) (lf 680003) (lf 138005152948451) (lf 16107143280)) (node (lf 819738705199775878) (lf 1712209) (lf 1056879) (lf 819738705199775878)) (node (lf 126455515504774) (lf 1117012018828214424) (lf 113259361976336) (lf 126455515504774)) (node (lf 2007189) (lf 136905372803273) (lf 133052584837166) (lf 2007189))) (node (node (lf 43433863667727) (lf 13893181639) (lf 13724918087124272316500) (lf 43433863667727)) (node (lf 102814874558611) (lf 941365585509941392) (lf 8658034801) (lf 102814874558611)) (node (lf 128655344099466) (lf 14832795804) (lf 126454038577176) (lf 128655344099466)) (node (lf 1515703) (lf 129207851638955) (lf 12483076154) (lf 1515703))) (node (node (lf 5570256915) (lf 15638012041) (lf 4722911483303528562744) (lf 5570256915)) (node (lf 8117414157133615890572) (lf 14295916693) (lf 3326259) (lf 8117414157133615890572)) (node (lf 96768768655502) (lf 63229100089443) (lf 133051376877596) (lf 96768768655502)) (node (lf 102816351084699) (lf 7584211051) (lf 1015875) (lf 102816351084699)))) (node (node (node (lf 11208351879) (lf 4228243487) (lf 132506990739664) (lf 1015909)) (node (lf 1237015) (lf 15906480269) (lf 8255135803) (lf 1237015)) (node (lf 811043) (lf 8120901717) (lf 3309941) (lf 811043)) (node (lf 133603213631667) (lf 127558852821158) (lf 16643981347) (lf 133603213631667))) (node (node (lf 11476885643) (lf 1728707) (lf 134706483716275) (lf 11476885643)) (node (lf 88520954929289) (lf 5436465169) (lf 1007679) (lf 88520954929289)) (node (lf 1400875) (lf 4501428942933745877018) (lf 131951059927056) (lf 1400875)) (node (lf 4353710855362368126998) (lf 1925227) (lf 13087719478) (lf 4353710855362368126998))) (node (node (lf 113811198713999) (lf 127007486173319) (lf 16443662549) (lf 113811198713999)) (node (lf 102265051635850) (lf 1728595) (lf 3187075) (lf 102265051635850)) (node (lf 1433647) (lf 778319) (lf 136349643374616) (lf 1433647)) (node (lf 16711622839) (lf 1062978719843958954) (lf 133053390143546) (lf 16711622839))) (node (node (lf 14161191059) (lf 113813212455051) (lf 136905641107641) (lf 14161191059)) (node (lf 3468267126628559273998) (lf 14967054547) (lf 3227973) (lf 3468267126628559273998)) (node (lf 11879702673) (lf 128658297348290) (lf 12214255646) (lf 11879702673)) (node (lf 1126003273486450858) (lf 7449960551) (lf 126457662455886) (lf 1126003273486450858))))) (node (node (node (node (lf 1138823) (lf 68723570860077) (lf 7449731119) (lf 13825441870)) (node (lf 14161240211) (lf 1679437) (lf 136904768684216) (lf 14161240211)) (node (lf 2214846489) (lf 14564253847) (lf 3244369) (lf 2214846489)) (node (lf 1466419) (lf 893029) (lf 15435874334) (lf 1466419))) (node (node (lf 110511187435657) (lf 103366442483872) (lf 1990771) (lf 15436054630)) (node (lf 30238650327047) (lf 4058707078566841499662) (lf 68727329366109) (lf 30238650327047)) (node (lf 30239724199943) (lf 16711885013) (lf 83572547584016) (lf 30239724199943)) (node (lf 1466517) (lf 66528037642313) (lf 13087653934) (lf 1466517))) (node (node (lf 1171471) (lf 1745091) (lf 1126034063570518226) (lf 1171471)) (node (lf 1269787) (lf 132505178595533) (lf 778303) (lf 1269787)) (node (lf 102816082649227) (lf 8389369947) (lf 10200793112) (lf 102816082649227)) (node (lf 100617327796375) (lf 4501501008774590709802) (lf 131953610063926) (lf 100617327796375))) (node (node (lf 114910844690577) (lf 14027399367) (lf 7986896999) (lf 114910844690577)) (node (lf 121506840682645) (lf 16309182611) (lf 3293461) (lf 121506840682645)) (node (lf 4058562945234340462606) (lf 1827023) (lf 102265050841116) (lf 4058562945234340462606)) (node (lf 16711622809) (lf 68726792478797) (lf 1597530) (lf 16711622809)))) (node (node (node (lf 1597579) (lf 12685107357) (lf 4722875450107926216784) (lf 16107044954)) (node (lf 1243039678521843730) (lf 15906480331) (lf 8389615707) (lf 1243039678521843730)) (node (lf 2214797329) (lf 14966907031) (lf 3195235) (lf 2214797329)) (node (lf 11289920815357025861650) (lf 4353927054535982596134) (lf 16643981342) (lf 11289920815357025861650))) (node (node (lf 9597722763) (lf 12349472928) (lf 4501537042520553046066) (lf 15704490090)) (node (lf 12282175639) (lf 999913480378728590) (lf 4722929499900524331068) (lf 12282175639)) (node (lf 127005338427527) (lf 16711884953) (lf 100065222246416) (lf 127005338427527)) (node (lf 2007225) (lf 136905372803303) (lf 126455514972206) (lf 2007225))) (node (node (lf 43433863553039) (lf 116561924391106) (lf 1126033512673722546) (lf 43433863553039)) (node (lf 50029859659795) (lf 132505178595473) (lf 8658067577) (lf 50029859659795)) (node (lf 102266259726474) (lf 8389369933) (lf 13087473688) (lf 102266259726474)) (node (lf 100617260679318) (lf 130307900137643) (lf 13087752250) (lf 100617260679318))) (node (node (lf 7674638256168252850312) (lf 14564335817) (lf 66528440393833) (lf 7674638256168252850312)) (node (lf 8117414157133615939732) (lf 14564368595) (lf 3326251) (lf 8117414157133615939732)) (node (lf 96218744414351) (lf 576512435524599840) (lf 126454307012636) (lf 96218744414351)) (node (lf 4501284810151336165402) (lf 16108069098) (lf 16107724912) (lf 4501284810151336165402)))) (node (node (node (lf 9597689991) (lf 4228341791) (lf 132507057856721) (lf 15435874405)) (node (lf 117108525703317) (lf 14027432077) (lf 8255332411) (lf 117108525703317)) (node (lf 88521156264080) (lf 122060287819926) (lf 3244397) (lf 88521156264080)) (node (lf 12550824083) (lf 128108608413863) (lf 15435874339) (lf 12550824083))) (node (node (lf 10403045515) (lf 811075) (lf 138005152948435) (lf 136355683172466)) (node (lf 1253401) (lf 5436465229) (lf 1056831) (lf 1253401)) (node (lf 126456052375686) (lf 51133398212635) (lf 9664413712) (lf 126456052375686)) (node (lf 1098981675520901268) (lf 131957033582792) (lf 136351119769646) (lf 1098981675520901268))) (node (node (lf 96216999387275) (lf 15503794375) (lf 13724936101522781798484) (lf 96216999387275)) (node (lf 102814874558603) (lf 1080978823360118928) (lf 1056889) (lf 102814874558603)) (node (lf 1053944579064422538) (lf 14832730268) (lf 128653061865496) (lf 1053944579064422538)) (node (lf 12416639129) (lf 138004481532075) (lf 126456320278586) (lf 12416639129))) (node (node (lf 5570453523) (lf 1663051) (lf 4722911483303528431672) (lf 5570453523)) (node (lf 3468132018089646800910) (lf 14832836821) (lf 3350935) (lf 3468132018089646800910)) (node (lf 96218677297294) (lf 106993846205060452603936802) (lf 136349911810076) (lf 96218677297294)) (node (lf 138001260109995) (lf 7584211047) (lf 1597564) (lf 138001260109995)))) (node (node (node (lf 13355835527) (lf 12685090993) (lf 132506990739632) (lf 128658296356966)) (node (lf 17044108140563) (lf 8707854109071898132620) (lf 16846315755) (lf 17044108140563)) (node (lf 368681) (lf 5973385241) (lf 3342709) (lf 368681)) (node (lf 133602945163411) (lf 127558852591782) (lf 1015843) (lf 133602945163411))) (node (node (lf 13624369291) (lf 1859779) (lf 138005018599635) (lf 13624369291)) (node (lf 119307817394327) (lf 62127843434513) (lf 974959) (lf 119307817394327)) (node (lf 58827026571307) (lf 4501428942933745811482) (lf 133050571571216) (lf 58827026571307)) (node (lf 4353710855362368028694) (lf 61030211084363) (lf 113261912113206) (lf 4353710855362368028694))) (node (node (lf 113811198697611) (lf 15503777927) (lf 16712114389) (lf 113811198697611)) (node (lf 102264984453258) (lf 63228026200147) (lf 3326211) (lf 102264984453258)) (node (lf 4058562945784431853606) (lf 778271) (lf 10201563160) (lf 4058562945784431853606)) (node (lf 136901614297241) (lf 1126029664986939562) (lf 136351925076026) (lf 136901614297241))) (node (node (lf 10403111059) (lf 129206375243915) (lf 136904835801273) (lf 10403111059)) (node (lf 1318945) (lf 14564352199) (lf 3260741) (lf 1318945)) (node (lf 16174686383) (lf 133056343859394) (lf 12482723870) (lf 16174686383)) (node (lf 1126003273486450842) (lf 7449960527) (lf 128656685744206) (lf 1126003273486450842))))) (node (node (node (node (lf 1204359) (lf 68723570860061) (lf 110620845065368920025317422) (lf 827482)) (node (lf 14161436819) (lf 7315628109) (lf 2056315) (lf 14161436819)) (node (lf 2214846481) (lf 14967005383) (lf 3162451) (lf 2214846481)) (node (lf 63225878470707) (lf 958565) (lf 15704342558) (lf 63225878470707))) (node (node (lf 109960827576454) (lf 12617973936) (lf 67627817787443) (lf 131957099724906)) (node (lf 10268893331) (lf 4058707078566841466894) (lf 4722929499901061333084) (lf 10268893331)) (node (lf 56628540203047) (lf 14564368537) (lf 85771570872336) (lf 56628540203047)) (node (lf 2007219) (lf 66528037642281) (lf 113261375242286) (lf 2007219))) (node (node (lf 17043571204107) (lf 1679561) (lf 1126034063570518194) (lf 17043571204107)) (node (lf 32437673631771) (lf 114912858316945) (lf 4722915986902753198142) (lf 32437673631771)) (node (lf 129205167055019) (lf 6241869853) (lf 95667712540696) (lf 129205167055019)) (node (lf 101167352135846) (lf 138004616012003) (lf 133053121708086) (lf 101167352135846))) (node (node (lf 7674566190327676371080) (lf 14564270279) (lf 7986896951) (lf 7674566190327676371080)) (node (lf 121508719763613) (lf 1089987672217763986) (lf 3178789) (lf 121508719763613)) (node (lf 97318524510375) (lf 6241853521) (lf 13087506460) (lf 97318524510375)) (node (lf 1531963) (lf 110016382146554406048989228) (lf 15435874371) (lf 1531963)))) (node (node (node (lf 1597587) (lf 1548445) (lf 4722875450107926216752) (lf 16241279066)) (node (lf 10268876947) (lf 13758980237) (lf 8389615675) (lf 10268876947)) (node (lf 10805813401) (lf 122060287918278) (lf 3342691) (lf 10805813401)) (node (lf 12550856883) (lf 4353927053985891008550) (lf 1015838) (lf 12550856883))) (node (node (lf 10403029131) (lf 581699) (lf 4501537042520552914994) (lf 133057014022256)) (node (lf 12282159251) (lf 999913480378695822) (lf 1056891) (lf 12282159251)) (node (lf 127005875298439) (lf 136903762026649) (lf 102264245534736) (lf 127005875298439)) (node (lf 1548437) (lf 132506789404873) (lf 128654538260526) (lf 1548437))) (node (node (lf 43432789794827) (lf 1630279) (lf 2007157) (lf 43432789794827)) (node (lf 50029859659787) (lf 132505178579089) (lf 8658067569) (lf 50029859659787)) (node (lf 128655344124075) (lf 8389369885) (lf 113259898847256) (lf 128655344124075)) (node (lf 1515577) (lf 138004481728715) (lf 113262180548666) (lf 1515577))) (node (node (lf 7674638256168252833928) (lf 15638077641) (lf 66528440393817) (lf 7674638256168252833928)) (node (lf 8117414157133615939724) (lf 14832804051) (lf 3162419) (lf 8117414157133615939724)) (node (lf 96768768688294) (lf 576512435256164384) (lf 128653330300956) (lf 96768768688294)) (node (lf 4501284809600976371738) (lf 15906717900) (lf 16241942642) (lf 4501284809600976371738)))) (node (node (node (lf 11208302727) (lf 4228309039) (lf 132507057856689) (lf 15704342629)) (node (lf 14295441557) (lf 15906611405) (lf 8255266907) (lf 14295441557)) (node (lf 352291) (lf 122059885166742) (lf 3211631) (lf 352291)) (node (lf 16308986035) (lf 127008828350631) (lf 15704342563) (lf 16308986035))) (node (node (lf 11476787339) (lf 1630403) (lf 138005152948403) (lf 16241361010)) (node (lf 3246879176145877778452) (lf 5436465225) (lf 1007735) (lf 3246879176145877778452)) (node (lf 1035927981531652230) (lf 67626072629275) (lf 126453501706256) (lf 1035927981531652230)) (node (lf 1499191) (lf 136355080093896) (lf 11677958190) (lf 1499191))) (node (node (lf 113809185431691) (lf 15503843527) (lf 136905641320661) (lf 113809185431691)) (node (lf 85772310036618) (lf 1080978823360086160) (lf 1056881) (lf 85772310036618)) (node (lf 4094009387) (lf 1826911) (lf 131951596797976) (lf 4094009387)) (node (lf 16711622839) (lf 1126029664987136202) (lf 128655343566906) (lf 16711622839))) (node (node (lf 10134659219) (lf 58829979639883) (lf 4722911483302723125304) (lf 10134659219)) (node (lf 3468267126628559306774) (lf 16443449557) (lf 3178821) (lf 3468267126628559306774)) (node (lf 1450033) (lf 106994141352965631956762658) (lf 10469998620) (lf 1450033)) (node (lf 138001260044443) (lf 7584211023) (lf 13825163342) (lf 138001260044443)))) (node (node (node (lf 11208417415) (lf 12685090977) (lf 132506990543024) (lf 131956831289446)) (node (lf 17044108140551) (lf 1695823) (lf 16846315707) (lf 17044108140551)) (node (lf 1315106069726691362) (lf 8120901705) (lf 3252619) (lf 1315106069726691362)) (node (lf 133603213598867) (lf 127008761233574) (lf 100067235512366) (lf 133603213598867))) (node (node (lf 13624500363) (lf 11953940565911115726914) (lf 138005018599603) (lf 13624500363)) (node (lf 119309428007049) (lf 5436416017) (lf 974911) (lf 119309428007049)) (node (lf 58827831894059) (lf 1810525) (lf 136349106503696) (lf 58827831894059)) (node (lf 4353710854812276670486) (lf 4501501009324950700106) (lf 12214550582) (lf 4353710854812276670486))) (node (node (lf 113811198697607) (lf 8486430125394151096454) (lf 8121147507) (lf 113811198697607)) (node (lf 1286173) (lf 12470512450370236071954) (lf 3350935) (lf 1286173)) (node (lf 4058499894839557275662) (lf 6376087631) (lf 10469228572) (lf 4058499894839557275662)) (node (lf 1515673) (lf 1126029114627145898) (lf 12483264570) (lf 1515673))) (node (node (lf 12013723795) (lf 129206509461643) (lf 136905574121688) (lf 12013723795)) (node (lf 18144022470681) (lf 14564352151) (lf 3293509) (lf 18144022470681)) (node (lf 132503030849681) (lf 133056612294850) (lf 1597470) (lf 132503030849681)) (node (lf 1126003273486385306) (lf 7449960495) (lf 131955220676686) (lf 1126003273486385306))))) (node (node (node (node (lf 1597575) (lf 1548475) (lf 1974385) (lf 15435874394)) (node (lf 7748434236364146507923) (lf 14027432139) (lf 8389615731) (lf 7748434236364146507923)) (node (lf 2214830105) (lf 14967005335) (lf 3277139) (lf 2214830105)) (node (lf 63225610002451) (lf 1892455) (lf 16107044894) (lf 63225610002451))) (node (node (lf 109961364447366) (lf 12617973920) (lf 64329148424243) (lf 133056611369066)) (node (lf 100615582834823) (lf 999913480378728646) (lf 4722929499901061333052) (lf 100615582834823)) (node (lf 100617059360903) (lf 16711885001) (lf 9663922192) (lf 100617059360903)) (node (lf 1548473) (lf 108807751456828358694338600) (lf 11677679662) (lf 1548473))) (node (node (lf 25840603766799) (lf 1745097) (lf 1126034063570387122) (lf 25840603766799)) (node (lf 50029859676187) (lf 132505178595529) (lf 2056415) (lf 50029859676187)) (node (lf 129204361715851) (lf 68725718605853) (lf 100065759117336) (lf 129204361715851)) (node (lf 101167352135830) (lf 130307900334283) (lf 136351656640566) (lf 101167352135830))) (node (node (lf 7674638247921714299016) (lf 15638012103) (lf 7986798647) (lf 7674638247921714299016)) (node (lf 6936696433977169445004) (lf 7852433491) (lf 3309861) (lf 6936696433977169445004)) (node (lf 97318524510351) (lf 576512435524665424) (lf 113260167282716) (lf 97318524510351)) (node (lf 4501284810151336230954) (lf 110016824868412175078228012) (lf 15436636262) (lf 4501284810151336230954)))) (node (node (node (lf 106662426919046) (lf 4228341815) (lf 4722875450107926020144) (lf 16643981402)) (node (lf 10537312403) (lf 14832771277) (lf 8255332459) (lf 10537312403)) (node (lf 10805813393) (lf 122060287918230) (lf 3211625) (lf 10805813393)) (node (lf 12282388627) (lf 128108608643271) (lf 12482723875) (lf 12282388627))) (node (node (lf 11476770955) (lf 614467) (lf 4501537041969656250418) (lf 136355548954736)) (node (lf 12282159239) (lf 999912930287337614) (lf 1056887) (lf 12282159239)) (node (lf 100067236438150) (lf 136903761928345) (lf 13087408144) (lf 100067236438150)) (node (lf 2007229) (lf 136904835915977) (lf 131953073193006) (lf 2007229))) (node (node (lf 43432789794823) (lf 12027736542807803314182) (lf 68727597867123) (lf 43432789794823)) (node (lf 50031738740763) (lf 132505178546321) (lf 1056893) (lf 50031738740763)) (node (lf 128654538793098) (lf 14832795852) (lf 10201284632) (lf 128654538793098)) (node (lf 66524279136281) (lf 138004481728683) (lf 12482986042) (lf 66524279136281))) (node (node (lf 3422724115) (lf 15638143177) (lf 66528440295513) (lf 3422724115)) (node (lf 8117414155484147122316) (lf 16443416787) (lf 3309875) (lf 8117414155484147122316)) (node (lf 96768768688270) (lf 1859683) (lf 131951865233436) (lf 96768768688270)) (node (lf 138001394393259) (lf 16108069068) (lf 16644595832) (lf 138001394393259)))) (node (node (node (lf 10134610055) (lf 4228309023) (lf 132506789224625) (lf 16107044965)) (node (lf 14295474325) (lf 14832738445) (lf 8255266875) (lf 14295474325)) (node (lf 417827) (lf 1777753) (lf 3285391) (lf 417827)) (node (lf 102816619585683) (lf 127558852821190) (lf 16107044899) (lf 102816619585683))) (node (node (lf 13624270987) (lf 1663171) (lf 134706483716307) (lf 16644014200)) (node (lf 3246879176145877778440) (lf 7583965263) (lf 1007727) (lf 3246879176145877778440)) (node (lf 7046897705) (lf 4501428942933745877066) (lf 128652524994576) (lf 7046897705)) (node (lf 4353710855362368127014) (lf 136355549880520) (lf 102266795671606) (lf 4353710855362368127014))) (node (node (lf 113809185431687) (lf 13893165191) (lf 16712114419) (lf 113809185431687)) (node (lf 102265051635858) (lf 1080978823225868432) (lf 3162371) (lf 102265051635858)) (node (lf 7315365933) (lf 778331) (lf 133051108442136) (lf 7315365933)) (node (lf 12416639129) (lf 1126029664987136170) (lf 131953878499386) (lf 12416639129))) (node (node (lf 10403094675) (lf 129206509478091) (lf 136905641238745) (lf 10403094675)) (node (lf 3468267126628559306766) (lf 16443482325) (lf 3195205) (lf 3468267126628559306766)) (node (lf 62125695688721) (lf 133606435250403) (lf 11677319198) (lf 62125695688721)) (node (lf 846779546229620890) (lf 7584210991) (lf 13825253454) (lf 846779546229620890)))) (node (node (node (lf 13355901063) (lf 12685025441) (lf 132506722107568) (lf 133056342933606)) (node (lf 30238650343447) (lf 61028331806795) (lf 16846250171) (lf 30238650343447)) (node (lf 1368103) (lf 5973286937) (lf 3187075) (lf 1368103)) (node (lf 1515699) (lf 1908841) (lf 102266258800686) (lf 1515699))) (node (node (lf 112710479126669) (lf 1646787) (lf 138005018468531) (lf 112710479126669)) (node (lf 7969822190145161576596) (lf 7583965201) (lf 909407) (lf 7969822190145161576596)) (node (lf 58827026554891) (lf 6241869909) (lf 9664692240) (lf 58827026554891)) (node (lf 101717107957911) (lf 4501501009324950700074) (lf 126456051843126) (lf 101717107957911))) (node (node (lf 783705509597364358) (lf 7047028807) (lf 8121147495) (lf 783705509597364358)) (node (lf 3394471143134332141588) (lf 16309199059) (lf 3178773) (lf 3394471143134332141588)) (node (lf 4058562945784431853582) (lf 6376087583) (lf 95667980976156) (lf 4058562945784431853582)) (node (lf 2039993) (lf 1941613) (lf 13826023502) (lf 2039993))) (node (node (lf 14161207443) (lf 927853687049044106) (lf 136905574121656) (lf 14161207443)) (node (lf 2214846493) (lf 14967054535) (lf 3342661) (lf 2214846493)) (node (lf 16174686353) (lf 827491) (lf 13825064990) (lf 16174686353)) (node (lf 1126002723126591642) (lf 7449927759) (lf 133054732320846) (lf 1126002723126591642))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18e61f983f50bf1 0xaaa31dc26b0495 0x16aa31ec2af04c6 0x16ba31fc61d07ee) (w 0x18fe31f83f30802 0x1552320c3210aa1 0x17a321c62f0642 0xb141554645806a)) (q (w 0x1882324c0590c8f 0x9ac19846418c82 0x19361bb83968c97 0x174a194c3290495) (w 0x1312327c607019e 0xfcc26246518932 0x195600b82ac8ca7 0xab432bc2870c75))) (q (q (w 0xb14164824a8cb3 0x13e428e85128593 0x5ca1f3c23d07ce 0x4940ad465b828a) (w 0x29c09381c88cbb 0xafc085836c814f 0x125424b85ce8cbf 0xfc41fc861c8cc3)) (q (w 0x199606780f68cc7 0x16fa32cc659055d 0x1882333c45f08c2 0x199e33385c708ce) (w 0x19a61ab835b0b01 0x3a335c13d02bd 0x147c276466d833a 0xb0c13c82a689db)))) (q (q (q (w 0x54013466f898e 0x19ce1d084748ce3 0x19d60b7803707b5 0x40c33bc09f01f1) (w 0xcac2414679842e 0x3ce1ad80f28cf7 0x1772107c20f0af5 0x3a33ec5cf0916)) (q (w 0x344069867f8bc6 0x17cc00746818b9e 0x1a162e5800e8d07 0xca2343c255054d) (w 0x4a40b64329864a 0x36400480d68d13 0x3660c181e881af 0x1a2e30084610b75))) (q (q (w 0x1202346c5b9001d 0x81c2db468f8656 0x1a4e24384a88d23 0x162a34ac4f50479) (w 0x1a662bc869788c2 0x1a6e2c383f50afd 0x137608e84dd09d1 0x7e2274c4570901)) (q (w 0x5b234ec1fb0072 0x8e418a469f828a 0x5141ed46a1846a 0x5ec11246a3893e) (w 0x1a9e1bb83d68d4b 0x1aa631183ab0c61 0x1aae2da817b0c61 0x1ab62d583ab0b5d))))) (q (q (q (q (w 0xab4153803700bd 0x1ac60d081c48d5f 0x19842ea84990c11 0x15dc109859e8cc3) (w 0x864108857a8d67 0x4a435846b58d66 0x16941b085768d63 0x161c1f885848d6f)) (q (w 0x1aee094839a8d73 0x15fa35ec12902e5 0x161235fc58307fe 0x1312360c57f07f6) (w 0x8ec1ce46c3890e 0xeac34d46c5846a 0x168c00746c78d7e 0x1b2e2ef800e8d93))) (q (q (w 0x1b362c483710b09 0x1b3e02d814302dd 0xc3a368c21902c1 0xed2369c32505c2) (w 0x1b5620e841b04da 0x1b5e1fc83f30c49 0x1b6626a84d30c5d 0x1b6e103818d03f1)) (q (w 0x1b76135826f083d 0xabc135828705ad 0xff42d746df855a 0xfc42d646e18c4a) (w 0xdf2370c6e107ee 0x1b8e005803b07b6 0xb5a372c29107dd 0x11ca16bc2470492)))) (q (q (q (w 0x96415646e7889e 0x81409e81ea8dd3 0x1bb60c281e88dd7 0x11ca377c3a10815) (w 0xf8425246f18642 0x1bd60ba815e8de7 0x1bde0cf81a703f5 0x6f237cc2050955)) (q (w 0x4f40b146fb830a 0x139428f84d68dfb 0x4ec09f811d0002 0x13961cf8470827f) (w 0x1bfe2c6844f0b15 0x2380c2050d25 0x1bc226bc4d909ae 0x113c25444d9839e))) (q (q (w 0x1c0e1f084aa8de3 0x7aa382c01f0559 0x6ea383c16f0272 0x4f42d94709823e) (w 0x804254470b8bb6 0x1c3e1a684a88e1b 0x58a388c2c70495 0xec1ee4713824a)) (q (w 0xdc1ee47158072 0x5dc2084717806a 0x1c6e15f84108e33 0x6e238ec12502c1) (w 0x1c860e7871f813e 0x10ba391c17b0b0d 0x147c282442f85b2 0x113c30144f589ea)))))) (q (q (q (q (q (w 0x1c9609e815a8a0b 0x103a393c2510625 0x954157472987c2 0x1cb61d084708e57) (w 0x1cbe00e80210629 0x1062398c2f30495 0x95c18a4733876a 0x1cde1ef84a48e6b)) (q (w 0x1ce623e81ab0905 0xe2a39dc44f08e1 0xe84206473d824a 0x1d061d9847c8e7f) (w 0x102a3a1c14702e5 0x127c1ea474587c2 0x111c22684728e8f 0x8ac0d382288e93))) (q (q (w 0x1d360cc81ca8e97 0x12aa3a7c19903fd 0x9241a94751868e 0xafc1b6435186a2) (w 0x1d4e17b844286a7 0x1d5618a8265061d 0x1d5e05680af001d 0x112a26cc46109b1)) (q (w 0xdea3acc49d0332 0x1174262475b872a 0x1d7e26784c48ebb 0x98c1cd476186ae) (w 0xa541f6476384da 0xfd415b82a28ecb 0xfc41f083bc8ecf 0xeac20f43bd8912)))) (q (q (q (w 0x1dae10980f48ed3 0x434113476d819e 0x1dc6067833a8edf 0x125413a80c70675) (w 0x1dd63b284188ee7 0xb921e1c2750785 0x6bc0fc47778936 0x12407b4779834a)) (q (w 0x84c06280f48ef7 0x1dfe19084748efb 0x127426447818742 0x1a400980268f07) (w 0x95418a401380da 0xd0c19d478586c6 0x6435747878916 0x117c2624789855a))) (q (q (w 0x1e3631f85ab0f17 0x169a3c7c1990889 0xadc20547918916 0x110c0d2844a8f27) (w 0x1e5e06380f48f2b 0x1243ccc2b90545 0x1e7619183108f37 0x16d23cfc19f0901)) (q (w 0xd0c2da47a18996 0x1e9608183690f47 0xda23d3c4cf0b69 0x40c2bb47a9868a) (w 0x1eb624585b48f57 0x1ec610b87af898a 0x1d3e24d81490e9d 0xddc3d9c4590885))))) (q (q (q (q (w 0x1ede15a836c8f6b 0x1ee62cf86b50ca1 0xda23ddc32106d1 0xae41b647bd8686) (w 0x1f0608185448f7f 0xda23e1c3430949 0x97418847c5869a 0x13123e3c3630eae)) (q (w 0x1f2e2d587c987fe 0xd542d387a50aed 0x1e7c18b832d0a8a 0x1e9624d8455088e) (w 0x126c0cc8459088d 0x1f3e104876e8f9b 0xd542d387cd0f71 0x1ee62d283ff08be))) (q (q (w 0xffc22f83550f5d 0x25604a80c08f9b 0x1ee42ce82170f99 0x1ee62d285770b4e) (w 0x131227fc4ff0479 0xd8c3dc47cd891a 0x1e962d587a50b66 0x1ed23dcc2170b39)) (q (w 0x1e9c3d247b58936 0x126c26447a58f6a 0x1c7a3d2c7a50f6b 0x10c07c471f842e) (w 0x1f4e158836a8fa3 0x13123eac34306cd 0x52433647d78916 0x1f6e10b84c48fb3)))) (q (q (q (w 0x7a23eec1dd0455 0xc3a3efc2050192 0xa9a3f0c30d003e 0xd9a3f1c2ab0036) (w 0x5c15747e58562 0x1fa60e6822a8fcf 0xc323edc7db0aed 0x12923f5c7e104ba)) (q (w 0x1f6a3f6c447089a 0x167423383570c7e 0xc5c1b347db8b56 0x1bbe37785b28fdf) (w 0x122c2d784cd0fb5 0x92c1f481910b6a 0xd0c3f685a30f4a 0x16bc26683df0936))) (q (q (w 0x92c2da848b07d2 0x4c23d2c5a30f4a 0x1f6e0e281c7003a 0x1ad410b81990b39) (w 0x1e963d285a68fdb 0x1e943f8c3770f29 0xd5c19b47a58936 0x1fd613983368fe7)) (q (w 0x129422687410ddd 0xadc2da83430f22 0xd8c17c85a50b4e 0x1ed42d587a507be) (w 0x1bbe2d784d50c7e 0x1f723fbc4cd0b69 0x40c294854502fe 0x92a3fcc0fb020a))))))) (q (q (q (q (q (q (w 0x1ff61f487fb85be 0x1bbe3d285a30dde 0x71a3ffc2b706cd 0xe7c3c9480180fe) (w 0xc141b183970b4a 0x115c0c884448f27 0x13e627c823c9007 0xd8c3c983f50b49)) (q (w 0x16bc377837707be 0x102a377c7a50f6a 0xedc1cb446f88de 0x20161d5847c8f27) (w 0x1e942d187fd0ddd 0xd0c3f946ef8f4e 0x1ff606183388f4b 0x15da3eac3570fa9))) (q (q (w 0x3c05287c18f82 0x11e40e348078b46 0x33c0f64479888e 0x11e40c187d90b3e) (w 0x126c2d1825d0622 0x12f42d3857706c6 0x16ac233859d096a 0x8418847d98272)) (q (w 0x1d360cc874d08f2 0x60c404c1d9038d 0x1d342cf80cf03da 0x169c2bb849b0fb2) (w 0x119c2ce84b5097a 0x1d023ecc1390b56 0x1f64180880b88ae 0x2036377849b07b6)))) (q (q (q (w 0x1f1c007819b08f1 0x1dc42cf44798eae 0x9ec3ab84790e9a 0x168c1a1880d04e6) (w 0x169c2bb83550936 0x16ac233859d096a 0x27c07a44798b6a 0x1d5e31f87b08e9b)) (q (w 0x7640e3830109d1 0x1ebc3d8c6b50332 0x169c23c87570b3a 0x92c3da83550aee) (w 0x131223cc63f0b46 0x64422347578c7e 0x1fdc23c47af88ae 0x2ac19844798b5e))) (q (q (w 0x8f23e3c30d062a 0x13441b344fd89fa 0xd0c2d347f7856e 0x122c1af84c4901b) (w 0x2ac0eb81c6901f 0x134440748118a8a 0x6ac3ed481388be 0x16740cc8447102b)) (q (w 0x15dc40986b5042e 0x16d42d985ab0936 0x169c23c863f0b5e 0x204e081836888f3) (w 0xc5c3cf48178aee 0x1fe422b844706d2 0x1ed41aa849b0aee 0x11e42da8343099e))))) (q (q (q (q (w 0x15dc3d887b88ff3 0x206602482a28f63 0x134c40dc34306d5 0x15dc08285b50b66) (w 0xac4166852906aa 0x1bbc3da87f90e66 0x11e623c85a30496 0x8f23fcc31706d1)) (q (w 0x11e42d344f589ea 0x4140bf852888f3 0xf6c001827e903b 0x6fc3ce87d904ba) (w 0x168c3eb84670b3a 0x1ec41aa82490dde 0x115422383230902 0x16941ff849b08f2))) (q (q (w 0x1e762d587b506c6 0x1e723b8c4990ee1 0xcea3cec5b5099e 0x169a3d8c4990192) (w 0x122c3c6479d8f3a 0x1f663f685768f1b 0xf5c1ea803d04fd 0x1ee63dc85768fdb)) (q (w 0x16ac1ff845f101d 0x20863d085b5103f 0x2082411c81d0da9 0x15dc2d984470fb2) (w 0xc84408859c8fb3 0x16bc40f87f7042e 0x1f4a3fbc3430aee 0xd0c3fb87331046)))) (q (q (q (w 0x1fb43ec84390b6a 0xd8c2bb85a50b4e 0x16cc3d087b506aa 0x168c23c82490f3a) (w 0x7ea23cc6ef0936 0x954186479d8412 0x1fc23ecc3630f43 0x11e623c87f18936)) (q (w 0xa923fbc3ab0831 0x740e24811849a 0x764240481f838e 0xdee11d837a9043) (w 0xb923adc2350eb5 0x8dc13f42e58472 0x97611a825c84ff 0x195a140c2370501))) (q (q (w 0xd8c3434657846e 0x1a9e24d86a68d0f 0x114a3bbc2390eed 0x8b41274453870a) (w 0x93e1c083a6845b 0x11421c0c3810751 0x45c0c543a7870a 0x45e08b81888317)) (q (w 0xb720c4c38307c9 0x4540a042dd8462 0xdd608c83748283 0x19e208cc11906e5) (w 0x294369437386b6 0xf961b187348753 0x1db2228c4d309b1 0xd5c3c344d986be)))))) (q (q (q (q (q (w 0x197e26a865e8cf3 0x1ac21a9c4d506a5 0x123437546b18436 0x1bae24587608da7) (w 0x4fa390c2170e41 0x122c19b413f822a 0x1d861ac836c8e6b 0x1ef23b6c3610ef5)) (q (w 0xd6c07a477b86ae 0x102e26a840a86b7 0x1e023c3c3570671 0x12ec237478189a6) (w 0x626d800088df 0x8f208ec4e70239 0x13ec11e44db89ee 0x101628a8404847b))) (q (q (w 0x142a273c51f0a01 0x148426d44f78a42 0x13e628e84f889b7 0x138a11ec5170479) (w 0x142427e44e38a12 0x13ae27984ea89f7 0x2278c4f309e1 0x8cc1ba400189e6)) (q (w 0x466119811886eb 0x462119c37f06e9 0x8ec1bc411986fe 0xdfe11d800e86eb) (w 0x3a279c57d001d 0x17b400744fd8bce 0x14262f5800e8a03 0x3a285c5ef001d)))) (q (q (q (w 0x14bc00745158bd2 0x84610886d28a2f 0x1dc228ec3590ecd 0xe4371451f86be) (w 0x1b4e082876c8a43 0x203a371c4cf0ef5 0x117c3c04767899e 0x11be268846e8ee3)) (q (w 0x1e062d187fb08f1 0x1fee15580350d91 0x203e042825b001d 0x15da411c3f90989) (w 0x1312412c5a706be 0xa5420e4827892a 0x53a415c2211053 0xbb43a9482d8072))) (q (q (w 0x1114177844a8ea7 0x209e1fd8826905f 0x1312418c6e10989 0xdc140483387f6) (w 0x20de15682a7106b 0x1d4241cc3ed0831 0x20cc2d64751840a 0x20f622a88049077)) (q (w 0x206241fc3470ee5 0x1a1c2d248198576 0x1312420c27304ea 0x774113484388c2) (w 0x211e16c8446908b 0x15da424c3ab0ee9 0x1224262484b8cca 0x2b405786c8909b))))) (q (q (q (q (w 0x21460eb8544909f 0x1cca238c1cf08e1 0x1cde22784910e6e 0x107239ac2750e69) (w 0xce2429c4ab07be 0x124426248558192 0x21661fa84c490af 0x1d7242dc019001d)) (q (w 0xdc364485d8922 0x218624784c490bf 0x1312431c45d10b1 0x9d415048658926) (w 0xd1c38042a187f6 0x219e0c0822a8e03 0x16ba434c75d0b65 0x118c262486b90b2))) (q (q (w 0x21be16c830e90db 0x2162438c09901e9 0xcda439c45d0922 0x6c18a48758922) (w 0x13d627a82dc90ef 0x16ba43cc7f507a9 0xa7c1b3487b8ffe 0x16ca43ec4c5066e)) (q (w 0x1244434487390e6 0x107440e857690d3 0x20761b383690562 0x21e243fc2d9066d) (w 0x21e623c837705b2 0x21aa440c2f90991 0xc143c948838916 0x117c2d583770992)))) (q (q (q (w 0x218c2d884791106 0x16bc24585b30b5a 0x93416c830c90c7 0x1fc1724883866e) (w 0x622442c313061a 0x55e252869302ae 0x62612983ad072d 0x10aa443c0fb06d5)) (q (w 0x804422488986de 0xce2445c44f0d26 0x144c0ab488d85b2 0x16842d482b309f2) (w 0x221c445488f87f6 0x21cc2da844f111e 0x15144348319063a 0x4ba443c5b30642))) (q (q (w 0x223e00e888b8156 0xcda448c17f0451 0x55c28984f905b6 0xfec14f82b50566) (w 0x16a42da8367089e 0x21a443985b30b42 0xe5a0abc7a3110e 0x9143f642db84a6)) (q (w 0x16b424d837710c6 0x11bc2d583df07c2 0x168c2da886b08be 0x55c2d885b3053a) (w 0x622237c5af056e 0x1c416e451386ee 0x1bbc28987ca85bb 0x218e41985ad0b62)))))))) (q (q (q (q (q (q (q (w 0x11140d581b10181 0xe740a58015032a 0xb8c364825b0152 0xf543f6847904f6) (w 0x16ac35383770a26 0x126c43184c507fe 0xa742d188330b5a 0x15140ab85b1062e)) (q (w 0x20ce23785b30642 0x16d2431c5130ddd 0x21ae1ef8869894a 0x1b2412d812d0739) (w 0x1fb423c827b05c6 0x126c1bb851307aa 0xb7419b45138b46 0xf8c11e85070cf2))) (q (q (w 0x9d42d085a9094a 0x21ac28985ad0b6a 0x118423685ab0b3a 0xc7414e883308be) (w 0x16cc0ab85b10632 0xc663ff82dd88de 0x21a21f1c17f083d 0x1f2a236c3df05ce)) (q (w 0xb640ab85b10fe2 0x11be41d82dd10fa 0x13d2283c8630a25 0xcec19b807108da) (w 0xad415985a10b52 0x16b413a82dd06ce 0x16ac230859d0a0e 0x16bc23785b308be)))) (q (q (q (w 0xa740ab85b10632 0xb7418c85af103a 0x55e1bb83d480e3 0x1c215ac0ab0625) (w 0x2a43e040718f46 0x137428842dd900e 0x11b622786f28633 0x1322038c0710b4d)) (q (w 0x68c060446f890a 0xe74133839889bb 0x141e15b836c89eb 0xddc0ab82890fd9) (w 0x144e12d83128a23 0x16860ff81a103f9 0x1b222d4c0d303f9 0x169a379c0a9014a))) (q (q (w 0x1322038c0710f5a 0xfbc3a347a3893e 0x91c12988848f5b 0x201e3eb85a68fdb) (w 0x10a2216c2d90859 0x26407c41198232 0x20760cc81c48853 0xdaa419c2750545)) (q (w 0x5fc1154863869a 0x14a42a281e310d3 0x21ae07d8109020e 0x1f22439c2b706d5) (w 0x8923e4c5ab08c6 0x5fc20e487d83b2 0xe5c010812e910f 0x67c0e448938732))))) (q (q (q (q (w 0xc5c24048958396 0x195e1758656912f 0x92a44cc3e907a9 0x52a44dc3270646) (w 0xebc16d489d8072 0x144e057851285b7 0xcb6197832d0495 0x1ce2197c1e30455)) (q (w 0xa3c31d489f8756 0x3140f5463b85e6 0x228e0f184829143 0x120c18983930391) (w 0x215c2d848a58156 0x16ac44f85ae90af 0x1c2453c3ff07ea 0x6340fd48a9913e))) (q (q (w 0xadc40d48ab8416 0x22b62da85a70b5e 0x76c24081af0edd 0x40c07f85450abe) (w 0x1f5c232859d115a 0x16d42bb88a71152 0x22a603885b10b4e 0x22a42d584630fad)) (q (w 0x16d42d88071114e 0x9cc43a48a78b4e 0xffc1fa86ac90eb 0x1d1615b87448d5b) (w 0xc5c43dc3ab10f5 0x229c03885a70686 0x16bc1f185289153 0xd9c15882b70572)))) (q (q (q (w 0x169c1a188a9115b 0x229e2da88a7062e 0x1f22356c6ad0989 0x16c42d38491114e) (w 0x11e424d88808f93 0x99417d8478914f 0xc9c45348a98c9a 0x21e2453c7c900e2)) (q (w 0x126c25a83af0dde 0x1eba43cc5b50686 0xc42457c49b060e 0x2022458c47904ce) (w 0x132445788b10882 0x1d3c42748098936 0x30c06788b10b3e 0x15dc19b833b05b2))) (q (q (w 0x115c410474f896a 0x9cc40483d4915f 0xcda3a7c49b0e9e 0xec41f74809896a) (w 0xd0c3a786ef048a 0x16ac233859d0b6a 0x1c43e488a710f2 0x21e622b847c8e9f)) (q (w 0x229c3e480710e9e 0x21ec2d5474f8b4e 0x229e1f0840a90f7 0x64422448b1856e) (w 0x22d617e81c69167 0x110a459c8b3087e 0x167445988819102 0x21ec1c3846706f2)))))) (q (q (q (q (q (w 0x11dc23d87c90b46 0x21ee03883170686 0x21ec18b83431159 0x202243dc74f0b6a) (w 0x33c33c480985b2 0x1d642cf88ad8aee 0x119c2ce83431012 0x16bc1d583790b56)) (q (w 0x1c43e485a30e8a 0xe7c2d682750976 0x1c43e485b510f2 0xd6a3a2c74f10f6) (w 0x6640fd474f8132 0x1d163a285a69013 0x1d1424586ad00e1 0x1f2445487ca8d5b))) (q (q (w 0x122c356883b0e8a 0x111a356c5a70e8a 0x20ee22b87cb832a 0x1312356c6ad0b69) (w 0x20123a2c48b0e8a 0x16ac2d7887b88ae 0x1f243a283ff07ea 0x169c2da86ad00e2)) (q (w 0xb6e1bb82da80e3 0x1d1c1ec80350295 0xaac1bd863f07d2 0x16aa356c2770d0e) (w 0x16b41fc86e10756 0x1d1e1f4824a8e8b 0x15123e4c255072d 0x22a61958817902e)))) (q (q (q (w 0x15416b48b3862e 0xdf413e82a7055e 0x120440281c1073a 0x221418982ef109e) (w 0x16ac2ce87a104aa 0x16c42d1846308ca 0xaac021884a909f 0x2112425c0710b4a)) (q (w 0x15142af88b7841a 0x212c07d87ab10d6 0x1c42d286870c7e 0x212e3a2849f0b3e) (w 0x22b2435c45b0901 0x127c2cf884b04e6 0xc4a3a2c7450b6a 0x132232ac2570caa))) (q (q (w 0x1d1639c88570e8a 0xaba425c8a30a89 0x223c1ce48ad80aa 0x215a447c2550626) (w 0x22cc03885a5109e 0x15c02a86c890af 0x22e43fa82ae9173 0xbbc170880505ae)) (q (w 0x1e8412a82d9110a 0x15123fac5b10922 0x1f4c07d87ab065e 0x1eac42548bb882e) (w 0x1fd431f88bb0fa6 0x1c42d2884f0e8a 0x4c23a2c8571166 0x76c44947f58756))))) (q (q (q (q (w 0x1d142d3484b8906 0x195442f82ac8e8b 0x1d5a427c2550d0e 0x208c2d648578922) (w 0x205e19488169167 0x16942d1868704ee 0xc4a45dc31700e2 0x1e8412a884f00fe)) (q (w 0x1c42d288bb109f 0x1fbe15887ee917b 0xb8445c8875055d 0x95416c888505ae) (w 0x1fbc2d385b10f42 0xb8603885a5117a 0x215a3f7c85d0b61 0x1d142d9845d05c2))) (q (q (w 0x22ea170c5a70b62 0x46242bc3170fca 0x113c42e840509ee 0x215c3d082d90b6a) (w 0x16941dc845d070e 0x16c42d3849100e2 0x1ab440b4119880e 0x1fbc3f283170b46)) (q (w 0x1c42d285b3062e 0x91c12888848773 0x16cc39b85b4880b 0x4142bb44f78b62) (w 0x13dc16585290fa6 0xaaa27bc0710b4a 0x101427b46ad806a 0x16942d981190772)))) (q (q (q (w 0x1d1417085a700e2 0xc4c37985448233 0x2262170c3170642 0x21fc3e343b984ee) (w 0x64140812f0492 0xab4420826f006e 0x123c3a2884f0d0e 0x9541ce85b10b5a)) (q (w 0x168c08c837d0f92 0x1f942d380710b4a 0x1514001888a89ef 0xc5c19082e10626) (w 0x16cc12a839d09ee 0x168c08c837d0e8a 0x1a4a170c0710b4a 0x9b43c944f7889e))) (q (q (w 0xb7416c83148e6f 0xab41398037066e 0x208c2d542dd854e 0x16b424782e1066f) (w 0x1d142d9845d0232 0x102425241198b62 0x11e2170c44f06ce 0x64097440984a2)) (q (w 0x76408782268e8b 0x12742cf82050abe 0x76411347d38402 0x1f4e3e984aa8fdf) (w 0xcac420c1e309d1 0xda42d987ab0a8a 0xa2439848578232 0xd9c15882dc8e63))))))) (q (q (q (q (q (q (w 0x1c42d2825506d2 0x193439b88bc90eb 0x1c42d2825506ee 0x16d424588748e6f) (w 0x1e342d348758b4e 0x1e3642b85b510ea 0xac444787c106d5 0xc5c3d0884f0876)) (q (w 0x1f0626480710b4a 0x1eac2a281db09d1 0xafc3e985288f57 0x119c2ce87ab06d6) (w 0x126c2d683e1090a 0x16bc242849b1062 0x16ac2da85b3062e 0x99c15347ab8f82))) (q (q (w 0x1f4e13e82aa8f83 0x215e17180ad061d 0x16d2204c4090619 0x1eac2644807900e) (w 0xad23d5c1190f1a 0x11842d5859d04aa 0x1cdc41842b588be 0x1c42d282b50f22)) (q (w 0x11a41908545062e 0xad440347378b6a 0x169418b83210a8a 0x1eac39b863f00e2) (w 0x191a15ac1190f1a 0xa2c20c464784ee 0x1cde16183ab0d0e 0x1e36242849b1165)))) (q (q (q (w 0x9dc23c82fb054d 0x1e4613b82a688f3 0x1f22388c2c30e21 0xeac40287a1086e) (w 0x12040df84488f57 0x201e16f8455061e 0x92c16383b11071 0x15dc08286649063)) (q (w 0x169c02180550a52 0x1b2443ac2790556 0x201c41882c30caa 0x1e0c2cf87b506f2) (w 0x168c233859d10ae 0xad445487ab0b56 0x222e03885a50232 0xf6c16186550ff5))) (q (q (w 0x126c2d186ef0496 0x1bbe20482e305be 0x1fee2d684891045 0x1eac2d5888b0f6a) (w 0x1c42d282b50232 0x1bba411c8a90b6a 0x21e436483b104fa 0x1c4420482e30caa)) (q (w 0x21e62d1840905be 0x1b242cf88751061 0xde442b8783100e 0x16cc43c87ab0b46) (w 0x1c42d283170caa 0x12243d583368b3f 0x16cc18b88790b5a 0x112219bc0710b4a))))) (q (q (q (q (w 0xcda403c481033e 0x16d42cf859d08ce 0x16cc18b87ab0b56 0x201a19bc0710b4a) (w 0xb0c41882df08aa 0x1eac43c8379066e 0x16cc03885a50b46 0x16cc08c8823062e)) (q (w 0x641ce4337856a 0x1e14171843b0d92 0x95432c866f0de6 0x1e3222ac2490b46) (w 0xcc422a85ab08be 0x169415a82450492 0x46419b846900e2 0x1a1c41a82ac88ab))) (q (q (w 0x115440b459f84aa 0x1e1222ac3170b46 0x9e437985a710fe 0x169a337c68704e6) (w 0x1e541b482fb05ba 0x16b4244866f06f2 0x91412484790662 0x1c42d281190b46)) (q (w 0x115418b833708d2 0xc5c2d188170b6a 0x1c4216ec3170fca 0x168c3d0884f05be) (w 0x1bbc13b878086f3 0xab442f82a688ab 0x115416382510caa 0x117c3fd840905c6)))) (q (q (q (w 0x1c42d283790b56 0x6bc11342c78b6a 0x46416e82c686f3 0x212a08cc337056a) (w 0xd8c08c42b58756 0x21b2038c0710b4a 0xeac3e44119890e 0x1c440685b4858f)) (q (w 0xb7617582e480e3 0x1e8219bc32305c9 0x9541b1831300fe 0x20c03d87848813) (w 0xe5c137879288ab 0x16ae1a9852888f3 0x16b612882e30619 0xcea336c66d03f5))) (q (q (w 0x1e9c038466f868a 0x1bbe1d5839680e3 0x1ad2379c3790901 0xafc4314781840e) (w 0x1e863e2855e8f1b 0x103a3d3c1af08fd 0x16aa3d5c4c10966 0x12cc3d080fb021e)) (q (w 0x16ae11380fb00e2 0x16ba3d0c34d0955 0x1c22d5c3170b56 0x16ae2d587e58f02) (w 0x1c410b81d10b39 0x12f425986e68ff7 0x16ac3fd85768dcf 0x9bc1db45ab8b6a)))))) (q (q (q (q (q (w 0x201e14680408ff7 0x85c08188510b39 0x208e15f836a902f 0x1e060388781044d) (w 0xd8c057884f0261 0x16940c681c7038a 0x16741b582b1056e 0x12cc2bb86b5042e)) (q (w 0x1e042d780fb00e2 0x16ae2da880d0b56 0x1c4259881706d1 0xdaa2d7c80d0aee) (w 0x1ee23c0c2bf0216 0x16cc190854503ae 0x16ac03885af03be 0xddc3c945ab8b6a))) (q (q (w 0x7403f800e8b5f 0x20361a185c88b6b 0x205e2e083fb0b75 0x7fa418c13902bd) (w 0x20441894835828a 0x212e01c800e9023 0xa02427c3210dc5 0x1962428c2af058a)) (q (w 0xf9412b831305d6 0x217e190835290af 0x1ca243ac3430b79 0x1224381472987e2) (w 0x21e602c816e8e07 0xd4a432c46310c9 0x172243fc52b020a 0x5a4097488b90ea)))) (q (q (q (w 0x12c43de488f8032 0xd143c34899897e 0x5fc10682289153 0x41407f852b0ac2) (w 0xc5c44c857901f6 0x110a44cc5c90b7a 0x21fa459c2f505d6 0xfdc2ce84bf00b2)) (q (w 0x21fe1fa85bb0af2 0x5e403580bd0455 0x414081852b0a8e 0x21fc445836901f6) (w 0x167425f84b10af2 0x22642e1831707ee 0x2f606786d280d7 0x7f22cec17d02dd))) (q (q (w 0x222c1b3487f828a 0xac425f84b1062e 0xddc459406b80d6 0x226626c85b686cf) (w 0x5ca45cc05b055d 0xd8c26448bb8266 0x22fe0a88172917b 0x9fa460c2870501)) (q (w 0x9fe1ee83d70516 0x89a461c19d03f5 0x1dc07848c5841a 0x9c4009407781da) (w 0xfbc0ab401380da 0x65422b844480db 0x7f404081f8918f 0x232614a87328103))))) (q (q (q (q (w 0x232e2e182bb0a55 0x3da466c2750675 0x114a467c0c706be 0x13bc28c818b091a) (w 0x426084855c88a7 0x13be12b80570559 0x1ce228cc11f02c1 0x16d418948d18766)) (q (w 0x1c241ce48d3861a 0x235616e83128e13 0xab246bc07d001d 0x195c18948c19182) (w 0x99412e4657855a 0x168246cc315061e 0x4a40e448db8286 0x237e227845091bb))) (q (q (w 0xc4a470c12f0739 0x238e12b83e505d6 0xe72472c14b07b9 0x95447048e784aa) (w 0x23ae098889491d3 0x1032476c1770a59 0x1e12477c483073e 0x195e12a872b0cae)) (q (w 0xe6a478c3710715 0x99c18948f384aa 0x6444a48f584de 0x6c1ce48f791d6) (w 0x4e41ec48f98032 0x23f61d5839891f7 0x1d1a47fc3cd0501 0xa2c1ee47478dba)))) (q (q (q (w 0x13343e6490187ae 0x12c02885269207 0x15fc0238530920b 0x1adc0384905920a) (w 0x180c37185f48d6f 0x86410a8578920f 0x242e02880f89213 0x1602486c4d50a0d)) (q (w 0x159a487c54f0206 0x24462e6857f018a 0x220622288810f3d 0xfbe48083ef07ad) (w 0x19be26184b90cdd 0x15e2489c1790a75 0x12e419d420f841e 0x113c38049158986))) (q (q (w 0x130c259836a922f 0x5b4019885a9233 0x84c2db485b82de 0x2476107891b842e) (w 0x1ee2337c2750cdd 0x20442d47b99212 0xaec394490983fa 0x1274366838a8577)) (q (w 0x1b3626084bd093e 0x111215dc4b30575 0xa441f6491f8356 0xf0a490c41b083e) (w 0xae41b543c386e2 0x130415c88329247 0x22241eb48338986 0x17f2492c4bd0972))))))))) (q (q (q (q (q (q (q (q (w 0x15d2493c2b9057e 0x1502494c343068a 0x153a495c5730642 0x1efa496c60f0642) (w 0x1efe19084c30966 0x197a497c3450ac5 0x12cc3d449318642 0x49c0e547a98986)) (q (w 0x9fe24f827e9267 0x24d6204847b0f91 0x24de2d382150b79 0x230a49cc19f03ed) (w 0xd3430848c3893a 0x17fa49dc9290ad2 0x24ec1b445058a0a 0x12f42598472927b))) (q (q (w 0x1b9e19086e6927f 0x89a4a0c49f029d 0x1a441134943840e 0x5e4411852a8d23) (w 0x151c0ee86909047 0x251e0ee8942928b 0x12cc41149498a86 0x85c4a248238986)) (q (w 0x13ca4a2c1e51292 0x206a4a4c68d042e 0x51413f481b857e 0x252e0a283dc84ff) (w 0x161a423c44d108d 0x24fa4a6c5c3042e 0x162c2c483210dfe 0x12e425984a6927f)))) (q (q (q (w 0x20c223494f87c2 0x1a424a8c8c3093a 0x217a348c21703ca 0x77c2e389450986) (w 0x5ec4a681790a56 0x5e429581010f72 0x1a4410b89450f72 0x2482348c2070452)) (q (w 0x24c24a9c16d028a 0x5e429389450986 0x77c2c5817b129a 0x1a443dc8207044e) (w 0x251609581709263 0x8a24aac3470b01 0x24c64988957840e 0x127c24e837d0731))) (q (q (w 0x5c00e817092b3 0x7144aec8d712b7 0x126c1bd495f8392 0xeca4b0c3db07b2) (w 0x11fc240896384de 0x259e1fb841092cb 0xb4e169824505a9 0x712168c24905a1)) (q (w 0xe40fd42d582ca 0x131c0d281af0ef2 0x10e621c837a92d3 0x21524b5c3ab0835) (w 0x24140af48558932 0xe44a880d492db 0x25be0ca81f903f6 0x6340cf86a50f71))))) (q (q (q (q (w 0x16c02e88d692e3 0x25ce0b881c50392 0xe22436c86d0b11 0x11ec3fd438988c6) (w 0x25de1a1858092eb 0x161c16183630f21 0x25e620183f70afe 0x1a6c1f987850b05)) (q (w 0x994326497b8b0e 0x203c3ca426584de 0xddc2be803d0936 0x203e17184f284df) (w 0x9bc225897d84b6 0x9be1bb849b007a 0x92c225c2df0f65 0x15f4137890104a6))) (q (q (w 0x112a137c3770936 0x71a3d9c3770936 0x224c0c88901923e 0xfa43ca8309076e) (w 0x15f40a387b30496 0x126c13783dd02ae 0x25f43ca426f86ee 0x9be137849b06ee)) (q (w 0x56c482817500cd 0x94c137415b82c6 0x126c440845704df 0x92a137c26f06ee) (w 0x1b23d9c3e9075a 0x1b63d983b7048a 0x644222882f08ae 0xf40a3815711c2)))) (q (q (q (w 0xddc24d857d0006 0x13ca417c26f0c9a 0x11140a580850256 0x220622b88c70886) (w 0x654279812b0295 0x25f62218445010a 0x22044be845900d9 0xe7424d857d0796)) (q (w 0x20bc137864d06ee 0x15e434c847080db 0x56a1e5c58b025a 0xee4143828d12f2) (w 0x56e2be83ad0496 0x11e41e580c10a85 0x1ee447c801502b6 0x19341cf857711c2))) (q (q (w 0x1b40ab8139023e 0x163426581b1089a 0x1e542da81c70b16 0x6940d5857d08b2) (w 0xe74417888112fa 0x5624d837704de 0x1e5400a812b101d 0x20bc1378377073a)) (q (w 0x126c1f780158936 0x112c3d9406d86ee 0x9bc326857d00da 0x126c1bb801507ae) (w 0x15ec246858c802b 0x18da0adc20700db 0x712137c4cf09a6 0x77405f428d83b2)))))) (q (q (q (q (q (w 0x112e13683b68797 0x120a238c1e51239 0xc842a1480f83b2 0x220613a862a905f) (w 0x13ca4bcc1a50389 0x99c3f5497d815a 0x1c6c293497f861a 0x8942c3817502f2)) (q (w 0x11341a1870d0d4a 0xd40b6470d873e 0x764386858c8e37 0xc842c58821101e) (w 0x11c42c08543062e 0x12cc25c84c10426 0xf2a386c1e50d6a 0xf2e11381ad0156))) (q (q (w 0xb924c0c31703ba 0xc440e380850322 0xc5c0ee824704d2 0x79410789810172) (w 0x92134c70d0426 0x2e413481c9024e 0x1ad44c0811103ba 0x84c0f2820f0e1a)) (q (w 0x9a626e81c68173 0x77405c80ab062e 0x794109820f0e1a 0x149c3c6855c8173) (w 0x83e07d8111021a 0x5c226ec1470ce9 0x542c446758e36 0x117438dc5830e1b)))) (q (q (q (w 0xbd43a3478d88be 0xbd6241892108fe 0x1d1e12282810c79 0x1d324c0c2170b09) (w 0x99c241474d81fa 0x7441124983861a 0x261e1048226930b 0x41407b498983c6)) (q (w 0x263614883da9317 0x7a2108c0c50421 0x16ea4c7c205018a 0x11340d9499180a2) (w 0x7a425480890306 0x226246820501be 0xdf206fc3fd0cd5 0x8e42da41e98476))) (q (q (w 0x16d6348891a86fb 0x55a348c031100d 0x126c1b341578936 0x1cae1b1872a86cf) (w 0x1cc2403c10d116d 0x4344c44731846e 0x246e2668728916f 0x231a277c36309dd)) (q (w 0x109422948c7893a 0x114e1b188e2884b 0x1c0a27bc4cb09ed 0x2bc4994703899a) (w 0x1dce1ae877291c7 0x20fa3efc48b0fbd 0xd7c332483f86ba 0x19561b1865486bf))))) (q (q (q (q (w 0x16aa202c3630809 0x135443945ab8cd2 0x21ce19389828ccb 0x11b23a8c48d0ea1) (w 0xd8c2cf446d891e 0x195e1b186568b3f 0x2162499c4cb0eb9 0xd8440c485989aa)) (q (w 0x144624d851086c3 0x215a40cc35706d5 0xfc44534857800e 0x260e269836c914f) (w 0xb82107c4d5041d 0x133447742e1897e 0x1c262308708897f 0xd7a477c35706d1))) (q (q (w 0xd8c2d6435f8426 0x101619384048b5b 0x2542332c3590cc9 0x1344236419d833a) (w 0x25461fd88b088db 0x25c2486c3591219 0x121c49949718342 0x21661ac88589267)) (q (w 0xd82413c35d104d 0x133c431436187ea 0x215e1b1885690c7 0x15d2170c4b105c1) (w 0x5c43b498981fe 0x77c3d3822690ef 0x5e40bd88ca9327 0x841c981329197)))) (q (q (q (w 0x130c25987c4932b 0x180c15c853e932f 0x149415c85669333 0x265e05c89969337) (w 0x26760b6867502a1 0x7340ec84750b15 0x12f4259820d044a 0x15741cf84710172)) (q (w 0x267e109858d132e 0x257a4d0c20d1309 0x267a4d1c4f3001a 0xac420f874b01f6) (w 0x269612283ec933f 0xe2a4d3c3d302dd 0x6840e349a9873e 0x26b60e882251357))) (q (q (w 0x7224d7c1d108e1 0x19d44d189b1802e 0x26941da49a382e2 0x1574431858c934b) (w 0x26bc11580fb1342 0x84c4cf84710986 0x12e4259870e90c7 0x2594226820d0aba)) (q (w 0x79435a89a30252 0x764112820110c6 0x84c2c6821308e2 0x267e09489648e1f) (w 0x7224d7c1e50d69 0xadc3b049b3933e 0x26d61e781e88ec3 0x13d61cc84f5076d))))))) (q (q (q (q (q (q (w 0x1d224dbc89508e1 0x7123a4c4bd0966 0x5c46b89b983a2 0x1b140b88675136e) (w 0x19cc2c149b788e2 0x12f425985870b16 0x1c3c43180b90426 0x26dc10989a3039a)) (q (w 0x12cc33949a388e2 0x1c3c2c580b9097a 0x4a42c188630b0e 0x1fa410984711346) (w 0x1c3e07d89968ce7 0x149c3f4c65f0a85 0x1c3c2ae810f021a 0x163410980b90986))) (q (q (w 0x84c33988630b0e 0x1c3e01e814a8ce7 0x1ad21ebc3d707aa 0x55a339c1e50ce6) (w 0x89a0abc6a70e1e 0x5d448d470f83a2 0x265e1d5847e90c7 0x84c15f81790a4d)) (q (w 0x13ca4d1c9af0ce6 0x7124dbc05d00b6 0x6940e349bb831e 0x2ac3f449bd88fe) (w 0x5e429380b90986 0x11c41098673135e 0xe8423f858a8173 0x160c0d28411073e)))) (q (q (q (w 0x130425988dd038e 0x26bc0e889a302ea 0x2e423882130ce6 0x84c33989af0e46) (w 0xcc00384f28173 0x7f4484808102de 0x149a109c49f028a 0x1b3c029857f1066)) (q (w 0x11c602180b90af6 0x2e42bd849d127d 0x1c8e1cf877e8ce7 0x12cc0ef89210b16) (w 0x7742a181cd097a 0x2e42bd821d0426 0x9d41e0421382f6 0x24c40e8822a8fd3))) (q (q (w 0x1ec06a483382f6 0x15ec10988329347 0x81c35242138172 0x2e42bd82131067) (w 0x26be10086a48427 0x77c2e486e70b8d 0x73410e88c30b8a 0x85c05285471066)) (q (w 0x2b448e807b0426 0x8ac0e885b48dcf 0x9c401345b582f6 0x92c1918820804f) (w 0x19c13682cd076a 0x51c0178921004e 0x256c089805302de 0x5ec33a81290016))))) (q (q (q (q (w 0x1a140d7820d0156 0x1a940bd895b0172 0x84c2da86e703a2 0x9c60e886a5040e) (w 0x12407980c70b79 0x4342dd852b0ac2 0x1a3405886cf0222 0x256c3738271123a)) (q (w 0x3ec10b817b0132 0x20ca138c2130b6a 0x1b9e48e83b583ba 0xe7c25e84b30efd) (w 0x171c0e6854712a6 0x1a94373817b03be 0x84c10b891d040e 0x5ec4d286d48eff))) (q (q (w 0x514461c17b1242 0x1dfc095801902de 0x81c352817b03be 0xb2c089477f923a) (w 0x171c391892092a7 0x81c35281df039a 0x151c0bd84bd0966 0x247410982170dce)) (q (w 0xcc4b881f68e47 0x34449c495b923a 0x824352895b1292 0x5ec0b7877f123a) (w 0x252410380809273 0x5bc24f877f00a6 0x5ec48e8723028a 0x1c8c0a289390226)))) (q (q (q (w 0x1b9c10985b5123a 0x9c40bd89ac8427 0x25c435a42138426 0x25040fd42718426) (w 0x16d6004807b03ee 0xe5c0f483010f45 0x11fc09884570606 0x71400e87f5101e)) (q (w 0x1ad40ec8271038e 0x13ca138c2130f72 0x20b40fd46e78432 0x1692391c2070db6) (w 0x151429485b30f7e 0x572294c0fb0432 0x1cac2948577120a 0x130409c8645007a))) (q (q (w 0x71c00e8131023e 0x44a0aec7b9038a 0x1ad40ae81f701a6 0x14a637386c882bb) (w 0x5d4113827102b9 0x74294822502fe 0x7440e385b5038a 0x1ad44b882070f72)) (q (w 0x25c40e380ab0426 0x84c3dc81d10d6a 0x84e05581c682bb 0x1624138c34709ed) (w 0x16342c585810aba 0x15de24e81f88a53 0x13d22d9c199123d 0x113c31646458252)))))) (q (q (q (q (q (w 0xd1c30746e78c62 0x594112477f8ae6 0x20b610386db0f7f 0x158248fc9810b81) (w 0xdaa49cc55d042e 0x3ec26184b310ea 0x253429582bf1262 0x24c449c810f02ba)) (q (w 0x3ec48c4875923a 0x21d410b8527057e 0x24744988939021e 0x85c4bb815d129a) (w 0x85c2de487590ea 0x24942c449198b02 0x85c49285c492b7 0xd1c48c492592b6))) (q (q (w 0x113c2e3495b90ea 0x1bfc2c449718b8a 0x16ea4b8c971042e 0xadc2bf48cb9196) (w 0x25343dc88cb042e 0xec06a48cb82ba 0x15fa4c0c08103fa 0x1f024d6c5bb042e)) (q (w 0x24223e0c3b304da 0x19924dfc49f028a 0x247449889c181f6 0x270e4ad815d129a) (w 0x25be48e849d12dd 0x25c24e2c1df0449 0x3744e2844d12de 0x12cc252820110ea)))) (q (q (q (w 0x44a4b7c95b0972 0x130c4b78179041e 0x253448e89310f72 0x83e43a80dd02ba) (w 0x13bc4a484090265 0xafc295805902e2 0xda41b583170562 0x83c10b88230d9e)) (q (w 0x24c407d84c30966 0x256c0ae894d123a 0x83e3dc89c3135a 0x127c0a289810d45) (w 0x83c1ef83e1123e 0x2474100887501ba 0x3760ae894d0f72 0x6540b9812b06f5))) (q (q (w 0x7e4040894900ba 0x2472107c7b9123a 0x245448c4823840e 0x30c0ca89250946) (w 0x208c0fc81fd0306 0x127c0a286a304e6 0x1ee41ef83e1123e 0x128e0ae894d123a)) (q (w 0x25340ba88cb0f55 0x1eb23d5c4a302ba 0x1eb611d82370482 0x242410487a11271) (w 0x37425c84b30f43 0x1ee43d6849f0946 0x1eae3d5891d02ba 0x5cc37283950551))))) (q (q (q (q (w 0x9f402d852106f6 0x7e40fe820f032a 0x127c498821f07de 0x1e8448e815d0f72) (w 0x12cc24f87ad0f56 0x57448e87b90972 0x1c0a107c4a301ba 0x5744a689190686)) (q (w 0x83e107891f01ba 0x25321cac0210559 0x247c06e815d0e06 0x1ee448e820f028a) (w 0x27400040dd92b6 0x128e07d8942841f 0x372290c3630f45 0x1b9605c857b031a))) (q (q (w 0x150c0ee80dd0426 0x1eae33285868f43 0x71a411c6650afd 0x232e0558875831a) (w 0x15ec0a1847102dd 0x6340fb44718172 0x16142388580922b 0x12cc3c04471893e)) (q (w 0x1e060ae85870986 0x149a48cc0af0391 0x8241148781021e 0x81c06a81f6923f) (w 0x250a492c0b90af6 0x1e04293810f03a2 0x15ec06e86e5124a 0x24523c0c7a10172)))) (q (q (q (w 0x37448ac20901a6 0x15fa492c0b90af6 0x714098872b0cde 0x127c2c0858503a2) (w 0x7e4061803b0066 0x15ec06e86e503ee 0x24942ae80030172 0x87c4a1466f8f02)) (q (w 0x2e42bd866f0436 0x2e4103857a8437 0x1e060cc85768cdf 0x21f4492c7bb0b15) (w 0x12cc2ae81070cde 0x86c3d080dd0986 0x2e42bd821b123e 0x764339421b8f42))) (q (q (w 0x7dc03d81c7039a 0x15ec06e81970102 0x2b40e340818172 0x86c10380808ce7) (w 0x2063d080b90af6 0x162c49f83210e91 0x3740e381cd03b2 0x1e840fd808300f6)) (q (w 0x2e42bd80dd032e 0x15ec004866f1282 0x208a10dc0810172 0x53c01e80350e56) (w 0x71c0e2801d0262 0x374236858b03b2 0x12742c4808103e6 0x2e42bd849f0b0a)))))))) (q (q (q (q (q (q (q (w 0x1c3a01ac15d0b0e 0x7bc01a866f81f6 0x20405c857b01ba 0x89c0e880dc806b) (w 0x3ec083855d0412 0x3723a4c0b90af6 0xd405c857b0e46 0x740e340358dca)) (q (w 0x21d2372c199103a 0x247e48c881d803a 0x37401a814909e6 0x20410d80b90af6) (w 0xd40ec8924806b 0x37426184b30e92 0x63414640358f42 0x86e181839c8103))) (q (q (w 0x1d2608789550ab9 0xc421dfc371077d 0x25f2041c25d0106 0x96c1cd47a191c6) (w 0x3742c6492586ea 0x13ca49fc1d11273 0x26c24a0c0070016 0x9ac24149498032)) (q (w 0x25dc01a426b84da 0x128c3d4494d8b1a 0x7dc2c080d30aba 0xc5c23f818d035e) (w 0x15ec49f893909e6 0x49c0b944a38172 0x15ec48f84a28f53 0x128e49c893f0172)))) (q (q (q (w 0x24fc48fc18d0389 0x255605c857b1272 0x15ec42d847103fd 0x1572238c9410172) (w 0x5744cf495b8f8a 0x128c4a68477127e 0xa6a251c9551272 0x10541a8803b005a)) (q (w 0x24540fb824b082e 0x6340d7845b08e2 0x250405c857b09e6 0x128c24184810762) (w 0x1ea2238c939127e 0x24fc23889419292 0x24fc4a044719272 0x24fc24049419272))) (q (q (w 0x2344172887292ab 0x255422d845712d2 0x250427980810252 0x24fc05c857b08e2) (w 0x11c64a684a31272 0x15ec23881970ce5 0x11c649c893f0172 0x24e40cb893f0ce5)) (q (w 0x71a251c0b90af6 0x21ce0cb81f700f6 0x250605c82090af5 0x1622446c88d088d) (w 0xd1c3bc888d09ee 0x11c42c584c30972 0x25042ae80c30402 0x2e42bd81ff0b02))))) (q (q (q (q (w 0x15ec49c818d0b1a 0x253c2c341ff8172 0x130e227820102ba 0x24e40e2811f0d99) (w 0x1b3605c857b127e 0x16142c684c30b11 0x15ec0ff849f093a 0x7fe238858b0172)) (q (w 0x162c1d0815d0b0d 0x1b340fc44c388e2 0x24e405c857b031a 0x149a261c4c303fe) (w 0x63449c46cd82ee 0x24623bcc0b90af6 0x130c2c1893f025a 0x19144a6412d9272))) (q (q (w 0x130c2c18471080e 0x24e40ff878103d2 0x247a261c0b90af6 0xec279488d8252) (w 0x7f425183dd025a 0x5742c384c3093e 0x22240ff80b90af6 0x130c24f81f90306)) (q (w 0x12f425c815d0b0e 0x24e40ff87810b12 0x162437f80b90af6 0x15ec23881ff0f02) (w 0x13ca096c9390172 0x7140e3801d00f6 0x2e42bd803903e2 0x7c60968939127e)))) (q (q (q (w 0x7120ffc9a51241 0x7c40fd43dd8252 0x8940b2814f093e 0x4b449f80b90af6) (w 0x7c605c857b040e 0xd60c087490069 0x24e449f81f10389 0x2e42bd8939031a)) (q (w 0x50c391893883e3 0x2e42bd81f10292 0xd42c64471825a 0x11c40f78225044e) (w 0x50c0ae893f0ef2 0x2e42bd812d03e2 0x4b63718580806b 0x7c619c88470951))) (q (q (w 0x162a19cc6690fad 0x1f5c2c0447189ee 0x1b0c2c444a3806a 0x19a426784a28987) (w 0x542c244a38b1a 0x6ac40247498b12 0x1de61d583010906 0x1522423c1df08fd)) (q (w 0x13da444c0b91262 0xd8c2fa49318402 0x7ae05c81ea927f 0xff41b884670e79) (w 0x10041fe861a8e7b 0x1ace35980709283 0xd7c4a6c0c50ad1 0x2e406f494f81ee)))))) (q (q (q (q (q (w 0x25be1d5889292ab 0x16da4b8c0470da1 0x1bb24bec0b9042a 0x33c4a646ed8926) (w 0x260613a851e929b 0x17524d2c1330ce9 0x187a4d6c493091e 0x134c26249b188ce)) (q (w 0x155c26987ba9387 0xb402047bb8cd2 0x15724e3c0f101d6 0x158a4e4c0c9019e) (w 0x2e40af49cb818e 0x209641286b282bf 0x13120afc04702bd 0x11c4c549cd8cd2))) (q (q (w 0x4f40af498b819e 0xb2c20f49cf87fa 0x240e05c890293a3 0x274e05280a9001d) (w 0x275620180510da1 0x242a4ebc4010989 0x86401a49d98cd2 0xe9c278851a93b7)) (q (w 0x113444b4117822e 0x1704092861a874f 0x17ea06fc16101be 0x8a2278c40307fa) (w 0x8e43ca451b82f2 0x66422348978476 0x277e24c833a93bb 0x2786067804701ed)))) (q (q (q (w 0x13ea4f1c04306bd 0xc743db43498692 0xd261a58348863b 0x147a1a5c19303f5) (w 0x15c37444fb84e6 0xa1614283e680af 0xf9e38b814702dd 0x259a374c05b02dd)) (q (w 0x2e42624717873e 0xfa413b83da8f6f 0x1c1e05c870693cb 0x279e22b81df0901) (w 0x135a40dc4cd1035 0x2e44c740a38146 0x67c352498f891a 0x6409949e98342))) (q (q (w 0x27ae05c86508033 0xe02376c0b90dd9 0x97e1c5838d04be 0x107436e82950495) (w 0xe2e05c88a08703 0xddc0ab84151125 0x79e05c81e6871b 0x5fc4e84893830a)) (q (w 0x28605080a29143 0xe02051c1df044d 0x33c0f8438185e6 0x33c06c848d0686) (w 0x136206cc48d0172 0x19d44ae41f18132 0x257609488dd038a 0x2592432c0b910c9))))) (q (q (q (q (w 0x19d44af49d1834a 0x1d3e3a781c692bf 0xb3e1d682cf083d 0xeb60d081a70389) (w 0x106a4f0c0b913c1 0x5ec3ed42f585ea 0x186a20dc1d90756 0x17fa331c6630dae)) (q (w 0x18224f6c62707f6 0x18324f7c4890916 0xd0c30749f1890e 0x16f24fac63713e7) (w 0x49c4af49f78dc6 0x50c2d4495f800e 0x21c643881c68b53 0x4b24a2c05d1289))) (q (q (w 0xbc07749f9862e 0xd0c24584a893f7 0x27c624589f093fb 0x27fe36080150d7d) (w 0x1842500c93b06d5 0x5ca501c6350922 0xfc43054a0580ba 0x28260d28480940f)) (q (w 0x17f2505c4031385 0x1ca2506c3fb07e2 0xeac2e14729857e 0xadc29c4a0f8b7e) (w 0x1722493c9270a62 0x24e606e8939042e 0x17e24f8c9f11405 0x1a72501c4030802)))) (q (q (q (w 0x3840fd469d898e 0x17d2508c4c701ca 0xdb41a18a138572 0x26442bc4a1586d2) (w 0x285e27884c49323 0xae42994a1980e2 0x124424a86269437 0x1c76200871c8923)) (q (w 0x53a418c83103f1 0x287626381f90d3a 0x17f250fc33d0ff1 0x1612510c40307ee) (w 0xd0c40c4a23904e 0x18c41a1860a9033 0x14fc1a18532944b 0x28a602888ce944f))) (q (q (w 0x20a4bbc9770b19 0x20e06a8005014a 0x3da515c77d0acd 0x244407b4a2d818a) (w 0x1d263a485829223 0x1772517c48d0c21 0x14640e44a318686 0x158423085729467)) (q (w 0x8ec11a8396946b 0xd9438b8482946f 0x65450e4365862e 0x1824247860c8e2f) (w 0x6343ed44918922 0x22ae26388aa9473 0x1b8251dc241069d 0x16da51ec63f06ee))))))) (q (q (q (q (q (q (w 0x12645174a3f819e 0x1c2e3858628945f 0xc42520c48b0c05 0x290e04c8239046a) (w 0x24fa522c19503f5 0x2382520c3631482 0x291e11d8007046a 0x74e0e981910425)) (q (w 0x19f2524c3630c05 0x207c007467d945e 0x9d42b64a2f8d3a 0x119438d4a4b8ace) (w 0x1224312471b88ce 0x12543154a4d8c62 0x182a4f7c9ef0c22 0x17f2527c6310916))) (q (q (w 0x159a528c5fb07c2 0xd143324a538416 0x162c22f858294ab 0x10e621c896494af) (w 0x296631583430c11 0x239252dc19f0889 0x297611d800b046e 0x11fa52fc457132d)) (q (w 0xcac15a4a6188ae 0x298e200878a856b 0x1dca532c0ff1459 0x9cc33c4773868a) (w 0x29a6232857894cf 0x118c2df4a6b8b12 0x26c42e24a6d88ca 0x3fc2b149b194da)))) (q (q (q (w 0x29c64d88a1894df 0x26b42ec84970c4d 0x6bc0d28a1c935b 0x123c3154a1d88fe) (w 0x213431a448f890e 0x123c538484d8c4e 0x26c403884f1109a 0x177409e83c2909b)) (q (w 0x26a450e43c38c22 0x18ac09283710786 0x172431186350c06 0x12b44d884f1099e) (w 0x1c4426826f03c6 0x21364d68a188787 0x19ec1cf88b1141d 0x119436148b183c6))) (q (q (w 0x26a627885c10c56 0x218603884f110c2 0x2116104810d1089 0x171c2dd88b10b91) (w 0x13c4430845d08ca 0xf0c03889a9070e 0x80437a822490c3 0x78c02880cf03d6)) (q (w 0x118431985890c1a 0x26b42ec813d109a 0x17fc2e2807109e2 0x183237ac8610c4e) (w 0x21142b885890ee6 0x21842ff86270dea 0x1dce0f1867a8deb 0x135413782b50c61))))) (q (q (q (q (w 0x1bd41e181e9099e 0x15b40288a64856b 0xf0e2ea85fb0b0a 0x15a402880ff129d) (w 0x1bd62e785f50b02 0x174c2eb872d0bb5 0x183c23085bc8e5b 0x218651a88cf109b)) (q (w 0x22c64828a170d32 0x26a62c284970af5 0x285e07f81050a49 0x1112366c6cd0b0d) (w 0x286626384570342 0x89c50c8a5f06e9 0xbe405f4a1983c6 0x6b42238a1d860e))) (q (q (w 0x131c11381a1035e 0x266a532c1dd056a 0xc5c1b689990f8a 0x43407d84570902) (w 0x299415a81e30222 0x29ce46786f494e3 0x44453886611161 0x1c453280fb021a)) (q (w 0x1634062876c9163 0x43408885750a7e 0x17743018a1901f6 0xad445884cf04de) (w 0x135426786309163 0x26264c4858c89ab 0x28662ee835f0b19 0x44449384d51401)))) (q (q (q (w 0x22c453280fb021a 0x280610387169163 0x29962e484610c6d 0xad64588a010569) (w 0x28ca134c0ab04d1 0x44443448b18156 0x29c60d082129403 0x29d615a81d7044a)) (q (w 0x42650b81090a4d 0x1c448284f11161 0x75c5008a7502ea 0x27542c248b1856a) (w 0x1442bd4a758bf6 0x5843928a778b9a 0x29e6028858c8e4b 0xeb408f872514e9))) (q (q (w 0x444113822b02ea 0xad40eb807109e2 0x163448d85868e4b 0x75c086886694eb) (w 0x1bf447685d694f7 0x1b3421481c9023e 0x10a451946fd920a 0x241449386fd14ea)) (q (w 0x29ec08483c309e2 0x22c439282b503ae 0x63439143c380e2 0xf0c15a84c70853) (w 0xf0e0888946856b 0x232a37ec4630c35 0x276c2d5472383ae 0x131215ac2b502ba)))))) (q (q (q (q (q (w 0x28d20adca6b02b6 0x27c40ad84c514e6 0x131c3478a1d088e 0x6b40d081af0212) (w 0x1c45008905100e 0x9ba0adc2270f72 0x89c0d7815b0d1e 0x17fc1c685f882b7)) (q (w 0x159c4c781850e3a 0x17342dd86030afe 0x56a0d6c17500e2 0x8ac40381ad0806) (w 0x1ee40388a01120a 0x124c2c4415b856a 0xe3646785ce835b 0x131238ec9110afd))) (q (q (w 0x3fc51447258cfa 0x1c9451a8699109a 0x89c40381af0d1e 0x1ee403884d51442) (w 0x3fc3be472582b6 0xcac1ef84be9163 0x11842fc860102ae 0x1bb42ff87cd08ce)) (q (w 0x15fc2fe893f019e 0x1c942e685bb0c06 0x89c10082b509aa 0x56c510822b02ea) (w 0x15e20abc7b900e2 0xe342b1415b8e36 0x13140ad894f071b 0x1c448280fb0cfa)))) (q (q (q (w 0x1ee40ab810d0222 0x28b42c642b5856a 0xad426785dd0aea 0x444482810d01f6) (w 0xad63dc807102ae 0x12fe4a78a730ac5 0x3ec15a84030e39 0x55c0888905021a)) (q (w 0x18d20abc7b900e2 0x176215ac493091a 0x1c6e15a85dd090e 0x55a38ec8cf127d) (w 0x11842ed415783ba 0x118432847258b6e 0x23b610382248f9b 0x20c0fd491183ba))) (q (q (w 0x6944b483ab0762 0x1a3c33d832b040e 0x162a041c7cf098e 0x251e2bf86991416) (w 0x218620188610989 0x251c430871d0acd 0x654418471d920a 0x131c38e84b713e2)) (q (w 0x89c07d826f120a 0x5d43e78083040e 0x1c40ab83c31222 0x602041c1dd0f72) (w 0x81c11382250222 0x20e0ee808302ae 0x161c2ae8a550b01 0x75c53841578afe))))) (q (q (q (q (w 0x263c2b3471d8106 0x17342bf88318c06 0x47c48281610806 0x2ac10981c90306) (w 0x4443b786b50d66 0x1c741128175044e 0x173238ec08303ae 0x232c38e48319062)) (q (w 0x162a041c08303ae 0x21862c1871d8f16 0x352041c3630105 0x1dba06ac1fb0d3a) (w 0x4144f0476f841a 0x170c230862e9197 0x151c23385509223 0x1a744d181c6928f))) (q (q (w 0x268e263818d03f6 0x278608180ff0a81 0x27842a181070ab9 0x8940bf81129417) (w 0x28ac2e64a1d844e 0x153419086009457 0x1444ed84be945b 0x233624a88cc897f)) (q (w 0x28ce30780cf0bb5 0x148a539c3210bb5 0x28b415c853d0642 0x161a53ac36906d6) (w 0x173253dc52706a6 0xc8431b4a7d86c6 0x1d444954a7f8ab6 0x29ce53985488ea3)))) (q (q (q (w 0xf7c15888870c85 0x1d4453a836b0cca 0x20c5398363145a 0x5640418a7f02b2) (w 0x24ec1b487519276 0x1bd61b186f4910f 0xda41a183631331 0xd0c53a4a8186da)) (q (w 0x20c5408a7f06c6 0xd0c4cc4a8182b2 0x106a4ccc36d06d2 0x2a0e410880f034a) (w 0xdac1a183650c61 0x266418b8a83124e 0x2a041b18a8582ea 0x286e50d893e9503))) (q (q (w 0x24b41b68227021e 0x89c07d81590106 0xc5c541860a950f 0x286c1b6836b06ca) (w 0x2a04543836582ea 0x89411380fb021e 0x136453b4a8183a2 0xd8c51081570da2)) (q (w 0x7140e3811f0132 0xc5c3a88821034a 0x287437a892906d2 0x89407d81751502) (w 0x56404181d1044e 0x289c1a98a2482af 0x2a0c49646d186d2 0x1bd650d836d062e)))))))))) (q (q (q (q (w 0x1bd436883651259 0x268a1b2c1590106 0x55c1b286d1821e 0x29fa1b2c225044e) (w 0x2a1437aca750686 0x1b440ac80831332 0x894113815706ca 0x1bd44cc415786c6)) (q (w 0x19bc0e8815686cb 0x71c180882082af 0x19be0ab81a1035e 0x564041892d1279) (w 0x19bc0ab820d110e 0x1b463fc88208cdf 0x19ba37ac9530839 0x19be0e88157040e))) (q (q (w 0x19bc3a8c20d1415 0x55e0ab81590106 0x19be5168a291255 0xdac51682b70c85) (w 0x42c2a147f986d2 0x40c2914887820a 0x55a494c8870a4e 0x43c434415793b6)) (q (w 0x26664ed84c490d3 0x17344d1c4d90be9 0x287608788909437 0x286a512c1570991) (w 0x40c514c9db1216 0x2a0e0ab87b49503 0x72418a802111b1 0xafc0bb891a91b3)))) (q (q (q (w 0x11fc19383b282ef 0x2a161a186649237 0x2852543c93b0ff1 0xd945138611125a) (w 0x33c3c34a1594ea 0x286650c8610944f 0x5d4544c20d0445 0x28540878a1b13aa)) (q (w 0x71c0e28099023e 0x40c0598a149517 0x10fc45a8820951b 0xe442244a8f8866) (w 0x11dc1cb4a9188fe 0xe4c4074a93861a 0x2a442188a930606 0x2a4654781c7051a))) (q (q (w 0xc5210dc1c30435 0x11fc10d81c90726 0x2a4421e84351042 0x12fc50d421b951e) (w 0x2cc0e38a8b0132 0x55c10d81910206 0x1f6a21ac1d1144a 0x5640ec8a8b8322)) (q (w 0x2a0404c88d8951f 0x55c0ac87db087e 0x10d60e88435144a 0x2a462ee80cf0c21) (w 0x564512821b1515 0xa9382ae 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(9,70427603630808318149271692),(10,133606435250206),(12,126456052375695),(19,128103306305670),(26,516126),(43,8523395675534191108231),(53,119309226336310),(54,12483256350),(56,95663820357678),(59,8117414157133615882380),(64,136901748514982),(65,122607224692830),(68,31240590181263027303997944923905302554),(74,7969952807728494854280),(80,117570471175457090184601610),(81,16711647392),(83,828762948495417479),(92,516155),(94,3357663239874520801297),(106,75566091820550744108662930),(107,12483526811),(108,5071204078462248637875371553284127),(110,12214837311),(111,4746653354682745509547569660157966),(121,144132232251097102),(132,10470162465),(139,36272091640008663909163026),(140,38690238431660998178619454),(142,1819509227992186914),(150,68725382578206),(159,264949393987743655112111964166),(160,10994520702001000833034),(171,1004403330808266799),(173,129204831051806),(174,1974335),(175,33247636971401623487373329),(187,563012083009314833),(196,132506655146185),(197,1378164162030886930),(206,1099011912359174291),(214,133049161834526),(233,16308953241),(243,549472143847866410),(244,16242262243),(245,549472143847800858),(248,680093575471693855),(255,9150670558377967141040),(263,1012654900665982928595003260938),(264,4612167936026263937053),(265,101167352135833),(269,75869282753868406013231287),(278,1468229558448218118),(281,194621209362531),(286,14794739153262386675778),(295,13282196222757367775272),(302,1035941177416278150),(303,7301964598591474088643648282755110),(306,1094503917571219657),(308,972878686863958152),(309,136903225057464),(311,2031745),(312,4612231017210325729309),(319,8670987641421523443850),(320,128656552321162),(322,2515288693821595332952751874785324),(326,136901480038566),(336,3948026620171965292614),(346,16241352763),(349,37783101309046415134425105),(355,1121528813870399695),(356,954878033860771985),(359,1085494517279621265),(360,959381633421082768),(361,131955422773392),(362,6789226075725338370219),(363,131955691233424),(365,1121529913650503881),(366,133055471313042),(368,309521886523473356839325499480),(370,133055135768722),(378,9187564043773922443440),(396,1625854444015255586),(398,4722911470106905747488),(404,119310703411353),(406,1121515617918664857),(407,136901010129049),(411,1121529362686566546),(412,4722929497701635285054),(420,14942425704639981224002),(421,1126003273486254227),(424,1810588),(425,508958440845213713),(429,279240771163602966),(431,409860003831472142),(432,508950193568473105),(434,614080524773717556881561182240),(435,1094503917571219669),(441,30238650343438),(442,15705358563),(444,16443179168),(445,16242229475),(446,116009685147786),(447,124804368777350),(448,8892326058356624605360),(452,4243246590093725286470),(453,4501275802401184669725),(454,56220806275486318885855246),(458,8191291231260195799175),(467,136901546647641),(468,122060086124691),(470,12685074598),(474,132503701938329),(476,9224457533572756660429),(478,563012083009732682),(479,36876480744838482845556778),(481,12550611089),(485,972878686864015513),(491,9224435015574619635886),(494,1040432681274720431),(497,132506722107537),(498,115462613680263),(499,9224430507023834407051),(503,1126031864010391722),(514,136905439699145),(516,127008090218643),(517,508967238281003088),(525,9187564044322940010673),(530,14905523218638552064018),(532,1126028562253930670),(534,7785075503138941591602),(535,7785075503138874343474),(538,4929135621205344186616107325710361),(540,9187559539076998037683),(549,136355549880529),(552,66528238559257),(553,117111881121927),(554,127007485812883),(566,4612231017211802509404),(567,1818747),(568,9150148073741452017694),(572,9150666051479267909830),(583,15704481907),(584,16242262139),(593,7919747102),(607,510087516991996286311279624223),(609,599201669252569224847632613406),(618,1966209),(619,14351864145614343323654),(620,409860003831472150),(621,14499591248083033849922),(622,9224435015571264102539),(625,3318037),(626,8596759265629327753272),(627,3187015),(628,136905506881720),(629,3350827),(630,3186995),(631,114363102011527),(632,128656685785135),(633,80273610948638),(634,1117024664487215270),(635,563016481593065532),(636,14647165200672710262850),(637,914281307998478367),(638,1035908187906162790),(639,15052993570294320398402),(640,1089951383434608754),(642,1089984367642452046),(643,4722875441310490812448),(644,1080944184179867760),(645,1116972981198831736),(648,73450951463264434129584322),(649,1040453574210281607),(650,1053922586415644778),(651,657604719695413264),(652,6161707950666083065870),(653,103365838373009),(654,62127709175822),(655,414381198463688735),(656,15772278971),(660,1117025758964318238),(699,1094478076094857386),(718,1085463728873414798),(719,1053969320358043852),(720,137451504222362),(724,9224218816400803995787),(725,16107552814),(726,1094493470600011923),(727,74962367014719950362837190),(729,9224466535821591650487),(730,6936818042713322741907),(796,126457662546031),(797,121510599205058),(798,999912930287362190),(799,131956831797359),(800,1117019161626460249),(801,1117024659184681049),(802,9150666051479267631279),(803,8670969627573977489550),(804,8191286726563405881489),(805,1117012018828288152),(806,1094503917638443206),(807,1035930175721955355),(808,38689980154717171209453627),(809,38690127764709004070862910),(810,118761216139399),(811,127007485771918),(812,67103389830416842886758542),(813,1058448728514674830),(814,33249260347934903160397866),(815,508958440845156369),(816,15704998011),(817,131957100691567),(818,62128581632032),(819,136354878374007),(820,95),(821,33249407921889691860066318),(822,619043469044415206315850285190),(823,41210246431993979100017629549610401823),(824,109962371203209),(825,101167352135827),(826,96768768655499),(827,28412044404924499361996814),(828,68725584248858),(829,136904768422041),(830,1523835),(831,80273610948698),(832,707150362641645626),(833,80273610948732),(834,837749804301860922),(835,127007553347786),(836,1040432131049119914),(837,1117005969500332110),(838,819735405792378934),(839,136905573728409),(840,13624279181),(841,4722929496602459209788),(842,14315123807345938333762),(843,136347428249630),(844,136351656632350),(845,131955220668446),(846,1004406083547447435),(847,1058448728581857446),(848,14899765398),(849,1062978718233223343),(850,132503769120943),(851,1094504467595583658),(852,1121524408642306150),(853,97315101474862),(854,8191291231262544846987),(855,67103057766500568564629638),(856,1040435430053781679),(857,102266259095598),(858,12483674175),(859,113261375111214),(860,131957099716638),(861,1044962120432017583),(862,1040432130981970062),(863,126457662529566),(864,128656685785118),(865,38690238445174546309562430),(866,15503745190),(867,1121524414145224734),(868,783706608773414958),(869,927821796849270862),(870,1080943078694838302),(871,932347939015483531),(872,75264635106347743248613408),(873,355818457503318033),(874,1117025214578606256),(875,131957099716711),(876,16644964481),(877,137451504328874),(878,132505715417264),(879,72543740508641409404895374),(880,131957100232815),(881,68725584363552),(882,1094477526137757831),(883,1090003059340124272),(884,932341891634380939),(885,563014831990071358),(886,517946946456313882),(887,1121528813870399686),(888,38690238463192243689455676),(889,136903694680224),(890,72846488427326089379152024),(891,137451504345242),(892,38690238463185095320100893),(893,35667554709024130031992854),(894,1053968764628787306),(895,136347294523422),(896,38690238436167345779466269),(897,563012083009683516),(898,8191291231259122057351),(899,53199193063047703353057306),(900,571996609764109536384279568406),(901,9150639005139001606187),(902,129208119345182),(903,12617965728),(904,1085484072456282306),(905,33249260347934903093248014),(906,1126029114626760843),(907,8966171584743811276974),(908,38689795687281930933755921),(909,16241868923),(910,614056949613277291058855133214),(911,4353683833214512390169),(912,4464643520833666670617),(913,12550856857),(914,1116994974384054330),(915,999917878425231510),(916,4722929494952654536721),(917,127007486197902),(918,5030631862444568640833098671931448),(919,122059884912775),(920,121510599155912),(921,9150670557827942711496),(922,37782879889577884168896591),(923,1121528813870244045),(924,16712007896),(925,38690238458686994794741816),(926,4243233079294842822703),(927,38690090848701209583083568),(928,9187577558973267247304),(929,1058442130840731787),(930,100067236438159),(931,8634076139426289926282),(932,62679277158430),(933,1441952),(934,28412044404923949471973401),(935,55617340012278740412522522),(936,12684820513),(937,1126033512673812693),(938,122059885191318),(939,594280738511653838610481528894),(940,1094498968359362743),(941,133056142303399),(942,38690127778220902934364222),(943,4612235522460495888446),(944,576522880616620064),(945,127007620407462),(946,15906717917),(947,4612217503662664564767),(948,1121528813870252208),(949,3468253615829677195286),(950,2914864804417272758289),(951,12349317273),(952,544997684231471129),(953,16712007833),(954,1085496168627806416),(955,1130532713315066002),(956,1121528813870375063),(957,576529477887787040),(958,3468253615829677219862),(959,1116978477884440669),(960,1094478076094898346),(961,16309272763),(962,127007687565462),(963,549489738181656602),(964,67103057766500568564818064),(965,38690127778218153685532734),(966,129200737411102),(967,9224471048769685119159),(968,8670969628123868012742),(969,9150666051479267770566),(970,137455262777554),(971,28413114347605971907616790),(972,4058707078016749674510),(973,4058707078016749789201),(974,1126002723126485146),(975,136905573990579),(976,6752310067928769839134),(977,15772401851),(978,563017029738184778),(979,136904768463032),(980,824254950485901447),(981,1080914493405659166),(982,131957167513787),(983,1126036812349456567),(984,3468402267055859392541),(985,72846525446946367144100034),(986,16309379294),(987,4722915986902753198139),(988,12215238719),(989,8928908745346887942176),(990,4722929484506220658720),(991,846777896760860839),(992,8855486620552499159242),(993,4722929499901061333083),(994,4722929484506018873373),(995,74961592125354319019557047),(996,127558852821199),(997,1126034063570387131),(998,316949224121807777519725142071),(999,102816686514329),(1000,5276192177532912787478),(1001,8670969628123867496587),(1002,576529477887787088),(1003,38690238445171796456726590),(1004,127008090243279),(1005,1035929081647349934),(1006,11812470937),(1007,4612095880082298912797),(1008,122060287918215),(1009,999913480378728583),(1010,103915526537262),(1011,8191286724913869807751),(1012,36876296268389995665547306),(1013,69521425955102886645530818),(1014,1089998118316605641),(1015,136901815623840),(1016,133606435250386),(1017,549489738181656650),(1018,9187564044322335940742),(1019,1121528814205984976),(1020,614090802635468669987196731424),(1021,136355549880537),(1022,5719040153687721467986),(1023,4722875441310759321679),(1024,950360688727310483),(1025,1126036812349587639),(1026,1121530463808970968),(1027,1286297),(1028,9224466514930870706330),(1029,9187573055373639876808),(1030,100061799997494),(1031,136904768684215),(1032,549710664971486701784937390094),(1033,4722789871818058752025),(1034,1103508364825346222),(1035,1053955574717079606),(1036,576529477887721504),(1037,4612194976868434444305),(1038,842274297670328455),(1039,101167352135815),(1040,136905573990583),(1041,927803651819569182),(1042,12483674158),(1043,4722897966455654572094),(1044,1085489020191482032),(1045,8892326053408620880033),(1046,9224214311152446202023),(1047,83571004612638),(1048,7600896313666168045599),(1049,132503702012079),(1050,9224430485583491883162),(1051,8634076139976448901318),(1052,1085496168627699916),(1053,1126036812349456571),(1054,9187573055923462799573),(1055,4612167953620597465117),(1056,136905506881689),(1057,38690127778218153081290807),(1058,12550643865),(1059,16712106216),(1060,9187564044875917402320),(1061,873792346357121158),(1062,136351656632410),(1063,563016479981961241),(1064,579423041480217957366827696266),(1065,596749969572003696644192960572),(1066,3468402267056396263453),(1067,113809520967815),(1068,549504033309188158),(1069,7158129430352400441490),(1070,38690090857708407898202174),(1071,4464621024274798551057),(1072,614087777443092440031143903262),(1073,797205861105492048),(1074,4722884457306845331515),(1075,1080965077316927632),(1076,132503500464273),(1077,136903694917816),(1078,599201669141852727760065642526),(1079,122060287426643),(1080,455617249380731573140201922586),(1081,6936818046012461760659),(1082,102816686727318),(1083,122059884716167),(1084,932341891634380945),(1085,1121529914053157080),(1086,136901815623856),(1087,9224430486133851676826),(1088,1053910488633172043),(1089,549710663938396974964391100487),(1090,1089993170111594694),(1091,10200817681),(1092,819743103312715800),(1093,12214575158),(1094,1040434330609311919),(1095,100067437764751),(1096,132503768924305),(1097,4501523500931586908202),(1098,12282282134),(1099,16779206851),(1100,56221765636780341953028118),(1101,136903761952962),(1102,102266259726491),(1103,136905372786904),(1104,132506722099345),(1105,136904768684185),(1106,75264155666690596819886233),(1107,563012083009781840),(1108,549489187821428762),(1109,1004405533523026074),(1110,8191286724913869758603),(1111,136905506881719),(1112,423370802646458390),(1113,1126033512673779925),(1114,977397129965658290),(1115,136901748301977),(1116,8191286724913870004363),(1117,8486322025257252274310),(1118,2048207),(1119,8633913992245169733770),(1120,70730351734181270345859210),(1121,1117025214444388527),(1122,12349341853),(1123,136905506963643),(1124,74962293182699961126068424),(1125,3468397745862233808913),(1126,3948026620722459303962),(1127,3357586662186302021646),(1128,1121528264047395016),(1129,8191327255111224582282),(1130,8929224046804464746642),(1131,873796744135131270),(1132,69521425928079088381517974),(1133,1126002722925133963),(1134,1040432681274695830),(1135,563016481592762393),(1136,8523413684433464967302),(1137,100617260753031),(1138,75566534713553545852207242),(1139,127008761307302),(1140,8523413689381267292294),(1141,1035928531287326854),(1142,12550865072),(1143,576511335945928736),(1144,35667554925223303713710118),(1145,127558852665510),(1146,128108004450454),(1147,1035928531287326863),(1148,127008760782983),(1149,1062978719843958827),(1150,1121528813870399654),(1151,1130528314731618442),(1152,9224466535821323157654),(1153,4612217505313207337019),(1154,113259361722383),(1155,113255603879968),(1156,75565021909394468820607146),(1157,28412671625756449282711574),(1158,62128313196576),(1159,10201284641),(1160,1117024661198004336),(1161,1089968428347703312),(1162,842273747042017419),(1163,38690238458685343916318749),(1164,101167352037511),(1165,9187577558973267255480),(1166,12483739711),(1167,102816686727334),(1168,132506856521904),(1169,4722789871817454780433),(1170,1053969871388590215),(1171,131955220938833),(1172,10201727009),(1173,1116978479696125980),(1174,136349643128921),(1175,837755298839748666),(1176,851249057170874460),(1177,4612231017211601076286),(1178,9187519004479986278547),(1179,100067235807295),(1180,1491007),(1181,1278045),(1182,702631916922929184),(1183,14966014030),(1184,128658296397871),(1185,12550865056),(1186,1040445325188653191),(1187,1035927980054863896),(1188,101167351849095),(1189,9224430507025579335855),(1190,85765866643483),(1191,47151575232112009846972430),(1192,563012083009781839),(1193,8892272009660383592600),(1194,481917598943272974),(1195,12550799520),(1196,9261310487122358526118),(1197,47152829894455043832414238),(1198,8523269561548874842287),(1199,828762948562706567),(1200,1062978720112394410),(1201,131957033582809),(1202,1121530463741853880),(1203,4722875446807511826479),(1204,134705141211275),(1205,1121528814205984944),(1206,62264992867876677941059626),(1207,9187564043226314096814),(1208,4058499894839288782865),(1209,62569069330520607659778214),(1210,131957033476281),(1211,761886),(1212,134702523932838),(1213,1080979369357074462),(1214,102266795712559),(1215,70428415494743934446977218),(1216,3948017612972643278879),(1217,544987237864570912),(1218,12617965744),(1219,102816686538909),(1220,10469998625),(1221,28413114347620816388349969),(1222,9224430497679931949226),(1223,562982392370028573),(1224,927841582420713487),(1225,16712007840),(1226,128106460790951),(1227,1121530463808970936),(1228,4722915986902753198127),(1229,927827294809628700),(1230,1053944579198673062),(1231,75264635363083714307678375),(1232,12282364061),(1233,7600409871577010921494),(1234,8486322025807343607942),(1235,9261323982526869790862),(1236,128655343706142),(1237,103916198355094),(1238,133056611958907),(1239,132503500611645),(1240,133056343490679),(1241,75264635363083714307678358),(1242,138004951490731),(1243,932341339932188702),(1244,12282380454),(1245,101167352037523),(1246,1121523862913605782),(1247,8670843516337842946223),(1248,88518270091343),(1249,4501550554418611208254),(1250,16711647408),(1251,66498447197151379519078544),(1252,85768014356507),(1253,6862891406993494630427),(1254,576527830432464958),(1255,3947868970543292342289),(1256,1121528264047132851),(1257,106662896787594),(1258,355810761995763743),(1259,38690127764703505908482095),(1260,2914864812663677116438),(1261,516143),(1262,9224471048768611377335),(1263,3468402267055859392538),(1264,85772107784223),(1265,644064778452729887),(1266,9224457533571481575594),(1267,16712098008),(1268,16174702767),(1269,4722897968105123438651),(1270,1089999766509469807),(1271,1917051),(1272,1982587),(1273,136347831435357),(1274,16643981405),(1275,819723857564188704),(1276,119305400483870),(1277,66497856824778177679360139),(1278,576529479565533244),(1279,133604488110110),(1280,132503500431505),(1281,126457662529583),(1282,932341341542989959),(1283,131948845293658),(1284,136903694680243),(1285,10470228001),(1286,131955220668523),(1287,9187527987483609186358),(1288,8228243255208392794269),(1289,113255738122257),(1290,74961001559291693955268640),(1291,85771570913311),(1292,102262903144462),(1293,7600896270782127398934),(1294,132503768899729),(1295,995414823251197984),(1296,131955220668463),(1297,70726883345413465476415518),(1298,1126000520747270191),(1299,4501419935184131153951),(1300,62266542322313028094386198),(1301,510087516991996285760517169174),(1302,1117005967486820430),(1303,552179897360348958132444479634),(1304,102260823253050),(1305,1116994970222583835),(1306,1116992773615968284),(1307,15571148995),(1308,1035930730981941422),(1309,14832795843),(1310,1094506666081501295),(1311,6863008500583537827867),(1312,14966284366),(1313,14497112087),(1314,1126033510123397274),(1315,127006680727726),(1316,14966292558),(1317,8634004053787322966044),(1318,131957099815024),(1319,16107135088),(1320,8855491110951476633678),(1321,927845439637143580),(1322,508956790973792285),(1323,136354877857822),(1324,15704342621),(1325,1126034063570518201),(1326,1126029112546640046),(1327,1121529914053157048),(1328,136905507012792),(1329,38690127778214304790593583),(1330,136351656673399),(1331,111608819572762),(1332,100063545024542),(1333,133053121749022),(1334,126456051982451),(1335,837755296490463263),(1336,103916198355097),(1337,1116994972370542650),(1338,614080524773717556881561190432),(1339,927843781712404495),(1340,68175022907407),(1341,8855085725409878474782),(1342,122608029384762),(1343,136349643407449),(1344,62266542322313028027228182),(1345,8966176066349178798127),(1346,563012081935835168),(1347,614090802635486697582127464480),(1348,101166882226333),(1349,1094501165637755054),(1350,74961001523254098561064985),(1351,1121529913314566191),(1352,102262903136283),(1353,75264598217393434308362287)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577777,get4 s2577777 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577777 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda453988b11255 0x25c0d948b19276 0x1f2411d84310e22 0x10c61068225082e) (w 0xabc29984fb0a59 0x24ec07c8043008e 0x10ec3ec44fb8206 0x112c16b87c90c96)) (q (w 0x9543c484fb0862 0x2cc0ac87db038a 0x289421a815713b6 0x10c604c8a930322) (w 0x167c343828b0839 0x112e165817f0877 0x22c427dc10f1189 0x10c404c81030166))) (q (q (w 0x10fc3c244319526 0x10fc264459f8992 0x7242cf813107ca 0x11e418948b1838e) (w 0x56421888b09527 0xd3a218c43502ae 0x117c2ed4435851e 0x74421848b18ba6)) (q (w 0x14cc067852c8863 0x3d607c80f5008e 0x2a5605680af06fd 0x10c60ab87830861) (w 0x219c0c089a10225 0x12fc0818a1a90cf 0x8ec44d44bf8206 0xeac1638737101e)))) (q (q (q (w 0x1a1426c867e858f 0x1bbc181880e9437 0x12845124a978756 0x9f43e8872a944b) (w 0x5643ed8a811436 0x40c04c80af015a 0x117c30f47d193b6 0x7443e84a1b88ba)) (q (w 0x8ac10686f48fa3 0x1abc20b8413044a 0x55c0ac82550f92 0x7421881e90166) (w 0x2a0625084c88827 0x289254cc4311449 0x239a3e8c4310fa2 0x118c3194a2583d2))) (q (q (w 0x276c0bf80f49537 0x3a54ec0990206 0xaac11b8a9f84fa 0x18c030810f097e) (w 0x5640578a9d10ce 0x261404c80b302ae 0x1f40e183ad044e 0x18654c87d1037e)) (q (w 0x843c4833711b1 0x20844cb88eb082e 0x5fc0d2818f137a 0x7240ac81a110fa) (w 0x219a0dfc1d9038e 0x1ddc18a433783b2 0x26f441083930646 0x71c0e481a5031e))))) (q (q (q (q (w 0x6fc4e884c903b2 0x26f20dfc1d9038e 0x6fc54044bf83b2 0x95446a41bf82ae) (w 0x1f460e3818f0f0a 0x843c484530e21 0x2a343e88131000e 0x72421881bf02b2)) (q (w 0x8923e8c15700c2 0x71c3e8817f0342 0xbac38847d180c2 0x1e1412a87890626) (w 0x7443e847898d42 0x1cbe46a872e8fa3 0x176c31b898f0ae5 0x26f6030889491b3))) (q (q (w 0x26ac113810f150d 0x6fc3e88a1503a2 0x2cc081843100c2 0xf3432586869357) (w 0x954189847905d6 0x55c26489ab0f0a 0x2cc2188061037e 0x24cc316464b8fa2)) (q (w 0x24cc3014a878c62 0x843974a8d8bfe 0x26f43258131000a 0x10c4030815702b2) (w 0x26ac12a8a928c97 0x1f4432581e902ae 0x1cbe2188061037e 0x14f431481770c5d)))) (q (q (q (w 0x286c26249ab8c6e 0x6fc4ed89ab137b 0x1b8421889ad00c2 0x1cbc0ac87d10c96) (w 0x177409e862a9357 0x43c4de88d8827b 0x71c0c181a1044e 0x7440ac86e1135a)) (q (w 0x1f44325872f1356 0x10c44ed8061037e 0x6fe13e88ac80c3 0x95423c87ed0f25) (w 0x23dc1ca88ea8c97 0x844754395912a 0x63454b81c68043 0x21a449e472f83b2))) (q (q (w 0x1e8c0f4872f142a 0x10c408181d102ae 0x104a3e8c0b300c2 0x10c43d18a250382) (w 0x239a209c06102ae 0x1f4422584130f12 0x10c43d181e902b2 0x28e23e8c06102ae)) (q (w 0x2a6c31048ad83b2 0x74451c48eb9436 0x1f4603081590fa2 0x76443384fb1279) (w 0x2a34300486782b2 0x141c543862e91ef 0x219c4ed8a2111ee 0x2cc08184310fa2)))))) (q (q (q (q (q (w 0x1e8c0f4864a8a0f 0x55c433850711ef 0x18421881030166 0x23ac26245078fa2) (w 0x1e8c24888ad10cf 0x141c0ac863f02ae 0x18421889db0fa2 0x17e423185fe8a0f)) (q (w 0x7444348a148fa3 0x28b402888cf1256 0x26ae059892d0206 0x95422584130625) (w 0x1e8c0f4872f1356 0x141c18b806113b6 0x1882209c1570862 0x104c45688eb13ae))) (q (q (w 0x276c0ab815908de 0x141c19080610862 0x116c1c988848827 0x1204407818d051a) (w 0x1cbe18b815703b2 0xadc48580991021 0x1cbc3178a2d00a2 0x2cc4ed81571442)) (q (w 0xc5c03084310206 0x1cbe20985070642 0x22123e1c3e10f85 0x204612a87d905de) (w 0x242e0ab81d90902 0x23da4d5c2550625 0x10c40ab872f1216 0x104c283831700c2)))) (q (q (q (w 0x18cc47586c28e5f 0x1cbc31f88ad14fe 0x2cc4ed81590826 0x141c19080610862) (w 0x104e0af853c80c3 0x1962218c0cf06b5 0x9543958507846e 0x1b0e49785ce8cb3)) (q (w 0xda2397c1591515 0x23de03088ad92ee 0x1fba096c12d0b19 0x117c42c490b841a) (w 0x26b60e888c4925f 0x23dc4dec0fb1416 0x6943ed49d78166 0x1eac512c3ab1437))) (q (q (w 0x162c0ec880f0902 0x5644eb83170642 0x242a3d5c0610afe 0x1b344b3490b821e) (w 0x1eac1a6855d1216 0x161c15b839f0b1a 0x7644078481144a 0x275c18b83210b16)) (q (w 0x1eae030857f02b2 0x282c443890b0a4d 0xc842c587ab12cf 0x1eae03080b313ae) (w 0x160c2008a8f10d9 0x163424689db058e 0xb1e3d580610af6 0x256a436c06114f5))))) (q (q (q (q (w 0xb1c2c6886d1216 0x86c40842c780c2 0x286c0ec84810992 0x259c16383170902) (w 0x2cc0ab815903b2 0x22b210dc7ab00c2 0x86c4de858b0642 0x212a10dc0b300c2)) (q (w 0x7ec0fc81c700f6 0x12740cc86e5040e 0x25dc25242c78afa 0x11342c68589090e) (w 0x12041d5858707c2 0xc5c190858b101e 0x55c3d1858511ee 0x18410d82c70b1a))) (q (q (w 0x3ec4c38a0a8f57 0x1eae10d80b30f56 0x100423182c70985 0xb1c2c487ab0b06) (w 0x1842c6821b13b6 0x24cc3c18588858f 0x276c3d1858507fa 0x55c2c681d90b16)) (q (w 0x18603082c70436 0x41450b88070a45 0xb1e465854e8437 0x1842ad87bd0a9d) (w 0x1eae403893c8987 0x1d4411344c38986 0x201c50b475181f6 0x130c0e987508f7b)))) (q (q (q (w 0x212e0c1898e9023 0x1522436c10d1511 0xda2163c523058e 0x156c2a783430ea2) (w 0xaba47bc061115b 0x1eac47b45078a0e 0x3ec53887ee9267 0x130a47bc8f71266)) (q (w 0x1844568a010f7a 0x155c1fb875c8987 0x1eac456c5590aaa 0x1eae4ed80610e36) (w 0x24ec2b984f70ae1 0x89c10088071312 0x22b43d580fb01fe 0x1844ed88f70986))) (q (q (w 0x12fa261c8110e36 0x1bbc1d5880f0606 0x1eae3ae85588ddf 0x84c2ec884b0ae1) (w 0x13ec2a0481188ba 0x154c0bb82110a46 0x8462a4855b0aaa 0x13ee22e88110c69)) (q (w 0x2362408c71b0989 0x13ee27d82130306 0x19ba425c3ab101d 0x1d4429188690896) (w 0x276c2a4854f1316 0x84c21f830e8cdf 0x1843da866f0156 0xc5c42581570992))))))) (q (q (q (q (q (q (w 0x1c04495443f8986 0x113c4c5852310d2 0x156c2ab85590a9e 0x2662337c9db0a92) (w 0x1c060ab84c9090a 0x7243c481831061 0x1c0420180ab0426 0x19bc500880709f6)) (q (w 0x212c0ab806102b2 0x10fe21f84c3062e 0xde219bc159066d 0x1eac2408337021e) (w 0xc5c4ed8a830aae 0x15242ad848d0986 0x18421f855507ee 0x263c0c18870866f))) (q (q (w 0xcdc4f08541018a 0x1844ed85490ab6 0x1ddc0128094866f 0x144c18787ed010a) (w 0xc5c0ab80ab0426 0x130c19b81570992 0x29c411340959506 0x25619b80950222)) (q (w 0x15542a981770a45 0x9413441778ab6 0x2ac289831304a6 0x8420bbc31702ee) (w 0x846030843f012a 0x5dc10881110795 0x130c18b806102ae 0xb1a04ac095087e)))) (q (q (q (w 0x694368417780c2 0x201c3ed821b1276 0x254030815902ee 0x263c485854082ef) (w 0x15242ad87db0306 0x86e0d087da8423 0x5dc10881110fde 0x5de04a806102b2)) (q (w 0x15642a8848d14c5 0x1844ed85490ab6 0xc4c01081c88423 0x24ec1b483170156) (w 0x55c0ac88070212 0x8604a81770422 0x842129c71b10cd 0x1d5a108c177012a))) (q (q (w 0x23ac3ed81a11122 0x8440888a830e36 0x5dc04a89db02b2 0x25439741778042) (w 0xb1e4c7856a84d3 0xcde3ed832b1411 0x1f6c0d087ef10cd 0x84413480210222)) (q (w 0x250433089db02b2 0x150a010c09502ee 0x25601080610ede 0x15fc055859f0425) (w 0x16044e489df04ea 0x15741a680150b0a 0x1842a18157012a 0x56010857b0b1a))))) (q (q (q (q (w 0x814238832b1149 0x162404a855d069a 0x1842a18157002a 0x56010857b0b1a) (w 0x276c0ac83370e39 0x163424680610a86 0x542c184010af6 0x15a200ac1d10042)) (q (w 0x10a2010c77d09b2 0x148a04ac7a3093a 0x89408781750e52 0x15540ec8209044e) (w 0x56404a81e90dde 0x55c00a87a30aa6 0x12920bbc0610ab6 0x15041a68369074e))) (q (q (w 0x1bbc2aa83e102ee 0x154c244809503d2 0x540ab81590f46 0x2560ec80610ab6) (w 0x10043c181190aad 0x156c2ac80950aa2 0x5403089db02ae 0x2543918014812b)) (q (w 0x156410487ee812b 0x1fba08cc0fb13c2 0x1f3c2b94177840e 0x3fc08c81d702ee) (w 0x54030809501f6 0x1e0c3ae8556812b 0x1e8c2a9848907fa 0x544ed81570ab6)))) (q (q (q (w 0x155a04ac061012a 0x1c8c04a41198e76 0x23ac4cc4095802a 0x184391854282af) (w 0x20a00ac095002a 0x12744ee406186aa 0x25605c81ec8107 0x1e3a0bbc0b90fbd)) (q (w 0x127441d41ed893a 0x9a61ae82a08423 0x1d32150c07d0b69 0xd6418e4337842e) (w 0xd56268873e863b 0x19621acc3571035 0x123437c437986c6 0xf2e24e85b2874f))) (q (q (w 0x232a21fc0b9129d 0xe0c142448986ae 0x130e2698472850b 0x1e5a06fc0b901bd) (w 0x2e404444fb86ae 0x144e1b1864a8113 0x110a06cc35701b1 0xc721abc3770936)) (q (w 0xfcc1aa431d89a6 0x150626789fc86ab 0xb821aec35d1199 0x74441642e1896e) (w 0x37e4a080de8b3f 0x276227dc0ff09f5 0x3fc46745b38432 0x36626780d88b6b)))))) (q (q (q (q (q (w 0x2352168c24705a1 0x22a2325c8770036 0x42c2a446598192 0x12c3cc466f8a5a) (w 0x110a025c52d0b9a 0x1edc2eb46d18472 0x9c610282708ddf 0x1be62e783470ac5)) (q (w 0x11fa380c7a30dc1 0x7640d081af0836 0x175c1a9852c8837 0xffc2fe471d8172) (w 0x162a394c6390c3a 0x5141f7472f91b2 0x1b144ae473b893e 0xfe430f473f8252))) (q (q (w 0xfe4311474d8c4e 0x7fc36a47518c56 0x1d5e1ff860283ff 0x1c3a3aec6b10e1d) (w 0x5ec3a5470f8fca 0x2672387c70f0edf 0x1e263ae87778252 0x1e3e2b583f90ad9)) (q (w 0x1e5e30383f90c11 0x1ed43c188c30d65 0x1c0424881568f33 0x55e3c187a30b56) (w 0x1d1c11a82430f8d 0x7dc069800f06fa 0x19cc0e2816902ca 0x44c0c688e3038e)))) (q (q (q (w 0x44a380c179043e 0x89410481ef10f2 0x11b2380c4c90e02 0x1a0c28085090686) (w 0x7dc06986810a2a 0x238c33981c502ca 0x14f2236c1e5031a 0x18bc31486010576)) (q (w 0x87c089846d0c6e 0x23b4380817502f2 0x13140e8894302ae 0x1e0c47584910cc6) (w 0x12aa0abc7230f46 0x5d41aa421f8df2 0x83410f42bb87c2 0x198415d82250402))) (q (q (w 0x2e42ee85d507c2 0x198433184c502ae 0x240c2e9421f82ae 0x55c331821f0c46) (w 0x80c1a4811c843f 0xe941d184a7094a 0x184c2f2859308d6 0x117c2e9840d08be)) (q (w 0x117c30d817507c2 0x80e1a18606823b 0x47411282010e06 0x87c22f86230c36) (w 0x4760ab86610cc6 0x47430e845f0ddd 0x7440ab86610cc6 0x87e22f87b6823b))))) (q (q (q (q (w 0x176c2b9877f074d 0x18dc317862907c2 0xafc43186368577 0x1c0a1a4c62f0a7a) (w 0xd24112820113e6 0x23143178637021e 0x47431482bb03a2 0xd64296411d82ae)) (q (w 0x8921a4c1790577 0x1acc2e783491262 0xd262ec8015069a 0xd564b081670555) (w 0x175c2b180fb0691 0x3f41a443a382ae 0x15ec0d082130a92 0x175c2b183a3044e))) (q (q (w 0x55c129434982ae 0x1a4a129c3490172 0x245c30343a3868e 0xfcc30f83a58ad6) (w 0x182a129c34904a6 0xe8e2b782050746 0xd24129862d0dce 0x2042129c11d0f6a)) (q (w 0x18c431183f308be 0x94c3da85dd0172 0x1cb2129c11d02ae 0x23ac0e685d9089e) (w 0x23ac481825302ae 0x55c38d88eb0dde 0x187c1d285d284a7 0x1b9c1d185d68693)))) (q (q (q (w 0x94c1a483f30c5a 0xfcc432425382ae 0x18c431185dd0c6a 0x1ed40ab82530693) (w 0x217c2964253823a 0xd0c17043a38a92 0x187c3208607074b 0xe8c05c84c507e6)) (q (w 0x23ac07d810f021a 0x55c12988c50e36 0x1b8c30543a383a2 0x231407d810d0c86) (w 0x7343218472881b 0xe8c373840d03ae 0x55c1a488eb04a6 0x219a129c11d0f6a))) (q (q (w 0x2e4317862107e6 0x18dc0ab85db091a 0x47608e87b504a6 0x19140abc0150b55) (w 0x94e08e87a303d2 0x94c1a4c0150d65 0x1764227842a8747 0x1c6c05c84bd0bba)) (q (w 0x17643be8570881b 0x7a4262845d0f1a 0x28ac34d442b8e36 0x16c206842b07ea) (w 0x252404c88d70306 0x5b411088dd038a 0xdbc0f483cf0d7a 0x4a426486c50c8a)))))))) (q (q (q (q (q (q (q (w 0x47412980fb0746 0xd1c0648088881b 0x5b430586b10442 0x132432281e9079e) (w 0x175c2b783490252 0x474129840d0c62 0x1e0c1a4408981f6 0x13d2129c0890193)) (q (w 0xd2609481c5087a 0x19d421e8a950395 0x4a41a482210c8a 0x47404482530992) (w 0x155c07e85708113 0x32606483a281fb 0x224064875d0e95 0x16c50a4089823a))) (q (q (w 0x3ec08688dd152a 0x5b43ae822102f2 0x2240f483cf0d7a 0x47409486450992) (w 0x19d454a408982ae 0xd240e587890442 0x94e1bb843d0f06 0x4a426486450112)) (q (w 0x162a044c11d02ae 0x10c3ae80fb06be 0x1af40b685db0c1e 0x13240f489b50f46) (w 0x324044812909ea 0x132427a8253023a 0x22608e80c90252 0x2240ae801500e1)))) (q (q (q (w 0x4763d188c28193 0x3220abc3fb0bf1 0x188a08ec089023a 0x3e429442538eae) (w 0x10c0e382010132 0x5bc4f481d1130a 0x1b540ae8a810792 0x22406484c902f6)) (q (w 0x5ec4d080fb023a 0x56438780890192 0x5643cc80890192 0x257208ec0890192) (w 0x4a4362834983a2 0x224064817b023a 0x8dc02f82ae8113 0x32600382350016))) (q (q (w 0x174a08ec76d0a69 0x15ea1d1c5d707e6 0x5e438e41ad835a 0x27244a68580881b) (w 0x7140b281f88857 0x66c339443d831a 0x173432885f48337 0x11ce02a87d288db)) (q (w 0x129e34284990cfd 0x1ab2011c02300c9 0x14c2ce4065807a 0x13f41fc851489eb) (w 0x174c1ff85cc8a53 0x21604288008bcb 0xa9a0abc1570c35 0xffc2fd46138e22))))) (q (q (q (q (w 0x14ca0abc15707f2 0xfe42c246219426 0xb2c23946818b06 0x1a4e3a9834e88e7) (w 0x1b92356c67d0f6d 0xb941f243cb8796 0x192a1f2c00508a6 0xdc1564005800a)) (q (w 0x8d411b82a688a7 0x8e411a830c8c97 0x976133825c8dcb 0x1024469837f11cd) (w 0xdc41c446e784aa 0x1bbe23085c08713 0x184237cc6691085 0xd76315860306ba))) (q (q (w 0x1c0650683f50c49 0x6e00d80170625 0x1842010c6690041 0x163431586031302) (w 0x132c266862e8e3b 0x19a426380890e47 0x1d1e3b6853e8e5b 0x194407c80490a65)) (q (w 0x288c2bf46518cd2 0x194423647578b02 0x12429f446d8cd2 0x1d7623088268ca3) (w 0x1dfe300845f0bf1 0x289a3c6c45f0c0d 0xb4421a479985b2 0x131c441826885a3)))) (q (q (q (w 0x1eae3348275090a 0x12023e7c66914e9 0xbb4219834f1056 0x1dd4263884912fe) (w 0x9bc3e747d38936 0x3ec08687d30f9f 0xb461688351067a 0x15fc2fd89cf0a61)) (q (w 0x89c0ef87ce8a63 0x24a23e7c20d100e 0xcf416887cf100e 0x43c3a542d186a2) (w 0xd4416887cf82fe 0x1f4e15b87aa85a3 0xadc3efc9810b0d 0x1f4c31847ab8f56))) (q (q (w 0x1f9631586030c22 0x200633484cf06d5 0x1804408c20d0145 0x26b42dd481b88c2) (w 0x2004493810f1036 0x17ec2678a0d098a 0x206e33480b9090a 0x2002415c33d0f55)) (q (w 0x20ac3058801856e 0x2004312482b867a 0x126c19e881b1056 0x201c2a6480186a2) (w 0x20ae2bf881b8206 0x160408188070a9d 0x201c2a947ab8f56 0x20ac3d585850206)))))) (q (q (q (q (q (w 0xd4424d833d1002 0x126c19e82d10fca 0xb443e985d68f57 0x1eac2e785cd0baa) (w 0xb4624e849b067a 0xda23d5c6690f61 0x13541b447b18cd2 0x1bbc31447d38cd2)) (q (w 0x1f9633480890ddf 0x38c0d9819101bd 0x212423d8477044e 0x241410688070662) (w 0xe040ba817b0d6e 0x2e424d87cf0eea 0xd3c147824506a2 0x1f4a06fc2d105e6))) (q (q (w 0x15fc40d8317067a 0x1f7c30540e386a2 0x5e4087806888f7 0x1dd63348a1e80d3) (w 0x1f4e33487ff08f5 0x21642a9832b0fc9 0x1f4c2c286250206 0x1214263833d0eea)) (q (w 0x135407180b9062e 0x37e168849b01be 0xe040bf879b0a59 0xfec2e782750c76) (w 0x17342bd849b0baa 0x19a406f849d05a2 0x1acc034852c81c7 0x14740218a770092)))) (q (q (q (w 0x175c1a8834f052e 0x18ec13a857b01c6 0x37c2e785cd0baa 0x127424d82d105e6) (w 0x73c38440698cd2 0x38e1218a3a81bf 0x2e43eb406980d2 0x1c2623382d18cd2)) (q (w 0x13623bac76d0a6d 0x1a426447d3813e 0x914123834e8faf 0x1f963348922848f) (w 0x200630483fb0be9 0x14441bb82950d25 0x19a405c88608a23 0x1ede33487b68d27))) (q (q (w 0x19a40f2867d043d 0x1ab60f286ac843f 0xa3c414481b8cd2 0x1d5e05c87569053) (w 0x54359817b0eed 0x7943ab86990eef 0x1d5e3ab8a570cd2 0x10d6424883d0869)) (q (w 0x1f323abc9e70ead 0x16ea3e6c6690172 0x79430087cd0eee 0x287429547cd8cd2) (w 0x1f3c29e482b841a 0x11843bb882a8f9f 0x1f343b687b70f9e 0xd440f2867d0172))))) (q (q (q (q (w 0x1c3a3e6c669019e 0x1184415882d802a 0x3ec08282d10f9e 0xb4633483510f9a) (w 0xb441ba87990f29 0x79433e8069067a 0x5ec29886b685a3 0x20a405c817502fe)) (q (w 0x1adc028866a8a63 0x5d40bf817b0a6e 0x14c43b688290172 0x24a2298c0cf0172) (w 0xd3c414817f0f7a 0xd3c29883750ea6 0xb4421a83750ea6 0xb4626780690eae))) (q (q (w 0x1a4a298c28f1191 0xb4428881e50cfa 0x1a92335c9e700d2 0x1acc38780e503a2) (w 0x1a4e3348351002a 0x19f434986670f6d 0x1a4168851103ca 0x22bc38485ba8d27)) (q (w 0x1a9435946b78bf2 0x119c295801503b2 0x19a4072810f0a6a 0x1c26334882c81cb) (w 0x14d43abc17f0e95 0x1c26384882b08ce 0x79405c876d01ca 0x41438440e5819e)))) (q (q (q (w 0x1adc3db80e501f6 0x79433e866b0d26 0x1a4168851106a2 0x20a411084e881cb) (w 0x39626780e485a3 0xbb417b89e9088d 0x13a60bd8829069e 0x19a4278866b8d66)) (q (w 0x1444501866a8d27 0x19ae33480690d26 0x206a349c6690eed 0x1a4e0f28693109a) (w 0xdd43a98531069d 0x1a4e12380690d26 0x43c210832f0025 0xa5c14a828f02fe))) (q (q (w 0xcbe23385bc8027 0x10d430388af098a 0x79433e80b90d26 0x1e2c30744218cd2) (w 0x1444303867d0172 0x39403484cf0842 0x1a4e33481e50cd6 0x16f423386690ebd)) (q (w 0x14443038693115e 0x19ac07284cf0842 0x79433e80b900d2 0x108619e871c81cb) (w 0x119c31b88af0b91 0xcf41ae469388be 0x144410f86228d6f 0x1a413786370d6e))))))) (q (q (q (q (q (q (w 0x394308858d019e 0x1d1a10fc1e50cd6 0x19ae06786030172 0xbb417b879f088d) (w 0x14fc082866a8d6f 0x87c35b834f0026 0xd4407286110b1a 0x19a439a40e580d2)) (q (w 0x283438085fa843f 0x1ab639186ac8d6f 0x1bba380c6690d6e 0x285238ec6991302) (w 0x1e2407d810f021a 0x1dfc34580150d66 0x254239ac6690e46 0x11ec1f084a508d6))) (q (q (w 0x79439a867d0e46 0x11ac28f858a88d7 0x11ae0f2873504ea 0x1e2407d810f0ee9) (w 0x117c06786b30c36 0x11ac3148585002a 0xd4438087350e3a 0x1c8c0f280b9067a)) (q (w 0x1e22235c66901ca 0x5430386b31382 0x183c42c884d08be 0xcf423585f50c16) (w 0x1c8c0f2867d0172 0x1ab2235c66901ca 0x1a423585110e52 0x47223dc66901ca)))) (q (q (q (w 0x2e44d680fb021e 0x43c3b6853c823b 0x47422f89ad01f6 0x199c3bf8a57019e) (w 0x1a41a8851108f6 0x144208ec46b0172 0x117c23d46ad80d2 0x47430786ad0c0e)) (q (w 0x119c2e0411d88d6 0x76c109445f8c36 0x11ee081866488d7 0x170a08ec9e70239) (w 0x153a30ec61d08ce 0x43c3a346ad88f6 0x1a4c262470181f6 0xd7428886230cd2))) (q (q (w 0xfd42c684d5019e 0x47430186110c62 0x2e4034833d01ca 0x1312072c1e50cfa) (w 0x204c2bf411d8d16 0xc5c19e835d8a9a 0x1872349c669099e 0x1c7633484cf0ffe)) (q (w 0x2732391c8130b01 0x19a41ae473588ce 0x1554081858686bb 0x1d1e334836910b2) (w 0x91c1a888070661 0x110a3bac0e505e6 0x212420c837508ee 0x1ffc3ef86248887))))) (q (q (q (q (w 0x1c8c2a746258cd2 0x1a4c3128669067a 0xbcc1a782950886 0xcf418b82f90c76) (w 0x3943eb87750656 0x25b2221c4cf00d2 0x5d40bd86b31406 0x79405c80130702)) (q (w 0x10e40e343818cd2 0xcbc303443983b2 0xd7438e8746865f 0x4e41c08439099e) (w 0x110c28883d507b6 0x1cc414a87750656 0xd44123834f0c76 0x1a419e87d70602))) (q (q (w 0xc5c0f2867d0172 0x17221c0c0e505e6 0x10e42e4444388ce 0x1c0436984670e12) (w 0x188c1ff80b91036 0x10e6308858d019e 0x10e426a80130cd5 0xc041ea858d0206)) (q (w 0x156c21085110992 0x1cc414a87750656 0x18441a88247069e 0x39417983810c06) (w 0x24b41b440e580d2 0x19a43fc43698cd2 0x108633489ea8703 0x10e62bf82b70b0d)))) (q (q (q (w 0xb6424cc499144d 0x19ae334876a8c4b 0x24a2349c84d10b1 0x1ab2380c0fb0a36) (w 0x43c28d46ad80c2 0x39607180e48e3b 0x7b60f681991029 0x162c2e380c7066d)) (q (w 0x1c8e33485590ae6 0x29442fe84cd0949 0xbcc42483308ed7 0x6545084775848e) (w 0x16a433647778992 0x1dfe18b86e28cdb 0x28523c4c6690f35 0x34400747998cd2))) (q (q (w 0x3da3cfc0d30f37 0xe43cd40f78cd2 0x1dd23c0c7811012 0xbcc195834f051e) (w 0x1a42744435886a 0x25f423086ea89d3 0x13a435980150b6e 0x132c2e685d507f6)) (q (w 0x176c33480e50bba 0x1c5c264477581ca 0x1a43ba87bd8412 0x12a3bac35109d2) (w 0xfec13a834f0026 0x19a42e685d50d66 0x12e26786028027 0xdd43a988c70025)))))) (q (q (q (q (q (w 0x1a42748775086a 0x8a2009c35101ca 0x8243de817b0eee 0x39400985cf00d2) (w 0x1adc08e401386a2 0x10d61db8924823b 0x1d4e33289111399 0x1dd612d812b0739)) (q (w 0x19b62d4879b0cd9 0x1dde06980d10d95 0x1d723cdc66906d5 0x176c35985b712fa) (w 0x19a436c85cd0baa 0x89c3cf86f68ebb 0xa40a046f78412 0x143417184eb0d0a))) (q (q (w 0x8cc0aa87950eea 0x1c0c1de83c106de 0x17742eb827507c2 0x108c19e85cd0baa) (w 0xa60ac83870d6e 0x96c09583b70735 0xa601482090cda 0x1b6435980150eb9)) (q (w 0x1b6408e41418cd2 0x3ec3a9411d8cd2 0x1adc19e811d0dee 0x8243c087b90db2) (w 0x4c12380290282 0xd4403480e513de 0xbcc0548330823b 0x1ff20aac7e1062a)))) (q (q (q (w 0x55416c833d13de 0x8ce334824704b6 0x8cc0fd84410f25 0x1a407281410412) (w 0xa4123825b02aa 0x27bc0098351048e 0x1c5c08e806901ca 0x91c01481410412)) (q (w 0x27bc1a880e500d2 0x10d43ba40298026 0x476104866d0256 0x169c00a89370d25) (w 0x173c3058247023a 0x1a436c80290bea 0x4c4f7835101ca 0x1e2429640298cd2))) (q (q (w 0x1c0c100857b0e3a 0x29dc28e411d84ea 0x9d408e85ab0b9a 0x17342ea85dd0bae) (w 0x384051411d8d6e 0xcf408e8209148a 0x153c23d858081c3 0x17d42e7860b116e)) (q (w 0x1a419e802901c2 0xa6009835101ca 0x17342ea821f0bb9 0x24e426240e1867a) (w 0x19b41e5811d8cce 0x82436c83750d6e 0x7b408e41418cd2 0xd4407280e10282))))) (q (q (q (q (w 0x4c36c86b713de 0xdd4034879505b2 0x2542070c6690052 0x182c30786070742) (w 0x3842fa86110c12 0x209a070c0290026 0x13342db8467123a 0x17742eb85d31006)) (q (w 0x4761ba85cd0baa 0x4720a0c143001d 0xdd400980e5118e 0x4e07080690052) (w 0x39400988c70b9d 0x4e014837501c2 0x17742bd80dd0ecd 0x3a014c5d707ea))) (q (q (w 0x13740e6819b12be 0x40c1ef840d0ee2 0x29cc2a4892f0816 0xe84014857b100e) (w 0x14442e988b1056e 0x1a427485d707ea 0x19f42e6801306a2 0xa633480e50bb6)) (q (w 0x22c400a897d0989 0xa435984030a22 0x177433e85db0996 0x4c07280690b9a) (w 0xa2435140298cd2 0xbdc3e540e1852a 0x38408ec34f05da 0x556014801300d2)))) (q (q (q (w 0xa408ec5310239 0x1a40098511048e 0x199c13784c48337 0x11ec2ad41ed8e52) (w 0x29042458a4f0b1a 0x19a43dc81ec843f 0x11ec422855a83db 0x122c52786030b1a)) (q (w 0x14440cd833d03da 0x1a41a880290026 0x744517419b82aa 0x20c17182090112) (w 0x9bc0cd8199102a 0x1a401481550a22 0xa6334801306a2 0xd743ff861d0e8d))) (q (q (w 0x842041c6690f72 0x8420aac34f05da 0xbdc3a0419985f2 0x66e123834f1136) (w 0x174c2db84670ebd 0x3942ee867d0bca 0x24e403480130a22 0xb4405141ed8cd2)) (q (w 0x28e104819902aa 0x87c04183171015 0x28c26a819b01c2 0xcf43eb81ed116e) (w 0x1444123802906a2 0x1eba041c0690026 0xa43eb88af05f2 0x175a014c08300d2))))))))) (q (q (q (q (q (q (q (q (w 0x91c08e40838cca 0x1c0433240e18a22 0x182c3568209100e 0xcf42c087b501c2) (w 0x17d4009835100d2 0x1a601480e50b9e 0x11ec30580a30f69 0x1a445b85810a9e)) (q (w 0x17d40098351067a 0x4e07280290b9e 0x270a014c669066d 0x1e24082876d066a) (w 0x19a433b40698cd2 0x38633489c28147 0x1802009c0e30025 0x119431940e38a0a))) (q (q (w 0x11742e340e588c2 0x18a208ec0e50b8a 0x18aa0aac60107f6 0xdaa0ccc60307f6) (w 0x19a419d8669053e 0x7b6056800e8337 0x3e20e5c1cb11c6 0x19a41b640f98cd2)) (q (w 0x8ce334865e843f 0xa8a12dc6690675 0x19a415242958cd2 0xa8e3348352853f) (w 0x2172152c6690ef9 0x19a403842d18cd2 0xbce334885480e3 0x10fa17bc6691305)))) (q (q (q (w 0x19a41b243358cd2 0xcee334878a866f 0x194a00ac6690029 0x19a407a43518cd2) (w 0xd4e33487c481eb 0x28a21aec6690e1d 0x19a404443658cd2 0x3c00b81728113)) (q (w 0x1ea20cbc1970386 0x133c31a436b802e 0xe860ef886a86db 0x1b421dec0c501ed) (w 0x22d422443cb8476 0x9d41a387aa8817 0x10d604c80f8881b 0x208219ac3350719))) (q (q (w 0xe360ec884b1436 0x660b6801902dd 0x10fe1ad84d91395 0x18d2220c04701f1) (w 0x31c30644c5899a 0x27c25e835b0997 0x15c40da855714d6 0x133607d810f0222)) (q (w 0xb1402a889b0dcd 0xb16395868706c6 0xe7c1d587190c59 0x12bc2d8812f0736) (w 0x1a1c15882550976 0x6d44d882c50a76 0x18b2097c5ed01ca 0xcac388888706b2))))) (q (q (q (q (w 0x4bc45c86e70646 0x18342f682c50a76 0x9541b180e50c6a 0x4be0da89b10d0e) (w 0x4bc002c0170009 0xd8c0da89b10e56 0xa1c47f84c8825f 0x5c00e82ad073a)) (q (w 0x26c412a836307ca 0x1282162c003036a 0x24d40b484c911da 0x9dc0f488e111ce) (w 0x1b9c191889b06f2 0x9541b185ed0a02 0x226c1d0824a89bb 0x101426e82790743))) (q (q (w 0x26c407285ed058a 0x1b9a097c12f036a 0x104200dc3630036 0x1bca162c4bb095e) (w 0x1376072832b03c6 0x15c402485b50c19 0x444086853b14d6 0x17fc0da84bd09ba)) (q (w 0xd0c30644dd825e 0xc6c18f84fe89d3 0x12408080f889d7 0x4bc2ff84bd09ff) (w 0x141626e8557013e 0xf8c16782cd0741 0xeac282853b02fe 0x6d44d880e50bda)))) (q (q (q (w 0xa60638028859f 0x6bc11143e38c1a 0x141607281df0902 0x77c241839f0589) (w 0xadc072850502ea 0x4bc2ff82cf0c5a 0x14ec0da8a6b099a 0xc5c081876081cb)) (q (w 0x4bc2ff84af01ca 0xb3c31684dd0aae 0x12f427f81b514d6 0x29ac04f812f0bfe) (w 0x39626e8557036a 0x2342097c4e90f35 0x10c07c42c5880a 0x7544bc8480859f))) (q (q (w 0xb9617782e4880b 0xe82135c26b11a1 0xbbe20f83b10bda 0x120433881a508d5) (w 0x24621d0c1d5080a 0xe8419580270ce2 0xbbc14c806703aa 0xec420e80e50b8a)) (q (w 0x63c3394027883e 0xd0c31a4067801e 0x11ac46e89d0831f 0x12bc00a80710156) (w 0x3942e281d9097a 0x23744e881c685df 0x12bc00a80710743 0x3942e281d9097a)))))) (q (q (q (q (q (w 0xbbc2ab8103086a 0xa8a177c407097a 0x1ac43f783b181f6 0x1c42f6895d1226) (w 0x76425e84af002a 0x244a235c0e50b8a 0x1c40d7887d0466 0x3942e284af002a)) (q (w 0xc5c1958557097a 0x11ac19383b308fe 0x17140ec8407062e 0xd8c156423381ca) (w 0x5a417780490bfe 0x21f413582671226 0x10140d781290766 0x12bc00a80710b12))) (q (q (w 0x20840ec8407097a 0x8cc07285c5101e 0x244c05e85d88467 0x1c4475895d111a) (w 0x17fc2f684bd002a 0x2242c4860d06c6 0x8cc07285c5095e 0x2f607285c503a2)) (q (w 0x5ec2f6834911d5 0x5403880bd0c5a 0x12f407285c5095e 0x44c16680268467) (w 0x27a441082131136 0x8ac0b581af041a 0x5ec43e83ad0bda 0x5403880bd0c5a)))) (q (q (q (w 0x8cc0ec84bd095e 0x3a013c0e50b8a 0x84c339811309ea 0x5ec115820d13d2) (w 0x21f41d68027024e 0x18b40bd823303b2 0x17b400a8071017a 0x3942e284bd095e)) (q (w 0x2f61818482804f 0x2072c8f50765 0x4a444a42338136 0x9ae25787b084cf) (w 0x2732177c3631355 0x9c4e6432787ee 0xece20189cc8693 0x201c2b8446b8bfe))) (q (q (w 0x1622266c58901fe 0x133626685570206 0x183226ec9f11399 0xdcc2c444e9819e) (w 0x13d602d800e86e7 0x5ac27fc8c1055d 0x14360d789648a0b 0xe72288c49f1069)) (q (w 0x5cc038451d8252 0x16d61d58a368b4f 0x145a329c1850129 0x3da32fc00b001a) (w 0x10fc2e74669808e 0x124c4e640218042 0x684223443f8172 0x892336c4c7035e))))) (q (q (q (q (w 0x10f610384c7087a 0x1072338c2090e39 0xfec3c446778596 0x69c3d3469384ea) (w 0x1ab60ef8a608d47 0x130a359c12b1409 0x223c15646d1839e 0x12ac1dd825a8def)) (q (w 0xeee200865c84b7 0xd4a32ec1dd0d49 0x21bc3c34353899e 0x6340e881c68e07) (w 0x1c5e3df88728e1f 0x70c0b98033032d 0x17ac10381f903fa 0x1b6404441978e1e))) (q (q (w 0x247a0cbc197098e 0x1c5c284471983a2 0x50c1038719024e 0x14220cbc19703a2) (w 0x2b638780ad015e 0x22e431e830311a1 0x14e407980490bfa 0x5e4061803b01f6)) (q (w 0x26140fb87ef02d2 0x4a44cf8969040e 0x50c2c387190386 0x2640e88197015a) (w 0x259439640ad8e1e 0xd1c2b640f383a2 0x31c2b641978c56 0x1c3e23287b68c7b)))) (q (q (q (w 0x273221ec1d10879 0x9a38bc66309aa 0x26432b471988c6 0x1d1e4f689cc8e5b) (w 0x1eda3a9c2170069 0x17cc0f6475d8ea2 0x1d74205871883db 0x188c0f6814706ea)) (q (w 0xdf4336475d838e 0x198423782b5028e 0x102c4788634856b 0x12bc258862b06ea) (w 0xad40f6875d028e 0x12041cf82070bba 0x6840d786a3038e 0x5c4311811f034e))) (q (q (w 0xad626785f283db 0x18fc4e6475d802a 0x160c08185508c7f 0x1d86143898c8ebf) (w 0x12023b3c93b0f61 0x161a172c2dd05ca 0x1c23b8c9771046 0x16aa3bec5ab02ba)) (q (w 0x16d43d64781802a 0x10a40a482a1001e 0x131c09886db040e 0x71c40f8131887a) (w 0x5260ec818d051a 0x1b2428584d30029 0x71c0a4869d0542 0x10f4103818d103e))))))) (q (q (q (q (q (q (w 0xb3c3a1414983a2 0x1db41b186008853 0x43c29e858b019e 0x183c05c89ad01f6) (w 0x45a285c1490bb6 0x12a403982e7084e 0x8141a1848d0cb2 0x142c2b981b50e5e)) (q (w 0x176c13786370c1e 0x5e408440738292 0x282c07d81d70456 0x45e41280fb135a) (w 0x74e22e81d3004d 0x27a446e872901c1 0x74410983630156 0x19f403981d303af))) (q (q (w 0x1902109c0b90292 0x148c0bc895d0676 0x33c516819b0eda 0xc842a5854306c6) (w 0x19f4039826f0f62 0x84c05c81d10292 0x84e0a48825022e 0x14fc06786d31491)) (q (w 0x24ec4d6810f0b1a 0x84e05c82130686 0xd0c13781170f61 0xb9e0a482130bba) (w 0x74c0eb815d0105 0xd0c1738a7314fa 0x45c33e82130bba 0x20e0a4882500e6)))) (q (q (q (w 0x1ec208bc3510c15 0x19f44e641d38206 0x6440f4864483af 0x4a41ee84050e86) (w 0x23ac4e6421383a2 0x2e42e742e78cc6 0x1c6c1f782e70677 0xdec04186d902ca)) (q (w 0x6840c889b3130a 0x71c46e89e9034a 0x5640a484c70392 0x1e3408b42e783a2) (w 0x1b6419d867d0c0e 0x5640a480730106 0x52433e411782f6 0x177415d85ce8677))) (q (q (w 0x2e438b42bb8bae 0x173434985d486a3 0xd442e7852d0af6 0xdec38c816507de) (w 0xc1c18087af080a 0x524263833b06c6 0xb9c08b817902f6 0x160c26c86068677)) (q (w 0x2640a4833b0ba6 0x183219dc0fb05ce 0x20c13786110de2 0x19f4336882100e6) (w 0x6bc18383011276 0xcec1128201041a 0xb9c0e881590292 0x20e05582e680e7))))) (q (q (q (q (w 0xcc123802b01dd 0x101400783b70426 0xc2c18080af0d76 0x5e40d180830226) (w 0xf7435889bb02f6 0x1cc09486c512ba 0x45a039c1d105ce 0x89c0d786b112ca)) (q (w 0x744039835d0456 0x40c50c407382b2 0x12c2c6855b00a2 0x5244128015099e) (w 0x20e1b1807300c2 0x45e07d87571251 0x16ea0d1c4cf0b19 0x75452f41d1950a))) (q (q (w 0x115c20588ae8427 0x17aa123c1d50322 0x24ec3cd42e78b6a 0xcee10389c48617) (w 0x1ddc2b383470ed5 0x3cc0fb844d0bea 0x10f43d1859f040e 0x12e42d286030252)) (q (w 0x3ce01a815d0432 0xb141a8c3030dbd 0x224094816902f2 0x127411285ab02d3) (w 0x12cc36d8207098e 0x1322162c1c102ba 0x864162435d80e6 0x740e180f3006a)))) (q (q (q (w 0x28bc031806481e7 0x168c1508181001e 0x89c11281650b4a 0x70c0e080f3040e) (w 0xd40ae8219003a 0xec2031c18d1372 0x101429687ef062e 0x172c4b98179075a)) (q (w 0x2e42e6815d0bae 0x2240ec80630d6a 0x115c0b440f38966 0x7644cf81af10fa) (w 0x1ad4259808902ba 0x18c05c85cd01e6 0x24e403186b500e6 0x3ce0ec83a080c7))) (q (q (w 0xd7426381818112 0x12cc49c806302ba 0x18e01a82190efa 0x11bc38c81c1939a) (w 0x267c31c85f908ae 0x17f404481d90252 0x17d4218857e8543 0x18c1d687ef01f6)) (q (w 0x173415080890132 0x6bc4cf42a18302 0x2240ec8225075a 0xd4400b84f4858b) (w 0x10140d2891b0d8a 0x7640b4828d00fa 0x267a03ec1790112 0x1f40c8828d08ae)))))) (q (q (q (q (q (w 0x7640c082a1058a 0x8dc157407d8112 0xa1c1564181846a 0x1d7446b42a1855e) (w 0x14fc220858c858b 0xd7600a807086a3 0x1f626a806300fa 0xe864f389630d59)) (q (w 0x5fc07d84cf06a1 0x18c1d6887d0fde 0x1f40ec81c90132 0xe521a8c01504de) (w 0x69425f8997082e 0x1aba0e1c1d90386 0x265c22d87110606 0x1f6c00e82e71096))) (q (q (w 0x101c0bf81c3038e 0x265c3ed41c383b2 0x70c43e81a1035e 0x9bc04441c383b2) (w 0x1c41a881c305cf 0x8aa0e1c07d00c6 0xd460ec87ef0836 0x1c40e1804b0029)) (q (w 0x27a43a741c380c6 0x18c2fa857f019e 0x2241a880fb03b2 0x1f40e185cd0096) (w 0xd460ec82e68113 0x254c08980590559 0x71c41080bb0606 0x1a944f481af041a)))) (q (q (q (w 0xb9c0bd83510456 0x20c03e81c30112 0x1354031835c80fb 0x180c3e185f48113) (w 0xe8424281690bf6 0x113410389850b3e 0x6340e2899f0252 0x22405687a310ea)) (q (w 0x52417384d503b2 0x5243c1408980fa 0x7a454b416980fa 0x81c3d186a50fb6) (w 0x20740e381690262 0x1f40ec8081031a 0x1f40a482e70112 0x1c44229861280fb))) (q (q (w 0xdfc11c87588113 0x127c43f4131801e 0x5a624f894a8293 0xef20e1c2150775) (w 0x1b9446941c58172 0xd7624e8a4486a3 0x25fa1cac6e50fd5 0x86407a43a18dca)) (q (w 0xec61b186e681eb 0xd6a1ddc4010e25 0x9142984217842e 0x86610c8440877b) (w 0x1c220cdc4b10335 0x8541dd440b895e 0x86e0ec821a842b 0x17a21ddc3ab05e9))))) (q (q (q (q (w 0x13ba20dc5e3092a 0x10c27f443d8592 0xc1bc83508883 0x23a447388f904aa) (w 0xc3621b830c88a7 0x1aaa173c08305cd 0x1c224ac17512aa 0x19442c644a98a32)) (q (w 0xe741e788be8973 0x13543c0436b86d6 0x252400f836a879f 0x20436284c911ae) (w 0x76409483dd11ba 0x246c202401f85ce 0x1cc00f81d9034a 0xdae173828d079e))) (q (q (w 0x8fc151831711a1 0x19cc00785090a2e 0x1fbc11280fb02f2 0x7644b289d1035e) (w 0x49c1738073003e 0xb9a00fc3cf06d6 0x16ac21a80f381e6 0x12405c84d5002a)) (q (w 0x26407942a380fa 0x16ac151853309b2 0x1e6a079c4d5002a 0x249c07984d512ee) (w 0x3ce15d807d053a 0x2b448a893b0cc9 0x1f400f83cf0286 0x143443e40f381e6)))) (q (q (q (w 0x3cc17381d902f2 0x1fba079c4d50f02 0x76407980fb0a1a 0x2e421440f385ce) (w 0xcf433285d70b0e 0x1d0c44d802b0536 0xe740f483c5079a 0xb4c20280fb0606)) (q (w 0x1ac40bc81910fde 0xf3c039873f0992 0xa3404081c90132 0xb9c0ec807d053a) (w 0x7e079801f0016 0x3cc00f81290f01 0x5d4490401f89aa 0x20cc00f407393aa))) (q (q (w 0x1632040c2e703b2 0x1df400a84cf00e6 0x1e8c08f80810fea 0x76403e891f103a) (w 0x1ce00f808305ce 0x7c0ec83bb0435 0x17cc040c2e710fa 0x133c00a40b982b2)) (q (w 0x58205cc0b901e7 0x5407984b314f2 0x100c08f80b902ea 0x23ec0af401580fa) (w 0x226c2c682c504f6 0x14fc1bd8415015e 0x5d40bf899708fe 0x1ed404081a5071a)))))))) (q (q (q (q (q (q (w 0x1f420181590106 0x5414681d90392 0x1cc07985dd0be6 0x1252040c2e7003e) (w 0x101c1d6822514f2 0x18ac2ee81d900fa 0x204173801f01e6 0x1e8200ac01500e6)) (q (w 0x5ec11580fb01f2 0x7c0398015104a 0x7640e380990086 0x2ec089805305ce) (w 0x27a40d781c71042 0x20940bd822b0d4a 0xb9c0ec8073002a 0x1a94106801f02ba))) (q (q (w 0x7c0398015104a 0x1d9a029c2e703b2 0x8340d78821062e 0x5bc09381ed099e) (w 0x1cfc352805302e2 0x20940bd822b01f6 0x76400f8073002a 0x16d41dd401585ce)) (q (w 0x14e427858a803f 0x20040cd83fb0c79 0x5449c4073896e 0x12dc063819a80fb) (w 0x1a9c3d983ee8103 0x20e326800f028e 0xb8c18282df0eea 0x131c1e5835706ee)))) (q (q (q (w 0x100c4f48070815f 0x179205cc7290982 0x2ee06180cf0a22 0x1d7c079c17b0fb9) (w 0x2e405d819b01f6 0x1ca430386230686 0xd8c4ff84b7015e 0x1304201807107fe)) (q (w 0x14d40d788908173 0x13040cd86d301f6 0xffc39489ff096e 0x49c0d280ba824f) (w 0x27fc30386230686 0x100c03883ff06c6 0x20a05dc0b90982 0x1fc444b82e3060a))) (q (q (w 0xddc3ba84c708b2 0x1c405c80bb0107 0xd7205cc4c10806 0x30c06785d50416) (w 0x200425b819b00e6 0x3cc08b407387f6 0x296403980bb81f6 0xfec03880b90d6e)) (q (w 0xd8c4ff84c10806 0x19b431285cc80e7 0x28b437140b9840e 0xeac05c865d01e7) (w 0x55c35b817b1242 0xd0c26084f100e2 0x2ec2fa89ff0332 0x1adc26084f100e2))))) (q (q (q (q (w 0x36205cc36300e6 0x17d430184c7040a 0x201c4f38a2c81b3 0x2ec30186e3062e) (w 0x27fc2e680d90ace 0x2ee1b180730bea 0x131c0ca820703f1 0x2ee05c80bb028a)) (q (w 0x2ec3948083015d 0x16ea041c0b906c6 0x130c18381cf1202 0x6943008a2d0f2a) (w 0x12ec263844d08ae 0x280c1bb80610a9a 0x2e4260808300e2 0xf5a05dc36300e6))) (q (q (w 0xb7c0ca864d0f66 0x2ec1ab8445060a 0x288403985df098e 0x20c0388a0306ee) (w 0x1ce05c83630982 0x150c2c080530b19 0x153c04f85bc80a7 0x2e61a189808107)) (q (w 0x36c06b802d01e1 0x2fc08880248177 0x40c1b440258182 0x173205fc5810a9e) (w 0x3062bf85f5019e 0xc2a06bc93b0701 0x27c10b40d9924e 0x160c39a857881b7)))) (q (q (q (w 0x220430841279272 0x57e221862282bb 0x18ba06ac4c701a9 0xd6a0b0c601121a) (w 0x5448e41c7813e 0x16dc23385d28393 0x7b60e4833483b3 0x49a0fcc1770ab9)) (q (w 0x49e2c0858d0916 0x3ce2fa80f30c05 0x180a10dc2b7053d 0x45c3e9427b8686) (w 0x13542e4855b0bba 0x8440d18611099e 0x18dc4f382f90656 0x15d2146c4cf09a6))) (q (q (w 0x1b4c27d853f021e 0x156c1138a91013e 0xbe4195866d0422 0x163430885c90c06) (w 0xa6e1b189e703be 0x81c0fd80c3042d 0x27c21085dd032a 0x85e308858d0206)) (q (w 0x444151c1790e95 0x156c03080690a7e 0x17243018a65042e 0x18dc263858d0c22) (w 0x1cc1b1807d0536 0x5fc06b4069851a 0x89411380fb021e 0x115c3cc81ab035e)))))) (q (q (q (q (q (w 0x6ac0d7822701f6 0x44435280d881af 0xd8c06b8061100e 0x6bc11380fb051a) (w 0x40c3cc40d78356 0x11ec31740d98ab2 0x15ca10bc58b02fe 0xa6e114810f0052)) (q (w 0xa6c103820d0041 0x40c04f80d9042e 0x171c30089f50ab2 0x36606e858b0c1e) (w 0x2fe106893b017d 0x24ec38e85b30ef9 0xc8437180bf03a6 0x153a05fc103013e))) (q (q (w 0x37423080bf0672 0x40c42740bf81b2 0x36405f85bd0a8e 0x2fc4948798817f) (w 0x153408180f2817f 0x21642c340bf817e 0x14c34c848b022e 0x37405f857f0b02)) (q (w 0x89c07d89f8817f 0x77c4f382f90cda 0x1cc1468069017e 0x3ec3bf40d986c6) (w 0x279c17c866d044e 0xa3403480bf03be 0x1822079c36300e6 0x265c1ab860b12a2)))) (q (q (q (w 0xe7c07985f5065e 0x77c4f382f90d5a 0xa3403480d7017e 0x11b2079c36300e6) (w 0x20c2e7893b021e 0x36407986e30f62 0x19b4108822701f6 0x279c0ef831705f2)) (q (w 0xa340398363017e 0x173a05fc06901ba 0x3660c18195131e 0xb8c0eb820701a9) (w 0x16042b480d9088e 0x3664038073098e 0x654103819d01a9 0x1cc19c80d881ab))) (q (q (w 0x2bc41f86ee80e7 0x1a2c4268699146a 0xa341b180730cce 0x774347806901ba) (w 0x35c05f8061100e 0x1ce099817080d3 0x17d2057c0bb01d5 0x5403440bb84f6)) (q (w 0x2fe24e88bc80d3 0x24a406bc8070211 0x376021821481b3 0x3ce2e584930bd9) (w 0x15d20cac32d1145 0x107a0cec563091a 0x24c411441d389ca 0xfc42ea41d78b16))))) (q (q (q (q (w 0xfec2b642158bae 0x31c4e48562842f 0x159a13dc94d0b9e 0x7240104217842e) (w 0x72651f85bc8043 0x1a1c15680370761 0xd1431040378caa 0xa363d8821f1336)) (q (w 0x132214dc1df1285 0xa443b442bb80d2 0xc9418742c592d6 0x1202169c06905be) (w 0x133c25242e794b6 0xc1603487b485f3 0x22e2183c06913e1 0xec412a830b84fa))) (q (q (w 0xd9c132824a865b 0xce600b8704866b 0xcf64f8806908dd 0xd5e2a7848b0ab5) (w 0xd7613e806507b5 0x26921b3c4cf0c55 0xda600c81510006 0xc5c135436b82f6)) (q (w 0x14440d0814884d7 0xe063f285248343 0x15b42b5832d0acd 0x15941f883f307ea) (w 0xe36216830e865b 0xbbc1b180a90659 0xfcc2af85670ad6 0x24ac4e683f707ea)))) (q (q (q (w 0x15cc22e84d1062e 0xb844e6432d890e 0x1174268893b065a 0x161a196c573090e) (w 0x1b8a1d6c58d114e 0xc340c443b18cde 0x1a441c824b04c6 0x20f4402824b05b6)) (q (w 0xeac2da82c51136 0x9c1d586ac8313 0x5fc209426388ca 0x1a43da870a85b7) (w 0x119401384bb05b6 0x1184131858b03ca 0xb6e25e807102ea 0x1f2447384170ded))) (q (q (w 0x5ec16d430d84aa 0x9d433c8a6485b7 0x6d442684610c52 0x119401380690f6a) (w 0x162c0da884d019e 0x1d2a1ddc46104c6 0xeec30043c581f6 0x215a1ddc46104c6)) (w 0x239c4748745003a 0x797 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(2,133055806300295),(9,16309264590),(10,183),(12,1035927981665935530),(13,8523368653385798639754),(15,1121528813870055600),(16,837755294745616406),(17,62871558931738411075223692),(18,65289373785565913398018182),(19,16241320050),(20,409857804741091353),(26,516126),(27,69823657410005444494672066),(37,13825482830),(41,136349642653726),(43,8523395675534191108231),(48,14966702233),(49,639039),(50,999913480378474635),(51,873799495061684358),(52,1990879),(53,119309226336310),(54,12483256350),(56,11677450286),(57,8486322025807343632518),(59,8117414157133615882380),(62,63),(64,33551086105086521103343645),(65,819738701105192983),(66,116010826260627),(68,72845971941027068562129035),(74,549471593488007194),(80,117570471175457090184601610),(81,2287643980713756401678),(83,828762948495417479),(86,1080966727188471920),(87,66497856892333821558685842),(92,4612167953620597694495),(93,13825187918),(94,1121523863920246935),(95,16309149883),(96,113262180548635),(100,999912929817378960),(106,1099011914707984540),(107,10268835873),(108,1179681),(109,247715573772009497),(110,644071375254183978),(111,571996609764109536384212213782),(112,549505682912428094),(113,1117025762320228430),(114,1080992019110412438),(121,133053994713211),(122,6862837339606965542934),(123,279240771163602958),(124,279240771163570190),(126,8928926776787827171359),(132,10470162465),(139,16174481441),(140,4908719496545885456885798201131032),(142,136355683680375),(147,1035927978444177438),(150,5905842206),(151,8928800661154854207520),(152,8965959893568273334406),(158,1053944575707963435),(159,264949393987743655112111964166),(160,7158178969948368552070),(164,1058449279075868826),(170,1117021364273741935),(171,128658297176175),(173,129204831051806),(174,128651182596171),(175,126456052023415),(176,9150666037728257966112),(180,1058470170803527855),(187,562999985160208413),(192,122059683815566),(196,1121529914053157040),(197,1378164162030886930),(199,133048558133339),(202,1121523864255873177),(203,1053928081825964123),(204,128656685891695),(205,36876333089811752148008986),(206,102265051373596),(208,129205167055002),(209,1056798),(214,133053390217246),(223,8670969627573507727499),(224,576527830432464974),(225,463901001410535466),(226,265729972281516046),(227,2287643980713756409881),(228,837769589873172507),(229,7158160957199395111050),(232,62266394888008314709786656),(233,596749969572003694444901466168),(235,74959894790665622168240158),(236,1035930181091385402),(243,549472143847866410),(244,16242262243),(245,549472143847800858),(246,837755294745616398),(248,680093575471693855),(252,5755947150982540312606),(255,1117025214444388528),(257,126452226637917),(263,1012654900665982928595003260938),(264,136905506832571),(265,1121529914053157047),(266,1080992565912526906),(267,1053955572972249116),(268,211686776753012753),(269,508967236334567438),(271,70374650413088),(278,1468229558448218118),(281,1012654900665982928595003195398),(286,14794739153262386675778),(291,136905506963639),(295,13282196222757367775272),(297,126457662636143),(301,2596457951153568316700270065582106),(302,1049465170840576134),(303,7301964598591474088643648282755110),(305,1121528813869522999),(306,1094503917571219657),(307,127005875363990),(308,481935193277063238),(309,119304998322208),(311,2031745),(312,4612231017210325721117),(317,102265050619931),(319,8670987641421523443850),(320,128656552321162),(322,307042076882487431396084695084),(326,7600761199083632918560),(330,495439944778072078),(333,16711639200),(335,495439944778039310),(336,999912930488664206),(337,11745362065),(338,265729972281516054),(346,1597569),(349,2048243),(354,1121528813870227632),(355,69518990574998207399870495),(356,954878033860771985),(359,644048833722179606),(360,4722911481653858361406),(361,133604958216342),(362,6789226075725338370219),(363,131955691233424),(365,8892371072356691959863),(366,133055471313042),(368,37783396492999086425473112),(370,1121529362283692178),(371,9224493567318718955736),(375,127008090218646),(377,414381199000559645),(378,9187564043773922443440),(379,66526359715872),(380,563017031416119388),(386,1990891),(387,1826939),(389,8670969627573507973259),(390,72846304045479037058334897),(396,1625854444015255586),(398,66525755678752),(403,4722915986902954262575),(404,119310703411353),(406,74959156763271189135605788),(407,126456051982426),(410,8966176092743431454914),(411,74961001559291693955244064),(412,999913480378310791),(413,16711639216),(414,123),(420,8928800659505587011646),(421,1126003273486254227),(424,999917877820973194),(425,68725382578205),(426,4787230567801684267853193982386351),(427,10201554968),(428,563012081935450129),(429,279240771163602966),(430,75566571647585086510588043),(431,409860003831472142),(432,508950193568473105),(434,7600896253739697168406),(435,15704531050),(436,8634112156677162008751),(437,8892384612297129509039),(438,16241401970),(441,1089933785677635598),(442,15705358563),(444,1040450825162973326),(445,16242229475),(446,116009685147786),(447,124804368777350),(448,47153420203775101304569884),(452,4243246591743059877958),(453,4501275802401184669725),(454,549710664971540758177021583410),(458,8486502191785020342472),(464,8597218688323234185422),(465,1080990366889271354),(466,37783396492999086425464920),(467,4722929492202868924445),(468,122060086124691),(470,1080922741420982302),(472,56220659070865736253243450),(473,4722915986900672561199),(474,132503701938329),(476,9224457533572756660429),(477,8892371088299610562615),(478,1117025214175879373),(479,36876480744838482845556778),(481,12550611089),(482,1441825),(485,1040455772629549230),(491,9224435015574619635886),(494,1040432681274720431),(497,8928737572271593594905),(498,133054799724679),(499,9224430507023834407051),(514,136903694672038),(516,127008090218643),(517,8892366559413766381584),(518,4612167953620597694493),(525,15705071739),(528,576525630872182843),(530,14905523218638552064018),(533,10469466139),(535,7785075503138874343474),(536,3357586677029776121878),(540,131955220422686),(541,8892384612848361922736),(542,954876933476327559),(543,576525631207882811),(544,8634076139426088566799),(549,1085496168560582801),(552,66528238559257),(553,69823805010981830958432430),(554,127007485812883),(559,1053968768856678506),(565,599225243416750193356694863919),(567,1818747),(568,9150148073741452017694),(569,8892389111500119351435),(572,9150666051479267909830),(580,409860004838105105),(583,15704481907),(584,16242262139),(588,414381199000559647),(593,7919747102),(595,837749804301860987),(596,6420219099265995505678),(604,79173159346191),(607,136904768413846),(609,545000433883217976),(610,133049564938353),(613,1089933784067055643),(614,16241279009),(618,1966209),(619,14351864145614343323654),(620,409860003831472150),(621,14499591248083033849922),(622,1089941486487584830),(625,3318037),(627,3187015),(628,1089933785946120219),(629,15052993573043099418649),(630,3186995),(631,114363102011527),(632,128656685785135),(633,80273610948638),(635,563016481593065532),(636,14647165200672710262850),(637,409861653031788566),(638,1035908187906162790),(639,8634076139426088599690),(640,1089951383434608754),(642,579423041406390436032704471178),(643,8191331766408306016398),(644,1080944184179867760),(648,1058448728716075162),(649,9150675063626660593871),(650,1053922586415644778),(651,657604719695413264),(653,103365838373009),(654,1040455772025577647),(655,414381198463688735),(656,15772278971),(660,8634112134683976319087),(672,68727262109756),(699,1094478076094857386),(718,1085463728873414798),(720,137451504222362),(723,765703205648056366),(724,9224218816400803995787),(726,1094493470600011923),(727,74962367014719950362837190),(729,355810211233259542),(730,136905372786883),(754,1035941176476033082),(777,72845971941027068830597314),(782,1080990366620901488),(797,121510599205058),(799,72544035462848368971006014),(801,1117024659184681049),(803,8670969627573977489550),(804,8191286726563405881489),(805,122059751022787),(807,1035930175721955355),(809,4501523500381562552346),(810,118761216139399),(811,127007485771918),(813,1058448728514674830),(814,132503769047193),(815,107212048482320),(816,15704998011),(817,131957100691567),(818,62128581632032),(819,136354878374007),(820,2287607951916737445905),(821,265729972281491478),(824,102816082534545),(826,96768768655499),(827,1085497266461343889),(828,68725584248858),(829,136904768422041),(830,1523835),(831,80273610948698),(832,128658296397854),(833,80273610948732),(834,837749804301860922),(835,127007553347786),(836,1040432131049119914),(837,1117005969500332110),(838,819735405792378934),(839,136905573728409),(840,13624279181),(842,14315123807345938333762),(843,136347428249630),(845,131955220668446),(847,1058448728581857446),(848,14899765398),(849,16712007869),(850,132503769120943),(852,1121524408642306150),(854,16712098024),(857,1040445325121503367),(859,131957100494959),(860,131957099716638),(862,1040432130981970062),(863,126457662529566),(864,128656685785118),(865,102265051127866),(867,1121524414145224734),(869,927821796849270862),(870,1080943078694838302),(871,932347939015483531),(872,4464643554371321651225),(873,355818457503318033),(874,1117025214578606256),(875,131957099716711),(878,132505715417264),(879,72543740508641409404895374),(880,131957100232815),(881,68725584363552),(882,14899937475),(884,932341891634380939),(885,563014831990071358),(886,517946946456313882),(887,1117021362663121002),(889,136903694680224),(890,72846488427326089379152024),(892,4722915988552020377655),(893,35667554709024130031992854),(894,1053968764628787306),(895,136347294523422),(896,103365838307361),(897,67103352657658782212120602),(899,53199193063047703353057306),(902,129208119345182),(903,4722915985253485469751),(904,1085484072456282306),(906,1126029114626760843),(907,8855491124145414914110),(909,16241868923),(910,103365838348433),(911,4353683833214512390169),(912,4464643520833666670617),(913,9150404801464227528795),(914,1116994974384054330),(915,999917878425231510),(916,131956832059503),(917,127007486197902),(918,127007485706263),(920,121510599155912),(921,9150670557827942711496),(923,1121528813870244045),(924,16712007896),(925,1080993118353318063),(926,4243233079294842822703),(927,1040432681274704047),(928,9187577558973267247304),(931,599233708775206595056664199230),(932,62679277158430),(933,1441952),(934,1089999768120082543),(936,128658296504431),(937,516151),(938,122059885191318),(941,133056142303399),(943,126454038577185),(944,1126029113486319786),(945,127007620407462),(946,15906717917),(948,1121528813870252208),(951,16174669984),(952,131955220021278),(953,16712007833),(954,127008761045127),(955,7600900817820719300686),(956,1121528813870375063),(957,576529477887787040),(958,1425454),(959,119305400967200),(961,16309272763),(962,127007687565462),(963,549489738181656602),(967,1053968767111782428),(968,8670969628123868012742),(970,137455262777554),(971,128658296397914),(973,70374918848544),(974,1126002723126485146),(975,873801142584434822),(977,15772401851),(978,563017029738184778),(984,70374918914080),(986,16309379294),(987,576527830432464955),(989,8928908745346887942176),(992,8855486620552499159242),(993,38690238463189494776291419),(995,74961592125354319019557047),(1000,1089997567486255182),(1001,3357573164031870754841),(1002,576529477887787088),(1004,127008090243279),(1006,11812470937),(1008,122060287918215),(1009,999913480378728583),(1010,576511335140163601),(1011,8191286724913869807751),(1012,36876296268389995665547306),(1014,1089998118316605641),(1017,549489738181656650),(1019,1121528814205984976),(1021,136355549880537),(1024,128656685785178),(1026,1121530463808970968),(1027,1286297),(1030,100061799997494),(1032,16711418013),(1035,1053955574717079606),(1036,576529477887721504),(1043,4722897966455654572094),(1044,132505983885488),(1047,83571004612638),(1049,132503702012079),(1051,8634076139976448901318),(1055,4612167953620597465117),(1056,136905506881689),(1059,16712106216),(1062,136351656632410),(1063,563016479981961241),(1064,579423041480217957366827696266),(1065,596749969572003696644192960572),(1067,113809520967815),(1069,7158129430352400441490),(1078,101166882201753),(1085,1121529914053157080),(1090,1089993170111594694),(1092,819743103312715800),(1093,12214575158),(1096,132503768924305),(1097,4501523500931586908202),(1099,16779206851),(1100,56221765636780341953028118),(1101,136903761952962),(1102,102266259726491),(1103,136905372786904),(1104,132506722099345),(1105,136904768684185),(1108,549489187821428762),(1109,1004405533523026074),(1113,1126033512673779925),(1116,8191286724913870004363),(1117,8486322025257252274310),(1118,2048207),(1120,70730351734181270345859210),(1122,12349341853),(1123,136905506963643),(1127,3357586662186302021646),(1131,873796744135131270),(1133,1126002722925133963),(1134,1040432681274695830),(1135,563016481592762393),(1136,8523413684433464967302),(1137,100617260753031),(1138,75566534713553545852207242),(1139,127008761307302),(1140,8523413689381267292294),(1141,136355684073591),(1143,576511335945928736),(1145,127558852665510),(1148,127008760782983),(1150,1121528813870399654),(1151,1130528314731618442),(1155,113255603879968),(1156,75565021909394468820607146),(1158,62128313196576),(1159,10201284641),(1160,1117024661198004336),(1161,1089968428347703312),(1167,102816686727334),(1168,132506856521904),(1171,131955220938833),(1172,10201727009),(1181,1278045),(1183,14966014030),(1184,128658296397871),(1185,12550865056),(1186,1040445325188653191),(1187,1035927980054863896),(1190,85765866643483),(1195,12550799520),(1196,9261310487122358526118),(1199,828762948562706567),(1200,1062978720112394410),(1207,9187564043226314096814),(1208,4058499894839288782865),(1210,131957033476281),(1211,761886),(1213,1080979369357074462),(1223,562982392370028573),(1224,927841582420713487),(1225,16712007840),(1226,128106460790951),(1227,1121530463808970936),(1230,1053944579198673062),(1233,7600409871577010921494),(1234,8486322025807343607942),(1235,9261323982526869790862),(1236,128655343706142),(1239,132503500611645),(1243,932341339932188702),(1247,8670843516337842946223),(1250,16711647408),(1251,66498447197151379519078544),(1254,576527830432464958),(1257,106662896787594),(1260,2914864812663677116438),(1265,644064778452729887),(1266,9224457533571481575594),(1267,16712098008),(1268,16174702767),(1270,1089999766509469807),(1271,1917051),(1272,1982587),(1274,16643981405),(1275,819723857564188704),(1277,66497856824778177679360139),(1279,133604488110110),(1280,132503500431505),(1281,126457662529583),(1282,932341341542989959),(1283,131948845293658),(1285,10470228001),(1287,9187527987483609186358),(1294,132503768899729),(1296,131955220668463),(1302,1117005967486820430),(1304,102260823253050),(1305,1116994970222583835),(1306,1116992773615968284),(1307,15571148995),(1310,1094506666081501295),(1313,14497112087),(1315,127006680727726),(1317,8634004053787322966044),(1318,131957099815024),(1319,16107135088),(1321,927845439637143580),(1322,508956790973792285),(1324,15704342621),(1326,1126029112546640046),(1331,111608819572762),(1332,100063545024542),(1334,126456051982451),(1335,837755296490463263),(1337,1116994972370542650),(1342,122608029384762),(1346,563012081935835168),(1352,102262903136283),(1359,8670902071379805487238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577777 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98c2c581f10cad 0x6d442689e308c2 0xb6c1e284610b16 0xa84125426384c6) (w 0x98e13183ba85b7 0xab20e3c103038d 0x126c4f243bb93c6 0xf3e24c8582879b)) (q (w 0xfa420e83550295 0xd5616183cd04ee 0x199c23289e7004d 0x9aa1e6c263036a) (w 0xf34311832f0686 0x9ae2338263036a 0x42c083840b0ad5 0xcac4a3826b01f6))) (q (q (w 0x98c0da8667079a 0xd0c1e7410788ce 0x6d42338623065e 0x13640ca875e8217) (w 0xe8404c82450b06 0x42c16c830f072a 0x9c19785e700d2 0x119c0da866708ca)) (q (w 0xc5c3ea832e8217 0x17e4083861d056e 0x119c0da810b095e 0xcac233875e8217) (w 0x57a131c1b50cce 0x2a7a085c1b50216 0x9b41ba87c10caa 0x1d04173847d0b5a)))) (q (q (q (w 0x41c232802700d2 0x119c2f381b50cce 0x98c3d8415f8216 0x12bc1a1815f062e) (w 0x119c31181b5065e 0xc5c131877a82bf 0x119c311832f095e 0x9b441b4263836a)) (q (w 0x1d0423e824504a2 0x1a40af849b04c6 0x199c0838465004e 0x1f0a085c10b036a) (w 0x41c30e84b5095e 0x113431181b5065e 0x126c22f84670216 0x42e2328027036a))) (q (q (w 0x42c23282bb004d 0x57e12a82da8217 0x1ce2128c1a901dd 0x1f9428b42638606) (w 0x5c432b812b0eee 0x3dc1ad80430132 0x14c13780d10186 0x1e742d4834303fe)) (q (w 0x8241da89e900fa 0x17bc04f80de84d7 0x14c11a85b90a96 0x7a406881f510b6) (w 0xc5c2044053893a 0x213c2ab844f0986 0x239c12a850481a3 0x7a4137833701bf))))) (q (q (q (q (w 0x127402981f70286 0x7fc4f4826b098e 0x5403e81130412 0x1a92029c0fb076a) (w 0x14e029820703be 0x44e391884f0231 0x44a06ac0d50f05 0x9bc0d580d5023a)) (q (w 0x3ec1cf801503be 0x73402981110ce2 0x14e41989210e96 0x35649d826f0f35) (w 0x122c06a82b110a5 0x9bc11580fb0402 0x356352820d1276 0x248406a83ab06d1))) (q (q (w 0x3560ef8053002a 0x1712089c07d1399 0x18ca08cc0150ea6 0x4641a4426b8f76) (w 0x86216dc9f10577 0xdb426e4219813e 0x155a173c119004e 0xcde00a85c507c6)) (q (w 0x19a21a4c2590a01 0x4641e1853b099a 0x132c2b843698b62 0xda62c48369100e) (w 0x16c431683f705b5 0x28721cac62d098a 0x213c31943a18412 0x100430f83ab0c6a)))) (q (q (q (w 0x16241d080fd05b6 0x3f630685571142 0x3ec2c480470145 0x155c00a85c50232) (w 0xda41ca80fd0a76 0x77c13540478b62 0x11c1b48209044e 0x15c419b8588808f)) (q (w 0x18340c78369008e 0xda42d880fd1252 0x9c4f8846b072a 0x11e1b685b10232) (w 0x4442ab81cf01a1 0x140431986350e96 0x11cc16580570ed2 0x189c316861f02fe))) (q (q (w 0x9c1fe83f70802 0x273426680150b8a 0xd8c2ff8119004e 0x17fc1b689f10b62) (w 0x122429d40d18c1a 0x17642d8858901a2 0x16c41d9860d008e 0x4644f8802706da)) (q (w 0x34624f88db008f 0xd1445c80810bfd 0x196c2b889cd0eb6 0xcc06989f10c1a) (w 0x127c06887150076 0x13340238119004e 0x18b2068c58906da 0x1d341f886bd061a)))))) (q (q (q (q (q (w 0x273431381e9008e 0x46401386e900b6 0x1244023814306da 0x464013874701a2) (w 0x346068849106da 0x235c03d820703ed 0x27b43a686b30a02 0xdb402385ed0576)) (q (w 0x5ec02940d38922 0x3f60b2892080a7 0x7a44f680df0e99 0x2734068804701a6) (w 0x12441b68119004e 0x7400b865a804f 0x235c03d851081a7 0x34401380d30a02))) (q (q (w 0x1d82013c0470bda 0xfa416287f702ca 0x814383804680f7 0x1c6c2b88589018a) (w 0x18b2068c5d90c6a 0x11c30f83f302f6 0xa92088c36d0576 0x18b41fa85ff0e5a)) (q (w 0x34415d811102f6 0x1c6c1b680fb008e 0x3462ec85710b12 0x162406880430389) (w 0x3462ec857101f6 0x18b415f836d025d 0x446023817b1226 0x155a068c0d10e95)))) (q (q (q (w 0x1714403858901b6 0x4440f280d1002a 0x244c3ee40d18c6a 0x3ec08181050aae) (w 0x82c2ec40db808e 0x44606380cf0ae2 0x1d344a281930a01 0x1b3c2f689bf03f6)) (q (w 0xb9c2638111008e 0x46606785d90186 0x4644f681110291 0xb9c02380cf0bb2) (w 0xe72088c60d0186 0x64c0f489ed0692 0x7ec46d814902ca 0x15c42ec820b03fa))) (q (q (w 0x131c02380c7019e 0x183408880c305ce 0x176410581488223 0x183406380cf0ae2) (w 0x11c06181110e9a 0x63c0cd411185ce 0x44425b80db0c1a 0x162417383630bfe)) (q (w 0xabc01e84fe81b7 0x46611984ea8223 0xab2097c3ab1241 0x52620f8171132a) (w 0x1764068c4e901a1 0x162406d84cd004e 0x7a406d80de804f 0x11c17389ed0e9a))))) (q (q (q (q (w 0x63c02d8656831f 0x1d344f68047004e 0xea4388402785ce 0x155c21d80db0bda) (w 0x5bc02185c506e6 0x4a44a286e90a02 0x18b43a6804702da 0xb9c4f6862707e2)) (q (w 0x13340684027804e 0x36c3d185d90b12 0xc32013c02701a3 0xfc431682550a3a) (w 0x7a431389ed0e9a 0x11c173802701a2 0x6441ee402781b6 0x3461fa8554808f))) (q (q (w 0x9a06dc17b1241 0x95401b418f8f6a 0xcfc1a08694838b 0x8ce267855a83cb) (w 0x146c2aa83f70a89 0x8dc0b4426b9122 0x41429e41698476 0x133c09e423b8b16)) (q (w 0x48c0c3813e827b 0x12bc0dd81b90242 0xa6c13741218966 0x15dc0134123827a) (w 0x9a09fc1210306 0x133c3114183893a 0xa6e26785f0830f 0x9a152c4cf0c31)))) (q (q (q (w 0xc6412f42ad8f06 0x49439e8371026e 0x7a4090896f0c46 0x5425884af004e) (w 0xd9c09d811502b2 0x13541528469080e 0x7a421b8210822b 0x9bc00a899712de)) (q (w 0x231c26781148243 0x56409083750536 0x45626a813d04de 0x73410e813f0371) (w 0xd9c25984af022a 0x4e409e829b054a 0x133c29f41158246 0x5426785c88247))) (q (q (w 0x231c1c48026826f 0x1aa41898375049a 0x19ec1958121073e 0x12c42ad81e300c2) (w 0x264267826f080e 0x135409b8115013e 0x68c09e815906ce 0x48626785dc822b)) (q (w 0xeac4b786ad03d1 0x2714137413b802a 0x4fe2678574827b 0x45409e81750385) (w 0xe2c09f413d826e 0x12b4103820d0242 0x4ec0c3813d0402 0x4540d1815904de))))))) (q (q (q (q (q (q (w 0x4ee51b85e6822b 0x86208ac11509a9 0xddc1eb41018202 0x19da09ec49b0f06) (w 0x25c40d1413f82fe 0x8464c786108387 0x70a10cc6fb0241 0x68a0e1c187024a)) (q (w 0x19ec11981370202 0x6bc112817f0246 0xeac0e1410183be 0x5d409b84b10202) (w 0x6bc112817f0246 0x2764025410183be 0x12cc1b181a3022e 0x12c3d182188097))) (q (q (w 0x61c09284b3095e 0x77c3478137132e 0x9a025c1150202 0x4540258117860a) (w 0x8cc04f81a28097 0x4040ef81370d1e 0x12e13784d50096 0x79a080c8990b79)) (q (w 0x5400c41158272 0x12cc025807102f6 0x65405182328247 0x3ec09183ab058a) (w 0x5bc02181a304de 0x12cc025807102f6 0x8aa051c2b5026e 0x5ec13780a303be)))) (q (q (q (w 0x1354259804b00e2 0x62424e836a8147 0x135426487b502f6 0x12c038801500d2) (w 0x482091c26f0966 0x89410082071126 0x9bc25681df026e 0x48c01380a30272)) (q (w 0x28c0bd84d48147 0x12e259804b00e2 0x12c08940a3939a 0x44e4f781128243) (w 0x96a091c0fb12ad 0x12c1d941378096 0x6564088a0a830f 0x12c08941a381f6))) (q (q (w 0x3c414989c68227 0x1c3a0e1c1a9034e 0x12c21f41e78096 0x15f402885de8433) (w 0x70602581c0843b 0x1be2119c0e30985 0x20bc2c5425b8096 0x6460c8802684bf)) (q (w 0x9a137c457004d 0x126c013429b8892 0xad61bb8026854b 0x87a0f4c42303d1) (w 0x12c3d8421f8096 0xafe02584748577 0x9a16dc2df004d 0x10cc01342df85c6))))) (q (q (q (q (w 0xb9e025840e85c7 0x1e6a182c04b0955 0x108c25043198096 0xd260258410866f) (w 0x22121b3c42306f5 0x12c41343698846 0xdc602587b686db 0x1fb2168c04b05a1)) (q (w 0x16bc01343738846 0xdee459802686ef 0x9a1c4c04b11dd 0x225c013426584ca) (w 0xe563ca80268717 0x9a1d0c04b0841 0x28f401343b393fe 0xf3621188ea8787))) (q (q (w 0x1f421e7c4230a25 0x12c1d343d78846 0x162118004874f 0x6b21edc42307c9) (w 0x108c08e41ad8846 0xf7602587e4823b 0x9a009c013004d 0x108c07143e390f6)) (q (w 0xf964f3802681c7 0x9a1f7c6ad004d 0x108c4f842138426 0xb9621182e4880f) (w 0xb72098c131004d 0x91c01342dd8846 0x2fe05f8026848f 0x74a146c04b0519)))) (q (q (q (w 0x1a401341d38096 0x49e025812680d3 0x2062079c42301e5 0xcd401344098096) (w 0xc9e0258326866b 0xe02205c04b0c7d 0xb4c01343818096 0x6260c4802685a7)) (q (w 0x13721aac355004d 0x9a025c04b0846 0x4f40134047808e 0x9e4208026827b) (w 0x1a2119c4230465 0x118c05143cd879a 0x10460bd801e881f 0x28a209c1570145))) (q (q (w 0x119c051441788ca 0x55a210c4fd083f 0xc62211c6b70756 0xfec2ea44298562) (w 0x474051442d8b9a 0x10d61b685ba8867 0x70221bc03913f5 0x181a1ebc3d702ae)) (q (w 0x12141ef87e9077e 0x5ec4d243bf8272 0xefa21fc003002a 0x12141e483d702ae) (w 0x55c37e8120877f 0xefe1e483bf090a 0x3ba1ebc1290395 0x14c304408f811e)))))) (q (q (q (q (q (w 0x11160e689ae8887 0x111e47e8165025d 0xcda07ec0fd0731 0x25c07743378792) (w 0xe6619580b0812f 0x1f403884f10145 0x7a4242896f023a 0xcdc1f58143077e)) (q (w 0xff403843378792 0x5419b43fd8982 0x55422781d2866f 0x8940e680a30332) (w 0x111c08e8291090a 0x90420a81f307ae 0xefc0f4814f01fa 0x5440f783ed07d6))) (q (q (w 0x3f603e83c9066e 0x17542e6842d0fd1 0x159c51a836c8523 0xc1419bc347032e) (w 0xbcc52587f2860b 0x19d41c8829b05b2 0x10fc0bd80db066e 0xf7c2428291002a)) (q (w 0x6ac03e83eb0272 0x1d940d48437033e 0xf240a681a702a2 0xf0206dc0fd0306) (w 0x664315860302ba 0x4e41ef848501b6 0x213405140db8792 0x36c400801502bb)))) (q (q (q (w 0x36e03e83c9090a 0x11c0ff819105a9 0xf241f58183029a 0x1214400815c808f) (w 0x36c023807d0792 0x10d42e0415d81fa 0x1bbc3f4868a8323 0x80432e42918976)) (q (w 0x27c0f5854d0537 0x47c0dd86c10182 0xb562168139090a 0xdb416a817b1339) (w 0x60c03e83eb029a 0x53216ac3c901fa 0x3f40c183eb02f6 0xa6c2a942f38792))) (q (q (w 0x1b04067809f03d6 0xbcc33a811f0376 0x28c0c8842d05aa 0x4e41ef84850522) (w 0xf240a883eb029a 0x36c023818300fa 0x48206dc15d01fa 0x834182415d890a)) (q (w 0x1a94100815d0332 0xfac0a683df090a 0x11c0c1807d0792 0xa4407e80db039a) (w 0xf2409c83df090a 0x3f406d81cd008e 0x173c426837082bb 0x734023815d1002))))) (q (q (q (q (w 0x3f40c1848501b6 0xdd412340478792 0x1a8c12840db8426 0x158421f83ab132e) (w 0x17242e085bb081a 0xbc01c8765020e 0x53406d826f02a2 0x3f41f580470306)) (q (w 0x7841d8402f8792 0x4bc4cb831702fa 0xbc0ec85dd07c6 0x60c0a680db04de) (w 0xf2407e83eb008e 0x9bc1d58846805f 0xf2407e83eb008e 0x1f4242802f0826))) (q (q (w 0x41c051402f8792 0xbc40085cf0b7a 0xfac03e804701b6 0xf2424280fd0306) (w 0x18c3cb80a2805f 0x233c3404039853a 0x23c09180a30f1e 0xa643b2829d00c6)) (q (w 0x7bc0fa800f0086 0x5ac0e58a6d0072 0xaac0b387e303e6 0x1940a88183029e) (w 0x904263828b0586 0x12141e4802f07da 0x53c0c181e901be 0xfb4161806502a2)))) (q (q (q (w 0xfac01783c9098e 0x281c304402f8792 0x17041f885c28073 0x19637080a2808f) (w 0xaea047c3170575 0x40c2bc40db868a 0x158407f857881bf 0x37c2a340fd900e)) (q (w 0xa740e040df81fa 0x48e083872481fb 0x4be4008345042d 0x145a0a6c9410145) (w 0x1d4c20b414f820a 0x222413580a282bb 0x11941934191802a 0xc9c03841c18926))) (q (q (w 0x7ce158821e83d7 0x37c18b89f70b91 0x85e1fa85d68427 0x4ea120c3f50b85) (w 0x159a09dc23f076e 0x5a44df42479152 0x9ae06786ec84a3 0xa460c180690991)) (q (w 0x22214dc3450631 0xb24154408986c6 0xd8c15742a980aa 0x5360a6807085ab) (w 0xee018803b01d1 0xbce30583f30c0d 0xd0c182c4290671 0x13240bd89a6866f)))))))) (q (q (q (q (q (q (q (w 0xce603f80b1002e 0x3d2182c9770609 0x2c449483050132 0x1e8c1b1807f002a) (w 0xabc16b833900e2 0x18c05880170caa 0xda403f8015053a 0xd8c17e8309022e)) (q (w 0x3a608680e88673 0x1c418584310d09 0xa74031852101ea 0xb3c15740f586c6) (w 0x18c07a867f04fa 0xa9a07ac363053a 0x25dc279827d0852 0x3a207ac36301ea))) (q (q (w 0x9f415780330056 0xac0a784f28057 0xce405480f50212 0xbb4178807f0132) (w 0xbf4184811706d2 0x8e44e9402b86c6 0xfcc26c860a8067 0x3a604c80fd0746)) (q (w 0x18c07480d30815 0x3a65368407053a 0x3a430383370c45 0xc1401584ef0596) (w 0x1fc00a80330162 0x7aa074c363022e 0x17242ee846501a6 0xa7403183370c62)))) (q (q (q (w 0x34e203809909b2 0x119405183f70b4d 0xf4406985bd0c16 0x18c18280e911ce) (w 0xdf408b8407053a 0xabc01584ef0596 0x5401980b1002e 0x34e1b1830900fe)) (q (w 0xf4c50288e70815 0x101c14e806311fe 0x40c2a440e988ca 0x3a426440f58af6) (w 0x13bc1658017055e 0x1fc01580330162 0xdf4069801501be 0xbf418483690492))) (q (q (w 0xac0df811706c6 0x28a00bc30906c6 0x107c2c1402b8a52 0x27bc34080150af2) (w 0xce14e8063002e 0xdf400d876302bd 0x8e418482fd006e 0x228c34b401b86c6)) (q (w 0x18c0af826d0146 0x8e416d8363053a 0xe6c1cf834881a7 0x26dc03886cd0952) (w 0xc05880d30086 0xb2435c85870036 0xa7403182db0e22 0x542bc89ef00fe))))) (q (q (q (q (w 0xbf401b82b1002e 0xd8c11c80330612 0xac41d6858481a7 0x3a418686e881d3) (w 0xe7c47489b70222 0x239c1cb8351003a 0xcc01b80d303d2 0xd8c00a807f0472)) (q (w 0xce00b830905fa 0xc3402d81110dd1 0x34e0f4836311d2 0x4d402d81111175) (w 0x34e1b1835101a6 0x1ba2074c8e90269 0xabc01e80e902f2 0x20dc06982d700aa))) (q (q (w 0x7a400a8351003a 0xc241b48249002e 0x5ca00ec36305fa 0x18c0a6805b0222) (w 0xd8c18489ef053a 0x7a400e88e714da 0xaa01ec015002e 0x27bc14e80630fce)) (q (w 0x7a400e88e714da 0xda41248281002a 0x5c1b182fd0612 0x2fc00ec07f007a) (w 0x76426c832e8057 0xe426c8214807b 0xf42148036817f 0x213201bc23906c6)))) (q (q (q (w 0x5417e801d07ca 0xf426c8a30807b 0xc24019802b006e 0xde04c801505fa) (w 0xa7403181c50e2d 0x18c05f80a2807b 0xb6c11c8089053a 0x264015803713de)) (q (w 0xc2400e8033002e 0x22e4048803a8057 0x18c164810900ca 0x5c4f78363053a) (w 0xc2400e82db0112 0x1fc00180b10472 0xde00a802b01f6 0x9e401880230495))) (q (q (w 0xf2011c0550552 0x27bc17e8363006e 0x7416d8089002e 0xd3a018c2390612) (w 0x22e4032403784f2 0xa740318031006e 0x22400b89ef06c6 0x8e4184801d05b6)) (q (w 0x8e16480228063 0x132201bc10b03b1 0x8ec0f1848105c6 0x37c011803108c2) (w 0xc058802b01f6 0xd8c00a807f0472 0x7416d830905fa 0x53c05489288047)))))) (q (q (q (q (q (w 0x18c22080f88057 0x1fc04c802b053a 0xcc00b830906c6 0xb6c11c843d0046) (w 0x14a4210402b803a 0xa74031802b0d1a 0x5c4f7801500fe 0x7416d80230036)) (q (w 0x7740bc886c802f 0xc0c19285068037 0x201c058401d86c6 0x1072011c0150006) (w 0x3bc11082930532 0xfa40ff402b81d6 0xd0c17c40318daa 0xe2201dc3df0067))) (q (q (w 0x1bca01ec60914b2 0x227202ac3bd03be 0x83401880ed02f6 0x1ccc14389610526) (w 0x15440883e9048a 0xb340e140318f46 0x834414841d0446 0xa3c0e1822680ab)) (q (w 0xda2031c17f041a 0x1a440a583d9071e 0x6a401580f1005a 0x5fc1068249118a) (w 0x5ec09e80630832 0xfa43d1803100aa 0xb612483688057 0xb41c7889d07b1)))) (q (q (q (w 0x89c10681a901ce 0x106401582970512 0x1540bd813d00c6 0xfa401887a3041a) (w 0xb608383708057 0x1c41fe84010e91 0xa2c1944031806a 0xd60e28687083a)) (q (w 0x5e3ec801705dd 0x18e39b80559136 0xcd2032c1df0821 0x101c15282b50772) (w 0x8bc3d2407f802e 0xdec22940898462 0xd8c15282b5002e 0x17412b85068123))) (q (q (w 0x2fe02e88568153 0x2262f080890be1 0x34e00b863b0d0d 0x3da044c33d0111) (w 0x83a073c04d019a 0xd2a04dc0890136 0x127c0f440e98416 0x2b42eb40eb8306)) (q (w 0x14165805e815b 0x161b1872b0d0e 0x3b603e83a30145 0x502078c1f30f21) (w 0x1baa074c1fd01d2 0xb1c2c140fd80fa 0x1c5446d41098c46 0x15aa09ac4c704fe))))) (q (q (q (q (w 0x31c2e9813d9156 0x29b42c18607019e 0x4d403840c78186 0xd9c14e840302ae) (w 0x201c3af407180fa 0x4242c180cf0336 0x174c0c282530686 0x181c2df829d00e2)) (q (w 0x1f40dc4071880e 0x536460872a8297 0xf3a0dcc25508f1 0x4820dfc0170656) (w 0x45c37041c38cc6 0x195c13b8662838b 0x1f41ad41eb8556 0x39c02282c083fb))) (q (q (w 0x79427c80a10a06 0x116044807d067e 0x7ac3238a4d0145 0xc7415e85fd0a72) (w 0x165c10f82b1008a 0xa0c04c860b0c2e 0xca407b807d0086 0xb7c04c830f001a)) (q (w 0x7f404f855500d2 0x170c2c3862f1222 0x11615d807d002a 0x1cc43c286490815) (w 0x244452780770026 0x14e401f8755002a 0x2941878329020a 0x1554006806905be)))) (q (q (q (w 0x161c07f856f0206 0x83403e804501f6 0x161c02280ff0ade 0xfe052830e8027) (w 0x1a400983170c86 0x1f40e3401385be 0x1554195803e808b 0x1a416f8013008a)) (q (w 0x4e2c380150b86 0x3e201fc07d02c5 0x1f407b404580fa 0x28603e81ba80ef) (w 0x6f2051c07d036d 0x1f436940f780fa 0x6044800081f3 0x136a082c0890479))) (q (q (w 0x22426b41638112 0x6ee03e82d0836f 0xa12070c07d01c1 0x1f427d41bd8112) (w 0x7ae04484ea838f 0xc9a0ffc07d04b5 0x1f4196420f80fa 0x12e03e804a8443)) (q (w 0x7920c3c07d030d 0x22408c41e58112 0x46603e84328113 0x702111c07d081d) (w 0x1f407341c180fa 0x39e35b812080fb 0x1422113c09903f9 0x6d401b422f80b6))))))) (q (q (q (q (q (q (w 0x8e0048022806f 0x202091c1b50245 0xd8c186408181fe 0x8ee00a836a8463) (w 0x8f600b82dd0f09 0x482124c9410241 0x29b409042578d72 0x9b60d6812084b7)) (q (w 0x156a13cc0990089 0x101c111427d900e 0xfa41ae83548447 0x1a416186870586) (w 0x1da141c277054a 0xfd431842858186 0xa260218076850f 0x482145c69b0241))) (q (q (w 0x26407b428f89e2 0xa660f481be852f 0x3341a084270f0d 0x6dc08284250316) (w 0x137c27084e309da 0x4403782e90116 0x40c05b80b504c2 0x1c7c22882bf0142)) (q (w 0x1532008c321013e 0x1df2037c601039e 0x286201808b8ede 0x2cc07d82a31251) (w 0x162c0e781d2816b 0x5fc06f87690dfe 0x161c3af80150596 0x12ec01889290afe)))) (q (q (q (w 0x10041fb84030166 0xc608180b50efa 0x2ce36583f50a11 0x54205ac14511c1) (w 0x2de007838b054a 0x3c34280f303cd 0xfec39585de820b 0xdfc1ce816b020a)) (q (w 0x14540078237046a 0xa5c350415182a6 0xf5401d867e8317 0x1a0c227818b098e) (w 0x1cac05985b50bde 0x4140a8811f02d6 0x11940c288e1073a 0x8dc11a837f036a))) (q (q (w 0xee00780f30d0a 0xec059c0150b71 0xfa01dc0b7001e 0xcec09d403f843a) (w 0xe740b2838700a6 0x8d41bf80b511c2 0x19fc00a803b001e 0x23940a9403b8d06)) (q (w 0x1df4200804a816b 0x2de01d84fd08c6 0x3ce152818302a5 0x1a340928401007d) (w 0x4c409c829d0efa 0x3c11b80f3016a 0xec27e80b706fe 0x4e406e8180807f))))) (q (q (q (q (w 0x3cc05a81310d1a 0x13f405b837f046e 0xfc2ef877d0076 0xfe05b8069001e) (w 0x19fc1d0810b0165 0xab4007803b0d0a 0xdfc1ca40b580d2 0x14a4152800f0472)) (q (w 0x178a05ac03b016a 0x10c02c80d906be 0x14a40a2868505aa 0x13cc01d8237046a) (w 0x2de01f800f0bbe 0xec27e82230169 0x5a420d40b5816e 0x5e403940b7894e))) (q (q (w 0x14bc01f803b002a 0x2d400784f30092 0x119c05940738086 0xffc09084fd01bb) (w 0x2dc01d84fd016a 0x34007c00f007e 0x149a01dc1cb11c6 0xc6415c843902fe)) (q (w 0xfe4bb83630afe 0x1cfc0a3819f0075 0x1b0405ac6890252 0x201205bc3630d7e) (w 0x97a079c2c51136 0x130c2ae8105900e 0x3cc2c586ff04e2 0x69c0d582510af6)))) (q (q (q (w 0xfc2c0857d039a 0x42e0348a690b1a 0x1502092c2010449 0xbd2098c58d0dfe) (w 0x42c09281310d8e 0x38622e80e08217 0x10e2098c9770631 0x160c09882b10ed2)) (q (w 0xfc070858b08c6 0x3f41b18069060e 0x42a070c58d0b02 0x1a6c201877d016e) (w 0xfc07086bf0d82 0x1a42be85810afe 0x6bc112403f86c6 0x85c53e40b788fe))) (q (q (w 0x4d41c8869e81c3 0xcac04680248217 0x4ac0a380730a9a 0x16ec0b8816f0fa6) (w 0x13640cd80430132 0x42c07080cf06be 0x1df439f80b7075e 0xd8c00f86b71442)) (q (w 0x194a012c03f060e 0x33c00c85bb0272 0x23626383e680e7 0x177c039895f00cd) (w 0x9fc2f280cf0336 0xd9c501877d011a 0xd8c034802502ae 0x181a012c03f060e)))))) (q (q (q (q (q (w 0xfd41ff860b003e 0x961b180250bea 0x19e2fa83f50c15 0x2ea012c1df0049) (w 0x19c1a1828706c6 0x2de012807386c6 0x2ec12983ff0405 0x16d40d580f28217)) (q (w 0xd8c05b810b003e 0x100c05d401f804a 0xd0c14380ba804b 0x5e449340b780ce) (w 0x3ce510877d0632 0x1ce00f836300e6 0x23e039808f113d 0x280c098c17b0ef9))) (q (q (w 0x1cc00f8363011e 0xe5c03d81e8803f 0x227c17f889b0736 0xeac2da8069098e) (w 0x961b1802480f7 0x943be807b0215 0x7e1b18073003e 0x9603380b70335)) (q (w 0x1534403829b0acd 0x18042dd81850e42 0x1a40bc8927004a 0x33c00f84bb060e) (w 0xfc1b1817b00ce 0x6143904025802a 0x180400a85bb00e7 0x1df403084030a9a)))) (q (q (q (w 0xd8c034802500f7 0x9600f84bb007e 0x1ee25d807b00d1 0x183c25d87210a9d) (w 0x614403808f8b7a 0x42e067894d0b7a 0x23c40382110ad1 0x15d2047c5bd030a)) (q (w 0xd0c25d807304fa 0x42c047819b068a 0xfc00f8307002a 0xd0c2e489f500d2) (w 0x54085808f0336 0x1a4183803f003e 0x73408f80a2811f 0x80409c822502da))) (q (q (w 0x2560c286ed012a 0x54085808f0b76 0xd8c034802500f6 0x7c25d803f060e) (w 0x159c3bb81fa804b 0xed42a6407b94a6 0xd8c49f803f0052 0x4d435b802514fa)) (q (w 0xa61b1802514fa 0x7a4047c20704a1 0x9453e80690052 0x5040c9807a8053) (w 0x24240f481570eea 0x131c0148a5304a2 0x1a40128a7d0bbe 0x63401d402986c6))))) (q (q (q (q (w 0xee34481290286 0x55c1b3808d04fd 0xa42dd803b00f7 0x9453e836300d2) (w 0x15040e681248053 0x28b430180e30466 0x24fc300802900c2 0x7c25d836300d2)) (q (w 0x100c047877c8053 0x65c040856c8077 0x66a046c3fb0416 0x7ec061879f025e) (w 0x23448481410326 0x7a440085e90eea 0xfc18384c70076 0xa4201877d07f6))) (q (q (w 0x1a403d836300d2 0xa4201877d06c6 0x29cc36885488077 0x12ec403807b8bb6) (w 0x113c548408f8b6e 0x176c2e7819b011e 0x2d4518819b04f6 0xec2e785e5085a)) (q (w 0x1a401484030efa 0x7c01f830706c6 0x28c41ee4029804a 0x100c3be817d0a5a) (w 0xee07085cf0b9a 0xe04046877501d1 0x16840a281e90bd2 0xfec03484c702fa)))) (q (q (q (w 0x30c201877d0102 0x9401d83070336 0x2360148363007e 0x1c404681a10d6d) (w 0x94014803b00d2 0x100c3be83ff06c6 0x1c6183819b0186 0x1c4056808d0279)) (q (w 0x66c040877d0186 0xc1c1fa840307fe 0xfc01280290076 0x3cc014407186c6) (w 0x5ec014408186c6 0x71c00840818102 0x1842a6806f013e 0x180400a85bb0102))) (q (q (w 0xd8c03885f70b22 0x9400f84bb007e 0x168406180f8803f 0x1df40be81450a66) (w 0x20042fa80670806 0xa401d84c7003e 0x7e1b1803f004a 0x14cc2d080490509)) (q (w 0x100c3be817d028a 0x1c640085f500ce 0x5142d084b90509 0x2964201877d0686) (w 0xec038801f02fa 0xd8c01f8029004a 0x100c3be83fb098e 0x2ec00f8363016e))))))))) (q (q (q (q (q (q (q (q (w 0x48200fc363003e 0x542dd4025860e 0x4841b1806908ca 0x1012014c01f060e) (w 0x32c0db403b8602 0x9600f802480e3 0x2061d58779097d 0x117423186230c6e)) (q (w 0x94371863100d2 0x1da046c029121a 0xadc14a83190666 0x9a40de82e6811f) (w 0x46c12783488147 0x139c287822d0146 0xd0c1a081e502c6 0x13c15b831f0636))) (q (q (w 0x28e15b8319011e 0xd04044c08903f9 0x4a42c980c70632 0x1df4051817502e2) (w 0x10c028804d009e 0x117423182b7011e 0xd040268088811f 0x334038404d853e)) (q (w 0x794273822d009a 0x274022404d863e 0x94231804d009e 0x1a401f801f0052) (w 0xc641a1859b011a 0x1f404d81fc809b 0x23402682b303d6 0x112038c03f0052)))) (q (q (q (w 0x32c04d8001009e 0x7ac01f8071019a 0x234014804d0566 0x164c04085988003) (w 0x23404780010b2e 0x118c014801f007e 0x6034802508ba 0x199201fca0f0e71)) (q (w 0x84c01f8029101a 0x118c2328001023a 0x2372000c069004a 0x16f201dc1290076) (w 0x942328001002a 0xcc30c400180d2 0x41c283830c0a 0x76c01d4001860e))) (q (q (w 0x2042aa403b80c2 0xec2a7855b150a 0x154201dc0010052 0x214172403f8446) (w 0x19ec195825d0622 0x18405581db014e 0xd8c034803b007e 0x48201dc001003e)) (q (w 0xec00f8307079a 0x1840558266807f 0x6ec2ac403f807e 0x1a401d803f0a9e) (w 0x151a01dc001003e 0x1194445403f82ba 0xec012831900d2 0x17242268032804b))))) (q (q (q (q (w 0x16f418381e10d1e 0x4642e1841d07be 0x401f806102fa 0x14ac0348307003e) (w 0xadc2e182b10572 0x57401d8029004a 0x600f830700d2 0x15ea00fc17901ad)) (q (w 0x7c1e2402594de 0x162a00fc00100c2 0x1522014c5590206 0xce100820904d6) (w 0xa403481bb121d 0xee00f80010346 0xec01fc0a101a1 0x3ec1b181030a9a))) (q (q (w 0x7fa01dc001003e 0xa401d85430062 0x7c0d1801501be 0x128a000c3070002) (w 0x37c08186970062 0x1b4090401f802a 0xc6232804a8053 0x7a01dc4650431)) (q (w 0x37a00fc0fb032a 0x1542025c0150382 0xff420085530122 0x7c1ab404d8efa) (w 0xfc026854c809f 0x118407d8121002a 0x5406f81a30ab2 0x834380801f009e)))) (q (q (q (w 0xcc0c8403f9416 0x1564230803f080e 0x24a450585430346 0x153c00a80df01f6) (w 0x1a5c090401f803e 0xfe00086e48067 0x1322027c2710441 0x201c00f40618002)) (q (w 0x7c0ee8a0080d3 0x161c07f856e80e3 0x20651a812080fb 0x1f41fb80150d1e) (w 0xf140bc877d00e2 0x1a400f81dd01fe 0x1f41fb8080810b 0x12c137408181fe))) (q (q (w 0x1f400a80850102 0xf140bc877d00e2 0xca025c069004a 0xec013403387ee) (w 0x5406f80330656 0x12c2bd83f7003e 0x1f41e281790efa 0x1b2019c06900e2)) (q (w 0x1a4019819d01fe 0x7c07d81dd1286 0xb6016857a803f 0x7632b801d002d) (w 0x2c006814f0af9 0x7c06c4033800e 0xee01b8120803f 0x5a025c40701cd)))))) (q (q (q (q (q (w 0x418a4069862e 0x1f602c877c80e3 0x1df2013c32b004d 0x964428408182fa) (w 0x2502001c00300ae 0x15e18b84f1002e 0x170423280270ddd 0x3f43044085802a)) (q (w 0x228c04280170846 0x3f2044c32b0c56 0x8ec3be408d810a 0x2344a086630522) (w 0x22631580890c12 0x8ea029c0530ef9 0x2504331877d076a 0xcac4518423002e))) (q (q (w 0x214044848f0242 0x23604281208113 0x11341c6408f891e 0x276221862a8137) (w 0x2742ea80c50129 0x1df40bd88070ada 0x17044a08663013b 0x123c0428585002a)) (q (w 0x27435b40a1811e 0x23c050801709e2 0x2142c280150b82 0x7c01e408f891e) (w 0x23e0478317007b 0x22f400c802f0da9 0x15c0ab877d02f6 0x21400a803d0242)))) (q (q (q (w 0x44a02bc9ef0112 0x15c30d86d7010a 0x1adc4f1801c80af 0x21602b8585003e) (w 0x10ec0bd84890ef9 0x112c19485370586 0x17a43048585002e 0x201c097405780ae)) (q (w 0x21402b85fb0336 0x7c0468609019e 0xab44f785d50b0a 0x18aa02bc001011e) (w 0x18a4304817b01aa 0x2144f780e6810b 0xf402b85530642 0x22400b81c28113))) (q (q (w 0xf418b8321010a 0xf64f780570aa6 0xa442ea87d30b09 0x7c304803d08ca) (w 0x15c2a980150b82 0x161404f8044807b 0x95402a82a10086 0x542e0801f0bd2)) (q (w 0x21600080570aa6 0x117c4a0833d0241 0xf43be8015010a 0x1df400f85b2810b) (w 0x27c04285fb007a 0x15c2a980150b82 0x1364008403d8b0a 0x18542ca8585013e))))) (q (q (q (q (w 0x17040e786ef003e 0x154c01e8629002a 0x1822042c60900ae 0x18a4190801f01b6) (w 0x15c2a98085007a 0x216360812080af 0x2262dd883f0ac1 0x1e1a046c11f01ed)) (q (w 0xfe42e0408f901a 0x170c1f985be813b 0x28e0b7877c8143 0x12dc2e483430335) (w 0xca43888790814f 0x42f9855b064a 0x192c16580c88157 0x9541dd40ad8002))) (q (q (w 0x84c00b40b58002 0x3160c786b68177 0x2c2063c1b9002d 0x195c00e814d0012) (w 0xe00080590006 0x16ea00ec05d045d 0x1c94090405d8482 0x27604e85be8193)) (q (w 0x92a065c18f0cc1 0x33616983290e4e 0x1772068c15d0425 0x48206bc5cf0812) (w 0xe6437240db83b2 0x4003800d0d42 0x14cc106871c81bf 0x11402484d90042)))) (q (q (q (w 0x3864d185b30efa 0xcac04180b90ab5 0x2e601e801507ca 0x27c05c80270a99) (w 0xf92013c0e1022e 0x9c2ee85cf0efe 0x14400d877c804f 0xd8414a8a350a7a)) (q (w 0x18a42ac827514aa 0xadc0fe8117013e 0x1a2c42689111466 0x9c00a812308c2) (w 0x6c06581208037 0x54080401b8002 0x9d433c85c8804f 0x16ec2de81170b82))) (q (q (w 0x6e00a801b0392 0xb6404740518062 0x84c2de8407061e 0x16dc0f88001002a) (w 0x6c02885bd0392 0x26c347401b802a 0x27c2a681e30656 0x614232867d0132)) (q (w 0x1522028c0010b9a 0xcac021808306be 0x26404f80170cae 0x5c191815e8107) (w 0x2ea047c0010302 0x26e00d80150062 0xc5c10f82b10169 0x72414440b5802e))))))) (q (q (q (q (q (q (w 0x5400d80990cae 0x9941bb4027804e 0x12144f7838b00fe 0x48403fc255002e) (w 0x213205cc01b0136 0x6c05c8015016a 0x6c00a807f0192 0x20c013407f8136)) (q (w 0x11400d807f002a 0x37c02a82a10086 0x6c12a807f002a 0x85c2e6401b8002) (w 0x12dc2178784804f 0x234479407f8976 0x61403f80990ff6 0x5c1e7806b06de))) (q (q (w 0x1fe00d84bb002a 0x1a42eb83a50bb9 0x6c03f85db0b9e 0x1b7c009801c80ff) (w 0x15c00180cf07e2 0x31c15a83c30072 0x6c00a801704aa 0x852001c00100fe)) (q (w 0x6c03f8003031e 0x7cc21d40038002 0xc5c0f48231003b 0x4fa03fc015002e) (w 0x23a402f8613078e 0x8f41ed82eb0012 0x5c00a86570f0a 0x1842004c00104aa)))) (q (q (q (w 0x17e307854f11be 0x27d41a181cf0155 0x9cc02f851f0296 0x84011800513a6) (w 0x12ec05680090132 0x1ac0c2807f04aa 0xc00d8015002e 0x1c4401a8330800b)) (q (w 0x1b743c286a105d6 0x17a01ac001002e 0x843358807019e 0x140bd80350132) (w 0x5400b806b0006 0x8c4e940058036 0x264227802100f6 0xff402b80090bba))) (q (q (w 0x5c03580030976 0x176c2e5801b002a 0x73c0084021800a 0x71c2b188070a92) (w 0x840bd80350132 0x17442c785db0b9e 0x5400b806b000a 0x16001801b0976)) (q (w 0x541fe809100ad 0x5ec0c7801c8023 0x1400b83170022 0xe000801b0006) (w 0x6c3be8403120d 0x83405740058006 0x92c1d4809305da 0xc3c2ef810d0056))))) (q (q (q (q (w 0xc3c16c82470002 0x264002831706e6 0x304039854d06ca 0x17342dd86010bea) (w 0x1df42018a2109e2 0x6c25d84b7002a 0x29a002c0010006 0x542dd85bd0392)) (q (w 0xb8430140118036 0x58405b819b0bfa 0xc03380cf096e 0x8c027401d8036) (w 0xc3c3f080a50d96 0x180c516878705b2 0x2dc0cd86010bfa 0x12dc067801d062e))) (q (q (w 0x400d800300ce 0x76001801b004e 0x12dc02f80cf0129 0x9ec04a40218976) (w 0x12ec25b8021100e 0xc008801b02f6 0x9ea002c005003a 0x113c0cd807b100e)) (q (w 0x173c2e685dd0686 0x12dc00880050bb6 0x16001801b0976 0x4da008c84f0a99) (w 0x444038567040a 0x66406783fb0686 0x20040aa842d00ae 0x12dc0018005031e)))) (q (q (q (w 0x1552001c0010036 0x11c1f882990fa6 0x6c01c803d042a 0x3c2002c003002a) (w 0x95406f8055062e 0xc00a8005002e 0x1440fe40058002 0x17425b80b70336)) (q (w 0x1403380cf002a 0x1401380030036 0x16d403140058036 0x7600180050023) (w 0xd9404f87730a99 0x8600a84030b76 0x7401080650ef9 0xc00d80050756))) (q (q (w 0x7600d81c5000b 0x16c1f880130a11 0xc8c1bc803d0152 0xe410a80cf002e) (w 0xc00d801d031e 0x6c0628001000a 0x44009c001000a 0x63c278401d8006)) (q (w 0x622010c0010efa 0x4c00e802102f6 0x7c00d8003000a 0x160bd80948007) (w 0x70a009c49700ad 0xfba00dc0130006 0x199c2df846301ca 0x400a801b0006)))))) (q (q (q (q (q (w 0xec00a81c9044e 0x7c00980030cc6 0x5453682188027 0x4009818f0006) (w 0xc06782f30037 0x201c3e98550803b 0x1552010c3f30212 0x54050809f100e)) (q (w 0x18c44c7856f03fa 0x5405081850042 0xc00d801d05e6 0xa9445e8728803b) (w 0x4c001801b003a 0x6e001803a8027 0x6a009c01f0025 0x7600180cf0f2e))) (q (q (w 0x26405f81331339 0x7f4001817b002a 0xc00e801b02ae 0x540e4401d8026) (w 0x199c06a85c88043 0x7404e85bd0242 0x4c0bd8003002a 0xb2c02c8148803b)) (q (w 0xff400d40278002 0x14aa01ac0210057 0xaaa01cc77d0912 0x10c4c882cb14ce) (w 0x172401c835f0002 0x1df401580350b7a 0x4c00a8057003a 0xc8422786d0803b)))) (q (q (q (w 0x77c10686a48057 0x9ec403805f006b 0x740c78013019e 0x1400940398002) (w 0x63c01c8003006e 0x84002c001003a 0xd0c04c87028043 0x111426140398002)) (q (w 0xe42e4403b89ee 0x16f426c80150426 0x1600a8021000a 0x4843be84010c9d) (w 0x201c0844021806e 0x61409084010aa2 0x1401b877d013e 0x1401081fd0006))) (q (q (w 0x33402640398006 0x27c00d8a030506 0x1df400180150132 0x6e00082a514ba) (w 0x7f400280030041 0x7401c80050036 0x100412d40138026 0x4c0c7877d0b7e)) (q (w 0x7400a8003000a 0x4237801f0002 0xc0ec80ec800b 0x36a009c005002a) (w 0x6e00a80050006 0x27c2a4880703d9 0x7600280150b6e 0x52415886c30631))))) (q (q (q (q (w 0x1524403801d0086 0x17940bd85b7013e 0x174c00d84010efa 0x1400a80130006) (w 0xac406b401d8002 0x7402280430292 0x10042f2877d02f6 0x5400185d30036)) (q (w 0xe0008013000a 0xc012880701e9 0xe000846f000a 0x1632002c6a50ef9) (w 0x1604293858706b2 0xc5c001812c8027 0x4a00dc037002e 0x161c1fb877d0546))) (q (q (w 0x77c1008470803b 0x1df40bd822b0452 0x75a010c5830802 0x962c6806502f6) (w 0x8c01589d30a85 0x1604138855d0012 0x162a004c0030af6 0x8401280090022)) (q (w 0x63c001801d0b1a 0xcf400d812112ee 0x1632004c0010006 0x10ac2ae8345026e) (w 0x5ec1148201041a 0x2402b86b907fa 0x15ec19e801b0242 0x542bc80030b02)))) (q (q (q (w 0xc13640098006 0x1afc093401b88ca 0x760048003002a 0x119400181ad0515) (w 0xea011c0090043 0x9c43be855d020a 0x25dc2c586ff0806 0x15ec2bf858d0b02)) (q (w 0x8ca012c4650006 0x11943008a2d00de 0x2401280308073 0xeac4c940258046) (w 0x7600e8023004a 0x540ad83b30051 0x8e00e80090006 0x9600480030ee1))) (q (q (w 0x198400183b30059 0x740048023004a 0x540ad81208013 0x540048578803b) (w 0x26001857d0006 0x13c170810d04bd 0x1e44bd40238b16 0x34c22a80ef00ea)) (q (w 0x9dc3c88293136e 0x5c12a80550dbe 0xfdc3be810f041a 0x42c383f30b06) (w 0x16344bb802303f2 0x161c0c285810036 0x15f400480030af6 0xd341d3401b8006)))))))) (q (q (q (q (q (q (w 0x119400182568047 0x8a00dc01b091e 0x6c010402387c2 0x161a00dc001031e) (w 0x43c00940218046 0x15ec2c680210aba 0x6c02b80090006 0x1b4001801c8027)) (q (w 0x97c368401b8006 0x540ad858b0dfe 0x2408680350a86 0x160c200877d0026) (w 0x6200ec0030036 0x742ae8205022a 0x163425b857b030a 0x1004009877d02f6))) (q (q (w 0x54001801b0b06 0x162a00cc001031e 0x1c342c6815b0056 0x442bf401d8a86) (w 0x74032877d0806 0x4c0048015021a 0x6e00180190036 0x6c2ae81770b01)) (q (w 0x163400c870d030a 0x48200cc0030af6 0x6400189a90d02 0x4189401b806e) (w 0x8600082a6803b 0x1f1a011c0010d41 0x41b440258002 0xae00087a28053)))) (q (q (q (w 0x442016c00106a1 0xd4c2ae40018002 0x150c42785808063 0x162c0348031021a) (w 0xc00d858d0012 0x214009801b0022 0x27bc001857b020e 0x1df2004c0130032)) (q (w 0x4ac3be4013828a 0x6e0b8877c8033 0x1df2018c1730ef9 0x4a43be40358286) (w 0xee0b5877c806f 0x1df201ec1670ef9 0x27a43be40478b3a 0x13e0ac896e809b))) (q (q (w 0x1df2028c7750ef9 0x5641e540598cba 0x17639d877c80b7 0x1df202fc1410ef9) (w 0x5640564063888e 0x19e0ac8a4680cb 0x22013c0270ef9 0xc00a8579003e)) (q (w 0x2604080268007 0x9e02a8245011d 0xa02ac1930005 0x82c0014069840e) (w 0x1b624f800280d7 0xa009c0130005 0x7ec001406f83ea 0x1ee0fb800280e7))))) (q (q (q (q (w 0xa03fc1ef0005 0xa440014035806a 0xae01580028107 0xa042c9590005) (w 0x247c001408d8f3e 0x2462d08002811f 0xa029c0530005 0x17c001405d80ba)) (q (w 0xe075800280bf 0xd9c536805d0385 0x1d4202ec083080e 0x174090879700a6) (w 0x24e333802b13de 0x24c0ef80690009 0x182002c01500ba 0xf3c002405d80de))) (q (q (w 0x123c073802b03d2 0x20c037c11d0056 0x10406980968127 0x1bd416187110502) (w 0xd400980050012 0xe2004c073005e 0x15c090881707f6 0x1074004848f023a)) (q (w 0x1640268073005e 0x24c045813100d2 0xec00040098026 0x7a4009825511ce) (w 0x1ea000c0050026 0x24a004c00900d2 0x260418009009a 0x14c2c6402f80ba)))) (q (q (q (w 0x28c02180770b02 0xbc037802b0186 0x7c03781310012 0xc03040098106) (w 0x2600a8008805f 0x1c423b80790365 0x7a41cb8055003a 0x24030807f0026)) (q (w 0xbec0434039800a 0xe4c23f84830362 0x1400480550072 0xe5c23b80288073) (w 0x1400981e908b6 0xe4c05e40298012 0xe403a81b30052 0x14030807f00aa))) (q (q (w 0x25d400e40298012 0xbec39c401d872e 0x76043801d0726 0xb61cb89750059) (w 0x74016839304c5 0x15401a80290352 0x24002801303d2 0xa600980e6803b)) (q (w 0x16f2016c013091e 0x29a42e085c90112 0x86c2dd403588ca 0x10c01484650b86) (w 0x741ce801b049a 0x17c24780010d6e 0x6002801303d2 0x401e80270011)))))) (q (q (q (q (q (w 0x7442de4001800a 0x119400dc5c30b92 0x12000c001005a 0x4e00981e900a2) (w 0x174009801f0001 0x8f40df80b08003 0x1404880030027 0x24ec15d40038002)) (q (w 0x69c0d78481062e 0xc02a807b00d6 0x482001c0010012 0x344240401d806a) (w 0x1ac03d81a5033e 0x1b435b84070012 0x9e00180010122 0xd4048806d0095))) (q (q (w 0xc048806d004e 0x115400940038002 0xc002802b03d2 0x1adc046801c8027) (w 0xc20380130056 0xc401788f88007 0x7c00140138032 0x20c00280010026)) (q (w 0x6940cf89968003 0x4406c828c8007 0xc5c001807b011a 0x1a8c490889f0102) (w 0x7a404280630032 0x20c1d5802b00c2 0x600280090002 0xdc00481d5011d)))) (q (q (q (w 0x922000c0050002 0x101c53680010056 0x119414780008007 0x16a002c02b091e) (w 0x14000802b03d2 0x4740c340058006 0xac0f4801b009e 0x121c00180010b76)) (q (w 0x84c00b80050b92 0x7c00a8003000a 0xc5c17b40018106 0x1600380008007) (w 0x2003c23f0001 0x8d400040098472 0x4e12180008023 0x2005c00b0001))) (q (q (w 0x8dc000400d801a 0x14006800e802f 0xc2f7400f8016 0x6d400f80df007e) (w 0x177c0598001056e 0x2c00680010a12 0x3740004003800a 0x16d401280668033)) (q (w 0x4c00380110002 0x11c32f40078012 0x179c00c81868013 0xcf400185df000e) (w 0x9e401140078002 0x4e000801f0afa 0x177c02180490011 0x3c00280010006))))) (q (q (q (w 0x42be80070026 0xc03280008007 0x179c00a805a800f 0x142419e820f0032) (w 0xbc001800b000e 0x16002800d0002 0x5c00882d50005 0xc0088020800f)) (q (w 0x15f40004009802e 0x3602180068017 0x1c001800500f9 0x1615880088007) (w 0x87c02283171485 0x3400580010066 0x3000a 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u208 := (R u136 Z3393 136)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2577777 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1500,(R u63 Z2824 63),Z4112⟩,⟨(R u65 Z449 65),(R Z1903 u109 109),(R (R Z3120 u123 123) u128 128),(R u65 Z449 65)⟩,⟨Z782,(R u107 Z2203 107),Z3642,Z782⟩,⟨(R (R Z1231 u84 84) u86 86),(R u34 (R u18 Z2557 18) 34),(R (R Z3971 u79 79) u109 109),(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1649 96),(R Z2911 u128 128),Z4156⟩,⟨Z524,(R Z1979 u167 167),(R (R Z3175 u109 109) u126 126),Z524⟩,⟨Z922,(R u48 Z2242 48),Z3868,Z922⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2652,Z4020,(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u98 Z1731 98),Z2958,(R (R Z296 u66 66) u86 86)⟩,⟨Z615,Z2034,(R u63 Z3245 63),Z615⟩,⟨Z1044,(R u48 Z2331 48),Z3918,Z1044⟩,⟨Z1375,(R Z2724 u181 181),Z4045,Z1375⟩⟩,⟨⟨Z387,(R u34 Z1815 34),(R u63 Z3025 63),Z387⟩,⟨Z701,(R u107 Z2094 107),Z3417,Z701⟩,⟨(R Z1154 u151 151),(R u63 Z2402 63),Z3944,(R Z1154 u151 151)⟩,⟨(R u90 Z1436 90),Z2755,(R Z4083 u109 109),(R u90 Z1436 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1529 96),Z2862,(R Z4128 u109 109)⟩,⟨Z459,(R u98 Z1936 98),(R u63 Z3126 63),Z459⟩,⟨(R u48 Z792 48),(R u107 Z2211 107),Z3756,(R u48 Z792 48)⟩,⟨(R Z1259 u26 26),(R Z2615 u179 179),(R Z3978 u79 79),(R Z1259 u26 26)⟩⟩,⟨⟨Z194,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z2933 u185 185),Z4160⟩,⟨(R u107 Z547 107),(R Z2007 u119 119),(R Z3200 u190 190),(R u107 Z547 107)⟩,⟨Z961,(R u107 Z2258 107),Z3900,Z961⟩,⟨(R u90 (R u82 Z1328 82) 90),Z2673,Z4026,(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨Z309,(R u98 Z1739 98),(R Z2962 u123 123),Z309⟩,⟨Z628,Z2044,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z628⟩,⟨Z1069,(R u48 Z2341 48),Z3924,Z1069⟩,⟨(R (R Z1392 u95 95) u123 123),Z2735,(R Z4049 u126 126),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z403,(R u98 Z1829 98),Z3071,Z403⟩,⟨Z719,(R u34 Z2137 34),Z3496,Z719⟩,⟨Z1161,(R (R u48 Z2458 48) u176 176),(R Z3951 u109 109),Z1161⟩,⟨(R Z1470 u157 157),Z2782,Z4094,(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u63 Z1568 63),(R Z2884 u184 184),(R (R Z4132 u109 109) u126 126)⟩,⟨(R u90 Z497 90),(R u98 Z1943 98),(R u63 Z3136 63),(R u90 Z497 90)⟩,⟨(R u96 Z820 96),(R (R u107 Z2220 107) u123 123),Z3800,(R u96 Z820 96)⟩,⟨(R u90 Z1265 90),Z2624,Z3993,(R u90 Z1265 90)⟩⟩,⟨⟨(R u65 Z227 65),(R u34 (R u1 Z1668 1) 34),Z2943,(R Z4164 u126 126)⟩,⟨(R Z559 u79 79),Z2011,(R u63 Z3234 63),(R Z559 u79 79)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z2275 u112 112),Z3906,(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z2690,Z4031,(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨Z320,(R u107 Z1777 107),(R Z2989 u26 26),Z320⟩,⟨Z650,(R Z2059 u112 112),(R u63 Z3269 63),Z650⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R (R Z2378 u109 109) u112 112) u126 126),Z3934,(R (R Z1074 u81 81) u86 86)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z2745,Z4057,(R u96 (R u90 Z1421 90) 96)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1841 98),(R Z3093 u188 188),(R u1 Z424 1)⟩,⟨Z723,(R u98 Z2152 98),Z3561,Z723⟩,⟨(R (R Z1180 u95 95) u119 119),Z2499,Z3958,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1490,(R u63 Z2808 63),(R Z4101 u126 126),Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u63 Z1573 63),(R (R Z2906 u119 119) u128 128),(R Z4151 u126 126)⟩,⟨Z512,(R u98 Z1950 98),(R u63 Z3140 63),Z512⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2235 48),Z3848,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1274,(R (R Z2642 u119 119) u123 123),Z4013,Z1274⟩⟩,⟨⟨(R u65 Z237 65),(R u98 (R u65 Z1694 65) 98),Z2947,(R u65 Z237 65)⟩,⟨Z596,(R u48 Z2020 48),(R u63 Z3240 63),Z596⟩,⟨Z1023,(R Z2299 u173 173),Z3914,Z1023⟩,⟨(R Z1364 u155 155),Z2700,Z4037,(R Z1364 u155 155)⟩⟩,⟨⟨Z336,Z1791,(R u90 Z3001 90),Z336⟩,⟨(R (R Z668 u79 79) u109 109),Z2064,Z3318,(R (R Z668 u79 79) u109 109)⟩,⟨Z1129,(R u63 (R u48 Z2390 48) 63),Z3938,Z1129⟩,⟨(R u96 Z1427 96),(R Z2749 u119 119),Z4062,(R u96 Z1427 96)⟩⟩,⟨⟨(R u65 Z441 65),Z1882,Z3113,(R u65 Z441 65)⟩,⟨(R Z749 u143 143),(R u107 Z2197 107),Z3635,(R Z749 u143 143)⟩,⟨(R u96 Z1216 96),(R (R Z2537 u81 81) u114 114),(R Z3964 u79 79),(R u96 Z1216 96)⟩,⟨(R Z1495 u95 95),(R u63 Z2817 63),Z4108,(R Z1495 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1509,(R u63 Z2826 63),(R Z4113 u126 126)⟩,⟨(R u65 Z450 65),Z1905,(R (R Z3122 u123 123) u128 128),(R u65 Z450 65)⟩,⟨(R u48 Z784 48),(R u107 Z2205 107),Z3691,(R u48 Z784 48)⟩,⟨Z1235,(R u34 (R u18 Z2560 18) 34),(R Z3975 u79 79),Z1235⟩⟩,⟨⟨Z185,(R u96 (R Z1653 u95 95) 96),Z2912,(R Z4157 u126 126)⟩,⟨Z529,(R Z1982 u167 167),Z3194,Z529⟩,⟨Z934,(R u107 Z2252 107),Z3895,Z934⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2664,Z4021,(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨Z300,(R u98 Z1732 98),(R Z2959 u123 123),Z300⟩,⟨Z618,Z2040,(R u63 Z3246 63),Z618⟩,⟨Z1063,(R u48 Z2332 48),(R Z3919 u79 79),Z1063⟩,⟨Z1381,(R Z2726 u181 181),Z4046,Z1381⟩⟩,⟨⟨Z399,(R u98 Z1826 98),(R u63 Z3029 63),Z399⟩,⟨Z710,(R u107 Z2106 107),Z3418,Z710⟩,⟨(R Z1155 u151 151),(R u127 (R u107 Z2425 107) 127),Z3945,(R Z1155 u151 151)⟩,⟨(R u96 Z1439 96),Z2761,(R Z4084 u109 109),(R u96 Z1439 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u90 Z1532 90),(R Z2880 u184 184),(R Z4129 u109 109)⟩,⟨(R (R Z484 u2 2) u26 26),(R u98 Z1937 98),(R u63 Z3127 63),(R (R Z484 u2 2) u26 26)⟩,⟨(R u48 Z795 48),(R u107 Z2214 107),Z3767,(R u48 Z795 48)⟩,⟨(R Z1260 u26 26),(R Z2616 u179 179),(R Z3979 u79 79),(R Z1260 u26 26)⟩⟩,⟨⟨(R u65 Z221 65),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z2934 u185 185),(R Z4161 u126 126)⟩,⟨(R u107 Z548 107),(R Z2008 u119 119),(R Z3201 u190 190),(R u107 Z548 107)⟩,⟨Z962,(R u107 Z2259 107),Z3901,Z962⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2678,Z4028,(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨Z310,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2964 u123 123),Z310⟩,⟨Z631,Z2047,(R u63 Z3265 63),Z631⟩,⟨(R (R Z1070 u81 81) u86 86),(R u48 Z2343 48),Z3927,(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2736,Z4052,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z404,(R u98 Z1836 98),Z3073,Z404⟩,⟨Z720,(R u98 Z2145 98),Z3525,Z720⟩,⟨Z1167,(R (R u48 Z2459 48) u176 176),Z3955,Z1167⟩,⟨(R Z1471 u157 157),(R (R (R Z2801 u86 86) u114 114) u126 126),Z4096,(R Z1471 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u63 Z1569 63),Z2897,Z4141⟩,⟨Z498,(R u98 Z1944 98),(R u63 Z3137 63),Z498⟩,⟨(R (R Z825 u79 79) u112 112),(R (R u107 Z2221 107) u123 123),Z3813,(R (R Z825 u79 79) u112 112)⟩,⟨(R u90 Z1267 90),Z2630,Z4005,(R u90 Z1267 90)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 (R u1 Z1669 1) 34),Z2944,Z4165⟩,⟨Z565,(R u48 Z2013 48),(R u63 Z3236 63),Z565⟩,⟨(R (R Z967 u81 81) u84 84),Z2285,(R Z3908 u109 109),(R (R Z967 u81 81) u84 84)⟩,⟨(R u90 Z1337 90),(R (R Z2696 u84 84) u114 114),Z4032,(R u90 Z1337 90)⟩⟩,⟨⟨Z329,(R u107 Z1780 107),(R Z2990 u26 26),Z329⟩,⟨Z652,(R Z2061 u112 112),(R u63 (R u48 Z3270 48) 63),Z652⟩,⟨(R Z1075 u81 81),(R (R (R Z2379 u109 109) u112 112) u126 126),Z3935,(R Z1075 u81 81)⟩,⟨(R u90 Z1423 90),Z2746,Z4059,(R u90 Z1423 90)⟩⟩,⟨⟨(R u1 Z426 1),Z1852,(R Z3094 u188 188),(R u1 Z426 1)⟩,⟨(R Z746 u143 143),(R u98 Z2154 98),Z3613,(R Z746 u143 143)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2511,Z3959,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1491,(R u63 Z2811 63),(R Z4102 u126 126),Z1491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 Z1643 96),(R (R Z2907 u119 119) u128 128),Z4153⟩,⟨Z513,Z1955,(R u127 Z3161 127),Z513⟩,⟨(R u18 Z890 18),(R u48 Z2236 48),Z3849,(R u18 Z890 18)⟩,⟨Z1277,(R (R Z2645 u119 119) u123 123),(R Z4015 u126 126),Z1277⟩⟩,⟨⟨(R u65 Z238 65),(R u98 (R u65 Z1695 65) 98),Z2955,(R u65 Z238 65)⟩,⟨Z598,Z2021,(R u63 Z3241 63),Z598⟩,⟨Z1027,(R Z2300 u173 173),Z3915,Z1027⟩,⟨(R Z1366 u155 155),Z2703,Z4038,(R Z1366 u155 155)⟩⟩,⟨⟨Z342,(R u107 Z1792 107),(R u90 Z3007 90),Z342⟩,⟨(R (R Z670 u79 79) u109 109),Z2070,Z3327,(R (R Z670 u79 79) u109 109)⟩,⟨(R Z1151 u151 151),(R u63 (R u48 Z2392 48) 63),(R Z3939 u126 126),(R Z1151 u151 151)⟩,⟨Z1430,(R Z2750 u119 119),Z4063,Z1430⟩⟩,⟨⟨(R u65 Z443 65),Z1888,Z3117,(R u65 Z443 65)⟩,⟨Z777,(R u107 Z2198 107),Z3637,Z777⟩,⟨(R u96 Z1217 96),(R (R Z2538 u81 81) u114 114),(R Z3965 u79 79),(R u96 Z1217 96)⟩,⟨(R Z1496 u95 95),(R u63 Z2820 63),Z4109,(R Z1496 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1510,Z2829,(R Z4125 u109 109)⟩,⟨(R u65 Z452 65),(R u34 Z1922 34),Z3124,(R u65 Z452 65)⟩,⟨(R u48 Z786 48),(R u107 Z2207 107),Z3697,(R u48 Z786 48)⟩,⟨Z1248,(R u34 (R u18 Z2561 18) 34),(R Z3976 u79 79),Z1248⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2919,Z4158⟩,⟨(R u107 Z542 107),(R Z1983 u167 167),(R Z3198 u190 190),(R u107 Z542 107)⟩,⟨Z935,(R u107 Z2253 107),Z3896,Z935⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2665,Z4022,(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨Z302,(R u98 Z1735 98),(R Z2960 u123 123),Z302⟩,⟨Z621,Z2041,(R (R u63 Z3247 63) u191 191),Z621⟩,⟨Z1064,(R u48 Z2333 48),Z3922,Z1064⟩,⟨(R (R Z1389 u95 95) u123 123),Z2731,Z4047,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z401,(R u98 Z1827 98),(R u63 Z3031 63),Z401⟩,⟨Z713,(R Z2115 u109 109),Z3488,Z713⟩,⟨Z1156,(R u48 Z2446 48),Z3948,Z1156⟩,⟨Z1447,Z2776,Z4091,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 (R u90 Z1538 90) 96),(R Z2881 u184 184),(R Z4130 u109 109)⟩,⟨(R u90 Z488 90),(R u98 Z1938 98),(R u63 Z3128 63),(R u90 Z488 90)⟩,⟨(R u96 Z815 96),(R (R u107 Z2217 107) u123 123),Z3774,(R u96 Z815 96)⟩,⟨(R u90 Z1262 90),(R Z2620 u179 179),(R (R Z3980 u79 79) u126 126),(R u90 Z1262 90)⟩⟩,⟨⟨(R u65 Z225 65),(R u34 (R u1 Z1663 1) 34),(R Z2935 u185 185),Z4162⟩,⟨(R u107 Z554 107),(R Z2009 u119 119),(R u63 Z3232 63),(R u107 Z554 107)⟩,⟨Z963,Z2265,Z3902,Z963⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2679,Z4029,(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨Z315,Z1746,Z2965,Z315⟩,⟨Z633,Z2053,(R u63 Z3266 63),Z633⟩,⟨(R (R Z1071 u81 81) u86 86),(R u48 Z2345 48),Z3928,(R (R Z1071 u81 81) u86 86)⟩,⟨Z1394,Z2743,Z4053,Z1394⟩⟩,⟨⟨Z405,(R u98 Z1837 98),Z3074,Z405⟩,⟨Z721,(R u98 Z2148 98),Z3553,Z721⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R u48 Z2460 48) u176 176),Z3956,(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1473 u157 157),(R (R (R Z2804 u86 86) u114 114) u126 126),Z4098,(R Z1473 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u63 Z1571 63),Z2898,Z4143⟩,⟨(R u90 Z501 90),(R u98 Z1948 98),(R u63 Z3138 63),(R u90 Z501 90)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R u107 Z2222 107) u123 123),Z3820,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u90 Z1268 90),Z2636,Z4007,(R u90 Z1268 90)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 (R u65 Z1689 65) 98),Z2945,(R Z4166 u126 126)⟩,⟨(R Z588 u140 140),(R u48 Z2016 48),(R u63 Z3237 63),(R Z588 u140 140)⟩,⟨(R Z969 u81 81),Z2296,Z3912,(R Z969 u81 81)⟩,⟨Z1341,(R (R Z2697 u84 84) u114 114),(R Z4033 u126 126),Z1341⟩⟩,⟨⟨Z330,(R u107 Z1789 107),Z2994,Z330⟩,⟨(R (R Z666 u79 79) u109 109),(R Z2062 u112 112),(R u63 (R u48 Z3272 48) 63),(R (R Z666 u79 79) u109 109)⟩,⟨(R u18 Z1081 18),Z2382,Z3936,(R u18 Z1081 18)⟩,⟨(R u90 Z1424 90),(R Z2747 u119 119),Z4060,(R u90 Z1424 90)⟩⟩,⟨⟨(R u65 Z434 65),Z1866,(R Z3096 u188 188),(R u65 Z434 65)⟩,⟨(R Z747 u143 143),(R u98 Z2157 98),Z3632,(R Z747 u143 143)⟩,⟨Z1182,Z2512,(R Z3960 u126 126),Z1182⟩,⟨Z1493,(R u63 Z2814 63),(R Z4104 u109 109),Z1493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u96 Z1644 96),(R (R Z2909 u119 119) u128 128),Z4154⟩,⟨Z517,Z1958,(R u127 Z3163 127),Z517⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u48 Z2240 48),Z3854,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨Z1280,(R (R Z2646 u119 119) u123 123),Z4017,Z1280⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R Z1729 u2 2) 34),Z2956,(R u65 Z239 65)⟩,⟨Z611,(R u48 Z2029 48),(R u63 Z3243 63),Z611⟩,⟨Z1038,Z2329,Z3916,Z1038⟩,⟨(R Z1367 u155 155),(R Z2721 u181 181),(R Z4040 u109 109),(R Z1367 u155 155)⟩⟩,⟨⟨Z345,Z1795,(R u63 Z3019 63),Z345⟩,⟨Z671,(R Z2088 u43 43),Z3328,Z671⟩,⟨(R Z1152 u151 151),(R u63 Z2396 63),(R Z3940 u79 79),(R Z1152 u151 151)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R Z2752 u119 119),(R Z4064 u126 126),(R u96 (R u90 Z1432 90) 96)⟩⟩,⟨⟨(R u65 Z446 65),Z1894,(R (R Z3118 u123 123) u128 128),(R u65 Z446 65)⟩,⟨Z778,(R u107 Z2200 107),Z3639,Z778⟩,⟨Z1218,(R (R Z2539 u81 81) u114 114),(R Z3968 u79 79),Z1218⟩,⟨(R Z1497 u95 95),(R u63 Z2821 63),Z4110,(R Z1497 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u96 (R u90 Z1527 90) 96),Z2859,(R Z4127 u109 109)⟩,⟨Z455,(R u98 Z1932 98),(R u63 Z3125 63),Z455⟩,⟨(R u48 Z790 48),(R u107 Z2209 107),Z3703,(R u48 Z790 48)⟩,⟨Z1251,Z2594,(R Z3977 u79 79),Z1251⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R u96 (R Z1655 u95 95) 96) u128 128),Z2922,Z4159⟩,⟨Z546,(R Z2005 u119 119),(R Z3199 u190 190),Z546⟩,⟨Z960,(R u107 Z2257 107),(R Z3897 u79 79),Z960⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2671,(R Z4024 u109 109),(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨Z308,(R u98 Z1736 98),(R Z2961 u123 123),Z308⟩,⟨Z622,Z2043,(R u127 Z3255 127),Z622⟩,⟨Z1065,Z2339,Z3923,Z1065⟩,⟨(R (R Z1390 u95 95) u123 123),Z2732,Z4048,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z402,(R u98 Z1828 98),(R u63 Z3036 63),Z402⟩,⟨Z718,(R u34 Z2125 34),Z3495,Z718⟩,⟨Z1158,(R (R u48 Z2456 48) u176 176),Z3949,Z1158⟩,⟨(R Z1469 u157 157),Z2778,Z4092,(R Z1469 u157 157)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u63 Z1566 63),(R Z2883 u184 184),(R Z4131 u109 109)⟩,⟨(R u90 Z491 90),(R u98 Z1942 98),(R u63 Z3135 63),(R u90 Z491 90)⟩,⟨(R u96 Z817 96),(R (R u107 Z2219 107) u123 123),Z3794,(R u96 Z817 96)⟩,⟨(R u90 Z1264 90),Z2623,Z3985,(R u90 Z1264 90)⟩⟩,⟨⟨(R u65 Z226 65),(R u34 (R u1 Z1666 1) 34),(R Z2938 u185 185),Z4163⟩,⟨(R u107 Z558 107),(R Z2010 u119 119),(R u63 Z3233 63),(R u107 Z558 107)⟩,⟨(R (R Z964 u81 81) u84 84),Z2269,Z3905,(R (R Z964 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z2681,Z4030,(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨Z318,(R Z1770 u43 43),Z2966,Z318⟩,⟨Z634,Z2056,(R u63 (R u48 Z3267 48) 63),Z634⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R (R Z2376 u109 109) u112 112) u126 126),(R Z3930 u109 109),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1404,Z2744,(R Z4055 u109 109),Z1404⟩⟩,⟨⟨(R u1 Z414 1),(R u98 Z1839 98),Z3079,(R u1 Z414 1)⟩,⟨Z722,(R u98 Z2151 98),Z3560,Z722⟩,⟨(R (R Z1179 u95 95) u119 119),Z2488,Z3957,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1482,(R (R (R Z2805 u86 86) u114 114) u126 126),Z4100,Z1482⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u63 Z1572 63),Z2904,Z4145⟩,⟨(R u90 Z504 90),(R u98 Z1949 98),(R u63 Z3139 63),(R u90 Z504 90)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2223,Z3823,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1273,(R (R Z2641 u119 119) u123 123),Z4009,Z1273⟩⟩,⟨⟨(R u65 Z233 65),(R u98 (R u65 Z1692 65) 98),Z2946,(R Z4167 u126 126)⟩,⟨(R Z590 u140 140),(R u48 Z2019 48),(R u63 Z3238 63),(R Z590 u140 140)⟩,⟨(R u18 Z985 18),(R Z2297 u173 173),Z3913,(R u18 Z985 18)⟩,⟨(R Z1363 u155 155),(R (R Z2699 u84 84) u114 114),Z4034,(R Z1363 u155 155)⟩⟩,⟨⟨Z333,(R u107 Z1790 107),(R u90 Z2995 90),Z333⟩,⟨(R (R Z667 u79 79) u109 109),(R Z2063 u112 112),Z3317,(R (R Z667 u79 79) u109 109)⟩,⟨(R u18 Z1094 18),(R u63 (R u48 Z2385 48) 63),Z3937,(R u18 Z1094 18)⟩,⟨(R u96 Z1426 96),(R Z2748 u119 119),Z4061,(R u96 Z1426 96)⟩⟩,⟨⟨(R u65 Z437 65),Z1881,Z3111,(R u65 Z437 65)⟩,⟨(R Z748 u143 143),(R u98 Z2160 98),Z3633,(R Z748 u143 143)⟩,⟨Z1192,Z2525,(R Z3963 u79 79),Z1192⟩,⟨(R Z1494 u95 95),(R u63 Z2815 63),Z4106,(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u96 Z1646 96),(R (R Z2910 u119 119) u128 128),Z4155⟩,⟨Z518,Z1961,(R u127 Z3165 127),Z518⟩,⟨Z917,(R u48 Z2241 48),Z3866,Z917⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2647,Z4018,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨Z288,(R u98 Z1730 98),Z2957,Z288⟩,⟨Z614,(R u48 Z2031 48),(R u63 Z3244 63),Z614⟩,⟨Z1039,(R u48 Z2330 48),(R Z3917 u126 126),Z1039⟩,⟨Z1370,(R Z2722 u181 181),Z4044,Z1370⟩⟩,⟨⟨(R Z347 u79 79),(R u34 Z1802 34),(R u63 Z3023 63),(R Z347 u79 79)⟩,⟨(R Z694 u142 142),(R u107 Z2093 107),Z3412,(R Z694 u142 142)⟩,⟨(R Z1153 u151 151),(R u63 Z2398 63),Z3943,(R Z1153 u151 151)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z2753,Z4080,(R u96 (R u90 Z1433 90) 96)⟩⟩,⟨⟨(R u65 Z447 65),(R Z1900 u109 109),(R (R Z3119 u123 123) u128 128),(R u65 Z447 65)⟩,⟨(R u48 Z781 48),(R u107 Z2201 107),Z3641,(R u48 Z781 48)⟩,⟨(R u96 Z1228 96),(R u34 (R u18 Z2551 18) 34),(R Z3969 u79 79),(R u96 Z1228 96)⟩,⟨(R Z1499 u95 95),(R u63 Z2823 63),Z4111,(R Z1499 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
