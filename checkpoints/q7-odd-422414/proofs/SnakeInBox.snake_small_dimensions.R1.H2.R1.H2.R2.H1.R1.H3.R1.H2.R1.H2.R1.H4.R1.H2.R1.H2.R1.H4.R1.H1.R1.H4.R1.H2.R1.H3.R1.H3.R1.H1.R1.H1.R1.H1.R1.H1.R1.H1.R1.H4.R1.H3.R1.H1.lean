import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2076283 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 133603213631667) (lf 1080992019110232232) (lf 16912449632)) (node (lf 3422740499) (lf 102816283967642) (lf 112434676557187076642734132) (lf 3422740499)) (node (lf 253981) (lf 6241787981) (lf 3178789) (lf 253981)) (node (lf 129204227498123) (lf 1558296054712647754) (lf 3342709) (lf 129204227498123))) (node (node (lf 13355835527) (lf 16443220149) (lf 1941613) (lf 13355835527)) (node (lf 954862087250813074) (lf 139100905971869) (lf 2039929) (lf 954862087250813074)) (node (lf 10773348927599370633250) (lf 1630351) (lf 3522875) (lf 10773348927599370633250)) (node (lf 15906250925) (lf 139103053652125) (lf 3473791) (lf 15906250925))) (node (node (lf 11476787339) (lf 100617260679318) (lf 1135039063399416012) (lf 11476787339)) (node (lf 972861642219094152) (lf 1745097) (lf 14020102025498287898684) (lf 972861642219094152)) (node (lf 127005875314855) (lf 133604958691475) (lf 3490135) (lf 127005875314855)) (node (lf 3288719405) (lf 860261) (lf 548894) (lf 3288719405))) (node (node (lf 96216999387271) (lf 136901614182553) (lf 64329148555315) (lf 96216999387271)) (node (lf 85772310036618) (lf 14564335817) (lf 3162371) (lf 85772310036618)) (node (lf 15637815465) (lf 1540279456911376406) (lf 3457383) (lf 15637815465)) (node (lf 1080961229026328744) (lf 1908841) (lf 12482953274) (lf 1080961229026328744)))) (node (node (node (lf 1204363) (lf 8929043885775664726162) (lf 59930565173323) (lf 1204363)) (node (lf 10403094675) (lf 8389107771) (lf 139104664576213) (lf 10403094675)) (node (lf 237593) (lf 14832771277) (lf 3326245) (lf 237593)) (node (lf 129205167022219) (lf 1810525) (lf 3449251) (lf 129205167022219))) (node (node (lf 7305658333200028598407) (lf 31339772796967) (lf 110016382146554406048989228) (lf 7305658333200028598407)) (node (lf 47832447049751) (lf 4094107697) (lf 13872528070709319761976) (lf 47832447049751)) (node (lf 1417385) (lf 62128917192777) (lf 3440961) (lf 1417385)) (node (lf 1433647) (lf 6510321745) (lf 9664462864) (lf 1433647))) (node (node (lf 7453250302387237781643) (lf 3825655849) (lf 1135039063399170220) (lf 7453250302387237781643)) (node (lf 972878684850651272) (lf 56630687899719) (lf 139104597278908) (lf 972878684850651272)) (node (lf 127005875298439) (lf 7852499029) (lf 3391835) (lf 127005875298439)) (node (lf 3288719377) (lf 57731273482279) (lf 827422) (lf 3288719377))) (node (node (lf 11745222791) (lf 1531963) (lf 1666395090623021106) (lf 11745222791)) (node (lf 1286173) (lf 15638012041) (lf 3293443) (lf 1286173)) (node (lf 32438747504683) (lf 66526426882133) (lf 3244397) (lf 32438747504683)) (node (lf 32439284424723) (lf 66528037642281) (lf 737366) (lf 32439284424723)))) (node (node (node (lf 1105927) (lf 4094074931) (lf 130307900334283) (lf 1105927)) (node (lf 12013723795) (lf 8389107757) (lf 139104933028021) (lf 12013723795)) (node (lf 794641) (lf 14832738445) (lf 3522863) (lf 794641)) (node (lf 1417261) (lf 53332555816989) (lf 3375485) (lf 1417261))) (node (node (lf 110511187435657) (lf 1396146674501730326) (lf 132507057873069) (lf 110511187435657)) (node (lf 83573018345606) (lf 466993) (lf 136905574121656) (lf 83573018345606)) (node (lf 1368103) (lf 14027399313) (lf 3293509) (lf 1368103)) (node (lf 1360113478899417102) (lf 106993846205060452603936802) (lf 10469720092) (lf 1360113478899417102))) (node (node (lf 112710479126669) (lf 8120639541) (lf 132507057856721) (lf 112710479126669)) (node (lf 50029859659795) (lf 13490512007) (lf 8658067569) (lf 50029859659795)) (node (lf 1384489) (lf 14295916693) (lf 3375457) (lf 1384489)) (node (lf 7583703081) (lf 128108608643271) (lf 16241279006) (lf 7583703081))) (node (node (lf 114910844559497) (lf 1414163272303001626) (lf 134156727763122) (lf 114910844559497)) (node (lf 990878240020267148) (lf 58829979607051) (lf 3482023) (lf 990878240020267148)) (node (lf 58827831894059) (lf 66526963769429) (lf 3408241) (lf 58827831894059)) (node (lf 92487031319405306755432466) (lf 132506789404873) (lf 827482) (lf 92487031319405306755432466)))) (node (node (node (lf 10134560903) (lf 12148170901) (lf 129758144512202) (lf 10134560903)) (node (lf 14161436819) (lf 139100906021045) (lf 1135043461982863540) (lf 14161436819)) (node (lf 1368227) (lf 1712327) (lf 3473719) (lf 1368227)) (node (lf 12684992683) (lf 68725987057749) (lf 3359103) (lf 12684992683))) (node (node (lf 10403029131) (lf 828762948696850582) (lf 139104396091597) (lf 10403029131)) (node (lf 1253401) (lf 811075) (lf 68727329366077) (lf 1253401)) (node (lf 100617059377319) (lf 1728595) (lf 3293511) (lf 100617059377319)) (node (lf 96768768688270) (lf 128658297348258) (lf 1335326) (lf 96768768688270))) (node (node (lf 25840603750407) (lf 101717107875993) (lf 1085497268139327664) (lf 25840603750407)) (node (lf 50031738707979) (lf 5973286983) (lf 8658034785) (lf 50031738707979)) (node (lf 11342766217) (lf 14832803989) (lf 3260771) (lf 11342766217)) (node (lf 132503030849705) (lf 127558852821190) (lf 1335392) (lf 132503030849705))) (node (node (lf 936845489248256140) (lf 102816351084699) (lf 68727597867093) (lf 936845489248256140)) (node (lf 990895282651824268) (lf 15772246155) (lf 3211535) (lf 990895282651824268)) (node (lf 96218878664843) (lf 136903761928345) (lf 3391859) (lf 96218878664843)) (node (lf 102816485367955) (lf 136905372803273) (lf 15704342624) (lf 102816485367955))))) (node (node (node (node (lf 1138823) (lf 133602945163411) (lf 1117020816129196200) (lf 16241279077)) (node (lf 3422773267) (lf 1548349) (lf 139104933028083) (lf 3422773267)) (node (lf 253977) (lf 7315529805) (lf 3227941) (lf 253977)) (node (lf 102816082649227) (lf 1558296054712647706) (lf 3252619) (lf 102816082649227))) (node (node (lf 11208417415) (lf 16443154581) (lf 68727060930667) (lf 11208417415)) (node (lf 1237015) (lf 139100905906333) (lf 13872528070710125199448) (lf 1237015)) (node (lf 1384611) (lf 114362766901390) (lf 3277117) (lf 1384611)) (node (lf 15906349229) (lf 138553297895628) (lf 3506559) (lf 15906349229))) (node (node (lf 11476885643) (lf 1515577) (lf 1135039063399415980) (lf 11476885643)) (node (lf 972878684850667668) (lf 1745101) (lf 139104664527069) (lf 972878684850667668)) (node (lf 100617059360903) (lf 14228807826) (lf 3539287) (lf 100617059360903)) (node (lf 62125695688749) (lf 893029) (lf 704542) (lf 62125695688749))) (node (node (lf 9731956871) (lf 833265998702641304) (lf 1666395641519816786) (lf 9731956871)) (node (lf 102265051635858) (lf 15638077641) (lf 3187075) (lf 102265051635858)) (node (lf 15637881001) (lf 1540278906820018198) (lf 3342697) (lf 15637881001)) (node (lf 1080961228892078224) (lf 66528037642343) (lf 12483035194) (lf 1080961228892078224)))) (node (node (node (lf 1335435) (lf 8929061900174174208146) (lf 1630362445917470794) (lf 1335435)) (node (lf 12013707411) (lf 68723570860085) (lf 139104664576181) (lf 12013707411)) (node (lf 237585) (lf 15906513101) (lf 3162411) (lf 237585)) (node (lf 6862972516324592599178) (lf 53332555817045) (lf 3539321) (lf 6862972516324592599178))) (node (node (lf 84122371432583) (lf 30239992635415) (lf 110016824868412175078228012) (lf 84122371432583)) (node (lf 47832446984199) (lf 499769) (lf 136905641238745) (lf 47832446984199)) (node (lf 1482921) (lf 16174948557) (lf 3522881) (lf 1482921)) (node (lf 26941189316623) (lf 12987084341976316444752) (lf 10200793112) (lf 26941189316623))) (node (node (lf 86321394720907) (lf 8120639543) (lf 13577380161132188991536) (lf 86321394720907)) (node (lf 1269787) (lf 56630687883271) (lf 139104060407996) (lf 1269787)) (node (lf 6715398561535624495238) (lf 14564368595) (lf 3440987) (lf 6715398561535624495238)) (node (lf 7583703087) (lf 1612345848116297766) (lf 15435874334) (lf 7583703087))) (node (node (lf 1187857) (lf 33539064487979) (lf 134706483716275) (lf 1187857)) (node (lf 86322065875085) (lf 8560262142083443769480) (lf 3326211) (lf 86322065875085)) (node (lf 58827026571307) (lf 53332287348809) (lf 3342701) (lf 58827026571307)) (node (lf 63225878470707) (lf 108807456308923179341512744) (lf 786518) (lf 63225878470707)))) (node (node (node (lf 2617368583) (lf 7852236853) (lf 130307900334251) (lf 2617368583)) (node (lf 14161207443) (lf 8389107741) (lf 136905641074869) (lf 14161207443)) (node (lf 352291) (lf 15906480269) (lf 3162419) (lf 352291)) (node (lf 7315234859) (lf 68725718605909) (lf 3391869) (lf 7315234859))) (node (node (lf 2885804043) (lf 1396146124410372118) (lf 139104127639757) (lf 2885804043)) (node (lf 100065759912082) (lf 1441222253529727024) (lf 136905573990584) (lf 100065759912082)) (node (lf 30239724216359) (lf 16174948497) (lf 3342661) (lf 30239724216359)) (node (lf 1360113478899384334) (lf 106994141352965631956762658) (lf 10469769244) (lf 1360113478899384334))) (node (node (lf 1171471) (lf 8120639529) (lf 132507057856689) (lf 1171471)) (node (lf 50029859659787) (lf 15503777927) (lf 8658067553) (lf 50029859659787)) (node (lf 3288670247) (lf 14832836821) (lf 3490145) (lf 3288670247)) (node (lf 97318524526737) (lf 128108608643239) (lf 16643981342) (lf 97318524526737))) (node (node (lf 792713258540826760) (lf 1414163272302936090) (lf 133605831098546) (lf 792713258540826760)) (node (lf 990895282651873428) (lf 12175328511995280900106) (lf 3514795) (lf 990895282651873428)) (node (lf 58827026554891) (lf 66526426865689) (lf 3457393) (lf 58827026554891)) (node (lf 102816619602099) (lf 132506789404841) (lf 16912449626) (lf 102816619602099)))) (node (node (node (lf 11208302727) (lf 16443154611) (lf 129758144512170) (lf 11208302727)) (node (lf 86321931657363) (lf 103916399599773) (lf 1117027414004367540) (lf 86321931657363)) (node (lf 1400995) (lf 1712271) (lf 3522871) (lf 1400995)) (node (lf 11611234445) (lf 68725987057741) (lf 3383707) (lf 11611234445))) (node (node (lf 11476770955) (lf 101167352135846) (lf 139104396091565) (lf 11476770955)) (node (lf 119307280507029) (lf 696393) (lf 14020102025498824900700) (lf 119307280507029)) (node (lf 96218610196615) (lf 50033618231379) (lf 3162443) (lf 96218610196615)) (node (lf 96768768655502) (lf 133056343859362) (lf 11677319198) (lf 96768768655502))) (node (node (lf 9961376916589078724614) (lf 136901614297257) (lf 132506990543024) (lf 9961376916589078724614)) (node (lf 85232590831888008332066826) (lf 7047094345) (lf 1056889) (lf 85232590831888008332066826)) (node (lf 15637749927) (lf 16443416725) (lf 3309923) (lf 15637749927)) (node (lf 132503030849681) (lf 127558852821158) (lf 11677728814) (lf 132503030849681))) (node (node (lf 936845489248256136) (lf 103366643826858) (lf 68727597867061) (lf 936845489248256136)) (node (lf 2080563215) (lf 128656552321162) (lf 3244303) (lf 2080563215)) (node (lf 129204361732267) (lf 136354006204616) (lf 3424627) (lf 129204361732267)) (node (lf 133603213615283) (lf 136905372803241) (lf 16107044960) (lf 133603213615283))))) (node (node (node (node (lf 1204359) (lf 133603213598867) (lf 1117024664621220008) (lf 1204359)) (node (lf 5570256915) (lf 4094124085) (lf 136905641320661) (lf 5570256915)) (node (lf 253969) (lf 7315628109) (lf 3260709) (lf 253969)) (node (lf 129205167055019) (lf 1558296054712582170) (lf 3375481) (lf 129205167055019))) (node (node (lf 13355901063) (lf 9002857885867424759956) (lf 68727060930637) (lf 13355901063)) (node (lf 47832447000599) (lf 1135011022429913244) (lf 13872528070710125199416) (lf 47832447000599)) (node (lf 1417379) (lf 1712209) (lf 3350935) (lf 1417379)) (node (lf 15906218125) (lf 121510263619740) (lf 3539327) (lf 15906218125))) (node (node (lf 13624369291) (lf 3825655861) (lf 1080994218401956012) (lf 13624369291)) (node (lf 7969822186296669536392) (lf 14228750536) (lf 139104597410012) (lf 7969822186296669536392)) (node (lf 127005875364007) (lf 16242073746) (lf 3293529) (lf 127005875364007)) (node (lf 3288719401) (lf 958565) (lf 737310) (lf 3288719401))) (node (node (lf 11745239183) (lf 1116994424628740264) (lf 1666395641519816754) (lf 11745239183)) (node (lf 102265051635850) (lf 15638143177) (lf 3195139) (lf 102265051635850)) (node (lf 15637749897) (lf 1777753) (lf 3391851) (lf 15637749897)) (node (lf 1466419) (lf 66527500755017) (lf 136351925076026) (lf 1466419)))) (node (node (node (lf 1335443) (lf 1482805) (lf 1630362445917470762) (lf 1335443)) (node (lf 14161191059) (lf 68723570860061) (lf 134706483601589) (lf 14161191059)) (node (lf 794653) (lf 14027432077) (lf 3440943) (lf 794653)) (node (lf 8633859947400709554314) (lf 53332555817037) (lf 3187075) (lf 8633859947400709554314))) (node (node (lf 92919001325703) (lf 1396146674501828646) (lf 139104396091627) (lf 92919001325703)) (node (lf 100615582834835) (lf 499761) (lf 136905641238713) (lf 100615582834835)) (node (lf 1482925) (lf 14027432081) (lf 3547567) (lf 1482925)) (node (lf 25841409253391) (lf 1859683) (lf 10201333784) (lf 25841409253391))) (node (node (lf 112710479093899) (lf 66524279136297) (lf 13577380161132188794928) (lf 112710479093899)) (node (lf 50029859676187) (lf 12027736542807803314182) (lf 3129472) (lf 50029859676187)) (node (lf 8486285992611741450374) (lf 14832804051) (lf 3490139) (lf 8486285992611741450374)) (node (lf 62125695688721) (lf 1612345848116068390) (lf 15704342558) (lf 62125695688721))) (node (node (lf 97316510998665) (lf 32439015923739) (lf 134156727894226) (lf 97316510998665)) (node (lf 121508719730829) (lf 1663051) (lf 3350935) (lf 121508719730829)) (node (lf 58827831877675) (lf 66526963769431) (lf 3285391) (lf 58827831877675)) (node (lf 63225610002451) (lf 108807751456828358694338600) (lf 827478) (lf 63225610002451)))) (node (node (node (lf 4764852231) (lf 12416622771) (lf 130307900137643) (lf 4764852231)) (node (lf 12013756563) (lf 95509714816837451367415836) (lf 139104664330421) (lf 12013756563)) (node (lf 417827) (lf 14027415751) (lf 3359031) (lf 417827)) (node (lf 7315365933) (lf 68725718605901) (lf 3416479) (lf 7315365933))) (node (node (lf 5033287691) (lf 101717107957911) (lf 139104127639725) (lf 5033287691)) (node (lf 100065759912070) (lf 581699) (lf 136904768684216) (lf 100065759912070)) (node (lf 30239724199943) (lf 132505178579089) (lf 3162439) (lf 30239724199943)) (node (lf 1360112928808026126) (lf 106994141370980030466244642) (lf 138548935098396) (lf 1360112928808026126))) (node (node (lf 25840603766799) (lf 101717107974297) (lf 132506990739664) (lf 25840603766799)) (node (lf 50031738740763) (lf 126457260597382) (lf 1056893) (lf 50031738740763)) (node (lf 11879653543) (lf 16443449557) (lf 3514795) (lf 11879653543)) (node (lf 132503030849709) (lf 128108608413863) (lf 16912449566) (lf 132503030849709))) (node (node (lf 936828446616682632) (lf 1414162721943142426) (lf 2007157) (lf 936828446616682632)) (node (lf 990895282651873420) (lf 15772262603) (lf 3547567) (lf 990895282651873420)) (node (lf 90068884532266470469812234) (lf 103972048137830297449857048) (lf 3482023) (lf 90068884532266470469812234)) (node (lf 100617462112403) (lf 136904835915977) (lf 827488) (lf 100617462112403)))) (node (node (node (lf 10134610055) (lf 12685090997) (lf 129758144315562) (lf 10134610055)) (node (lf 99516339658901) (lf 139100906021037) (lf 1135041812513849524) (lf 99516339658901)) (node (lf 1466531) (lf 13624729743) (lf 3359035) (lf 1466531)) (node (lf 15906218155) (lf 68725987057693) (lf 3408255) (lf 15906218155))) (node (node (lf 13624254603) (lf 101167352135830) (lf 132507057627309) (lf 13624254603)) (node (lf 101715094462601) (lf 11953940565911115726914) (lf 14020102025498824900668) (lf 101715094462601)) (node (lf 127005338443943) (lf 63228026216531) (lf 3293515) (lf 127005338443943)) (node (lf 96218677297294) (lf 133056612294818) (lf 12214255646) (lf 96218677297294))) (node (node (lf 96216999387275) (lf 136901614297241) (lf 132506722107568) (lf 96216999387275)) (node (lf 102814874558611) (lf 7047159881) (lf 1056881) (lf 102814874558611)) (node (lf 12416589993) (lf 1540279456911474758) (lf 3342691) (lf 12416589993)) (node (lf 132503030833297) (lf 127558852591782) (lf 12214550582) (lf 132503030833297))) (node (node (lf 936845489248239752) (lf 103366643826842) (lf 112434528969722038816768052) (lf 936845489248239752)) (node (lf 1288046537603203086) (lf 1679437) (lf 3162395) (lf 1288046537603203086)) (node (lf 102815948431499) (lf 119311240331416) (lf 3277173) (lf 102815948431499)) (node (lf 133602810945683) (lf 132506789159081) (lf 16241279072) (lf 133602810945683))))) (node (node (node (node (lf 1335431) (lf 6863008549520194945170) (lf 1925227) (lf 1335431)) (node (lf 10134659219) (lf 4094124077) (lf 136905641320629) (lf 10134659219)) (node (lf 794655) (lf 15906480331) (lf 3309861) (lf 794655)) (node (lf 129204361715851) (lf 1558295504352788506) (lf 3424633) (lf 129204361715851))) (node (node (lf 13356032135) (lf 1499191) (lf 68727060930605) (lf 13356032135)) (node (lf 47832446984211) (lf 1135011022429847708) (lf 13872528070710125068344) (lf 47832446984211)) (node (lf 1482915) (lf 62128917192781) (lf 3375425) (lf 1482915)) (node (lf 8707709976289488486540) (lf 6510321753) (lf 9663922192) (lf 8707709976289488486540))) (node (node (lf 13624500363) (lf 66524279136309) (lf 1135037413930401964) (lf 13624500363)) (node (lf 972878684850667656) (lf 1630279) (lf 139104597409980) (lf 972878684850667656)) (node (lf 127005338427527) (lf 7852466261) (lf 3359067) (lf 127005338427527)) (node (lf 62125695688745) (lf 1892455) (lf 786462) (lf 62125695688745))) (node (node (lf 11745222795) (lf 1116994424494424216) (lf 1666395641519685682) (lf 11745222795)) (node (lf 102264984453258) (lf 14564270217) (lf 3227907) (lf 102264984453258)) (node (lf 1400875) (lf 53332287348821) (lf 3457387) (lf 1400875)) (node (lf 32439284441139) (lf 66528037642313) (lf 786499) (lf 32439284441139)))) (node (node (node (lf 89070240874630) (lf 3825639475) (lf 1630362445917274154) (lf 89070240874630)) (node (lf 10403111059) (lf 8389107765) (lf 139104933028053) (lf 10403111059)) (node (lf 794649) (lf 15906611405) (lf 3457327) (lf 794649)) (node (lf 8633913990596238000266) (lf 68725987057755) (lf 3219847) (lf 8633913990596238000266))) (node (node (lf 92919001391241) (lf 1396146674501828630) (lf 132507057873101) (lf 92919001391241)) (node (lf 100615582834823) (lf 1056829) (lf 136905574121688) (lf 100615582834823)) (node (lf 98967590600866) (lf 16174948553) (lf 3178821) (lf 98967590600866)) (node (lf 1360113478899417126) (lf 63229100089443) (lf 10469228572) (lf 1360113478899417126))) (node (node (lf 95118293082253) (lf 66524279136281) (lf 13577380161131920359472) (lf 95118293082253)) (node (lf 50031738724379) (lf 15503794375) (lf 8658067577) (lf 50031738724379)) (node (lf 8486322021408760414342) (lf 16443416787) (lf 3318163) (lf 8486322021408760414342)) (node (lf 7583703085) (lf 1612345298024710182) (lf 16107044894) (lf 7583703085))) (node (node (lf 114910844559501) (lf 1414163272303001642) (lf 134156727894194) (lf 114910844559501)) (node (lf 846763051944411276) (lf 58829979623499) (lf 3449251) (lf 846763051944411276)) (node (lf 32438747488267) (lf 66526426882121) (lf 3375473) (lf 32438747488267)) (node (lf 92487031301390908245950482) (lf 136905372803303) (lf 786522) (lf 92487031301390908245950482)))) (node (node (node (lf 4764917767) (lf 12685058227) (lf 129207851638955) (lf 4764917767)) (node (lf 14161240211) (lf 103916399665309) (lf 1135043461982863572) (lf 14161240211)) (node (lf 811043) (lf 1712331) (lf 3424567) (lf 811043)) (node (lf 11879686315) (lf 68725718605853) (lf 3539325) (lf 11879686315))) (node (node (lf 5033385995) (lf 100617327796375) (lf 130307900154029) (lf 5033385995)) (node (lf 100065692762246) (lf 614467) (lf 2072701) (lf 100065692762246)) (node (lf 56628540203047) (lf 132505178546321) (lf 3211591) (lf 56628540203047)) (node (lf 96768768688294) (lf 133606435250403) (lf 286750) (lf 96768768688294))) (node (node (lf 25840603750411) (lf 136901614297269) (lf 132506990739632) (lf 25840603750411)) (node (lf 50031738707987) (lf 5436416071) (lf 8658034801) (lf 50031738707987)) (node (lf 12416524455) (lf 16443482325) (lf 3162467) (lf 12416524455)) (node (lf 97318524493969) (lf 127008828350631) (lf 786467) (lf 97318524493969))) (node (node (lf 7674638247921714299016) (lf 103916399648939) (lf 68727597867123) (lf 7674638247921714299016)) (node (lf 8117414155484147122316) (lf 13758980235) (lf 3383707) (lf 8117414155484147122316)) (node (lf 102816082665643) (lf 136903762026649) (lf 3539313) (lf 102816082665643)) (node (lf 133602945179827) (lf 136904835915945) (lf 15435874400) (lf 133602945179827)))) (node (node (node (lf 11208351879) (lf 16443187381) (lf 129207784521898) (lf 11208351879)) (node (lf 117108525703317) (lf 139100906021021) (lf 1135043461982617780) (lf 117108525703317)) (node (lf 1859747) (lf 1663119) (lf 3391803) (lf 1859747)) (node (lf 12685025453) (lf 139103053717661) (lf 3441023) (lf 12685025453))) (node (node (lf 10403045515) (lf 101167352037526) (lf 139104127393965) (lf 10403045515)) (node (lf 828746454143238280) (lf 1679561) (lf 14020102025498824769596) (lf 828746454143238280)) (node (lf 100616656707719) (lf 50033618214931) (lf 3359063) (lf 100616656707719)) (node (lf 1450033) (lf 827491) (lf 12482723870) (lf 1450033))) (node (node (lf 9731956875) (lf 136901614280857) (lf 1990771) (lf 9731956875)) (node (lf 102814874558603) (lf 15638012103) (lf 1056865) (lf 102814874558603)) (node (lf 11879653513) (lf 1540279456911474710) (lf 3424615) (lf 11879653513)) (node (lf 132503030800529) (lf 127008761233574) (lf 12214599734) (lf 132503030800529))) (node (node (lf 1812127763) (lf 103366643761306) (lf 112434676543674628493180980) (lf 1812127763)) (node (lf 2080612377) (lf 6241755211) (lf 3490079) (lf 2080612377)) (node (lf 129205167038635) (lf 51133398212635) (lf 3309941) (lf 129205167038635)) (node (lf 102816619585683) (lf 136904835670185) (lf 16643981408) (lf 102816619585683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb12215c3c30855 0xf8c2ff460585c2 0x23c13e46078bee 0x14ae27a852a8c13) (w 0x14a42c3c5890b0d 0x182e06a85e28a53 0x1332306c3b707b1 0x1846279860f8b46)) (q (w 0x13de27b85990999 0x166c2c245998b0a 0x14762cd851c8c27 0x484298854f0a0d) (w 0x16642534615857a 0x158627885608c2f 0x184c28a43cf879e 0x18660ad84048c27))) (q (q (w 0xb1217dc2bf05f5 0x6f230dc32d0662 0x50c11f461d830a 0x80413d461f815e) (w 0x133427a85a48c43 0x16ec0c285be8c47 0x189e056823c8c4b 0x6c22cfc59f0999)) (q (w 0x4142d4462982e2 0x8140074105820e 0x1634289462b823a 0x4840f785010a27) (w 0x18b6125822c83df 0xf5616f83d50805 0x127a317c2890565 0xfa42254631843e)))) (q (q (q (w 0x85410341c7838e 0x6640ce84c68c67 0x18de21684548c6b 0x154a31cc259017d) (w 0x9b411945538aaa 0x13be277851684db 0x147a28bc59b0a8d 0xa7c30045478b2a)) (q (w 0x1354300463b8bc6 0x145c2c8463d89be 0x17662ec800e8c7f 0x38a311c6230a35) (w 0x1452071c0e50012 0x166c29f40e58b36 0x14fe04780b68a2b 0x133428785750b41))) (q (q (w 0x13d4288450f8366 0x166e0a282408a23 0x13fa320c5950b25 0x56c09744f389e6) (w 0x177c12585fe89ff 0x191612e823c8c87 0x1422297c52f0579 0x12ca276c12109da)) (q (w 0x121c27f45098906 0x13fe08c84b3096a 0x191e13e804304f5 0x106a324c185036d) (w 0x16542a4464b876e 0x193624184ae8a93 0x1712327c43908b5 0x136c2ff4651867a))))) (q (q (q (q (w 0xfcc1ee465389be 0x5140de4655827a 0x196619e85d08caf 0x196e2e883af0b99) (w 0x6e232ec3af0bf1 0x53232fc0670306 0x15542d1414d8232 0x2b40ff823c8b47)) (q (w 0xb84172845c8cc3 0x13c6278857285c3 0x16cc30083970bdd 0x6640d1841c8cc7) (w 0x199e13e85e28ccb 0x1ca2bdc5890af5 0x9ea334c03b0082 0x12a2335c16703ca))) (q (q (w 0x14742c2466d8b0a 0x85410e827c8a3b 0x14042c684e08cdf 0x5cc338c1210002) (w 0x11dc2e9416b82d6 0x15e62ca85788ce7 0x2339c6730ba9 0x15c2270c4e309c2)) (q (w 0x11d425e44e38c82 0x8c430984a88ae3 0x19d60cb818e8c27 0x148233bc32f0589) (w 0x108426044f589ea 0x19e623b84be8a43 0x19b21ddc11f0775 0x10b420d466d87c6)))) (q (q (q (w 0xe2423a84c88cf7 0x159e2ba85668cfb 0x19fe26582210989 0x1a060cc819f0371) (w 0x9c2341c1550371 0x16542b2468583d6 0x108423a84c68acb 0x1a2627a826e8d0f)) (q (w 0x132a345c3f108a9 0x11d4253468d86ae 0x14ee2c6853a8d1f 0xf62348c4230981) (w 0x16242af4693859e 0x16261a982c48abf 0x90234ac12d03c5 0x58c200469783ca))) (q (q (w 0x19c234cc4af0966 0x3a34dc1e703d2 0xeb423741238246 0x1a7e10082408d3b) (w 0x11b2350c2010501 0x58c25946a386ae 0x80423946a5895e 0x1aa60fa823c8d4f)) (q (w 0x1672355c4770c2d 0x13341c085498a92 0x11b2269c4d3071e 0xfbc22e46ad876e) (w 0x16862d084cc8d5f 0x18442a645758aea 0x3c0bc812e8c23 0x9ea358c147027a)))))) (q (q (q (q (q (w 0x6f2359c21b0442 0x167426646838d06 0x16662cc84a88b3b 0x122311c623045d) (w 0x62435046b58096 0x5041f983da8d6f 0x16562ca859c8d73 0x168c2a045938b26)) (q (w 0x164c25d45a3899a 0x4fc12c823e8d77 0x1afe08385ba8d7b 0x15ca299c5330579) (w 0x15542a045738aea 0x15d60c4862a8a83 0x133413a84f50b49 0x146e296851a8d83))) (q (q (w 0x9c2296c25d0965 0xb5419146c3851a 0x8f4011814c8d8b 0x168c1ae46c78476) (w 0x1b26049823c8b47 0xfdc1ed81570969 0xfdc0a083da8d97 0x121c0fb846e8d9b)) (q (w 0x1b4616983de8d9f 0x18661ec861907bd 0x9cc28fc5950a3d 0x1b4e110827c8b2b) (w 0x131236ac3ef095d 0x56c20046d78906 0x121c0fb84708db3 0x1b7606a83848db7)))) (q (q (q (w 0x127a15ec5310579 0x14c623684730436 0x153236fc33508b5 0x147c138454d8aaa) (w 0x147e065838284e3 0x152626685490705 0x155613b81990315 0x1152370c2f50589)) (q (w 0x8c11d46e387de 0x47c1dc46e5847a 0x82e08e820a8773 0xef20a5c1190295) (w 0x47410443bd823e 0x62e08d818a8413 0x6320c7c11b031d 0x4640a7418d8236))) (q (q (w 0x81e08e8206829f 0x19d2319c11d0c65 0x4742aa46758236 0xfae1e083ea8aab) (w 0xbca23fc3c508fd 0x44c0ba42f3856e 0xfb61e083ec82eb 0x11f2240c3c50901)) (q (w 0x4540f8447d878a 0xf0e1e1842883e3 0xeca15ac2b50599 0x45c1d842cd822e) (w 0xece08b83b48763 0x71a1dac0af0d79 0x4540f741c789ae 0x10a608d86b083df))))) (q (q (q (q (w 0x2089c11302d5 0x13ac000416b89d2 0x1396272800089d3 0x482000c4e70001) (w 0x140c09044e78a02 0x1406282812089d7 0x1332090c5070241 0x16342ab44cd8b4a)) (q (w 0x14162c685348a07 0x142a27ec58d09f9 0x163c27245078b1a 0x62c1800089cb) (w 0x1562275c58309d5 0x15b4280450b8ada 0x14d62a785388a03 0x151229cc54f0a79))) (q (q (w 0x153c0b5453d8a9e 0xaf62a782bc82d7 0x3a274c52509d1 0x49c00741198232) (w 0x47e08f800e824f 0x3a08dc11b001d 0x494007411d823a 0x3e2dc800e824b)) (q (w 0x4ba003c007025d 0x34097400b8016 0x4be15c82cc801b 0xeca166c2b90761) (w 0xefc09743b18572 0xb361df82cc825f 0xf521d8c3bf0761 0x135431743b382b6)))) (q (q (q (w 0x14960a4820687ab 0x4722a2c0cf0d85 0x11ba2a7c00b000e 0x149a2abc3430132) (w 0x15cc226455989ee 0x15ce1a686a28adb 0x160e237834f08e5 0x33c260863f0709)) (q (w 0x1b52146c28d072e 0xf9c30a4385890a 0x163e323818c8b1b 0x1852271c4e30979) (w 0x79434e416d82da 0x15b6211856c8b4b 0x12fa2dcc641097d 0xcf42a4462f8b26))) (q (q (w 0x1a8e14f84c88d3b 0x1ac620f819d0891 0x185235ec01f0231 0xe0a212c427084a) (w 0xb12066c0cd072e 0x132c30ac39f0742 0x1b9e2b483c28d87 0x14c2374c21b04f9)) (q (w 0xedc20c46eb876e 0x1bbe245846e8ddb 0x102e18282ff0815 0xf6a378c4ed0ac5) (w 0x9fa16fc3df05be 0x1bd60c486f381be 0x1bde0e8825307a9 0x8ea37cc4750c2d))))))) (q (q (q (q (q (q (w 0x9c0a546fb8402 0x12ca013c3db07b2 0x1bfe12186fd86ca 0xb12380c42f0831) (w 0xddc162470387f2 0xc24302470586f2 0xa64264460586a6 0x25410447078922)) (q (w 0x1c2613d820984fe 0x1c2e2cf857b08c5 0x9f2386c2570965 0x132a387c29703e6) (w 0x12d2388c4350546 0x57425a471384b6 0x1c5621683fb08ae 0x106a38bc02f018d))) (q (q (w 0xc9422e4719875a 0x1c762bc859c8e37 0x9ea386c4870e19 0x9f238fc20102fe) (w 0x7ec23847218402 0x7941164723890e 0x1c9e02780728e4b 0x11b2394c43b098d)) (q (w 0x10bc16245578aae 0x1cb60ce818a8e57 0x12ca397c2910ce1 0x123c34c47318926) (w 0x14ec17946998582 0xfbc0a6453b8a5e 0x123c162414d87f6 0x1cd60ee845a8e67)))) (q (q (q (w 0x74427647378862 0xde01b853a83a3 0xad2369c21b0da5 0x5e1af835d002e) (w 0x74215ac2f50e01 0x83c0f741cf839e 0x7be1a082c483a3 0x83e15e857f08f9)) (q (w 0x482380c3250755 0xcac33b47398492 0x19de1f886928657 0x1a4e1ec82e50c31) (w 0x1cee1fb82610969 0xd7a109c2130949 0xcf41ae473d867a 0x1afe35f85da8e7f))) (q (q (w 0x19b23a0c62b04f9 0x79411d466d89ee 0x1d1630284ae8e87 0x122c2634747898a) (w 0x12c41aa849c8e93 0x18661db86188e97 0x1d3601180930231 0x16f23a7c1870839)) (q (w 0x6141404751820e 0x1d561db841e8ea7 0x6e23abc55907a9 0xfa4212475982ce) (w 0x714273442587ce 0x34c0b5475b8382 0xcd432740d181a2 0x7040e281208c9f))))) (q (q (q (q (w 0xd541a5846c8ebb 0x1d8603081ba8ebf 0x6e23b1c3b70ebd 0xd2c1a1476583aa) (w 0x1a0c0a781bc8697 0x6ec33a81bc8d07 0x1d9e09e83da8ceb 0x1da614f80dd01e5)) (q (w 0x22607a808901f1 0x1ac23b5c15b029d 0x11ba358c6ed076e 0x6da3b6c1fb090e) (w 0x25413d476f827a 0x67c22d477184fe 0x1dd608685ae8ee7 0x1dde2d381110b8d))) (q (q (w 0x184a3bcc4210899 0xf641ef83e10262 0x1dee09881bc8c27 0x108423a84c70c01) (w 0x1dfe08085b28efb 0x8fa3c0c0910239 0x4640de4783828a 0x67422b47858236)) (q (w 0xf7c0ad814a8f0f 0xc3c224414b87b2 0x107c396841887b3 0x1e2617283dc8e5b) (w 0x112a3c5c1eb08cd 0x12cc1f0847509c6 0x141c27344e3896a 0x1e3e28881ae8f1b)))) (q (q (q (w 0x19c23c8c1eb0459 0x8b215cc2b9077e 0xf7a338c52701ca 0x1d0a010c01f0042) (w 0x6bc13787438262 0x9ba3c9c51109ea 0x1e22145c1e70516 0x10fc2654789859e)) (q (w 0x1cae170872a887f 0x115234bc1310d2d 0x120c2ab479587f2 0x131a3ccc75f0f2f) (w 0x8542a78435053a 0x1e6425986a50c66 0x120c237846d0132 0x106c183841e8f33))) (q (q (w 0x1e6e3af8556860f 0x16ca3cec0a906bd 0x10c420d479f8526 0x11407c80e08863) (w 0x6940d1841f04fe 0xb141a885730836 0x8542a7817f060e 0x26425986330d4a)) (q (w 0x386236879b08de 0x155a3d0c07d0209 0x1332070c0e10582 0x1e8e14486898d12) (w 0x1c08d8119036d 0xfc35e47a58016 0x1dc435ec1b9036e 0x1e9600687a48f4f)))))) (q (q (q (q (q (w 0x5dc3d3c7a704fd 0x1c005800e8f53 0xd5c24d47ab801a 0x18c23d6c4cb098e) (w 0x111a318c46f0b06 0x115c22e84478616 0x1ec616980288f5f 0x6da3d9c21d04f5)) (q (w 0xf7a3dac15d02ae 0xd341a147b7858e 0x126e346849a869b 0x5ec346c4350835) (w 0x5dc340827e8f73 0x1ece10a87b28f77 0x16d224cc49b0931 0x9021c8c38f0722))) (q (q (w 0x10b422b449b8232 0x13b42ae812e8b6b 0x16c41ce85f2825f 0x120c26343918722) (w 0x11161878444873b 0x198a2d8c185083d 0x108c2e643918722 0x131c22284c88be7)) (q (w 0x6dc0c287ae888b 0x1ef60a381ba8cc7 0x1eac09dc13b0ec1 0x1efe0bb81830236) (w 0x6dc030805d0231 0x3a3dfc7bf0372 0xaca3e0c06100ba 0x8c0dd46718ce2)))) (q (q (q (w 0x1e063c087c3803a 0x1eaa3e2c23f0476 0xe923e3c1d903aa 0xc261ab86150612) (w 0xe960d181a10f51 0x1b623e4c17b0861 0x1b6625884b305ca 0x884359804304f9)) (q (w 0x18c00747cb8436 0x1040c747cd80be 0xf8c22547cf8376 0x1eaa3e9c1cb0fa3) (w 0xeea3eac1dd03be 0xc4060446b88d6 0x10ec0aa87aa8faf 0x132a3ecc45508ba))) (q (q (w 0x115a184c4c70612 0x42c2d347db87de 0xcbc18482a30b5e 0x131a3eec3330876) (w 0x171a3efc4910532 0xfe430a85af021a 0x1d123f0c70708ba 0x43c2d5445188a2)) (q (w 0x12bc3f1c7050e8b 0x1f8422985c70922 0x1c1c3ef830f08a2 0x9843a244518922) (w 0x171c1fd84b508a7 0x114e22985c68fc3 0x114c25884c308a9 0x114e1fd87e10c0a))))) (q (q (q (q (w 0x1dd2261c4390fc5 0x130c26587e1853e 0x196c38e84648987 0x171c22984c28fc7) (w 0x574195845c8987 0x130c35284b5091e 0x114622887ab07f6 0x16f42e581eb0fc5)) (q (w 0xef40ab825b07b6 0x11d41fd8715096a 0x11442df84830ba2 0x96e2e386a509be) (w 0x43e2d5810f0b8d 0x124425984c384be 0x16ba12dc25b0f56 0x16ac26482a10212))) (q (q (w 0x12ac26284390e0a 0x42430a87748213 0xfec1fc87ab0b8e 0x874258410984b6) (w 0x124426184b08e2b 0x130c22987aa8987 0x1c1408744538212 0x1f8e26284c38872)) (q (w 0x5c42ce85650819 0x171c2dd865b09be 0xf6c21087c70b96 0xef422a845d0fb2) (w 0x18dc2e687e30906 0x123c19546378b7e 0xcae31b815d0962 0x1eac19584c308ad)))) (q (q (q (w 0x114c084825b08a2 0x124438a84c884b7 0x426084845304b6 0x132212dc3370589) (w 0x5c4206432b8542 0x114e1c785c488a3 0x4f410380090e59 0x15d43d584c38282)) (q (w 0xedc2368473090e 0x18dc19c85a28c6f 0x170c1db830706ca 0x10cc2ea84d1086e) (w 0x1d8c16282f50dda 0x1e6c25583db0b9e 0xedc3b182c5056a 0x12ae16782d3058e))) (q (q (w 0xedc24386cb0f55 0xedc16185568b47 0x7dc36687aa8d97 0xbe436586b10f32) (w 0x11bc36a8099001e 0xb4c1db84ab0b46 0x3c17a81ee8957 0x12ac0ce81810dda)) (q (w 0x3a0f7c2cf05a6 0xc1c17c82c50682 0xb4c1db81ef083e 0xfdc1ed41ef859e) (w 0x1bb421b86370f56 0x121c162830705ea 0xedc0f7846d090a 0xda0f7c2cf05a6)))))))) (q (q (q (q (q (q (q (w 0xe041c1836906de 0x164428a851706ba 0x3dc2d783970976 0x17242e080970b8a) (w 0x127c11083390b86 0xd0c046855708ea 0xc4c21985d50a62 0x1bb426b8421061e)) (q (w 0xbf415a82f50b9e 0x174c1db84070586 0x151407885ae806f 0xdb41ae854309ea) (w 0x3da046c5d50b8e 0x33c13785af0506 0x135c2ce86c10a8e 0x16fc046842d0b9e))) (q (q (w 0x59c2ba80430076 0x3c17c86ed083e 0xce41a883410b8a 0x160c0f285730b86) (w 0x130c1ed408d876e 0x6742ba87ab07e6 0xedc376841f0d62 0x151428e84a285fb)) (q (w 0x3dc01385af07c2 0x62c2aa81290336 0x66e2df84cf03ca 0x1f1c3d583f308b1) (w 0x66e20a819b0f92 0xf6c28d81310c59 0x1eac25d83f30b2e 0x66c20d84310842)))) (q (q (q (w 0x7942e3838f06da 0x66e2de82f9099e 0x6940d180f70b5d 0x17542108449051a) (w 0x5ec202802686bb 0x5840dd43978252 0x1eac0c5813d07b6 0x66c1ae864b072e)) (q (w 0x18ac10180950b7e 0xc7418a82f9001e 0x175426782fd05da 0x12341ad84890b8a) (w 0x160c046846d08ea 0x174c01b82c50ae6 0xb4c16785c303de 0x192a01bc2c7076e))) (q (q (w 0x1b343d584350c6a 0x120c3cc846f03ee 0xfc4162408d876e 0xafc358419b885e) (w 0x7be245819b080a 0x7dc2378583090e 0x604376814b0f56 0x56c0018047030e)) (q (w 0xdc30683b707be 0x2640a3800e808f 0x1db4236846f0316 0x51c0c54181890e) (w 0x11bc04c81fb001e 0x12340f742fd88da 0x10543d5818105fa 0xedc1ef815b033a))))) (q (q (q (q (w 0x7be02380370c1a 0x7c4289875b035d 0x146c118822d0102 0x92c252858b0a22) (w 0x62c13485c90b6e 0x18341f0845f0b76 0x11d410681670262 0x16f42e985d5099e)) (q (w 0x1234298874d047a 0xbf410d821f0916 0xf7c023812d0302 0x16ba040c3b7006e) (w 0xe04067838901e6 0x92c25240cf870e 0x1714067854b0b0e 0x51c312800f012e))) (q (q (w 0x8f42de80810352 0x175419c874d099e 0x87c111848b0a62 0x11d4246821b0442) (w 0x4b40c082fd0ba6 0x18341f083b707be 0x1bb41768047006e 0x1494007408183de)) (q (w 0x1b820c0c099019f 0x11bc2c1849f07ea 0x7bc37680470302 0x2043d584b702fe) (w 0x18341db83df02b6 0x80c0a54181806e 0x33e1ef80cf000a 0x15341c083890995)))) (q (q (q (w 0xbb42e784d70c1e 0xce40cc81ef0dda 0x6042ea84830ba6 0x33c23985c508de) (w 0x1eac0bf804702f6 0xedc1ef815b0102 0x116a0c5c0370c1a 0x17540c581f18fba)) (q (w 0x5fc06784730302 0x2043d5819702f6 0xf7c0ad804703de 0x11e01b860d076e) (w 0x13b41b9858108fd 0x71c25484a50386 0x39427885850896 0x16ac127822d0a32))) (q (q (w 0x6a40a58023018a 0xf7c09885c90b6e 0x3a040c5bd09ae 0x2042dd814705f2) (w 0x7940fb82150432 0xba4106848b08de 0x173c20286930f56 0x23421684350ba6)) (q (w 0x56c1f0845f096e 0x107c01b860d07be 0xedc023841b0842 0x5141d282068103) (w 0xbe4067408d825a 0xedc023841f006e 0x91c126878c8303 0x6cc116803302ea)))))) (q (q (q (q (q (w 0x15dc288851b035e 0x1dc2d381cd0896 0x8042de814b0042 0x2342dd818104d2) (w 0xba424f846f03ca 0x174c20282c105c6 0xf8420385c90b6e 0x18341ef815b0262)) (q (w 0x173c2688421006e 0x6840c8812d0baa 0x2041838449034a 0x861db80470836) (w 0xfd4162848501c1 0x11c18380370c1a 0x1141ae4077876e 0x1dc10085bf019e))) (q (q (w 0x11b404683510b8a 0xb1424285730b06 0x1344096802107ea 0xf7c30685cf0892) (w 0xbb4183841b006e 0x17541db8047083e 0x29430940218102 0x171c2d5836d049e)) (q (w 0x52c011801b018a 0x1de2e185bd07be 0x3c01e804501ed 0xa342d78077028e) (w 0x85410c85bf0b8a 0x133c0fb81fb042e 0x1eac2b987630b06 0xfbc218819b0ba6)))) (q (q (q (w 0x56c04085d50042 0xbb401b860d07be 0x11c20d8421083e 0x7f42c14021876e) (w 0x56c218819b0f56 0x106c01b860d07be 0x1de01083b7008e 0x20616084850c31)) (q (w 0x20429883f50589 0x7f423687ab086a 0x18341ef815b0132 0x11c183841b006e) (w 0x8603b8021076e 0x2063d58435093d 0x204096848b0891 0x11bc2c182c507ea))) (q (q (w 0x106c18380770042 0x18341ef815b008e 0x39a010c3b7006e 0x12d42e94037808a) (w 0xa9a023c36506da 0x168203bc2a5025a 0x1012040c3af079e 0x1040db408d85c6)) (q (w 0x8ec048820a814b 0x1a1c25240c5847e 0x29605281ba819f 0x172c07bc0210ba1) (w 0x12c41aa872a8297 0x6ea0c0c4b50f5e 0x1eba0c5c16102b6 0x7e413e419b87f6))))) (q (q (q (q (w 0xee409e87a48387 0x4160828776839b 0x167430b82ab0b71 0x61435941ef871e) (w 0x86624982c483fb 0x97c123c09d0191 0x342a7424d8e0a 0xa361978794849f)) (q (w 0x1a42152c4cf0cf1 0x45c15c42a789a2 0xae626b87d2822f 0x14ea107c3c5041d) (w 0x4a40cd42b7856e 0xb8e26786aa8337 0x138a17ec3c10849 0x1405a431589a2))) (q (q (w 0x13543d140b38166 0x160c24f846e816b 0xcbe1d783ca863b 0x10121adc0430d79) (w 0xfb216fc3db05be 0xc1c224435d8de2 0x343c243078836 0x17bc39e85ea86e7)) (q (w 0x7c21e0c5fd072f 0x18fc25f41f18876 0x80431840cd819a 0xc740a083b8879f) (w 0x118a1f6c2010df6 0x126439443f1867a 0x67413d44258876 0x2c006811e8863)))) (q (q (q (w 0x7cc1274437800e 0x118e006811888b3 0x1e9a249c5010a45 0x51c1dd449f830a) (w 0x116414d827e8957 0x130e0ed81b88977 0x6f225dc4bb0501 0x8c11e44e380c2)) (q (w 0x8f2280c2010df6 0x144e011813f08b2 0x3a28ac061001d 0xb4419145178f86) (w 0x8040f9849c8a3b 0xc1c0d0841a893b 0x14960a2823a8a47 0xa9626785930549))) (q (q (w 0x133e2e880210b99 0x10da298c1eb045d 0x9f229dc7b30f6a 0x5dc3b845438532) (w 0x34003811a8a8b 0x153e1f780268a97 0x17622aac4830961 0x15d6005800d000e)) (q (w 0x11722bbc78f0999 0x13442d0458b8666 0x168e05482308b2f 0x18b41e584750b49) (w 0x161c277855f094a 0x16ae0fd86ee8b4b 0x171a2dcc17f0d19 0x144c11f460d8206))))))) (q (q (q (q (q (q (w 0x1fc0f482328a27 0x18f4248865280ff 0x180424585fc8c27 0x18b6309860e8c33) (w 0x8843e586090231 0x87c11d823d0046 0x121c2fe46318436 0xe1c17f82b68c6f)) (q (w 0xcf41b783690706 0x17ac2fa85fd0782 0xcb419142b78bde 0x122c23983a307ae) (w 0xe0c1a1833d0bfa 0x3bc1c48357008a 0x2b42ec804b01f2 0x40c08085ad0b66))) (q (q (w 0x3f402980550b52 0x171c2f585ef01aa 0x8c05182230442 0x86c10f823b047a) (w 0x178c31684f30a9a 0x86c09586c70c62 0x188a02ac5db043e 0x40e2ef86130c86)) (q (w 0x101c15b805701f9 0x1acc13e818d0196 0x119c0f585e30f96 0x13cc2a0854d0af6) (w 0x11d4096860f0b3e 0x177c2ed82210436 0x17fc2e380a300aa 0x122c2fe833d0922)))) (q (q (q (w 0x124432985ef0bd6 0xe4414980cc856f 0x33630085ef0b66 0x9340648355092d) (w 0x3e429f80510032 0x88c110810501e6 0xe0c1c480b3043e 0xcf430980cd0c22)) (q (w 0x171c2f785eb0bfa 0x35433340cd88ea 0xa4e2f785c70196 0x3cc07780510745) (w 0xbfe2e381050efe 0x4dc266851b0b45 0x1acc0c686eb0bee 0x14fc1a1800301ce))) (q (q (w 0x123432182ff011e 0x4b430980cd090e 0x1542ef85db0446 0xa4c15b85eb0b8e) (w 0x18da047c21b0442 0xb741f540cd83d6 0x17fc32184a7094a 0x1f6c1f781808437)) (q (w 0x17dc2b1821b0922 0x72c09b84ed0bf6 0x6d40df81530382 0x4b42eb85f50362) (w 0x176c10f8475041a 0x167c2c384cd0a22 0x54e02a85df0c26 0x8c411980cd0c85))))) (q (q (q (q (w 0x119431b40cd8bbe 0x15740f482cd0206 0x5a409084ed02d6 0x17d42f3816f02e2) (w 0x15ec23a820d0bae 0x4dc09a81330b3e 0x184c266851b019a 0x7ac05a41038bbe)) (q (w 0x124424386010bfa 0x14c41ea86188437 0x54c0d5821b0c86 0x14ac28d80cd0206) (w 0x1542ef85db099a 0x18342d640cd8c26 0x185c1b280c30207 0x88c23a85ff0c86))) (q (q (w 0x184c0478055043e 0x5ac02b85c6811f 0x6ac15982910242 0x8c40f68133026a) (w 0x175c2fa85e70c46 0x86e266851b0a56 0xf8427684270895 0x153c1ed855d0bf6)) (q (w 0x17dc23283ad059a 0x6bc09881370452 0x83409585d70bea 0x133428885df0bb6) (w 0x167c2bd85a109e2 0x15ac18283c28447 0xaa427684bf097a 0x92411181c10396)))) (q (q (q (w 0x13dc0a985910436 0x124424386010bfa 0x59c0c68407011e 0x3342f187cb0d66) (w 0x83409685d70bea 0x1542ef85db08ea 0x2a42f5408f8c26 0x1542ef808f0b8e)) (q (w 0x23e19e878a80ab 0x1d5a066c4750df9 0x57c0f0415389aa 0x1e20afc07900ea) (w 0xaca0c6c1a50342 0x14a415941e18ab2 0x68c3d3421b8952 0x5d601981748447))) (q (q (w 0x14ca149c3a9054d 0x6ca15bc39b0732 0x8fa0bac1af02ea 0x117c06242dd815e) (w 0x11dc23d812e85ff 0xc160a386d0825f 0x70a1aac3e70a65 0x64c21541c381ba)) (q (w 0x64e227844b064e 0x9f21abc29106b9 0x12e4225435d81ba 0x61c0dc4369894a) (w 0xe4603381b886df 0x12c21ccc0690ce9 0x13ac37343a387de 0xfae17a841c8787)))))) (q (q (q (q (q (w 0x101e23985830685 0xb12215c7cf0edd 0xcd419b8705070a 0xc841ef44658d5e) (w 0x7c3b544978376 0x1c1421983b8894f 0x14a604e8224897f 0xfec2a7c7050969)) (q (w 0x17aa2acc2610872 0x13222aec5c3020e 0x7ac13845638906 0x45e1f481168ad7) (w 0x192c07084210ae1 0x7a403f82708ae3 0x162a03fc4cd0a36 0x8a40d745db87c2))) (q (q (w 0x1354266851102a6 0xc3c162460d816a 0x15c2170c45b05c2 0x4cc34d4571876e) (w 0x18460b4816f026a 0x1e62309c1710d11 0x15f423f4619876e 0x12a41d883710a16)) (q (w 0xdc626c83cb094a 0xec602c805702d5 0x1322103c099040d 0x84c1b8447f8912) (w 0x146407285610b0a 0x10b422d40e5845a 0xb861a982e08427 0xdc60cb81a10839)))) (q (q (q (w 0x116c22e843d0e05 0x96e19a825a887b 0x20c0e84335887a 0x1e2041c27304de) (w 0x2943c041d1809e 0x10f60a287830476 0x11a2052c0a50f89 0xc7c3404489875e)) (q (w 0x158c172861489b3 0x1a2a285c5090aaa 0xfcc2c54519866e 0x15f6199845a87e7) (w 0x1b0a316c4910889 0xde425a45198a32 0x8ea31bc25d07ea 0x31231fc217043a))) (q (q (w 0x954123464b8272 0x115a038c071048f 0x5dc3d741818302 0x19e60c186f28ccf) (w 0x34003800b0935 0x1a40de449b88b2 0x1a260ce827e8d0f 0x6ec35f468b8346)) (q (w 0x6fc02981310356 0x1a4603487bc8d1b 0xa52349c2c70645 0x1a742e842958926) (w 0x3c2e28501071e 0x124e33080cb01be 0x12d2271c18509c5 0x334233469d87fe))))) (q (q (q (q (w 0x90c2a0857b06be 0x336311860f0b3e 0x46435b83ed086d 0x12d21f6c23b080e) (w 0xb941be46ab8e96 0xb9625984b106a6 0x18ba1bec37d0969 0x77c22e462f871e)) (q (w 0x6e2358c33307f6 0x1ade0bb86b383a6 0x6ea365c71d08cd 0x152a366c1d70272) (w 0x97c259454b8016 0xcf436546d18922 0x11d4370c5c50ba2 0x191c08d46e78966))) (q (q (w 0x1c12377c6e504f6 0x4dc28746f18866 0x1bce17c841c8a1f 0x126a37ec2c70e7d) (w 0x10c2381c25904aa 0x6243794431853a 0xa6431884c68de7 0x18c6381823c8533)) (q (w 0x1c0e12c82550ae9 0x826096819d0411 0x115a2c7c58f04f5 0x106a38ac3fb03be) (w 0x11a38ec4370a96 0xa74344404787c2 0xfdc25f85568d13 0x984352855506ee)))) (q (q (q (w 0x12fe24181fb049e 0x1c6a38ac5590e29 0x46411d471b87c2 0x1cb6003800b0e57) (w 0x144e12e80af0a25 0x93c10086890f59 0x95424d829d04fa 0x114c2ea429d84b2)) (q (w 0x1a2614b86e88937 0x15662ac843b0ae9 0x18c2374c4310c61 0x7c4084474d88b2) (w 0x4260df81cb0b9e 0x7c23abc1e504e1 0x1cd42ba475b83ba 0x85c26345598ab2))) (q (q (w 0xe8c38286c70872 0xccc2ac84910da2 0x47a39ac25d0e2a 0x80428084070c8e) (w 0x17a405485dc8ec7 0x9ec218854a8bbb 0x10c4104824e8863 0x1c740bf87088413)) (q (w 0x132a218c6190412 0x742104c5630412 0x1b4421841d183ba 0x7ec2c744318e76) (w 0x12cc18887048bd3 0xa5c34480f301de 0x1d2188c09d04be 0x1c14196868980a2))))))))) (q (q (q (q (q (q (q (q (w 0x101a3b5c02f0e76 0x1dde1008501023e 0x1e06017815500e5 0x13c382832d00e9) (w 0xac0578513018e 0x9fa3c2c06304ba 0x5243d8478b82fa 0x52601580af00c6)) (q (w 0x1c1dc829b0e3d 0x47c12c82550292 0x37c10084070eee 0x2b41f6477781ba) (w 0x10dc3188259076a 0x80418e827d0536 0x1043c043ed8e1e 0x9f4140829b0a96))) (q (q (w 0x12c38782010df6 0x1c3e14d878a8503 0x1c4a104c7070411 0xbc33481610e96) (w 0x19a612e817d0016 0x1c1e001800501cd 0x9320e8c33303a1 0x1a26093802b0d12)) (q (w 0x1c1401882190965 0x1c143eb424d849a 0x26c04483a10c2a 0x1322389c04f0546) (w 0x1244150824d0742 0x123c259474b84be 0xcc419682c50e0a 0x32400c853e8f03)))) (q (q (q (w 0x14407587050186 0x1e2e1fd84b481d7 0xbc02887050191 0x1e3604d800d01e2) (w 0x39c01b803f0d89 0x25431340378e0e 0x256018807c807f 0x18dc1ff824f0d8d)) (q (w 0x27405f43ff84ba 0x1b1c11b80c68c4f 0x123c162863705d2 0x97438284b50966) (w 0xa8c1d0843e846f 0x142c11b80c485d3 0x4b409482a305d2 0xffc399423784ba))) (q (q (w 0x1c1436884b50966 0x56c06243ff84ba 0x46221fc4b50a12 0x10fc062800b000e) (w 0x93c396443f8a12 0x82c0ad85548a13 0x3c405d823d047e 0x14241da8123009a)) (q (w 0x1361d0825d087e 0x3411f8159017d 0x136026809b015a 0x8fc003801b0c4d) (w 0x1caa00dc0af076a 0x9740264123823a 0x8b433581b4809b 0x56e12c871682b3))))) (q (q (q (q (w 0x9d2105c09d0185 0x15621dac1af0d2e 0x10fe3a587150666 0x37c0f9866904fd) (w 0x19843c285d90c8e 0xa0c300879f04ba 0x1c3c025815e8a13 0x19843c285d901be)) (q (w 0x65c003455984ba 0x113c192868900f6 0xf741f083ef0bf6 0x18c01582d30ed6) (w 0x4dc06e811b0bee 0x9f413d86470262 0x146c2b781e50462 0x2a426684f70c46))) (q (q (w 0x1cd43c0815e8c6f 0x17c06f870f0096 0x19843b185d90a12 0x18dc2ef825d0f0a) (w 0xabc15582ad0b66 0x1afc1418101020a 0xabe08385ff0bd6 0xdd21e0c3650781)) (q (w 0xd8c1c182d90726 0x14f41d8833f0f3a 0xb6c10742d98152 0x11341ca8393041f) (w 0xdd6260844b097a 0x4d406882d901f9 0x484273850702ea 0x5d605484270846)))) (q (q (q (w 0xc541ba83650e79 0xacc124824502ea 0x150427980a90396 0x1444295860f0a9a) (w 0x13dc2c8856f099a 0x1540fd852882eb 0x32c34542d9852e 0x774029845b01fa)) (q (w 0x12ca18ac33303a2 0x15d402a82d90782 0x5d42fd86b1062a 0x179c2eb85f50172) (w 0x13cc2f780a904d2 0x1afc2ff860f0a82 0xc542fd40b98bd6 0x98415985750396))) (q (q (w 0x15da0bac24304be 0x794114827b02ce 0x72c19e82b3019a 0x10fc28585fb0bfa) (w 0x5d405c86010c76 0x183c26684f30a56 0x17fc13486bf0bde 0x16cc08285eb0152)) (q (w 0x10fc2fd40b98202 0x177c05c863d09ba 0x16cc08282af0bfe 0x12205cc1070202) (w 0x156418b87810cd2 0xa0418885750d62 0x17c06f870f0096 0x97433087850bb2)))))) (q (q (q (q (q (w 0x40408285b30172 0xfca024c1070bfe 0x7fc1ae40b983be 0x162a0bac6f50bb2) (w 0x15d430a81df07fa 0x11dc30084250992 0x1bbc0f2846708ea 0x19843b185fd067a)) (q (w 0x8a62f785eb0942 0xda422581950529 0xc8c20b858e832b 0x6542fd8333062a) (w 0xb4c1ef83dd07c2 0x37407e85d900a6 0x191c13e827b0196 0x17d414182ad0422))) (q (q (w 0x41426d82690bae 0x6560f281010b66 0x3442ba820d0eb9 0x17ec07e83150172) (w 0x65415981cb0356 0x4d409b81330bee 0x15bc2c285a30262 0x188c279852b0a36)) (q (w 0x17bc30784cd09ee 0x179c2eb85f50d7e 0x4042d9810509b6 0x190c2f585df0152) (w 0x2e608380490942 0x1f4425283690ef9 0xa0c25085f70c0e 0x37c06e85d881a3)))) (q (q (q (w 0x3ec3db8362832b 0x6bc0d8833d0262 0x8040b385fd077a 0x5d40ca827d04fe) (w 0x15d207dc5ef0292 0x1b1a0bac22904b2 0x6ae09581f304aa 0x1e842c580310805)) (q (w 0x5d412c804f03ba 0x17ec19981ab0452 0xaac15680fb01a2 0x183c2a084a10506) (w 0x16142b784cd0a22 0x4142cf857b09ee 0x1afc05c81010b66 0x41c2f5804909b6))) (q (q (w 0x1eb423b860081a3 0x1f4419e842108ce 0x17dc0d585fd03ca 0x128407d87630dde) (w 0x144430785410bde 0x15ec27b856f099a 0x19842f586bf0b3e 0xe4c17e844e81f7)) (q (w 0x11dc1528325097a 0x17c02585fd00ea 0xbc0ca85d907da 0xa7c14b85750036) (w 0x198407d863b0536 0x72c159824304a2 0x128413485e70bae 0x15bc266852b0bde))))) (q (q (q (q (w 0x16cc08284f70b22 0x3ee26d86bf0202 0x198411481f30ddd 0x18c0ca868a82eb) (w 0x15d40df81d108b6 0x90c12c82550566 0x17c03d41ab8666 0x6c01781df0bb2)) (q (w 0x5d414d82970aea 0x17ec19981ab0cc2 0x14ac2bd80d101f6 0x12426d84cd0b3e) (w 0x41c08085b3020a 0x10d42ba40498172 0x142c1ce825f04c2 0xec439c82308173))) (q (q (w 0x7a40f3861101fa 0x9c4279851b02d2 0x135430784cd0b2a 0x175c2fa86bf0512) (w 0x177c2f780d50bce 0xcc40c640d1820e 0x2e42b184450c2a 0x2e621f839d0906)) (q (w 0x17f419e81eb0199 0x13cc07e80530172 0x10fc2fd84dd0c1e 0x2e605485ef01aa) (w 0x4cc2ca82870d35 0x168c02c80570c22 0x188c279851b01fa 0x194c321860f099a)))) (q (q (q (w 0x41406886010172 0x17d435f85df0152 0x3542f585e70bae 0x41c02485e30bde) (w 0x2240a0803680af 0x3142ba804d006f 0x132c02a830b0626 0xffc15f83a10992)) (q (w 0x2e612e82370a16 0xe2425980bb01f1 0x108425e84c108ea 0x176402582f9083a) (w 0x17e4372823d015a 0x59c0b881e50b22 0x9742ca827109ee 0x8f4056840681f7))) (q (q (w 0x135407d86be82eb 0xe5417940fb8512 0xec419f83870706 0x48409885390366) (w 0x54c12182510476 0x5c40b781cb0dee 0x9c40f2859502d2 0x183c2a680d50512)) (q (w 0x135426685110a56 0xc41eb82d48357 0xbe403a841f0646 0x3f42ec80530096) (w 0x8ec11e80a3015a 0x1cdc38181e78dca 0x17e40d585fb0666 0x59c0b881e509e6))))))) (q (q (q (q (q (q (w 0x17fc2ca82710c1e 0x1afc26a828901f6 0x17ac2f385d70bea 0x9d207dc5ef01aa) (w 0x133427a85770e86 0x181c06782b883d3 0x1762067c5ff0bee 0x846101875505f2)) (q (w 0xcf4233867d0705 0xedc10881748453 0x33c0a482290bfa 0x17bc2f582ab04d6) (w 0x5260b885f902ce 0xc9419887790611 0x9ae02580748423 0x2bc05680bd0bb2))) (q (q (w 0x18a41da81e900a6 0x133427a851102e2 0x5243ab81e6817b 0x153427981e902ce) (w 0x167c2bd85850c1e 0x15bc10880bd0bf2 0x35408281cb09ee 0xbb437641498bde)) (q (w 0xe2426386dd0932 0x33c2ba8711086a 0x524121825904aa 0x72c10880bd0bf2) (w 0x153408285ef01aa 0x13dc2c2856f0c1e 0x2f41568594819f 0x15438e40bd82e2)))) (q (q (q (w 0x84c21681df098e 0xccc05e85f90e6e 0x2e432980cf0bf6 0x15c08280fb0c02) (w 0x178c2f780d50d7e 0x41c3bf81070092 0x3f402c869a80ab 0x9c4279816f02d2)) (q (w 0x137402bc60f0b2a 0x17d435f843f0bf6 0x17bc06a85e70bae 0x164329805680b3) (w 0xa8c150857502a2 0x1afc08280d10c02 0x3542f385d70bea 0xa0c02485e30bde))) (q (q (w 0x17ac2ef80a900aa 0x15e083877f020e 0xcb433284490839 0x17e40f383170666) (w 0x13cc0b3817103ca 0x18f4307859504e2 0x16614185ef01aa 0x57c01f805f0bb1)) (q (w 0x1e0400d804d00a2 0xa8c15083ff0e6a 0x178c35f825d00b2 0x15d41998736807f) (w 0x6ac12c82550bf6 0x175c2fa860100b2 0x1662f785eb0bce 0x10742fd84210571))))) (q (q (q (q (w 0x50418b83330bee 0x15d412c823b03ce 0x17e402c82a30542 0x15bc0b3817103ca) (w 0x13dc2ca827109e6 0xfc32985ff0c1e 0x15c08282830d7e 0x178c2f780d500aa)) (q (w 0x41c3bf81070092 0x9bc3a181b4807f 0x91405381128093 0x7742f440558492) (w 0xaca02bc4650faa 0x14ac23d80a70e5e 0x92c26686170c46 0x2e601f85c480b3))) (q (q (w 0x8cc11680ab00a9 0x15dc0b3827b03ca 0xd5a02ac4cd0a36 0xa9c194844b051e) (w 0x16442b7856d0846 0x173a05ec4df09ee 0x4cc2e580bd00ae 0x137c2e68055026e)) (q (w 0x12842e485c10b6e 0x16c27284f880af 0x79411980ab014e 0x15dc0b3803304f6) (w 0x15a019c4cd0a36 0x29c06640578042 0x9f427d81e50002 0xe0c01a80cb00b6)))) (q (q (q (w 0x15c2e8833d09a6 0xcc00981370b96 0x183c2a6810500d6 0x17042db85bb09be) (w 0xfc2de849b0baa 0x4bc20685cc8003 0x172c14884b90042 0x6b409b81330566)) (q (w 0xcc29585670ba2 0x13342d081ef05c6 0x174c1b6824b0222 0x17242de85d50002) (w 0x170c2df85b70b82 0x2e401f85bb09be 0xcf428f827e8003 0x15c0d885d102ce))) (q (q (w 0x1334082854d0a22 0x143c2e5838f0c1e 0xfc2dd84df0b7a 0x5cc0f280588027) (w 0x4d409985cd04f6 0x6c40d9802102ce 0x133417185110ba2 0x172c2e485c10b6e)) (q (w 0x174c1b6824b0a1e 0x137c2e185bd0026 0x405c803f0b76 0xfc2df803f0baa) (w 0x104c25f827a8003 0x4e1ce8799086a 0xd63ef86f10da1 0x112c23484090701)))))) (q (q (q (q (q (w 0x8242e7822b0712 0xf841fb83ef06c6 0xcf41ef83db058e 0x4c42e685d1077a) (w 0xf8422585ce80af 0xc3c38284af0daa 0x120c1ce85630842 0x15ec09b85cb00ae)) (q (w 0x1542a0854d0ade 0x173430784f70b3e 0xf7202bc5c90b82 0x10c41fb83650dfa) (w 0x152c09881370b96 0x1c240b3817f0aee 0xd42e8860f0a82 0x4e2e180570026))) (q (q (w 0xc43c482cf05d5 0x172c30a83e10662 0x4c409b84c90952 0x13dc02a84750b0a) (w 0x92c2e485c10c2e 0x173c3ea85b4806b 0x19c407283e107c6 0x12dc26f81e503f6)) (q (w 0x842e5845f0496 0x1a3c26340558b9a 0x101c28684130b0e 0x9f40b380dd035e) (w 0x172c09b805504f6 0x170c1b684df0042 0x172a02ac5cd0496 0x15e098813707ba)))) (q (q (q (w 0xf8402b803302b1 0x161439f84a9058e 0x13dc288851b0a82 0x1542e884cd0c1e) (w 0x44408285af006a 0x174c1b6824b021a 0x170c2db85c10026 0x2e401f85bb09be)) (q (w 0x42df803f0b7a 0x2ec3734001807e 0x2bc007803b01de 0x59c2bb8131047e) (w 0x4342d7849304fe 0x175437781e50402 0x97433084df0b86 0x17443bb83ec8027))) (q (q (w 0x17140f781050ce6 0x174c1b685d509be 0xce08685af0b86 0xc3c26440138026) (w 0x1c142338475098e 0x7942e286e7067a 0x198437782010ba2 0x137c2cf857b04ba)) (q (w 0x1ddc2d740358b86 0x80413e810d020a 0xe2437484ca80ab 0xcf4114838303ca) (w 0x8fc098857680af 0x32c13f829d02ce 0x150439e80a300ae 0x167c2bd860f0a9a))))) (q (q (q (q (w 0xdb402a85d10b8a 0x170c26f80350ba6 0x2bc056800e806b 0x8040c4863100ab) (w 0x1eb202bc6210e3e 0xd400940598532 0x42df803f0b76 0x1be42644001807e)) (q (w 0x1c62009c389074e 0x4dc2bb83cb02ce 0x11ba01ac5a10ac2 0x11d4154865b0e4a) (w 0x4dc35d84c10796 0xf842e583b90842 0x162c1c786af08b6 0x173c0df85c50666))) (q (q (w 0x146c0e485a70396 0x158427b8591099a 0x175402dc4df0b42 0x176c254406b8b7a) (w 0x1ac2e9824b06da 0x6fc26f84f70b0a 0x7242d381cb0b9e 0xeaa035c5bd0b86)) (q (w 0x161400984a90e36 0x29e30784f70aa6 0x174c05ec24b06da 0x6fc26f806b0212) (w 0x16f42e181cb0b9e 0x97c3828730819b 0xfe43d5842f058a 0x162c358873708b6)))) (q (q (q (w 0x9843c540cf8666 0x97c24384b281a3 0x3ee21786de81cb 0x1c02088c03f019d) (w 0xf841f2845d056e 0x8425484ed0b96 0x17442a9858508f6 0xb8c30784f70c2e)) (q (w 0x7140e081bf09be 0x173c2e485c10b6e 0x174c1b685d50396 0x4be2e9824b0227) (w 0x3342de85c30222 0x72c2e781c90b4e 0x4460df803f0b76 0x84c21683370611))) (q (q (w 0x173c2d380cd0222 0x40e481cb037e 0x12a2066c03f0b76 0x44626f824b06da) (w 0x130205ec4df0179 0x108427b8591055a 0x137c24d833308b6 0x169c0e585cf037e)) (q (w 0x4099c5d50392 0x11a209ac03f0b76 0x172c2bd865b0ca2 0x17441de86b90b3e) (w 0x163c0f2820108b2 0x15c21680588283 0x173c08481f10282 0x72c0df85c30b7e)))))))) (q (q (q (q (q (q (q (w 0x16ec26f80cd026a 0xa4a000c001007e 0x137c2b684f70b22 0xf8401a85ca80af) (w 0x10843d584b107ee 0x130414d82970486 0x14ac2c885af0566 0x133427b810d08ea)) (q (w 0x137c2e2849b0c5e 0xa0c2ea80570b9a 0xb8c1f1814a806b 0x137c125836d0436) (w 0x16401a85d280b3 0x16ec2e780570b9a 0x174a01ac5d50506 0x92c3d587d50336))) (q (q (w 0x16bc159829b052e 0x1334086852b020a 0x41202cc28309be 0x3443d540cd819e) (w 0x3ec14d82970e0a 0x16408681050b5e 0x16bc14b87d480b3 0xd402c810d020a)) (q (w 0xd601f85c30b7a 0xd42e9824b03c1 0xfc2de828309be 0xa6c14b87aa806b) (w 0x1c14068877500b3 0x1ac0e485a701f6 0xfc2dd81cb0b9e 0x1ac0978035037e)))) (q (q (q (w 0x170c2df85bd006a 0xd6000803f0b76 0x442035c03f0fc1 0x154c2c283ab0e36) (w 0xdb426f860f09ee 0xfc03585be819f 0x1dd201ac0350002 0x127411d406b8536)) (q (w 0x604258837702aa 0x4be12e83fb01a2 0x13dc37985910a41 0x2e402b838f0b9a) (w 0x137c02c812f0b9e 0x144c00785d50506 0x974330800100d6 0xfc3ba803f006a))) (q (q (w 0x11640a6823a80af 0x72c2e7812f0302 0x1ac2898057037e 0x974000803f0b76) (w 0xd401f8033006a 0x16fc000803f0fc2 0x11c1b04001807e 0x13840558015079a)) (q (w 0x5bc124824509ce 0x16dc287857702a6 0x183c2a085c90b82 0x4dc03f85a10ac2) (w 0x36a00ac4df0512 0x15ac2348085067a 0x13f42e882cd03d6 0x173427385710a06))))) (q (q (q (q (w 0x5c412482450b96 0x54c00a816702de 0x16f42e485b70c1a 0x15ec27b85910512) (w 0x16a00ac4df0b3e 0xce0e585cf019a 0x5201ac153037e 0x64401a82430562)) (q (w 0x3a42ea85bd0aba 0x18340b48014806b 0x3ec02d40158b7a 0x6041fd87ab049a) (w 0x72c0e485cf0b4e 0x3a42de8015037e 0x9843d540478baa 0x11e023805784be))) (q (q (w 0x3d201ac55d006a 0x1ebc1c480cb034a 0x33c0b8827308ae 0x4442e785cd07c2) (w 0x16140df81cb0226 0x133427b815309ea 0x137c01a85d30496 0x175414485bd0aba)) (q (w 0x7ac37040358eea 0x142c25985d108ea 0xc4361405b8e0a 0x1ae0278075031a) (w 0x26c389853f01dd 0x84403580630f9a 0x13dc2b78105009e 0x1152035c10909be)))) (q (q (q (w 0x1f74394843b095a 0xba402d806b0b9e 0x1712035c5bd09be 0x167c23a857b011e) (w 0x16c2e883a10992 0x1ac02b84df0a16 0x25202bc7750b7a 0x132426386150342)) (q (w 0x185c2b784750422 0x173a02dc04f09ee 0x137c082805b0eb6 0x14cc19d801680b7) (w 0xfa427384ed0a0a 0xa1c142806b87c6 0xacc0888329064e 0x154c29585850756))) (q (q (w 0x133427b80130a82 0xdb426f85c50c1e 0x17242e085b70496 0xf2401385ca8027) (w 0x5c42288577075a 0xf84210842d0b9a 0x11d40ef8111098e 0x185c05385850ace)) (q (w 0x92c26f84f70b42 0x4c2e7836d0b7a 0x173a009c5bd020a 0x4c0df81cb017a) (w 0x15c2e985bd0aba 0x157401f85bb006a 0xcf423440138002 0x11d4047402783d6)))))) (q (q (q (q (q (w 0x5c41f585cc806b 0x14c03c405782ce 0x15c3c98049037e 0x10843828051065a) (w 0x164423a84c10966 0x18bc2d7851109ea 0x41426684f70512 0x17142ea849b021a)) (q (w 0x4c024c25d09be 0x1fe01f85bb0002 0xc0c15e83290785 0x18bc1d584c108f2) (w 0x17542e085c50936 0x13dc2c8860f0aa6 0x5a42db85c90242 0x944129879302e2))) (q (q (w 0x13341b681530486 0x4cc26f85d50512 0x16ec03f80858ba6 0x4c000855d007e) (w 0x13401b80c480ff 0x1244189830b0f56 0xafc1d084c90996 0x97411b850b07fe)) (q (w 0x12a201bc2690eea 0xaac194832700d6 0x154c2a0836d0756 0x137c27b85850c1e) (w 0x128c0e3858c809b 0x132426584750842 0x1341c4838d0716 0x13dc2c2856f06da)))) (q (q (q (w 0xc4135404d89be 0x185400d811d0f9a 0x95404e822503ea 0x29c23a87d50992) (w 0xaac192805b0c2e 0x183c2a983ab020a 0x6e08685af09be 0x5c4207837f03d1)) (q (w 0x10b430b85cd0486 0x132426584750842 0x1342e7801b0712 0x17242e085b70b8a) (w 0x137c2d0856706da 0xdc2e98285050e 0x5c01086588037 0x64c1f183e70b96))) (q (q (w 0x1b1a010c5cd06da 0x116c28c81df08d6 0x10b433d8333098e 0x12dc2e280210b9e) (w 0x14142b485cd02ce 0x5c40b484e709d6 0x90c12882530f26 0x16bc00d82b3020a)) (q (w 0x174c2e485b7021a 0x14ac3078541006e 0x137c27b856f099a 0x173c15880a68037) (w 0x137c00d81bf0396 0x16ec01b85d306da 0x4c000855d007e 0x90c00a401380fe))))) (q (q (q (q (w 0x137c266852b0566 0x3a4023819f0066 0x9a42ae828300ee 0x1eba00ac5bd0baa) (w 0x72c2e784570346 0x54c08983e1037e 0x542e9824b0222 0x157427b85850b7a)) (q (w 0x21200ac4df0baa 0xfc2dd80150092 0x5600980010aba 0x1f3407580ed0f19) (w 0x1eac017807b00fa 0x12c401a85d08037 0x1e0400d81610aaa 0xa843d585bd0b8a))) (q (q (w 0x41415982430546 0x434295857b0b5e 0xa0c26f84cd0b3e 0x42ae80130212) (w 0x6e01f85bb002a 0x17341ff843300ad 0x1e4c2d781710546 0xa0c26f84cd021a)) (q (w 0x5400d825d0212 0xfc2dd80010026 0x7ac2c185d08037 0x184c16283ad03ca) (w 0x10842e6833708a2 0x115c32785b508ba 0x6fc0e583e10b9e 0x159c08282b30222)))) (q (q (q (w 0x13dc2d0852b0b0a 0x16f412584df099a 0x1f542be40338ba6 0x171401085cf085a) (w 0x14d42b485cd096e 0x5c40b4812109d6 0x16bc08287930542 0x434121825104a6)) (q (w 0x174c2e485b70566 0x183c2a082830066 0x13dc2b784cd0a56 0x1184041402189be) (w 0x12a40b8861308a2 0xf842e684210946 0xccc2c5821308b6 0x7142e785a70b92))) (q (q (w 0x6fc0e581c10392 0x13d42c285670042 0x137c26684f70b42 0xcc11385d306da) (w 0xfc2dd801b0506 0x5400980010aba 0x11bc04c86328003 0x81c237401388da)) (q (w 0x3640b5401588da 0xfc00085c68037 0x6e06b801a8003 0x8606982f1070d) (w 0x302019c1970a95 0x93c20340358046 0x85c110846e806f 0x4b42458444807f))))))) (q (q (q (q (w 0x1260838744808f 0x360068437006d 0x28201bc63f0189 0x13607780f506b2) (w 0x15e005800708c5 0x63202dc0ad0d51 0x1ae22184410616 0x1c3a03bc2970385)) (q (w 0x244304407d81be 0x20e268856c80ff 0x152a042c1dd0669 0x4e43244095833a) (w 0x29e0ff811c8143 0x2e62f0836d0bc5 0x6da05ec12b0c95 0x2e42f240c58f9e))) (q (q (w 0x33602e836e8173 0x16ba067c1070b9d 0x3a069c10d020e 0x41c2e540db820e) (w 0x34c06e80da81d3 0x3b6018807481d7 0x130a07dc1070ba5 0xcf4244410980ba)) (q (w 0x47612a823c8227 0x3aa04cc0990d91 0x1402075c0d301be 0x50c1cc4121879e) (w 0x4ce0c18682825f 0x17e209ac0d50705 0x41c2e24137820e 0x52609b85cc8283)))) (q (q (q (w 0x173a0a0c1410bdd 0x4042e3414b8be6 0x6ea069c0d30b66 0x19e43a0410183b6) (w 0x54608385be829b 0x1af20a9c1470ec1 0x56606f80dd0236 0x47a0a8c1510bc5)) (q (w 0x3ac0ca411f81ba 0x37408d827a82bf 0x53633c814d0c56 0x2a08fc0df023d) (w 0x92c2d2407d80fa 0x3ee07d85fe82d3 0x53a0b5c7510bbd 0x129c0dc401f803e))) (w 0x12c078416f836e 0x5ce30a80f882e3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425561),(3,98967590600839),(5,98967590600843),(6,133602743779496),(7,80273610948638),(9,9003105606937009922230),(10,9003105606937009897652),(11,103375185313602399407587400),(13,122407096840672632358789126),(15,1035927981128999055),(16,12765628834200420605963),(19,111829881506892948957519927),(25,98967926169768),(26,7969745625102869921927),(27,8929075414271926919334),(31,133605830926517),(35,9335147007963584495797),(36,1245281),(38,56826155056903920744022156),(42,824242854582894622),(43,98967590600871),(44,851283145185796126),(45,828762948898070675),(53,9298240007368015487118),(56,534853270097682722958366417041),(59,102816485187731),(62,842272097640358027),(63,103366643605651),(64,4722884455657577693222),(65,563012083009585200),(66,1121528812594897041),(68,990895282651816076),(70,1117024664621293736),(71,111829918476942290041921591),(74,130304208887976),(76,116010826260627),(80,8670811988390934077609),(82,828762948562706598),(83,842273747645841542),(89,12215058583),(90,68723436568618),(92,136351924822074),(94,8929061902373466005673),(98,8633913992795529773222),(102,1058442681200550027),(103,16107044961),(104,1121528812863299737),(105,156),(109,80273610948705),(112,9187577560622870315190),(113,12483526811),(114,1121529912375025817),(116,15435874401),(117,102814740168801),(118,7674750842310646415500),(123,129208119345182),(125,2031736),(128,1085463728604979342),(129,1245280),(130,144),(132,1085463728873414795),(135,1245214),(136,13872496536165609562167),(137,111829881547431942942285874),(139,2454451368228686071661726022057990),(140,91819019944070),(141,94018043199622),(142,824258249557745814),(143,1022419930287661190),(144,76171477315281164759916679),(145,828762946549137542),(146,95117554827398),(147,99515601338502),(151,8633913996643820191879),(153,69520134529876093897367686),(154,12765561280206010277919),(155,15704342559),(157,792729753027223687),(160,90),(164,1917034),(165,1080992561818869790),(166,8965964399368870273158),(167,1035927981128999046),(168,1523770),(169,1040428282691068039),(172,6899875013319594303622),(173,7969817691493336531089),(175,102814874558598),(180,1042418960044743255793500348454),(181,1490998),(182,145657470096019569166547312004427082432546),(183,8597218666330316988586),(184,8117274542246028517515),(185,9334953324587137532044),(186,8966135534505979953305),(197,128104850071694),(199,1053944578930204810),(205,9298280541963685331113),(230,70730536080009972552138919),(231,15089945614031377539106),(232,1085462628489371790),(240,70372771168304),(254,1103511113872875695),(261,7969822201690302128278),(263,2434178864865653283477311055216692),(268,1121531011081502901),(273,8744598960837414461610),(291,7969817698090674757768),(295,98968060395688),(301,132505379938449),(310,93693927983656080322551830),(325,11585118260682304167978),(326,136905372827849),(339,14020088508102268911676),(346,132506923581645),(358,194620672491619),(366,828762947891437703),(367,9150666051479267508390),(368,1085489020795486384),(370,1121530462466408600),(372,139101979648157),(381,128656485195914),(383,6863017558368784269427),(386,127008761045127),(387,9298240006267967209642),(388,1139540462124204220),(398,9298276039463032750258),(405,1139544860908757149),(407,13208386729564038815782),(421,14564352146),(422,14832787602),(426,1010195646232350740450671951938),(429,792729752087707787),(436,62481180045575623294736281731837919280),(440,129206173704365),(441,54408119017795615619891334),(446,9187523500382562484376),(450,9187573055923462799573),(456,96768768688267),(459,1540294300922478614),(460,8633913992245169700999),(465,1121530463808970936),(466,130304678682797),(473,136355079839911),(476,15705358563),(477,16242229475),(478,16242262243),(490,1441220604195176496),(492,1135039063399309484),(504,13651113095330339184727),(515,133605830836370),(517,1630361895557636173),(532,8523206506205483950226),(533,579425760714622238660811366566),(539,124806650757288),(542,1040432681274704047),(546,9335151511563211866284),(547,1135037413930442924),(553,68725987057694),(556,842273747646120104),(574,13724918087124272185396),(575,1139544311153205436),(576,13724936103172250435636),(587,1040455770549117094),(589,138544975421470),(591,1058449279075877039),(597,1089995916138832007),(605,6899906535768945041562),(609,1085463728873414798),(614,3539072),(615,127001244287006),(620,111613115228333),(624,14351864145614343323654),(625,8670811983992216232071),(626,14499438098204019736582),(628,15089733908562725388294),(631,3449143),(632,3481969),(633,3514655),(634,3547451),(635,3383424),(639,9187573042176412975271),(650,6457018031068129869854),(651,6494042126903478927390),(653,3547447),(654,936859786657513607),(657,9298240006267967250602),(658,1040432681274720431),(661,3547457),(662,1121530462130856089),(663,14315123807345938333762),(664,11437499272096421175318),(665,15052993570294320398402),(669,8375664084311025746090),(671,100065961238662),(672,3514711),(673,1139513522210095258),(674,846779546028318867),(675,3416379),(676,576511335945879578),(677,98967590625448),(678,3514715),(679,1121523864255791257),(683,134156727894228),(686,86),(687,3449191),(689,1139547611231649980),(690,3416427),(691,3481963),(697,133605831188693),(698,98967590600800),(700,3416435),(702,132506990280849),(705,133605831123122),(708,121510599164104),(713,3121280),(714,576493741612023834),(715,28455182449),(716,576527279736946744),(717,1040432131183337622),(718,3408000),(719,3440768),(720,3473536),(721,11437373169657520111647),(725,1139544311555645621),(728,1058470170803527855),(732,1139539913509134509),(748,80273610948704),(750,100061598179351),(770,14832836817),(771,1117019159009239136),(773,837722313356206107),(775,3506304),(778,139103053611165),(779,576527280542253112),(780,9335174031210683621558),(781,14228791441),(782,1058448728514674830),(783,828762948495417479),(784,1094478076094898346),(785,576491542320398358),(786,1058439924568932382),(787,6789217056979600720008),(789,1094477525801844870),(790,76473745650166568704188588),(794,139104596893867),(796,6752269523437428572296),(798,2064513),(800,3416445),(801,136351656443961),(802,1121496924475826326),(806,1139547611231748312),(809,2031745),(810,1085494517078286505),(811,1040432130981970062),(813,1089999759597133854),(814,1053905541636317280),(815,102816149790859),(817,623994626140594960057253593254),(818,129206173802669),(819,623994626214584604382704558251),(822,4722911480553876947000),(823,102816753819802),(826,8633913992245169733770),(827,132506655146185),(828,846779546028187787),(831,139104060407989),(832,103915594293390),(833,8486322025257252274310),(834,11585073225236054728730),(835,96218677297287),(838,3288653839),(840,127005405601927),(841,114362766442567),(842,1080963428250878096),(844,9335174029561080512725),(846,1121515067961442473),(847,1094477526070509718),(848,1094477526070542490),(849,1139544860908806301),(850,136905573990569),(851,1094498968359362743),(853,9298280542513306992820),(854,1099011915513651410),(855,1121528813870252208),(857,788225053955334286),(858,61057026490673648194666635),(859,842269349196734606),(864,576493191252230170),(869,576524531696025650),(870,824254950418817166),(871,1121529913046130869),(872,1139547609419391129),(873,134702725243034),(875,1139547611231781084),(876,9187577558973266985127),(877,1121529911972389045),(881,1121528814205984976),(885,76171477315286115515269330),(890,1058449279075721355),(893,1094477526137757862),(895,136905572950073),(898,136903761952921),(901,576524531696156754),(902,1121529912375042229),(912,1094478076094898330),(913,1121529911972421813),(915,6494033123002691993736),(925,1121523315305160857),(926,12618090910408166268950),(927,12618090910408166268998),(931,9335174031760506552529),(932,1139544312226742453),(934,6899906536868456636566),(935,1062978718233125003),(937,1058448728716075162),(940,96768768458795),(943,133605831155925),(946,1085463729074946190),(947,1044962122311000233),(948,9335043396029929128083),(950,1121529913046163637),(951,1040428282691272873),(952,103366643761299),(953,1085497266528559277),(957,96218677100583),(961,1040432681274695830),(963,1085495065357689003),(968,11437499272096421175334),(970,1121528814205796553),(971,1139547611231699156),(974,12617969311018801094687),(978,810744701695393960),(980,846779546095444141),(981,98967590600734),(983,9298244509318241452204),(985,102816753819818),(986,101716571013289),(988,1139539913509036205),(989,842269349196808334),(991,56523923687580200839815198),(992,788210208870621214),(993,96768768532615),(996,1085496717980590253),(1003,7969898747490334834833),(1005,1121528814205984944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2076283,get4 s2076283 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2076283 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2c600180090161 0x1aba0bfc43b0ee5 0x3220c0c6e30342 0x1bc07c41838c0a) (w 0x636004835a8313 0x87433f86050965 0x42c2d441918442 0x17ec172800103b6)) (q (w 0x87426f85b309ba 0x13140bf86150aea 0x1e5431e845b098e 0x13742fd845507f6) (w 0x171a085c65309be 0x42d985ad01fe 0x15d416281d505d2 0xfec0858491091e))) (q (q (w 0x194c22d84550f2a 0x137c26e85fb0c7a 0xc2415180d281ff 0x194c26e85fb051a) (w 0x42e07f84df0c7a 0x574247800106f9 0xfec22b874703b2 0xc240c8810b0aea)) (q (w 0x17ec31e8653051a 0x3fe26f80ff09ba 0x1c1406886d10ae9 0x17ec21d84390206) (w 0x3fc31e865309ba 0x34638280d081ff 0xdca07fc4df01fd 0x1d92085c00b000e)))) (q (q (q (w 0x152a0bfc1d50f0e 0x13da0c8c26104be 0x7543d4419381fe 0x65e3d984b2832b) (w 0x1b02052c1390149 0x3fc2ce419d81fe 0x69607f860e8343 0x1aca0d5c0ff0c45)) (q (w 0xeb41ed41ad82f6 0x15041b141af8262 0x6ce2c984bc8363 0x6920dac0ff0e15) (w 0x85c23841c18a82 0x7ec25541c38442 0xac03d41c589c6 0x2bc31c41c780c2))) (q (q (w 0x13cc0d2402d805a 0x108c26881b28393 0x160c04b83428367 0x7ec01f827d08e6) (w 0x6e400f81b6807f 0x72e0a38686803f 0x11720eac12d0c59 0x1eba0eec3b30632)) (q (w 0xee20efc4570446 0x13320f3c27b030a 0x199c0ef41e981fe 0x7be2c984c083bf) (w 0x7c61b3836b0a65 0x5ca0fac0ff0b3d 0x7ba036c03100da 0x41c2fd41738512))))) (q (q (q (q (w 0xd842ee85c483df 0x7ac36042078e7e 0x12f41a4847c8413 0x13dc2c8828902e6) (w 0xbe40c3841e8423 0x6e40aa861c8427 0xb9c2c44155830a 0xc8a061c0bf0186)) (q (w 0x18141704217882a 0x40e02481028437 0x40a10ec65d0bed 0x1852053c0a7015e) (w 0x3d402680bb0d3a 0x126c2e3404d81de 0x41406f81708177 0x584039417181a6))) (q (q (w 0x37c25d804b02ca 0x412110c0d3020a 0x1aac0b2816100e6 0x93c01d80410402) (w 0x7cc11a80a702fa 0x10402680d28083 0x9e40be803b049e 0x8d405381f303fe)) (q (w 0x9fc06f80d28083 0x882020c0a70082 0x804355810500be 0x9dc053823503e6) (w 0xa7c069404d8082 0x106a020c041009a 0x15cc2ab404d830a 0x37e0fb811c814f)))) (q (q (q (w 0xe141d1837704c5 0x4a40968085090a 0x55c337854a823b 0x106020823e82fb) (w 0x5f20f0c0ff03c1 0x90439086a10332 0x8ea0bec201047a 0x95402d40418082)) (q (w 0x1361d2804c80b7 0x5a20ccc4d706d1 0x6140dc416989b6 0x88626b866c83ff) (w 0x111a0b9c4d502e5 0x4763ed86af023a 0x17da111c24b0b79 0xe407c422781d2))) (q (q (w 0x53201cc0e701c6 0x5843b740e3853e 0x413342298ece 0x6f2119c59b047a) (w 0x173a11ac67502f2 0x88c2e941ef83de 0x158c0d186d6846f 0x4ee0eb813a8347)) (q (w 0x116c22e841302dd 0x2840ae86fa82df 0x73421540a18272 0xcaa09cc1290772) (w 0xe407941cd8916 0x106404a841e847f 0x82607f8208812b 0x95402d861f0245)))))) (q (q (q (q (q (w 0x121c36780e08247 0x9060e9810481c3 0x1eaa052c1d90149 0x2fa125c1d303ae) (w 0x24404582770f6a 0x1814032807a8117 0x26c03f87690182 0x34c3df807f853e)) (q (w 0x246081802f0496 0xe9c0e783550b31 0x149c15382b30736 0x13dc23d84790c82) (w 0x17042e681b30342 0x173c07f85c90b6e 0x93431281b6849b 0x55c0b185d30cc6))) (q (q (w 0x4a40d4824304c2 0x1d4a0b1c5d504d2 0x1843df80eb0116 0x22e125802f03fe) (w 0x173c2e982370441 0x4f40ef87050b96 0x6ec0c58365061a 0x324366807b00e6)) (q (w 0xbc3df809b00ca 0xa0c0b1808b01a6 0x1ce12580910b8e 0x26c0ab818301e5) (w 0x1ec3df81bb01ba 0x1cc032824b005e 0x1ce081812b01a6 0x9ec00781c50a45)))) (q (q (q (w 0x1bd43b881db0496 0x9a40d48625093e 0xa9c1d485c68117 0x8bc15882ab0106) (w 0x190427780bf0146 0x3c2ce859f0056 0x7cc0fc82150b7a 0x24604e80ff03ca)) (q (w 0x103432d83050b95 0x17341de859d0aca 0x170c19f811681d7 0x152415682910332) (w 0x171c05d8223049a 0xbc43b685d30242 0x1614206840f075a 0x168427b856509e2))) (q (q (w 0x8342e680ff0b3a 0x22c2ea814b0b9e 0x1714069807300b2 0x37400780eb0022) (w 0x9ec13e81670196 0x3fc2e7814b0122 0x19e404585cd0baa 0x40c069807300b2)) (q (w 0x56419981c68023 0x145c061409183b6 0x19bc079805103f2 0x76c04880ef04fa) (w 0x19e4081809d0022 0x4603980d300b2 0x15140ca851500d5 0x1eac0bb804f034e))))) (q (q (q (q (w 0x22c33c80110496 0x46069807300b2 0xd9405782370c2d 0x89406480bf08ea) (w 0x1112028c5d301fe 0x7540968051043e 0x2fc051862280a3 0x854035c5bd046e)) (q (w 0x3c02881e503e6 0x27433c80ff01ba 0x1aa028c05903aa 0x150c33781e503e6) (w 0x16407f81d500a2 0x8c2714051813a 0x1dc43d9800f017e 0x14413481a90c4a))) (q (q (w 0x16433c81db00da 0xd942cc4051813a 0x2fc06083e30486 0xac0a987c30b96) (w 0x7542e98077001e 0x27433c80ff0b9e 0x1fc05b406b893e 0xc43eb8247038e)) (q (w 0xe7c30a821b04b6 0x96c0e34031813a 0x1a8c3b48495001e 0x274028806b0062) (w 0x1c9a018c0590cf2 0x3c028c0610056 0xc412587ab0a8a 0x34c02c80110cf2)))) (q (q (q (w 0x1cf2007c10300e6 0x19040d040118382 0x1661cf847e8063 0x1d4a030c01f0001) (w 0x72407e406b8c56 0x1ce12e82dc80db 0x17b201ac02b0069 0xefc2f8860307e2)) (q (w 0x4081407f878a 0x116412a82388117 0x1adc08180af0066 0x50c34386cd0376) (w 0x24608280630116 0x40a180730205 0x95431340738206 0x3041a98188817f))) (q (q (w 0x67c03a861b013e 0xdea03ac727009e 0x56c014809f05a2 0x1d4003813f005a) (w 0x18c01580d3017e 0xa60578073020a 0x40a015c003025d 0x24c0be40298052)) (q (w 0x8043538407012e 0x18e17c874e805b 0x1ce00180670265 0x88203ac12b0d29) (w 0x134183409786da 0x27e0fb8406809b 0x73c23085810421 0x108c145840d016a))))))) (q (q (q (q (q (q (w 0x133427a85970ace 0x112a05fc2890366 0x2d405f8461041e 0x159c278828b081a) (w 0xd2426684f50b2e 0x5cc18082890366 0xb6c0b640bf8846 0x112c1248301017e)) (q (w 0x165c27883d50106 0x6cc1a484cd0a56 0x20e21181730512 0x1872026c1850099) (w 0x153a05fc023003a 0x3fc2ca40c184be 0x37608385fc8197 0x3ae0dc831f083d))) (q (q (w 0x14ea06ec0dd0ba1 0x6dc292827b033e 0x1adc3a640f3828a 0x4860078104822f) (w 0x92a097c1070116 0x4ce292843d03ee 0x80c05a87c10eb1 0x1b3c125817503ca)) (q (w 0x17542df81330772 0x12412e808b025e 0x92a024c105020e 0x20c2e74133820e) (w 0x17342ea85bf0b7a 0x41c2e485c10b6e 0x6fc0ed8133041a 0x414024812f0942)))) (q (q (q (w 0x5ca041c0ff0116 0x16fc2ea814b08a6 0x121c3d2413f825e 0x7942c1846f010a) (w 0xee400f8167016a 0x16fc09f811d0336 0x41409780490baa 0x3f2024c0830116)) (q (w 0x6dc029813104da 0x122029c1670372 0x1940004049820e 0x75c0e9810a8107) (w 0x1bac24686ac810b 0x29612c80a48117 0x38202ec05d0d69 0x7dc06e40b5876e))) (q (q (w 0x3f60fd80dc81c3 0x37208ec48701b9 0x11c406e412f8916 0x50e1db80dc827f) (w 0x3720a5c45f0779 0x117c1a241538682 0x56607f83aa82af 0x3720adc20101b9)) (q (w 0x80c06e4163840a 0x5ce27f80dc82db 0x3720bac45f0775 0x1b6c06e417d8d3e) (w 0x62607f86168307 0x3720c5c58301b9 0x1c3406e41998aae 0x67e3af80dc8337))))) (q (q (q (q (w 0x372040c0ff0101 0x188406e41a7863a 0x6ce37d80dc8353 0x3720e2c72301b9) (w 0x186406e41c98b56 0x4e00980dc839f 0x37200ac01501b9 0x1ab406e4047808e)) (q (w 0xde22f803683a7 0x37205ec45f0179 0x5a406e414d829a 0x3600680dc82d3) (w 0x3720eac79701b9 0xfc06e41df8c9a 0x70e0e180dc807f 0x1b2a053c0a701b9))) (q (q (w 0x68c06e40ff81fe 0x38e07180dc8347 0x3720e6c1cd01b9 0x16406e40a18142) (w 0x27e04f80dc80b3 0x37203fc45f00fd 0xb406e406b80d6 0x7ce3a480dc805b)) (q (w 0x372072c0e501b9 0x12406e40df81be 0x22e04580dc8093 0x3d205ac0b501b9) (w 0xcba044c08901ce 0xd6406140dd87c6 0x50c05340c38586 0x1360a1804c81eb)))) (q (q (q (w 0x7de2d187910b7d 0x4020bcc1790721 0x77a0fcc0010106 0xcf400b41df87ea) (w 0x1e40258118802f 0x71e0ed8101038e 0xaac0b3877b0459 0x7d427786850412)) (q (w 0x7ee0f581a10a8e 0x6920ffc1850295 0x7fc18241b18362 0xc415341ff8396) (w 0x17c06d85d88063 0x7041af4201820a 0x171c2e185d306da 0xd0c1a7810f0a5a))) (q (q (w 0x24c19c80a30696 0x17c30d8322821f 0x40c05785d88383 0x2be0878093020e) (w 0x11601e804501e1 0x1a040c680710015 0xc8c025823f01e2 0x80408281710d9a)) (q (w 0xd4406980450002 0xc1a5834d0686 0x2e04980af0162 0x157416383390361) (w 0xfa005c00b0146 0x8c0fc40458772 0xc02283988097 0x4e00980c8808b)))))) (q (q (q (q (q (w 0xc8c03780f101a5 0x2fc0738013082e 0x39420283dd008a 0x1f0c09d8687010a) (w 0xd3c082804b0002 0xd0c0ab82c106a2 0x6400e834b069a 0x2cc0018023004a)) (q (w 0xe0058093016e 0xbdc01e80ed0589 0x2e30d805f0382 0x16e4114805705bd) (w 0x1340c281cf0392 0x7640dd40138286 0x760cf81988033 0x8e2f381070b81))) (q (q (w 0x960c5816d0231 0xee021803b01dd 0x6ac00884750dfd 0x4f400c403d81fe) (w 0x18740aa814e8033 0x1160a982c48087 0x40dd87c30401 0x58406480c7010e)) (q (w 0x4a40b984b502ca 0x1ea025c10304c2 0x75c01780650c36 0xddc017c001020a) (w 0x752025c1030096 0x4bc0e9404d833e 0x1a640ea405f8116 0x204115836280df)))) (q (q (q (w 0x1ee01184e880e3 0x1382040c0230a5d 0x8c27240878046 0x6e011801a8117) (w 0x1ba011c02303e1 0x1261dc8049009a 0xee2026c12b0271 0x41c2ea406f82de)) (q (w 0x2641a540938c02 0x2660cd818304ae 0x84c033865702e9 0x19408040af830e) (w 0x52c1ef40b1828a 0xdc402e81e28167 0xaac118405d830e 0x2de0fa80cb09de))) (q (q (w 0x1a05fc0850375 0x36c099813b00a2 0x1e00080d3020a 0x171c2f181350bdd) (w 0x57401940c782b2 0x12ca064c1bb037a 0x65a06dc66f0da6 0x42a073c18503fa)) (q (w 0x3b62d8831f02aa 0x36e06d87bb0215 0xe02078c60b0bdd 0x97c10540ff85de) (w 0x52c05781228203 0x1b340dd82df0066 0x40c0a280b10cae 0x1874059403380ca))))) (q (q (q (q (w 0x6c405c8131058e 0x2a43ce85a30a62 0x41c019816b0c86 0x7a428d81a50a82) (w 0x414081800100ca 0x2be2ae8141067a 0x7940a880f10339 0x1494083804102ce)) (q (w 0x412e81450cae 0x7fc0af40418206 0x7ac39d815101b6 0x2a43ce803d06ca) (w 0x34c057804102d6 0x403281a50a82 0x50419e81050206 0xf840d740418aba))) (q (q (w 0x8dc08880270f22 0x157407d803302d6 0x5442e38141020a 0xce08180010242) (w 0xdc02a809d0075 0x51432b878305fe 0x8a01bc10304ba 0x1202011c3a701fe)) (q (w 0x4c41c781f7048a 0xaec16b83df018e 0x8c39f8017058e 0x156c2bf8537059a) (w 0x2ac00d808b00f6 0x35c06c83ad007a 0x7ec013808f03d6 0xcc250803702d6)))) (q (q (q (w 0x16dc2e3812102a2 0x1fc0a0833d0082 0x15342bc851b00ca 0x7a42a885850a82) (w 0x40c981a50342 0x41406983c70206 0xc7c1b840178aba 0x6e0bd81b7037a)) (q (w 0xce3dc852301d5 0x85a01bc4d90cc9 0x7e42be84c303ba 0x403281db0666) (w 0x2943d2403b8206 0x862020c1030246 0x64406084b307f2 0x34438280610f4a))) (q (q (w 0x2f202ac1030002 0xca030c10304b2 0xc7c085403382f6 0x48c0768061012a) (w 0xca030c2130206 0x40c00080610f92 0x63a030c01702ea 0xccc0e881c70012)) (q (w 0x3ea004c1030986 0x40c1b2836d0a5a 0x24067408b8aba 0x3ec1218097022e) (w 0x440518645047a 0x79436684750116 0x44c1d78083036a 0x3a40698105067a)))))))) (q (q (q (q (q (q (w 0x15e403081490282 0x5c08180010342 0x37407d40118aba 0x17dc11d81310db2) (w 0x17ec03085f9002e 0x4c406e408b8022 0x95412e80c901f6 0x40c00085fb0116)) (q (w 0x1842fc80170bee 0x197c020408b8022 0x22c0ed81d10012 0x44c0da81e508ea) (w 0x4140328141067a 0x1574081800101a6 0x18410e85f90bee 0x157c0d085790022))) (q (q (w 0xea008c01703ea 0x6b415a81db00aa 0x106081800100ca 0xdb404b879d046d) (w 0x42a02ac16b01f6 0x18608181010d4a 0x81c30d82f50d25 0x22e1b283770e0a)) (q (w 0xf423a80a300c1 0xf619e81eb011e 0xf40a880e701d9 0x10406780550116) (w 0x1940a081ad067a 0x407480d3020a 0x5ac2ae81750206 0x15e40d285410022)))) (q (q (q (w 0x8a01ec0170342 0x3c3ce802100f6 0x7b403881510596 0xcf40898027022a) (w 0x4141d7814100fe 0x1574081800101d2 0xf40a4801102d6 0x15e40d2854d0a82)) (q (w 0x7ea007c0170342 0x440b5815101e2 0x4032800f0b8e 0xd2011c1050206) (w 0x187402180ed013a 0x9e0328103035a 0x204177840b0701 0x6d40f68087068e))) (q (q (w 0x17e410e81130042 0xb241658023004e 0xe5c19e83650362 0x34c08280a90282) (w 0x5d408180010b8e 0x175c008816b0aba 0x150400785f70bea 0x15e42b281a50a9a)) (q (w 0x8ea007c0170342 0x40c0a2825501c2 0x4741d14011801e 0x5e007810304be) (w 0x6041f7831b02fd 0x5b405682328043 0xac11a8067024a 0x44007800d0036))))) (q (q (q (q (w 0x6e0818001028a 0xc1433b8045024d 0x50c02f8213056a 0x3d40234023801e) (w 0x3c0e682a1025e 0x641908654804f 0x1d9c0b084968033 0x50c019800d027a)) (q (w 0x84006402b801e 0x5e007804b002e 0x1d4041800b0ce9 0x12c41e883d3018a) (w 0x97c05a8377003a 0x5c09680e5023a 0x2e0818001001e 0xba430a870503bd))) (q (q (w 0x8600781030346 0x4fc01c812f07b1 0x424066805d0386 0xee403182f9030e) (w 0x27c04e81230006 0x4b402d80df01c2 0x186a001c00f0206 0x9603c83b9004a)) (q (w 0x13c0d681790376 0x6c001800d010a 0x34c00080290d9a 0x40c0828083001e) (w 0x6e01180088007 0x13cc28d81bf00a5 0x6940f481e10196 0x24c08386430512)))) (q (q (q (w 0x34c000801b004e 0x35408181050106 0x5ac05481510282 0x186a00dc55d0006) (w 0x3e403c853f0186 0x994027868101de 0x10a409e80570136 0x21434881b90376)) (q (w 0x20c06980010036 0x6e0018103020a 0x40c000803b0011 0x147420986828013) (w 0x1854053861b0822 0xa84097805903e6 0x5a2011c00f039a 0x7840fa806d0d1a))) (q (q (w 0x190c2fd82890c0e 0x2a407d800f020e 0x11a014c22702d6 0x8e00782a10046) (w 0x6ec0b38131016d 0x24c01180850372 0x2a400d80090052 0x1574000800302d6)) (q (w 0x40c082808301a6 0x6e0a8814101aa 0xe24011c2890061 0x5e4049808903de) (w 0x4dc010804f0d02 0x2c0158085001a 0x20c0698001002e 0x12c0a88103020a)))))) (q (q (q (q (q (w 0x1ba014c00f0036 0x12c430d840103b6 0x97c1bc8377003a 0x40c04c80e5023a) (w 0x53a00ec00f0096 0x13c0d68179004a 0x21400681bb00a2 0x6c0258029003a)) (q (w 0x406981050106 0x8a00dc00f0206 0x10da011c0930176 0x540dc804d0c6a) (w 0x3dc01180270496 0x6241138475099e 0x8dc00485cf012e 0x34c08280030106))) (q (q (w 0x40c00085d306da 0x16fc2e3800f0aba 0x2600580038036 0x4342d780210045) (w 0x133c2e780090f56 0x171c0818001002e 0xc025801b0b7e 0x6b40244009801e)) (q (w 0x2400e87ab03a2 0x12c06981050106 0x400d85c70006 0x46a001c00f0206) (w 0x32407980ad00ce 0x56c04881b302fa 0x40c0a28011005a 0x20c05f4009801e)))) (q (q (q (w 0x412005c1030002 0xa5c0a6869103b6 0x400780d30006 0xa6c0ca40118206) (w 0x3c00c8011001a 0x34c08180010006 0x101417d83228023 0x1a40a383dd011a)) (q (w 0xa5c33c814d05a6 0x3c00480130256 0xa6c0e5814c8013 0x3c006801382ee) (w 0x2c08240158012 0x440048015027a 0xc081800101a6 0x1dc1a580e48013))) (q (q (w 0x2e0078103038a 0x3408180130001 0x12c00180d30016 0xee2004c00f0012) (w 0x3c01681a9006e 0x2841dc400b82ee 0x79a008c00f005a 0x3c01f80fd052e)) (q (w 0xa6c2a280068027 0x34c009807d001a 0x40c00080030012 0x47c035400d801e) (w 0x561dc815500d2 0x440398013000d 0xc00480d3001a 0x69a003c1030002))))) (q (q (w 0x1c002816301c6 0x12c0088073002a 0x34c009800f001a 0x40c00080030012) (w 0x2c120801e800b 0xc009857502ee 0xba003c1030002 0x2a40d581e50316)) (q (w 0x190c03985df002a 0x34c003804b0022 0x400785c70012 0x142f580030206) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  intro h16 h31 h32 h55 h59 h61 h79 h95 h96 h97 h103 h114 h119 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have good : Claims4 f s2076283 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1274,(R Z2696 u114 114),(R Z4140 u112 112)⟩,⟨(R u1 Z420 1),(R (R Z1499 u95 95) u125 125),Z2991,(R u1 Z420 1)⟩,⟨(R u32 (R u16 Z780 16) 32),(R u34 Z1916 34),Z3488,(R u32 (R u16 Z780 16) 32)⟩,⟨Z1059,(R (R Z2297 u47 47) u61 61),Z3849,Z1059⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1332 82),Z2753,(R u65 Z127 65)⟩,⟨(R Z509 u66 66),Z1545,Z3071,(R Z509 u66 66)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u111 (R u103 Z2002 103) 111),Z3596,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1115 82),Z2375,Z3884,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1393 u95 95) u123 123),(R Z2800 u114 114),(R u65 Z232 65)⟩,⟨(R Z613 u80 80),(R u98 Z1736 98),(R Z3201 u61 61),(R Z613 u80 80)⟩,⟨Z952,Z2100,Z3722,Z952⟩,⟨(R u32 Z1184 32),(R u34 (R u18 Z2557 18) 34),(R Z3967 u79 79),(R u32 Z1184 32)⟩⟩,⟨⟨Z332,Z1440,Z2921,Z332⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1836 98),Z3317,(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z1009 82),(R (R Z2195 u47 47) u59 59),Z3789,(R u82 Z1009 82)⟩,⟨(R Z1230 u96 96),Z2647,(R Z4054 u107 107),(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1285,Z2706,(R u65 Z28 65)⟩,⟨(R u65 Z437 65),(R u32 Z1504 32),Z2997,(R u65 Z437 65)⟩,⟨(R u32 (R u16 Z789 16) 32),(R u98 Z1942 98),Z3496,(R u32 (R u16 Z789 16) 32)⟩,⟨Z1069,Z2329,Z3861,Z1069⟩⟩,⟨⟨Z139,Z1343,Z2776,Z139⟩,⟨Z531,(R u32 Z1617 32),(R Z3096 u59 59),Z531⟩,⟨(R u82 Z906 82),Z2028,Z3616,(R u82 Z906 82)⟩,⟨Z1129,(R u16 Z2450 16),(R Z3909 u112 112),Z1129⟩⟩,⟨⟨Z244,(R u32 Z1399 32),(R Z2805 u114 114),Z244⟩,⟨(R Z617 u80 80),Z1754,(R (R Z3226 u125 125) u128 128),(R Z617 u80 80)⟩,⟨Z963,(R u34 Z2134 34),Z3735,Z963⟩,⟨(R u32 Z1190 32),Z2598,(R Z3973 u79 79),(R u32 Z1190 32)⟩⟩,⟨⟨(R u103 Z345 103),Z1447,(R (R Z2938 u59 59) u61 61),(R u103 Z345 103)⟩,⟨Z671,(R u98 Z1841 98),Z3325,Z671⟩,⟨Z1025,Z2226,Z3813,Z1025⟩,⟨Z1247,Z2665,(R (R Z4114 u107 107) u109 109),Z1247⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1293 18),Z2732,Z88⟩,⟨(R u65 Z446 65),(R u32 Z1515 32),Z3004,(R u65 Z446 65)⟩,⟨(R u32 (R u16 Z797 16) 32),(R u98 Z1949 98),Z3543,(R u32 (R u16 Z797 16) 32)⟩,⟨Z1076,Z2333,Z3873,Z1076⟩⟩,⟨⟨Z185,(R (R Z1366 u31 31) u59 59),Z2783,Z185⟩,⟨(R (R Z560 u79 79) u107 107),(R u32 (R u16 Z1623 16) 32),(R (R Z3119 u123 123) u128 128),(R (R Z560 u79 79) u107 107)⟩,⟨Z917,(R u103 Z2044 103),Z3639,Z917⟩,⟨(R (R Z1153 u31 31) u55 55),Z2511,(R Z3951 u109 109),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z288,(R u32 Z1407 32),Z2897,Z288⟩,⟨Z631,(R u103 Z1779 103),(R u63 Z3266 63),Z631⟩,⟨Z970,(R u98 Z2152 98),Z3758,Z970⟩,⟨(R u32 Z1200 32),Z2623,(R Z3978 u79 79),(R u32 Z1200 32)⟩⟩,⟨⟨Z398,(R (R Z1470 u31 31) u61 61),(R (R Z2961 u123 123) u125 125),Z398⟩,⟨(R Z719 u80 80),Z1872,Z3335,(R Z719 u80 80)⟩,⟨Z1038,Z2235,Z3827,Z1038⟩,⟨Z1260,Z2679,(R Z4125 u109 109),Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1322 82),(R (R Z2747 u119 119) u125 125),(R u65 Z116 65)⟩,⟨(R u65 Z452 65),Z1533,(R Z3013 u114 114),(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u111 (R u103 Z1989 103) 111),Z3577,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1107 82),Z2341,Z3880,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1388 u95 95),Z2793,(R u65 Z225 65)⟩,⟨Z565,(R u34 (R u1 Z1669 1) 34),Z3195,Z565⟩,⟨Z948,Z2064,Z3649,Z948⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2537 u97 97) u114 114),(R Z3962 u79 79),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z317,Z1428,(R Z2908 u119 119),Z317⟩,⟨Z638,(R u34 Z1801 34),(R u63 Z3270 63),Z638⟩,⟨(R u82 Z999 82),(R u98 Z2161 98),Z3771,(R u82 Z999 82)⟩,⟨Z1215,(R (R Z2641 u119 119) u123 123),(R Z4000 u112 112),Z1215⟩⟩,⟨⟨(R Z403 u80 80),Z1490,Z2977,(R Z403 u80 80)⟩,⟨(R Z723 u80 80),(R u103 Z1894 103),Z3384,(R Z723 u80 80)⟩,⟨Z1052,Z2269,Z3835,Z1052⟩,⟨Z1267,Z2690,(R Z4136 u112 112),Z1267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1277,(R Z2697 u114 114),Z4147⟩,⟨(R u1 Z423 1),Z1500,Z2992,(R u1 Z423 1)⟩,⟨(R u32 (R u16 Z783 16) 32),(R u34 Z1917 34),Z3491,(R u32 (R u16 Z783 16) 32)⟩,⟨Z1063,(R (R Z2299 u47 47) u61 61),Z3854,Z1063⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1334 82),Z2755,(R u65 Z128 65)⟩,⟨Z512,Z1546,(R Z3092 u59 59),Z512⟩,⟨(R u82 Z901 82),(R (R u103 Z2007 103) u119 119),Z3602,(R u82 Z901 82)⟩,⟨(R u82 Z1120 82),(R (R Z2376 u109 109) u112 112),Z3885,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1394,(R Z2801 u114 114),(R u65 Z237 65)⟩,⟨(R Z614 u80 80),(R u98 Z1739 98),Z3220,(R Z614 u80 80)⟩,⟨Z960,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3724,Z960⟩,⟨Z1186,(R u34 (R u18 Z2560 18) 34),(R (R Z3970 u79 79) u107 107),Z1186⟩⟩,⟨⟨(R u103 Z333 103),(R Z1441 u96 96),(R (R Z2933 u59 59) u61 61),(R u103 Z333 103)⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1837 98),Z3318,(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z1011 82),(R (R Z2196 u47 47) u59 59),Z3800,(R u82 Z1011 82)⟩,⟨(R Z1234 u96 96),Z2652,(R Z4056 u112 112),(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1286,(R (R Z2721 u55 55) u61 61),(R u65 Z29 65)⟩,⟨(R u65 Z440 65),Z1507,Z2998,(R u65 Z440 65)⟩,⟨(R u32 (R u16 Z791 16) 32),(R u98 Z1943 98),Z3517,(R u32 (R u16 Z791 16) 32)⟩,⟨Z1070,Z2330,Z3864,Z1070⟩⟩,⟨⟨Z172,Z1355,Z2778,Z172⟩,⟨Z532,(R u32 (R u16 Z1618 16) 32),Z3111,Z532⟩,⟨(R u82 Z907 82),(R u103 Z2040 103),Z3619,(R u82 Z907 82)⟩,⟨Z1135,(R Z2456 u47 47),(R Z3919 u79 79),Z1135⟩⟩,⟨⟨Z275,(R u32 Z1401 32),(R Z2881 u55 55),Z275⟩,⟨Z618,Z1766,(R (R Z3227 u125 125) u128 128),Z618⟩,⟨Z964,(R u98 Z2145 98),Z3737,Z964⟩,⟨(R u32 Z1191 32),(R (R Z2616 u55 55) u59 59),(R Z3975 u79 79),(R u32 Z1191 32)⟩⟩,⟨⟨Z353,Z1452,Z2947,Z353⟩,⟨Z702,Z1850,Z3327,Z702⟩,⟨Z1027,Z2228,Z3817,Z1027⟩,⟨Z1248,Z2670,(R (R Z4115 u107 107) u112 112),Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1306 18),Z2733,(R u1 Z100 1)⟩,⟨(R u65 Z447 65),(R u32 Z1516 32),Z3007,(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1950 98),Z3553,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1083 18),Z2335,Z3874,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1367 u31 31) u59 59),Z2787,(R u1 Z206 1)⟩,⟨(R (R Z561 u79 79) u107 107),(R u32 (R Z1628 u31 31) 32),(R (R Z3120 u123 123) u128 128),(R (R Z561 u79 79) u107 107)⟩,⟨Z922,(R u103 Z2047 103),Z3641,Z922⟩,⟨(R (R Z1154 u31 31) u55 55),Z2512,(R Z3952 u112 112),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z300,(R u32 Z1412 32),Z2898,Z300⟩,⟨Z633,(R u103 Z1791 103),(R u63 Z3267 63),Z633⟩,⟨(R u18 Z971 18),(R u98 Z2154 98),Z3762,(R u18 Z971 18)⟩,⟨Z1211,Z2624,(R Z3979 u79 79),Z1211⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z1471 u31 31) u61 61),(R (R Z2964 u123 123) u125 125),(R Z400 u80 80)⟩,⟨(R Z720 u80 80),(R Z1875 u39 39),Z3337,(R Z720 u80 80)⟩,⟨Z1039,Z2239,Z3829,Z1039⟩,⟨Z1262,Z2680,(R Z4132 u109 109),Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1323 82),(R (R Z2748 u119 119) u125 125),(R u65 Z117 65)⟩,⟨Z486,Z1534,(R Z3015 u114 114),Z486⟩,⟨(R u82 (R u65 Z862 65) 82),(R u111 (R u103 Z1993 103) 111),Z3579,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1108 82),Z2343,Z3881,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1389 u95 95) u123 123),Z2794,(R u65 Z226 65)⟩,⟨Z595,(R u34 Z1720 34),(R Z3198 u61 61),Z595⟩,⟨Z949,Z2065,Z3661,Z949⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2538 u97 97) u114 114),(R Z3963 u79 79),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z322 u39 39),Z1429,(R (R Z2909 u119 119) u128 128),(R Z322 u39 39)⟩,⟨Z640,(R u34 Z1811 34),(R u63 (R u32 Z3271 32) 63),Z640⟩,⟨(R u82 Z1000 82),(R u98 Z2163 98),Z3773,(R u82 Z1000 82)⟩,⟨Z1218,(R (R Z2642 u119 119) u123 123),(R Z4025 u112 112),Z1218⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z1495 u95 95) u125 125),Z2978,(R Z404 u80 80)⟩,⟨(R u16 Z729 16),(R (R Z1903 u97 97) u109 109),Z3385,(R u16 Z729 16)⟩,⟨Z1053,(R (R Z2270 u107 107) u112 112),Z3837,Z1053⟩,⟨Z1268,Z2691,(R Z4137 u112 112),Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1280,(R Z2699 u114 114),(R u65 Z25 65)⟩,⟨(R u1 Z424 1),(R u32 Z1501 32),Z2994,(R u1 Z424 1)⟩,⟨(R u32 (R u16 Z785 16) 32),(R u34 Z1922 34),Z3493,(R u32 (R u16 Z785 16) 32)⟩,⟨Z1064,(R (R Z2300 u47 47) u61 61),Z3858,Z1064⟩⟩,⟨⟨(R u65 Z129 65),Z1337,Z2767,(R u65 Z129 65)⟩,⟨Z522,(R Z1549 u96 96),(R Z3093 u59 59),Z522⟩,⟨(R u82 Z902 82),Z2011,Z3613,(R u82 Z902 82)⟩,⟨(R u82 Z1121 82),(R (R Z2377 u109 109) u112 112),Z3886,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1395 32),(R Z2802 u114 114),(R u65 Z238 65)⟩,⟨Z615,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3224 u125 125) u128 128),Z615⟩,⟨Z961,(R (R (R Z2116 u97 97) u107 107) u109 109),Z3730,Z961⟩,⟨(R u32 Z1187 32),(R u34 (R u18 Z2561 18) 34),(R (R Z3971 u79 79) u109 109),(R u32 Z1187 32)⟩⟩,⟨⟨(R u103 Z336 103),(R Z1442 u96 96),(R (R Z2934 u59 59) u61 61),(R u103 Z336 103)⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1839 98),Z3319,(R (R Z668 u79 79) u109 109)⟩,⟨(R u82 Z1012 82),Z2223,Z3803,(R u82 Z1012 82)⟩,⟨Z1235,Z2655,Z4063,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1288,(R (R Z2722 u55 55) u61 61),(R u65 Z31 65)⟩,⟨(R u65 Z441 65),Z1510,Z3001,(R u65 Z441 65)⟩,⟨(R u32 (R u16 Z793 16) 32),(R u98 Z1944 98),Z3539,(R u32 (R u16 Z793 16) 32)⟩,⟨Z1072,Z2331,Z3866,Z1072⟩⟩,⟨⟨Z175,(R (R Z1363 u31 31) u59 59),Z2781,Z175⟩,⟨Z541,(R u32 (R u16 Z1620 16) 32),Z3112,Z541⟩,⟨(R u82 Z910 82),(R u103 Z2041 103),Z3620,(R u82 Z910 82)⟩,⟨Z1141,Z2488,(R Z3931 u112 112),Z1141⟩⟩,⟨⟨Z282,Z1403,(R Z2883 u55 55),Z282⟩,⟨Z622,(R Z1769 u39 39),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z622⟩,⟨Z966,(R u98 Z2148 98),Z3739,Z966⟩,⟨Z1192,(R (R Z2619 u55 55) u59 59),(R Z3976 u79 79),Z1192⟩⟩,⟨⟨Z391,Z1464,(R (R Z2959 u123 123) u125 125),Z391⟩,⟨Z717,Z1852,Z3328,Z717⟩,⟨Z1032,Z2229,Z3823,Z1032⟩,⟨Z1251,Z2671,(R Z4116 u107 107),Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1316 82),Z2736,(R u1 Z101 1)⟩,⟨(R u65 Z449 65),Z1525,Z3010,(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u103 Z1985 103),Z3572,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1094 18),Z2337,Z3875,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1370,Z2788,(R u1 Z207 1)⟩,⟨(R (R Z563 u79 79) u107 107),(R u34 (R u1 Z1663 1) 34),(R (R Z3122 u123 123) u128 128),(R (R Z563 u79 79) u107 107)⟩,⟨Z934,Z2053,Z3642,Z934⟩,⟨(R (R Z1155 u31 31) u55 55),Z2513,Z3960,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z308,Z1423,(R (R Z2906 u119 119) u128 128),Z308⟩,⟨Z634,(R (R Z1796 u97 97) u107 107),(R u63 (R u32 Z3268 32) 63),Z634⟩,⟨(R u82 Z997 82),(R u98 Z2157 98),Z3763,(R u82 Z997 82)⟩,⟨Z1212,Z2630,(R Z3980 u79 79),Z1212⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z1473 u31 31) u61 61),Z2965,(R Z401 u80 80)⟩,⟨(R Z721 u80 80),(R u103 Z1881 103),Z3339,(R Z721 u80 80)⟩,⟨Z1048,Z2249,Z3830,Z1048⟩,⟨Z1264,Z2681,(R Z4133 u112 112),Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1325 82),(R (R Z2750 u119 119) u125 125),(R u65 Z125 65)⟩,⟨Z497,Z1535,(R Z3016 u114 114),Z497⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1997 103),Z3589,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1109 82),Z2345,Z3882,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1390 u95 95) u123 123),Z2795,(R u65 Z227 65)⟩,⟨Z599,(R u34 (R Z1729 u2 2) 34),(R Z3199 u61 61),Z599⟩,⟨Z950,Z2076,Z3668,Z950⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2539 u97 97) u114 114),(R Z3964 u79 79),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z329,Z1430,(R (R Z2910 u119 119) u128 128),Z329⟩,⟨Z650,(R u34 Z1813 34),(R u63 (R u32 Z3273 32) 63),Z650⟩,⟨(R u82 Z1007 82),(R (R Z2191 u47 47) u59 59),Z3774,(R u82 Z1007 82)⟩,⟨Z1224,(R (R Z2645 u119 119) u123 123),(R Z4040 u109 109),Z1224⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z1496 u95 95) u125 125),Z2989,(R Z405 u80 80)⟩,⟨(R (R Z750 u31 31) u47 47),Z1905,Z3441,(R (R Z750 u31 31) u47 47)⟩,⟨Z1057,(R (R Z2271 u107 107) u112 112),Z3847,Z1057⟩,⟨Z1271,Z2692,(R Z4138 u112 112),Z1271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1282,Z2700,(R u65 Z26 65)⟩,⟨(R u65 Z434 65),(R u32 Z1502 32),Z2995,(R u65 Z434 65)⟩,⟨(R u32 (R u16 Z787 16) 32),(R u98 Z1937 98),Z3495,(R u32 (R u16 Z787 16) 32)⟩,⟨Z1065,(R (R Z2302 u47 47) u61 61),Z3860,Z1065⟩⟩,⟨⟨(R u65 Z130 65),Z1341,Z2768,(R u65 Z130 65)⟩,⟨Z528,(R Z1550 u96 96),(R Z3094 u59 59),Z528⟩,⟨(R u82 Z903 82),Z2025,Z3614,(R u82 Z903 82)⟩,⟨Z1126,(R u16 Z2448 16),(R Z3897 u79 79),Z1126⟩⟩,⟨⟨(R u65 Z239 65),Z1398,(R Z2804 u114 114),(R u65 Z239 65)⟩,⟨(R Z616 u80 80),Z1746,(R (R Z3225 u125 125) u128 128),(R Z616 u80 80)⟩,⟨Z962,(R u34 Z2131 34),Z3733,Z962⟩,⟨Z1189,Z2594,(R (R Z3972 u79 79) u112 112),Z1189⟩⟩,⟨⟨(R u103 Z342 103),(R Z1446 u96 96),(R (R Z2935 u59 59) u61 61),(R u103 Z342 103)⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1840 98),Z3321,(R (R Z670 u79 79) u109 109)⟩,⟨Z1023,Z2224,Z3806,Z1023⟩,⟨Z1236,Z2664,(R Z4085 u112 112),Z1236⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1290 18),(R (R Z2724 u55 55) u61 61),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u65 Z443 65),(R u32 Z1513 32),Z3003,(R u65 Z443 65)⟩,⟨(R u32 (R u16 Z796 16) 32),(R u98 Z1948 98),Z3540,(R u32 (R u16 Z796 16) 32)⟩,⟨Z1074,Z2332,Z3868,Z1074⟩⟩,⟨⟨Z184,(R (R Z1364 u31 31) u59 59),Z2782,Z184⟩,⟨Z546,(R u32 (R u16 Z1622 16) 32),(R (R Z3118 u123 123) u128 128),Z546⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u103 Z2043 103),Z3632,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2499,(R Z3940 u79 79),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z287,Z1404,(R Z2884 u55 55),Z287⟩,⟨Z628,(R u103 Z1778 103),(R u63 Z3265 63),Z628⟩,⟨Z967,(R u98 Z2151 98),Z3756,Z967⟩,⟨(R u32 Z1197 32),(R (R Z2620 u55 55) u59 59),(R Z3977 u79 79),(R u32 Z1197 32)⟩⟩,⟨⟨Z395,(R (R Z1469 u31 31) u61 61),(R (R Z2960 u123 123) u125 125),Z395⟩,⟨(R Z718 u80 80),Z1860,Z3333,(R Z718 u80 80)⟩,⟨Z1037,Z2231,Z3826,Z1037⟩,⟨Z1259,Z2678,(R (R Z4124 u109 109) u112 112),Z1259⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1319 82),Z2745,(R u1 Z103 1)⟩,⟨(R u65 Z450 65),Z1532,(R Z3012 u114 114),(R u65 Z450 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u111 (R u103 Z1986 103) 111),Z3575,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1103 82),Z2339,Z3879,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1381,Z2789,(R u1 Z212 1)⟩,⟨(R (R Z564 u79 79) u107 107),(R u34 (R u1 Z1666 1) 34),Z3177,(R (R Z564 u79 79) u107 107)⟩,⟨Z935,Z2056,Z3644,Z935⟩,⟨(R (R Z1177 u95 95) u119 119),Z2525,(R Z3961 u79 79),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z314,Z1424,(R (R Z2907 u119 119) u128 128),Z314⟩,⟨Z637,(R u34 Z1800 34),(R u63 Z3269 63),Z637⟩,⟨(R u82 Z998 82),(R u98 Z2160 98),Z3765,(R u82 Z998 82)⟩,⟨Z1214,Z2636,(R Z3999 u112 112),Z1214⟩⟩,⟨⟨Z402,Z1478,Z2966,Z402⟩,⟨Z722,(R u103 Z1882 103),Z3341,Z722⟩,⟨Z1051,Z2265,Z3832,Z1051⟩,⟨Z1265,Z2682,(R Z4135 u112 112),Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1329 82),(R (R Z2752 u119 119) u125 125),(R u65 Z126 65)⟩,⟨Z498,Z1536,(R Z3017 u114 114),Z498⟩,⟨(R u82 (R u65 Z866 65) 82),(R u111 (R u103 Z1999 103) 111),Z3591,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1113 82),Z2374,Z3883,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1392 u95 95) u123 123),Z2799,(R u65 Z231 65)⟩,⟨(R Z612 u80 80),(R u98 Z1735 98),(R Z3200 u61 61),(R Z612 u80 80)⟩,⟨Z951,Z2077,Z3716,Z951⟩,⟨Z1182,(R u34 (R u18 Z2551 18) 34),(R Z3965 u79 79),Z1182⟩⟩,⟨⟨(R u103 Z330 103),Z1436,Z2912,(R u103 Z330 103)⟩,⟨Z652,(R u98 Z1828 98),(R u63 (R u32 Z3274 32) 63),Z652⟩,⟨(R u82 Z1008 82),(R (R Z2193 u47 47) u59 59),Z3787,(R u82 Z1008 82)⟩,⟨Z1227,(R (R Z2646 u119 119) u123 123),(R Z4041 u112 112),Z1227⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1497 u95 95) u125 125),Z2990,(R u1 Z417 1)⟩,⟨(R u16 Z778 16),(R u34 Z1910 34),Z3465,(R u16 Z778 16)⟩,⟨Z1058,Z2285,Z3848,Z1058⟩,⟨Z1273,Z2693,(R Z4139 u112 112),Z1273⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
