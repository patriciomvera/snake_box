import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2577457 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044931) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046766631) (lf 2039961) (lf 3359031)) (node (lf 43431850270727) (lf 102816619585683) (lf 860261) (lf 3285391)) (node (lf 10268893331) (lf 1679555) (lf 1892559) (lf 113259898847256)) (node (lf 85837127537679366701088780) (lf 8707854109071898132620) (lf 16980541676) (lf 1876131))) (node (node (node (lf 4764852231) (lf 14630559834) (lf 4764852231) (lf 4764852231)) (lf 129205167055019) (lf 120960977551514) (lf 3195205)) (node (lf 113809185431687) (lf 2007221) (lf 127008828350631) (lf 3252619)) (node (lf 10268893333) (lf 13893165191) (lf 1666395641519816754) (lf 102265050841116)) (node (lf 87421577519247) (lf 13893165199) (lf 3260675) (lf 119858445107246))) (node (node (node (lf 109961364504713) (lf 15435874405) (lf 109961364504713) (lf 109961364504713)) (lf 1433647) (lf 139103053766861) (lf 3162451)) (node (lf 3422724115) (lf 136351657132184) (lf 1630362445917470794) (lf 3506559)) (node (lf 32437673615371) (lf 50033081294923) (lf 68727329415253) (lf 95668115193886)) (node (lf 10625756950164750401552) (lf 63228026200147) (lf 3490067) (lf 12214640694))) (node (node (node (lf 13624369291) (lf 131957099724906) (lf 13624369291) (lf 13624369291)) (lf 131953073684624) (lf 12987084341976450695248) (lf 3539297)) (node (lf 7748434236364146507923) (lf 33539064504349) (lf 110016824881924623227781164) (lf 15369109520)) (node (lf 102815008776339) (lf 8634058123378647646346) (lf 2039929) (lf 11677319203)) (node (lf 1876149) (lf 1745107) (lf 3178789) (lf 131953878499386)))) (node (node (node (node (lf 1597575) (lf 16913031292) (lf 1597575) (lf 1597575)) (lf 58827026571307) (lf 50033349713947) (lf 3506487)) (node (lf 25840603750411) (lf 6863008549520194945170) (lf 1908965) (lf 3457393)) (node (lf 10268893319) (lf 1876169) (lf 1974385) (lf 15369175064)) (node (lf 120956816408724) (lf 44535523106831) (lf 1056863) (lf 16107044899))) (node (node (node (lf 13355786375) (lf 131956025983066) (lf 13355786375) (lf 13355786375)) (lf 8633913991695749628042) (lf 53332555817037) (lf 3342661)) (node (lf 113810124955787) (lf 170427993702422) (lf 66528037642343) (lf 3506553)) (node (lf 1253513) (lf 5436416071) (lf 134706483585203) (lf 119857237147676)) (node (lf 10671538318) (lf 53331750412361) (lf 3416479) (lf 126455514972206))) (node (node (node (lf 2885804043) (lf 16107044965) (lf 2885804043) (lf 2885804043)) (lf 166029410222094) (lf 139103053652125) (lf 3391835)) (node (lf 3422773267) (lf 33539064422427) (lf 15906726115) (lf 86871082516496)) (node (lf 50031738707979) (lf 99739700883462732043010058) (lf 112434676543674628493180980) (lf 13087522846)) (node (lf 417827) (lf 16309199059) (lf 3375385) (lf 131953610063926))) (node (node (node (lf 86321394720907) (lf 133057014022256) (lf 86321394720907) (lf 86321394720907)) (lf 63225878454323) (lf 12987084341976450596896) (lf 3359079)) (node (lf 86321931657363) (lf 68723570860061) (lf 139104127639725) (lf 133050571571216)) (node (lf 120409073901723) (lf 7315497035) (lf 206716776947816) (lf 12482723875)) (node (lf 56628003282983) (lf 2007253) (lf 3326245) (lf 13825065027)))) (node (node (node (node (lf 1335443) (lf 15369617486) (lf 1335443) (lf 1335443)) (lf 58827026554891) (lf 12765570287405265141786) (lf 3473723)) (node (lf 43432789794823) (lf 1482805) (lf 57731273482279) (lf 3359091)) (node (lf 100615985488007) (lf 1026937276964864194) (lf 1657395039200706664) (lf 133051108442136)) (node (lf 18144022454295) (lf 12322848423588720590862) (lf 8658067553) (lf 16644333688))) (node (node (node (lf 11208417415) (lf 827488) (lf 11208417415) (lf 11208417415)) (lf 4094009357) (lf 68725987057749) (lf 3195211)) (node (lf 6420178585566483398790) (lf 12282388631) (lf 66527500754985) (lf 3375485)) (node (lf 32437673631771) (lf 7047028745) (lf 134156727763122) (lf 126454307012636)) (node (lf 53328528793629) (lf 62128917192781) (lf 3547567) (lf 136351119769646))) (node (node (node (lf 80396297311661228071944203) (lf 16644874360) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 1433743) (lf 1135028616763637916) (lf 3244381)) (node (lf 10403094675) (lf 1414163272302936090) (lf 15772442795) (lf 100065222246416)) (node (lf 87421711769739) (lf 129207314784459) (lf 136905641320629) (lf 10604027934)) (node (lf 1466531) (lf 16309182611) (lf 3391773) (lf 13087752250))) (node (node (node (lf 112710479126669) (lf 138554706460786) (lf 112710479126669) (lf 112710479126669)) (lf 63225610002451) (lf 106993846205060452603936802) (lf 3539303)) (node (lf 17044108140563) (lf 680003) (lf 8855504637150434525356) (lf 86871619387416)) (node (lf 8043492070650799079562) (lf 14027432139) (lf 68727329366109) (lf 13825064995)) (node (lf 56628003266567) (lf 1728711) (lf 3359023) (lf 1597536)))) (node (node (node (node (lf 1006706695) (lf 133054732320846) (lf 1006706695) (lf 1006706695)) (lf 102815948431499) (lf 120410684874907) (lf 3309885)) (node (lf 81605370723237347941498886) (lf 1482931) (lf 1612345848116068390) (lf 3506547)) (node (lf 6715326495144419672198) (lf 13893181639) (lf 1990771) (lf 10469269532)) (node (lf 10551960966121102983190) (lf 14027448463) (lf 3162371) (lf 102266258800686))) (node (node (node (lf 9740205152083120300038) (lf 16107044960) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15906218155) (lf 68725987057693) (lf 3457359)) (node (lf 9731956877) (lf 2039991) (lf 136904835915977) (lf 3383707)) (node (lf 32437539397643) (lf 1908937) (lf 2007157) (lf 136349911810076)) (node (lf 18143888220177) (lf 114912858316945) (lf 3326221) (lf 13087719478))) (node (node (node (lf 10403045515) (lf 131956831289446) (lf 10403045515) (lf 10403045515)) (lf 1417361) (lf 6376087631) (lf 3440993)) (node (lf 14161207443) (lf 12550815914) (lf 62129722712141) (lf 113259361976336)) (node (lf 120407060603027) (lf 120410416439435) (lf 139104933028021) (lf 131951999451166)) (node (lf 1417379) (lf 7852433491) (lf 3473695) (lf 12483076154))) (node (node (lf 17043571204107) (lf 102816619602099) (lf 8634112179769926238370) (lf 3441003)) (node (lf 30238247673863) (lf 1728707) (lf 1974447) (lf 100065759117336)) (node (lf 8043618172539877081226) (lf 14832771277) (lf 14020102025498824900668) (lf 786467)) (node (lf 127005875298439) (lf 2040021) (lf 3506479) (lf 15435874371))))) (node (node (node (node (node (lf 1138823) (lf 16107724912) (lf 1138823) (lf 1138823)) (lf 7046766601) (lf 136353670561944) (lf 3408183)) (node (lf 25840603766799) (lf 133603213631667) (lf 893029) (lf 3375473)) (node (lf 87421443301511) (lf 1745091) (lf 1892527) (lf 119856968712216)) (node (lf 121506572230797) (lf 1695823) (lf 16980541660) (lf 15436374118))) (node (node (node (lf 2617434119) (lf 15369715802) (lf 2617434119) (lf 2617434119)) (lf 129205167022219) (lf 120410617757850) (lf 3227973)) (node (lf 96217938927759) (lf 1499191) (lf 15503777959) (lf 3375481)) (node (lf 10268893333) (lf 15503777927) (lf 1666395641519685682) (lf 10469531676)) (node (lf 87421510402190) (lf 936862535504150670) (lf 3293443) (lf 11677728814))) (node (node (node (lf 1138699) (lf 15436914790) (lf 1138699) (lf 1138699)) (lf 25841409253391) (lf 121510733389981) (lf 3277139)) (node (lf 1812127763) (lf 1531963) (lf 1630362445917470762) (lf 3539327)) (node (lf 50029859659787) (lf 58829979639883) (lf 68727329415221) (lf 100066161770526)) (node (lf 1335331) (lf 63228026183699) (lf 3178773) (lf 15369420854))) (node (node (node (lf 13624500363) (lf 133056611369066) (lf 13624500363) (lf 13624500363)) (lf 1466419) (lf 12986944728738600452128) (lf 3162467)) (node (lf 46731190542357) (lf 68723570860085) (lf 139104396091627) (lf 126453501706256)) (node (lf 120407194820755) (lf 1679437) (lf 1693423836756607080) (lf 11678277678)) (node (lf 125356406571170) (lf 14832804051) (lf 3227941) (lf 133053390143546)))) (node (node (node (node (lf 1204363) (lf 119860592590926) (lf 1204363) (lf 1204363)) (lf 58827831877675) (lf 12765570287955625001034) (lf 3522871)) (node (lf 43432789794827) (lf 8929061901273753084066) (lf 1941733) (lf 3482023)) (node (lf 100615985488019) (lf 1745101) (lf 70926084186217) (lf 126454038577176)) (node (lf 120956816408716) (lf 43435743043599) (lf 25636634718) (lf 16107462768))) (node (node (node (lf 10134610055) (lf 133055537627226) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 68725987057755) (lf 3211591)) (node (lf 96217938911367) (lf 170427993604118) (lf 62129454243913) (lf 3539321)) (node (lf 1269787) (lf 7047028807) (lf 133605898215603) (lf 10469769244)) (node (lf 87421510402190) (lf 62128917192783) (lf 3449251) (lf 128654538260526))) (node (node (node (lf 5033287691) (lf 16108003440) (lf 5033287691) (lf 5033287691)) (lf 1360112928808026126) (lf 1135028616763703500) (lf 3473755)) (node (lf 5570256915) (lf 32439015923739) (lf 15906726091) (lf 9663963152)) (node (lf 85231410240267290920763402) (lf 99740291233316286277107722) (lf 112434676557187076642734132) (lf 113260301500446)) (node (lf 811043) (lf 133605361361107) (lf 3490073) (lf 133053121708086))) (node (node (node (lf 95118293049483) (lf 136355548954736) (lf 95118293049483) (lf 95118293049483)) (lf 63225475784723) (lf 12987084341976316379168) (lf 3408231)) (node (lf 99516339658901) (lf 11658900734476825231388) (lf 139104396091597) (lf 136349106503696)) (node (lf 120409073868947) (lf 6241787981) (lf 2040053) (lf 12483584058)) (node (lf 56628540153895) (lf 1745045) (lf 3211559) (lf 13826023502)))) (node (node (node (node (lf 1597587) (lf 126457662455886) (lf 1597587) (lf 1597587)) (lf 58827831861259) (lf 121510733439179) (lf 3506491)) (node (lf 43433863536647) (lf 4094074931) (lf 57731273252903) (lf 3391859)) (node (lf 10671546503) (lf 1630279) (lf 1657395039200706640) (lf 136349643374616)) (node (lf 18144022454287) (lf 12322848423038629232654) (lf 8658034801) (lf 16912449571))) (node (node (node (lf 13355901063) (lf 1876064) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 53332555767837) (lf 3244363)) (node (lf 7600842263877932630150) (lf 100617260679318) (lf 66528037642313) (lf 3391869)) (node (lf 50029859676187) (lf 1646791) (lf 1099011914909499570) (lf 128653330300956)) (node (lf 18144022437905) (lf 62128917192777) (lf 3383707) (lf 138550143057966))) (node (node (node (lf 9597722763) (lf 16912449637) (lf 9597722763) (lf 9597722763)) (lf 1433773) (lf 6510338139) (lf 3318163)) (node (lf 12013707411) (lf 1414162721943142426) (lf 1062978719843958954) (lf 102264245534736)) (node (lf 102815008792731) (lf 120410282221707) (lf 139104664576213) (lf 15369224222)) (node (lf 1859747) (lf 133605361344659) (lf 3359007) (lf 113262180548666))) (node (node (node (lf 112711552966797) (lf 138555109113976) (lf 112711552966797) (lf 112711552966797)) (lf 63225878437907) (lf 106994141352965631956762658) (lf 3309929)) (node (lf 30238247673875) (lf 811075) (lf 1974507) (lf 10200834072)) (node (lf 8043618172539944263826) (lf 14832738507) (lf 68727329366077) (lf 13825761358)) (node (lf 56628540137479) (lf 1728663) (lf 3408175) (lf 1876035)))) (node (node (node (node (lf 2617319431) (lf 136353267253326) (lf 2617319431) (lf 2617319431)) (lf 129205167038635) (lf 120960977617098) (lf 3350935)) (node (lf 87420906365067) (lf 12148170901) (lf 1612345298024710182) (lf 3539315)) (node (lf 1253401) (lf 15503794375) (lf 64329148555347) (lf 10940022812)) (node (lf 10551960966121102983182) (lf 13893198023) (lf 3187075) (lf 11677491246))) (node (node (node (lf 84122371432583) (lf 16241279072) (lf 84122371432583) (lf 84122371432583)) (lf 1417357) (lf 105181121517887267174711324) (lf 3490127)) (node (lf 936828446616682632) (lf 1482905) (lf 1117024664621449416) (lf 3408255)) (node (lf 50031738724379) (lf 1646729) (lf 68727597867123) (lf 138548935098396)) (node (lf 53328528777241) (lf 114912858284177) (lf 3211535) (lf 113261912113206))) (node (node (node (lf 11476787339) (lf 133056342933606) (lf 11476787339) (lf 11476787339)) (lf 1974445) (lf 6376087583) (lf 3473761)) (node (lf 12013756563) (lf 12550815898) (lf 62129722712109) (lf 119856431841296)) (node (lf 102814874558603) (lf 129207314768011) (lf 9298276040563618513076) (lf 133051511095326)) (node (lf 1482915) (lf 7852499029) (lf 3490079) (lf 15369453626))) (node (node (lf 25839664226315) (lf 133602945179827) (lf 8929260084949279064226) (lf 3457387)) (node (lf 30238650327059) (lf 1859779) (lf 1925351) (lf 102264782405656)) (node (lf 1286173) (lf 15906513101) (lf 14020102025498824769596) (lf 1335392)) (node (lf 819750800901554310) (lf 1745049) (lf 3522863) (lf 15436636262))))) (node (node (node (node (node (lf 1204359) (lf 16241942642) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 1794139) (lf 3424567)) (node (lf 43432789811215) (lf 133602945163411) (lf 958565) (lf 3408241)) (node (lf 100615985504407) (lf 1679561) (lf 1695919) (lf 10201333784)) (node (lf 86321998758028) (lf 44535523139655) (lf 16980476124) (lf 15704342563))) (node (node (node (lf 4764917767) (lf 126458467762266) (lf 4764917767) (lf 4764917767)) (lf 8633859947400709554314) (lf 1810525) (lf 3260741)) (node (lf 113810124972175) (lf 30239992635415) (lf 1044962122311188646) (lf 3424633)) (node (lf 1253527) (lf 8486430125394151096454) (lf 1666395090623021106) (lf 13087506460)) (node (lf 10671571094) (lf 1712209) (lf 3326211) (lf 11677769774))) (node (node (node (lf 5033271307) (lf 15704342629) (lf 5033271307) (lf 5033271307)) (lf 166029410254886) (lf 139103053766813) (lf 3342675)) (node (lf 3422740499) (lf 33539064487979) (lf 1630362445917274154) (lf 83572547584016)) (node (lf 50031738740763) (lf 50033081278475) (lf 68727597867093) (lf 102265185058846)) (node (lf 319523) (lf 12470404363979179180050) (lf 3227925) (lf 126456051843126))) (node (node (node (lf 1155085) (lf 136355146301546) (lf 1155085) (lf 1155085)) (lf 32439284441139) (lf 12987084341976450695200) (lf 3309923)) (node (lf 46732801187861) (lf 33539064438813) (lf 132507057873101) (lf 128652524994576)) (node (lf 102815008776331) (lf 5436448843) (lf 1693423836756607080) (lf 12214255651)) (node (lf 1368103) (lf 16443416787) (lf 3260709) (lf 136351925076026)))) (node (node (node (node (lf 1335435) (lf 13825212494) (lf 1335435) (lf 1335435)) (lf 32438747488267) (lf 12765570287955625000986) (lf 3359035)) (node (lf 43433863536651) (lf 8929043885775664726162) (lf 2007269) (lf 3506545)) (node (lf 10671546515) (lf 1876173) (lf 62129722695761) (lf 128653061865496)) (node (lf 120956816359564) (lf 12322848423588720623686) (lf 8658067577) (lf 16241680498))) (node (node (node (lf 11208351879) (lf 136354072559706) (lf 11208351879) (lf 11208351879)) (lf 4094009387) (lf 53332555816989) (lf 3342663)) (node (lf 113810124955783) (lf 1396146124410372118) (lf 62129454243881) (lf 3187075)) (node (lf 17044376608787) (lf 7047094345) (lf 134156727894226) (lf 10469810204)) (node (lf 18144022470681) (lf 53331750412305) (lf 3482023) (lf 131953073193006))) (node (node (node (lf 5033385995) (lf 16242221170) (lf 5033385995) (lf 5033385995)) (lf 1433771) (lf 995415378645057692) (lf 3490139)) (node (lf 5570453523) (lf 1414163272303001642) (lf 15906726059) (lf 10939924496)) (node (lf 85232590957988797898440714) (lf 120410416455883) (lf 139104933028083) (lf 119857371365406)) (node (lf 1368227) (lf 16309248211) (lf 3522841) (lf 136351656640566))) (node (node (node (lf 112710479093899) (lf 138554572243056) (lf 112710479093899) (lf 112710479093899)) (lf 32439284424723) (lf 1859683) (lf 3424615)) (node (lf 954862087250813074) (lf 581699) (lf 139104396091565) (lf 138548129792016)) (node (lf 120409073868939) (lf 7315529805) (lf 2040041) (lf 1597475)) (node (lf 30239724199943) (lf 16443482325) (lf 3326247) (lf 14631329882)))) (node (node (node (node (lf 873787397950750854) (lf 128656685744206) (lf 873787397950750854) (lf 873787397950750854)) (lf 90067113590792198824411146) (lf 121510733439131) (lf 3522875)) (node (lf 43433863667727) (lf 7852171315) (lf 1612345848116297798) (lf 3424627)) (node (lf 12282224791) (lf 12027628456416746422278) (lf 1657395039200673872) (lf 138548666662936)) (node (lf 18144022421519) (lf 114912858300615) (lf 8658034785) (lf 16912769148))) (node (node (node (lf 13356032135) (lf 15435874400) (lf 13356032135) (lf 13356032135)) (lf 1417387) (lf 68725987057741) (lf 3342667)) (node (lf 1187857) (lf 1499317) (lf 66528037642281) (lf 3416479)) (node (lf 32437539397651) (lf 13490512009) (lf 1099011914909499570) (lf 131951865233436)) (node (lf 53328528793625) (lf 62128917192721) (lf 3227913) (lf 102266795671606))) (node (node (node (lf 10403029131) (lf 16913309820) (lf 10403029131) (lf 10403029131)) (lf 1433745) (lf 6510338127) (lf 3375457)) (node (lf 10403111059) (lf 102816351084699) (lf 1941613) (lf 9664225296)) (node (lf 120407194837147) (lf 129206375243915) (lf 139104664576181) (lf 126454441230366)) (node (lf 434217) (lf 8929206032956583854226) (lf 3408159) (lf 119859250413626))) (node (node (lf 918828892453707914) (lf 92487031301390908245950482) (lf 106994141370980030466244642) (lf 3359083)) (node (lf 17044108140551) (lf 1630403) (lf 1974503) (lf 10939990040)) (node (lf 8043618172539944263818) (lf 15906480331) (lf 68727329235005) (lf 14630469667)) (node (lf 88859811084653856798556166) (lf 1630359) (lf 3440943) (lf 1597541)))) (node (node (node (node (lf 1543626759) (lf 138552290541646) (lf 1543626759) (lf 1543626759)) (lf 129204227498123) (lf 990912328639266970) (lf 3547567)) (node (lf 113809185431691) (lf 16443154611) (lf 15504007367) (lf 3277173)) (node (lf 1261025489527685140) (lf 13490512007) (lf 64329148424243) (lf 95667980976156)) (node (lf 10551960966121102950414) (lf 113813078204559) (lf 3195139) (lf 13087653934))) (node (node (node (lf 110510650499207) (lf 16643981408) (lf 110510650499207) (lf 110510650499207)) (lf 1941677) (lf 139103053766869) (lf 3539279)) (node (lf 1204243) (lf 2039989) (lf 1925227) (lf 3441023)) (node (lf 32437673615379) (lf 15638012041) (lf 66528306159701) (lf 10603487262)) (node (lf 53328528777233) (lf 1080978823360118984) (lf 3244303) (lf 119858981978166))) (node (node (node (lf 13624270987) (lf 136354877866086) (lf 13624270987) (lf 13624270987)) (lf 16174653585) (lf 6375989279) (lf 3490145)) (node (lf 14161240211) (lf 12550750362) (lf 68727060930637) (lf 9664462864)) (node (lf 120407060603019) (lf 8043708269824413548682) (lf 9150688575524852891828) (lf 136350046027806)) (node (lf 1482925) (lf 6241820693) (lf 3522847) (lf 126456320278586))) (node (node (lf 17043571204103) (lf 102816485367955) (lf 8929278099347788546210) (lf 3539307)) (node (lf 30238650327047) (lf 11953940565911115726914) (lf 1925327) (lf 10201096216)) (node (lf 51129237069845) (lf 15906611405) (lf 14020102025498287898684) (lf 1876003)) (node (lf 1035927981531652258) (lf 2040009) (lf 3162419) (lf 15704342595))))) (node (node (node (node (node (lf 1335431) (lf 16644595832) (lf 1335431) (lf 1335431)) (lf 32438747504683) (lf 51133398278219) (lf 3473719)) (node (lf 43433863553039) (lf 133603213598867) (lf 1876195) (lf 3441009)) (node (lf 10671562903) (lf 1745097) (lf 1080992568866095278) (lf 10201374744)) (node (lf 990878240020267148) (lf 44535523139599) (lf 139104597410012) (lf 15704809578))) (node (node (node (lf 4765048839) (lf 128657491050586) (lf 4765048839) (lf 4765048839)) (lf 8633913990596238000266) (lf 53332555817045) (lf 3293509)) (node (lf 96217938911371) (lf 170427993702438) (lf 1908841) (lf 3449251)) (node (lf 1253525) (lf 1646665) (lf 134706483716275) (lf 113260167282716)) (node (lf 10671571086) (lf 53331750412365) (lf 3350935) (lf 15369355310))) (node (node (node (lf 1812062219) (lf 15705350250) (lf 1812062219) (lf 1812062219)) (lf 166029410254862) (lf 139103053717661) (lf 3359067)) (node (lf 5570224147) (lf 33539064487963) (lf 1630361895557480490) (lf 85771570872336)) (node (lf 50031738707987) (lf 58829979607051) (lf 68727597867061) (lf 10603749406)) (node (lf 352291) (lf 14698586323) (lf 3277077) (lf 128655075131446))) (node (node (node (lf 9887797121271134814221) (lf 138554169589866) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 63225610018867) (lf 106390194929471084095471648) (lf 3342691)) (node (lf 10182981059645553156114) (lf 68723570860077) (lf 139104127639757) (lf 131951059927056)) (node (lf 120407194820747) (lf 6241755211) (lf 206716776947828) (lf 12215148598)) (node (lf 30239724216359) (lf 1810645) (lf 3309861) (lf 138550948364346)))) (node (node (node (node (lf 1597579) (lf 13825253454) (lf 1597579) (lf 1597579)) (lf 58827831894059) (lf 12765570287955624935450) (lf 3391803)) (node (lf 25840603750407) (lf 8929061900174174208146) (lf 1892455) (lf 3539313)) (node (lf 12282159251) (lf 1876181) (lf 13577380161132188991568) (lf 131951596797976)) (node (lf 1302559) (lf 12322848423588720623630) (lf 8658067569) (lf 16643981347))) (node (node (node (lf 13355835527) (lf 138553095848026) (lf 13355835527) (lf 13355835527)) (lf 7315234859) (lf 68725718605853) (lf 3162443)) (node (lf 113811198828687) (lf 12282388647) (lf 66527500755017) (lf 3219847)) (node (lf 17044376608779) (lf 5436416009) (lf 134156727894194) (lf 15369207836)) (node (lf 18144022470673) (lf 62127843434513) (lf 3514795) (lf 133052584837166))) (node (node (node (lf 5033517067) (lf 16643981413) (lf 5033517067) (lf 5033517067)) (lf 11745419407) (lf 1135028616763703452) (lf 3539291)) (node (lf 82814444134824463330082835) (lf 1414163272303001626) (lf 15772442827) (lf 95667175669776)) (node (lf 87421711769747) (lf 113813212455051) (lf 136905641320661) (lf 10603986974)) (node (lf 1400995) (lf 14698569875) (lf 3244315) (lf 138550679928886))) (node (node (node (lf 95118293082253) (lf 136355683172466) (lf 95118293082253) (lf 95118293082253)) (lf 63225878470707) (lf 63229100089443) (lf 3457383)) (node (lf 1237015) (lf 614467) (lf 139104127393965) (lf 85772107743256)) (node (lf 6862900449933387776138) (lf 7315628109) (lf 2072701) (lf 1597603)) (node (lf 56628540203047) (lf 14832803989) (lf 3309867) (lf 786499)))) (node (node (node (node (lf 1105927) (lf 131955220676686) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 121510733373595) (lf 3178813)) (node (lf 81605370651179753903570950) (lf 7852236853) (lf 1612345848116297766) (lf 3473779)) (node (lf 12282159239) (lf 12027736542807803314182) (lf 1974509) (lf 86871887822876)) (node (lf 17044242358287) (lf 114912858267791) (lf 8657969249) (lf 100067235512366))) (node (node (node (lf 7305658333200028598407) (lf 15704342624) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11611234445) (lf 53332555702301) (lf 3359055)) (node (lf 10035389081661512728588) (lf 1499289) (lf 108807751488355205353373736) (lf 3359103)) (node (lf 50029725442067) (lf 1712329) (lf 133605831098546) (lf 133051376877596)) (node (lf 53328528793617) (lf 101553901283135817486237712) (lf 3490059) (lf 12214362166))) (node (node (node (lf 11476770955) (lf 128658296356966) (lf 11476770955) (lf 11476770955)) (lf 1974447) (lf 6510338079) (lf 3408225)) (node (lf 12013723795) (lf 102816283967642) (lf 68727060930667) (lf 13087408144)) (node (lf 102814874558611) (lf 129207314800843) (lf 139104933028053) (lf 128653464518686)) (node (lf 10773348927599370633250) (lf 6241820755) (lf 3440927) (lf 12483035194))) (node (node (lf 1171471) (lf 92487031319405306755432466) (lf 133606435250403) (lf 3391851)) (node (lf 30238650343447) (lf 1663171) (lf 1974479) (lf 95667712540696)) (node (lf 8043618171440365453450) (lf 13758980237) (lf 14020102025498824900700) (lf 14631067738)) (node (lf 88859811120682653817520134) (lf 14094483606) (lf 3457327) (lf 1876163)))) (node (node (node (node (lf 2617368583) (lf 14630518874) (lf 2617368583) (lf 2617368583)) (lf 102816082649227) (lf 120960977617050) (lf 3178821)) (node (lf 87420906365063) (lf 1482901) (lf 15504007335) (lf 3309941)) (node (lf 1261025489527685128) (lf 15503843527) (lf 1666395641519816786) (lf 100066027552796)) (node (lf 10551960965571011592206) (lf 13893197967) (lf 3227907) (lf 113261375242286))) (node (node (node (lf 109961364447366) (lf 16912449632) (lf 109961364447366) (lf 109961364447366)) (lf 15906218125) (lf 121510733455517) (lf 3244369)) (node (lf 1812111379) (lf 2039961) (lf 59930564976683) (lf 3473791)) (node (lf 50029859659795) (lf 1663051) (lf 66528306159669) (lf 10940039198)) (node (lf 53328528744465) (lf 1728595) (lf 3522833) (lf 12214599734))) (node (node (node (lf 11476885643) (lf 138553901154406) (lf 11476885643) (lf 11476885643)) (lf 1974417) (lf 53332555735073) (lf 3514795)) (node (lf 14161436819) (lf 102816283967642) (lf 68727060930605) (lf 9664503824)) (node (lf 120409073885339) (lf 8634004080183119200394) (lf 9298276040562678857908) (lf 138549069316126)) (node (lf 1876141) (lf 7852433429) (lf 3277089) (lf 128655343566906))) (node (node (lf 25839664226311) (lf 133603213615283) (lf 827491) (lf 3178861)) (node (lf 87421443301523) (lf 1646787) (lf 1925295) (lf 13087473688)) (node (lf 51131384569883) (lf 14832738445) (lf 139104597410012) (lf 1335397)) (node (lf 1035923583015338118) (lf 1646745) (lf 3309875) (lf 15705071722))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21d61d584550719 0x21de0e281cb092d 0x19a243cc083048d 0x1ae42e946698d72) (w 0x21ee35385f48ba7 0x12a441e487d8cda 0x1a9c352487f906a 0x1a9435386869103)) (q (w 0x221619b84029107 0x17c2443c3ff0621 0x1a9c32c48898d72 0x222e23486a58d4a) (w 0x1f72446c4a90ac5 0x1952447c825028a 0x224e0ce88918ba6 0x22562d986b70b15))) (q (q (w 0x1ada44bc6b90d45 0x162c32a88998d72 0x183244ec4691137 0xed4371489f8d72) (w 0xed436448a190b2 0x194c2f348a38eb2 0x229617e81d70c4e 0x126c337c5ad0cdd)) (q (w 0x226644c86a2914f 0x225c30048a98b16 0x22ae1ab841a912f 0x1a0a456c3cd0835) (w 0x1ade35b88af8d72 0x22c61dc83bb0621 0x1772459c0db0a6d 0x7bc12245dd8b62)))) (q (q (q (w 0x4ac10282dc916b 0x222434148b7848e 0x20a421687349173 0x1b06360858a9177) (w 0x176245ec5db0b5e 0x11a245fc5f70d16 0x66a460c3b5037e 0x115c3a648c3828a)) (q (w 0x116c3a748c588a6 0x91a462c8c5103e 0x1d043a288c7841e 0x232e18f86e29193) (w 0x23360e882870029 0x157a2fec6ad0bf9 0x220c28848cf8542 0x163426b84a90ad2))) (q (q (w 0x6d407b819c91a3 0x235614c828891a7 0x171246bc2390b01 0x153429845c58d42) (w 0x236e15d81e291b3 0x237635986b50cad 0x6a246fc1070349 0x237c3a048e1820e)) (q (w 0x239605781a691c7 0x1ee43b380a70029 0x197c32e48e78f2e 0x18e6345863891d3) (w 0x197c31d48eb8d7e 0x23b62d586048c77 0x224423348ef8556 0x191e35c864691e3))))) (q (q (q (q (w 0x16bc30948f38caa 0x23d635a860e8c27 0x52309c6130c99 0x523bbc7ed0eee) (w 0x5247bc7951012 0x5247cc77b0fe2 0x5443b5c7d10ed6 0x169c31447d1829e)) (q (w 0x1af635e858a91f7 0x8f42c248fd8b56 0x11041a6842091ff 0x221e1fd88869203) (w 0x240e3bb80a91015 0x924482c5ad0bed 0x23e4054880c920f 0x5d400581729213))) (q (q (w 0x3c009816e82e7 0x1e063c0801482eb 0xbe420d490b8622 0x1ae4300490d85ee) (w 0x225e44b82aa8c03 0x15fa487c263059d 0x175a488c48b091a 0x1d9c00a491391da)) (q (w 0x1a2c35f49158f72 0x9242fbc58b0bee 0x17ee2d885fa922f 0x110418849198492) (w 0x247635a86b29237 0x69a2d7c5af0bb5 0x247e0b285db8152 0x1ecc490c25303c5)))) (q (q (q (w 0xbf2491c8550f2a 0x74416c49258c3e 0x12342c04927839e 0x236c495c48b1253) (w 0x1e540f148db924e 0xaec46d879590aa 0x75c2d385e8924f 0x17a605381a68b4f)) (q (w 0x584496c0ff0349 0x121c246852e925f 0x7340e882b29263 0x5940b087769267) (w 0xbe41fb493582d2 0x23d4301493785ea 0x24ee46e846a9273 0x69249ec54d0a5d))) (q (q (w 0x1ae431b493f82c6 0xe444a1c6551283 0x251e35a8648928b 0x20f24a4c6390bb1) (w 0x1d724a5c5910b1a 0x20f24a6c74f0b2a 0x1f324a7c5930b2e 0x1e8a4a8c7bf0b2a)) (q (w 0x24863bd88331242 0x92443dc87b0c09 0x25561ac841a92a7 0x255e3b1879d0029) (w 0x24ce49b89330029 0x1dce3f587730029 0x256641a84570ea9 0x1d6c4adc46f0ead)))))) (q (q (q (q (q (w 0x257e237883692bb 0x25764ae84571076 0x25863a984571065 0x1dee3bd84570e7d) (w 0x258e41a859510b9 0x2596243848d0a59 0x1cc20ffc1cd03fd 0x259e3ee87550262)) (q (w 0x21aa4b4c8bd0339 0x253e4a788390b2a 0x1a224b5c27905b1 0x10bc40f46898b5a) (w 0x19d24b6c72b107e 0x25be35186758d72 0x220e28788830ad1 0x25c6174820f05a1))) (q (q (w 0x14424b9c1dd0581 0x1a9c34a49759172 0x1a4635c86908d2b 0x5235cc321006d) (w 0x7bc4124977815a 0x1a4434149798f7a 0x25f6351856892f7 0x25fe089810d0029)) (q (w 0x162426b84a91105 0x260614c82da9107 0x92c4c1c87b054d 0x207a4c2c26f041e) (w 0x16624c3c80d08b2 0x42f089898d5a 0x824108898b83ae 0x14f629e8566931b)))) (q (q (q (w 0x1f4c3a280a50da5 0x24d404f86da931f 0x14ec3ae499182d2 0x265635a86929327) (w 0x92a4cbc6910d45 0x264c3af4999841e 0x166c2cc80009327 0x166e29d85228b33)) (q (w 0x23e249cc9390559 0x1ad42f9499b82c6 0x7f24cfc60f133b 0x83c3d841fd839a) (w 0x115440c49a18fca 0x11543dd49a39076 0x115441f49a58f7e 0x5a420f49a7903a))) (q (q (w 0x114c22a880a9353 0x9bc1694987930e 0x26b60f7824a9357 0x126a2d8c5b10c29) (w 0x121c23d461583de 0x227c358447b83a6 0x26be05681a8913f 0x9bc4d8c2df0fad)) (q (w 0x44c47c49b384c6 0x26de0b18167136b 0x16244dcc3b50a29 0x26f625485689377) (w 0x1d2a31bc8af0c6d 0x1d3a457c45508ae 0x22be457880d08ba 0x15fa4dfc8c506ae))))) (q (q (q (q (w 0x9bc3eb49c18a72 0x271629c85829387 0x271e37884570e09 0x1d0a4e4c077048d) (w 0x69a4e5c7bf08ae 0x10f448d49cd80b6 0x91a4e7c41b1237 0x25d62c487a312ea)) (q (w 0x1d224e8c0d90349 0x1dec00a88f908ae 0x274e1f4855c8ef7 0x1a4a4eac013110d) (w 0x13544e04693933a 0x115c3a049d78a3e 0x20c36e49d98f46 0x277621289c493b7))) (q (q (w 0x1d5a4efc16b083d 0x19ea4f0c83708ae 0x279630889e38d16 0xb424f3c20f0989) (w 0x19da4f4c4c513ca 0x180e30189eb8d6a 0x27b647c84550ee5 0x27be26a85390b01)) (q (w 0x279616889e50985 0x26ea4f8c5b10599 0x22e412349f38d12 0x19de4ce867693eb) (w 0x25da4cec4c7048e 0x1ee43b389a50152 0x242422989028ecf 0x240e4c38383015a)))) (q (q (q (w 0x1f5a4bbc1ef054d 0x58c0b087d508a6 0x20d4229882493ef 0x27ee1f6858493f3) (w 0x27f617b82f90845 0x27fe41a84551025 0x19024c1c1ef1305 0x1ab431746418d5a)) (q (w 0xbf41a4861f0c5f 0x280e29d881c9403 0x281605680af12ad 0x15f2503c5891379) (w 0xf342114a0989ae 0x283626b85129417 0xfda336c6a70cd9 0xc42353c031006a))) (q (q (w 0xde419b8a0f87ce 0xb401a83a29423 0x284e0b181aa806b 0xaca50ac32107ed) (w 0x12442614a1784c6 0x17cc33d8511048a 0x16cc2d485ad0d06 0xb44306860f0c22)) (q (w 0x83c2c482e909ae 0x16b613182de8b53 0x1312306c9d70981 0x7fc159460f93c6) (w 0x1bfc37a801493af 0x26c01f80ba8deb 0x286e43d82aa9433 0xbf400089890c3d))))))) (q (q (q (q (q (q (w 0x140c27f84788c3f 0x994136898a9313 0x80426d81ed143b 0x145428982ab0552) (w 0x16cc2d586830c0a 0x83c12385f10bea 0x1ac0c245ab8b12 0x17c604d81a68b67)) (q (w 0xaca4f2c20f13c9 0x267c4d54a1f8506 0x288e1f4857e9443 0x20da23cc48708f1) (w 0x1142512c81508aa 0x11a2227c44f0616 0x197c3464451876a 0x289e14182da8d1b))) (q (q (w 0x107c514c3ed0a59 0xccc1fb4a2b8796 0x28be4488464945b 0xdcc20f4a318332) (w 0xa0c29b4a338846 0x28de35a85d4946b 0x22662c588990acd 0x226c2324a398a76)) (q (w 0x28f64a386ba9477 0x10ac51fc58b0816 0x187a520c4530b22 0xd7a1a0c341068a) (w 0x290e20f841b00c2 0x291615489130339 0xeac1c7894308c1 0x292626b84c0948f)))) (q (q (q (w 0x292e0148335007d 0x1922526c1450331 0x4cc2074649946e 0x1a2c3254a378686) (w 0xa7416c467b8cf6 0x293e44884688d17 0x294604283ad0336 0x222e254888b0ad1)) (q (w 0x294e36281af0ddd 0x103a52ac31f07ed 0x23cc2324a578856 0x197252cc40d11e7) (w 0xecc287465d8d1a 0x5540d3468d8956 0xaa447e860494b7 0x11a44a1838c8c0b))) (q (q (w 0x297645e819891fb 0x1c72527ca4f0331 0x6d40dd874102a2 0x29861d4846894bf) (w 0x298e23483ab0f59 0x162a532c1b50ded 0x10e451d4a678d76 0x29ae2158a3a94d3)) (q (w 0x1ace35986b50d75 0x29b62bb86bb8b16 0x6aa314c62905f9 0x16c43614a6f8152) (w 0x29ce2c582d314e3 0x1b3a305c61d0c15 0x1acc2bc4a75813e 0xba416746b38b16))))) (q (q (q (q (w 0x143c32e846094ef 0x29ee30582ac94f3 0x162a53ec8a91119 0x194c34f46b78d6e) (w 0x152617e85490c4e 0xbf253fc4a90929 0xd5426946238c46 0x1b6036818486ab)) (q (w 0x1602540c89b08c1 0x15342bf4a838a9a 0x29965328740950b 0x1d8c00a897f0202) (w 0x51416947638f3a 0x2a1e15f86f692ff 0x5142074a89836a 0x189e31382fc9517))) (q (q (w 0x14b2546c3510835 0xa742af4a8f88da 0x17b2548c52d0a6e 0x15a22f6c2fd11f6) (w 0x80425b48a99152 0x11a2100c4950936 0x97c36744b7928a 0x193632f864c91f7)) (q (w 0x108a549c3e70835 0x29c42c54a9582da 0x1ea453e87ac94e3 0x29c653882ce952f) (w 0x1094215857f0f65 0x2a6e44d84669533 0x28f62c58a3d0819 0x2a760d280590351)))) (q (q (q (w 0x25a254fc4a91151 0x23ac2c54aa1810a 0x2a8e042819a91d7 0x11e223dc2fb08f5) (w 0x744147447983a6 0x7ee0e681fa851f 0x11f22aec48d0ab9 0x744146447d83a6)) (q (w 0xf5617c83d4851b 0x892113c1cf044d 0xbdc1ae4225839e 0xc9617a832486bb) (w 0xa2a2adc48d0ab5 0x744144428b83a2 0x233e24688ce8513 0x8a22afc48d0abd))) (q (q (w 0xbdc1b04229839e 0x13c624584f086c3 0x12ea1afc2f706bd 0x74446a44bb8912) (w 0x240e48188c491ab 0x274a502c0a91409 0x74c4c449d3891a 0x2a962c9888c9313)) (q (w 0xd2a18bc2ed062d 0xbbc1a4434b85de 0x152e242854a8693 0x9d213bc1c904ed) (w 0x120c27042758392 0xbc617883c489c3 0x7da10ac1c70429 0x7140fa41f7838a)))))) (q (q (q (q (q (w 0xc56176831483eb 0x11c21e2c1cb08e5 0x72c23a44718396 0x11d622b88d288e7) (w 0x272a469c5950acd 0x116c52647678ece 0x295e2298a56949b 0x1142460c5971181)) (q (w 0x24dc50844518b2e 0x291e2cb8a46954f 0xd024c6c1c71319 0x115447e434185de) (w 0x294622e8a5091fb 0x293a554c45314d5 0x165c53c4a4f88ae 0x29662298a5894f3))) (q (q (w 0x2445c5951115 0x169400045a38b46 0x16762ce80008b4b 0x22cfc59f0001) (w 0x16dc02840018b42 0x33e2e080ce80a3 0x75a2d0c5e103ad 0x17940eb45b78bc6)) (q (w 0x75e2f381d68b83 0xbf22f0c62105f9 0x1b0c2c542fd8c4a 0x162e35f858a8bc7) (w 0x172a2e8c6b50ba1 0x197c02845cb8cbe 0x33e32f80ce80a3 0x17322dfc61d0b7d)))) (q (q (q (w 0x1ab433145cd8c3a 0x179e35786308bcb 0x17822cec6af0b39 0x1a842da45e18d5e) (w 0x167e350859e8b6b 0x188a2dbc6a10b6d 0x1a04000461d8d42 0x170634085c08003)) (q (w 0x168a17ec68105f9 0x194c31345a38ca6 0x16e630d85b88c43 0x522d2c61b0b49) (w 0x76c00a41cd839a 0x74e0e9801483b7 0x520e1c1c30029 0x74400a41cf839e))) (q (q (w 0x7660ec801483a3 0x5230dc77f0029 0x1e0c00a46238e7e 0x189e3c680148c4b) (w 0x52318c78b0029 0x1e4400a46538e36 0x198e3c380148cbf 0x78a00ac6cd0029)) (q (w 0x340f14007800e 0x4600881e2801b 0xf120f1c76f03c5 0xbcc23843c585e6) (w 0x11ce179847288e3 0x11c21e2c47f0789 0x11fc239447188fe 0x1a063fb878088e7))))) (q (q (q (q (w 0x11f2350c2fb08f1 0x121c4c4447d890e 0x74e17d81d28d5b 0x186a0e1c76d0385) (w 0x1fdc0f1461b8fea 0x188e3a4862283c7 0x189a312c7fb0c49 0x200c3184627900a)) (q (w 0x194e39286528c63 0x198a32fc8070cbd 0x1b5c00a46638ffe 0x1abe22a8a46802b) (w 0x2aa235ac1b714a1 0xc8c0e846bf8b22 0x4ec53b46c381be 0x3400381d08d9b))) (q (q (w 0x1c6e4a38a668daf 0x229239fc343147d 0x8923b7c4af0962 0x3644eb477f80be) (w 0x37416d4781800a 0x1e1e18983a28f07 0x17fa3c5c6b70a25 0x182c154478d8b46)) (q (w 0x1fee1f18a288f23 0x201629783e50a6d 0x69a403c9490335 0x278c2c549898256) (w 0x28a63d587ad1492 0x5440d38053030d 0x28fe1df8a8e830f 0x1292523c4f50f59)))) (q (q (q (w 0x14043cf4a518976 0x44003895694ef 0xefc2984a8f801a 0x2aae1bd85849553) (w 0xb6c16c84ef0efd 0x201c1c74aad8b0a 0x2abe0028176900f 0x201e04283af100d)) (q (w 0x1e2a558c71b081d 0x1640584ab389ae 0x2ad61df841e8163 0xd0255bc32307ed) (w 0xaf454743418786 0x135428943c38f4e 0xf961f285829573 0x147a55dc0ef14b9))) (q (q (w 0x27c0d44abd8a72 0x2a944b78a48957f 0x22924b7c53b08de 0x255a26ec4df09ba) (w 0x143a26fc16702c6 0x155c2c148a589ae 0x1e0606f87809583 0xb72561c26305b5)) (q (w 0x1a2428a4ac580b6 0x62c06880ec958f 0xbc1fb40d1831a 0x1ebc51c87b09593) (w 0x2b3621285829597 0x1182567c62b062d 0xeac36088e9159a 0x8bc2704ad18f5a)))))))) (q (q (q (q (q (q (q (w 0x13ac2c244e18982 0x2a3e3d38a8e95a7 0x161256ac5530b05 0xeac5404ad7884a) (w 0x111c22483109503 0x6c438e858515b3 0x145256dc7a70f3a 0xf9c5114add8952)) (q (w 0x15de26b85769447 0x103256fc4f30f59 0x2b8e0958ae1877e 0x2a3a572c1bf11f5) (w 0xeb447d4ae78576 0x1eb436088e908c2 0xf242964ae99502 0x2baa576c3e915d7))) (q (q (w 0x271444c4aeb8aa6 0x10ac577c4250f66 0x14ba574cae90f62 0x6f447d4af18aaa) (w 0x1874328843a95e7 0x147c06682f08877 0x4241fb40cd8a42 0x2ea57ac3230ca3)) (q (w 0x1bdc443837786ee 0x16941fb80f10052 0x66403b808b01de 0xea422f86290336) (w 0x1e943d3879d074a 0x10c421a87610f36 0x194437b4af7802e 0x11a41c681b50626)))) (q (q (q (w 0x255c35a86cf15ee 0x55403081590e82 0x106c20f833f0256 0x10e438e8425079a) (w 0x18ec4748acb0ca3 0x1e842f185dd0d82 0x2b9c37b4acb95d2 0x2bbc3d84ae78376)) (q (w 0x23ec3d64acb9596 0x299247dc3ab075a 0x1d8e3b181130212 0x144a532c117156d) (w 0xd9c2604ab786de 0x13cc23c436f86de 0x1ebc1e6852d09ea 0x1e7444c85390a76))) (q (q (w 0x2bde44c87b095df 0x1c7257cc4ed0b01 0x14e42c1844515e6 0x28ec57787b315ee) (w 0x2b2c3d88a810f5a 0x15da565cae90f42 0xd6c2104ae98a76 0x160c29482da95df)) (q (w 0x2bde07783f695e7 0xb7257dc8f10331 0x88e1118afd82b6 0x1dfa3c1c0df0f05) (w 0xb7257fc2db046a 0xcfc2104b018436 0x12a4563858a9607 0x2b2e56587a2958f))))) (q (q (q (q (w 0xc42582c5391131 0x2a1a21fc443087e 0xeac44e4b078376 0x2c2e27987ad1613) (w 0x10840d2835b0ec5 0x6a40de8a74961b 0x137c0aa81130e3a 0x29d63a08b0b161a)) (q (w 0x1bdc04d81bf0d9d 0x69447181a70ec6 0x2a043d648e38e82 0x29d42128b0b89e6) (w 0xeac56f4a758f46 0x29d653a87a095bf 0x2aca586c1550349 0x13d4587c7ad0756))) (q (q (w 0x1302588c7b30f56 0xcfc28f85718ae2 0x55420f8421077e 0x119a589c4390e3a) (w 0x27ac4748b1311f6 0x1af453386c10d2a 0x1e8458887a908de 0x23ee3d987ab0e82)) (q (w 0xba423388dd0af9 0x4344ab48dd8872 0x6940d3802b0136 0x2cc029818a9627) (w 0x6940d38b130056 0x2c4e3a081550706 0x29d43d188fb0f5d 0x2c5655987ac91f7)))) (q (q (q (w 0x2b2c5898b070e39 0x1c740aa88e29627 0x1dc0d34b07960e 0x1e8458988fa962f) (w 0x13ac2bf48fb8f46 0x14841df85391486 0xcfc3064b138a4a 0x183620f8421077e)) (q (w 0x9bc3cb81110351 0x5a426f8799013e 0x1a544f58b130c1a 0x1ea423786bd14ce) (w 0xeb43d686cf09ea 0x1eac1c1879d0756 0xcfc58b838e89bf 0xa6414747998842))) (q (q (w 0x4440fc8b138566 0x2c6655c8584962f 0x1e843d784df1139 0x1c7447f8ae689bf) (w 0xeac3cc8ae782aa 0x162c31c84f50f5a 0x2b9c30647998e82 0x1af4533869513d6)) (q (w 0x137c3cc87a908de 0x1d043d187af11f6 0x137e53a87ab0f42 0x2b2c51d8b070e81) (w 0x1e843d184df084a 0x1e66544846889bf 0x23ee1fe83f90621 0x13cc3d683ab0f31)))))) (q (q (q (q (q (w 0x23a426f87a31596 0x56420f47998d82 0x2b9e5448aca94eb 0x332583cb0f0f55) (w 0x80610083850ae2 0x188449286730c82 0x28ec1d483a70862 0x225432a846f08d2)) (q (w 0x27ac35e86950cda 0x2c1c2848a8914ce 0x1e943d98b110f52 0x1ebc56585610f36) (w 0x1e643d584df0f46 0xeac57384688ae3 0x2b9e27a87ad1136 0xea42d283d70c51))) (q (q (w 0x3d4078808b0a3e 0x66c29c84691476 0x1e942bf8adb14ba 0x225432a87610f36) (w 0x1af434a86c10b5e 0x6d42758a628ec3 0xd8c37b812b0ec2 0x23ec1fe84010c1a)) (q (w 0x299c32a869513d6 0x1ea423788950d7a 0x2b2c3d3857115ce 0x137c3d187a10f5e) (w 0x15c63cc87ab0f3a 0x10945658a891475 0x137e26f87a30ae2 0x160a2b8c4e90b09)))) (q (q (q (w 0x139c2c247618ab2 0xb7406d828c8f33 0x13ec23d4a6385b2 0x2b6e26a8ad69513) (w 0xf041a04ae78982 0xf065408a468683 0x2b42523c4df0856 0x291c3d984f50ad6)) (q (w 0x2c2a523c7a31596 0x2b4626f87a30856 0x2a04585cae50f59 0x2b5c2304b0f88ca) (w 0x2b443d984e715be 0x23ec44a86550f46 0x2b46565879d0f4e 0x2b5e5838ae50d7d))) (q (q (w 0x2b2c20086f70f46 0x1e8a56fc4df15a2 0x1bdc44a8655161e 0x1ecc5738acb0802) (w 0x1eac1a1846f15be 0x1ea453389eb15a2 0x137e3d784df148e 0x14ba523c12b0349)) (q (w 0xf4c29b4ad18ad6 0xeac26b8a7895bf 0x2a64275850694f3 0x2b9607b81989533) (w 0x2c1e1be83750835 0x632587c4411509 0x2c1c47d4b118476 0xde41884b1b879a))))) (q (q (q (q (w 0x1bdc2798ad6963b 0x2a043d68acb0802 0x28ea56bc7a30856 0x18ec3288a811616) (w 0x225436086550b5e 0x1e8c56584010dee 0x194626f8ad70f42 0x1eca452c3ab1149)) (q (w 0x6ec51d46518ca2 0x2a1421284490e3a 0x23ec20084e70dee 0x2b2c3d187a70f3a) (w 0x1e8a56bc4df0ca2 0x2b2c2a68acd0782 0x1cfa1e0c4df0ca2 0x11e429683bf1532))) (q (q (w 0x1e9c3ce88fb0782 0x2b2c2a687a30706 0x2b5c3d584df0ca2 0x23ec58d8b0e8783) (w 0x19441e087a11533 0x2b2c26f87a70f3a 0x137e0cb840c8783 0x4622f2c5e50b41)) (q (w 0x2940d346518006 0x2943b181a88f3b 0x1d0447186cf14be 0x2802367c1b5037e) (w 0x53c0d2404f809e 0xa542a54763821a 0x16022a5c51f0a4a 0xf0453b48e389d2)))) (q (q (q (w 0x297e56083109403 0x108253bc65d0a25 0x99c2904ac1887e 0x13f43cf45438a86) (w 0x14ec2bd4acb8782 0xe561ca841a95af 0x1eb2352c6a508c9 0x1ea444a86a3137a)) (q (w 0x2c2e2f0862a937b 0x125a587c3070899 0x2a1a258c4b103d6 0x1ec41e0879f0d9e) (w 0x1b3e3d1889b08ca 0x1b3a543c373141d 0x249a367ca01137a 0x5145584b1b84b2))) (q (q (w 0xf242a7852c963f 0x2c8634185108a9f 0x1b3a591c4f70f3d 0x1b3e1e0879f09ee) (w 0x11a2592c6210d3d 0x13a593c50f0cba 0x27ac34484c30d1a 0x11bc533858b1452)) (q (w 0x135c1e0879b0f4a 0x1ea2027c7ab0f5a 0x1e7c565804f0a02 0x10ac21a84310782) (w 0x1ecc3d787a30d9e 0x13c1e08b22809f 0x255c55d8a14809f 0x4ac0aa81590e82))))))) (q (q (q (q (q (q (w 0x10941e68955083e 0xf043cf84390e3a 0x1ecc21587a1009e 0x29d2027c7a30d9e) (w 0xf841ea4a2987a6 0x2aee1ba858494eb 0x2b2e06e80d514a9 0x26f42a5840715cd)) (q (w 0x27ac3d4856f08de 0x188434f8a67132a 0x1e6c3d287ad0766 0x1b3c3d18429084e) (w 0x101c27e87aa880f 0x13c44a865508d2 0x13dc1e0879f0f46 0x1e7c3d087af1402))) (q (q (w 0x14e406644078782 0x190426084d50afe 0xf5c20d8925067e 0x10943cd87a5077e) (w 0xf5e237836f080a 0x147c1ed8b250a95 0xdbc4de83b307ae 0x19544f5899508d2)) (q (w 0x1eb4237889514ce 0x1e9427e84f70f56 0x15bc36787a30f36 0xf043cf8407009e) (w 0xdbe3d78a010f52 0x14e42a68a970f61 0x1b3c566804e87af 0xdbc1eb804e880f)))) (q (q (q (w 0xdbe18584f0809f 0x140427b804f080d 0x1452027c3c10f3e 0x13dc58a43d78cba) (w 0x1e7c3d984fd0f56 0x1b3c027845f0782 0xa84547404f8f46 0x109402788ff0b06)) (q (w 0x233416d404f8d9e 0x101e08581a48783 0xf0a309c61305a1 0x28442bf43c384b6) (w 0x1ec41e187ac8aff 0xf0e3d185950b2e 0x160a320c0f71489 0x15542c0469f8aaa))) (q (q (w 0x13e1e1804e8d9f 0x16021e1c5b105a1 0xa842c047a5847a 0xed453b8450937b) (w 0x291605281a89403 0x13762a3854509b9 0x108a53bc14f1229 0x2a5e1e783f7073a)) (q (w 0x6a24a2c94508c1 0x54453b4acd8226 0x4f40a085a494ef 0x2c560b4842295cf) (w 0x1f0c008800d1229 0x2c960af82dc9647 0x93e016824f03f5 0x2bb2591c0071645))))) (q (q (q (q (w 0x37420d4b2988ee 0x9fc16c4b2b8842 0x5940b08914965b 0x2cc64a1838e965f) (w 0xb6a591c7c31645 0x292c05d4b33850e 0x2cd64408aa49497 0x1ee448a88cd15bd)) (q (w 0x9fc2a8852e95bf 0x28fe51f8a48966f 0x2ce616e80db05b1 0x66a59dc2bb1645) (w 0x276259ec13308b6 0x13dc3ac4b3f8a0a 0x1d743af896f1683 0x22045038b409687))) (q (q (w 0x161426a84c10cf2 0x105c19f846f1686 0x23ec3ae89bf13c2 0x258446288af069a) (w 0x1e425a1c4570e92 0x234c50a86ab01de 0x98c06d85390ef6 0x2d0c3ad85370a5a)) (q (w 0xd644df848f08f2 0xd3447d875d0832 0x1d244b088c5115e 0x14043aa479188ae) (w 0x115c45787911687 0x2d1628088ae8f23 0x1025a3ca171395 0x22bc1cc86b90252)))) (q (q (q (w 0x1d7c3448a0c8083 0x98c29285850d2e 0x83c3a282d90b12 0x1040f28245040a) (w 0x27843ad83bf0bf6 0x28541e684fd12ba 0xe942808959118a 0x27643a489611422)) (q (w 0x22bc27b87590a0a 0x147c4e0875e8083 0x4a6347869b141a 0x28441dc837b0082) (w 0x1d244b08589074a 0x13dc3ac875b077e 0xf3427e895d13c2 0x14044ac88c5142a))) (q (q (w 0x4a2020c305115e 0x6f438b41298b12 0x232405b815f0733 0x19409485fb0b7e) (w 0x272a032c3b50702 0x7bc5a340b78566 0x17ec34882490a4a 0x2402094c68f0d06)) (q (w 0x1d7c26a891b00ca 0xed40948a0d0a26 0xd403b80a10d92 0x162418280410746) (w 0xc843a7874912c2 0x13dc3ac875b077e 0x25744f0850513b2 0x231450a83cd09fa)))))) (q (q (q (q (q (w 0x106457850112b2 0x28436481291375 0x12a41d1803500ee 0x23ec443875d110a) (w 0x25644ec895d0082 0x140428284fd0eb2 0x1d3c3a4896109ee 0x1d6c1e383bf0642)) (q (w 0x23144578a15079a 0xfdc55383948083 0xc441e38a9280cb 0xe564b088c50e92) (w 0x1e443bd81171395 0x284420f85bf81aa 0x22bc032839506b2 0x258418883c70e9e))) (q (q (w 0xee41dd88c50e92 0x3543bd4065915e 0xee627e89e0872b 0x27921ddc41b1189) (w 0xac1d1469b85d2 0x1a6a3c8c321142a 0x36c3a2853712ba 0x12f409588c502d6)) (q (w 0x25c444f8a089383 0x5b43a2889f85d2 0x135c23c89c10ef6 0x1d244628589097a) (w 0xee44e0c12b12b2 0x109421f87170846 0x1d7c28289d90776 0x1d244628961139e)))) (q (q (q (w 0x1943c887590a02 0xe5421143b9915e 0xc641fb83a3013a 0x231445787910772) (w 0x1a5455e439580ca 0x130c3af86790b06 0x1c5c26a820f0d36 0x5b40ae83810e8a)) (q (w 0xee61df812b082a 0x2741ddc3f10745 0x1a6e1ca8065115e 0x279619080a10745) (w 0x23141e784f70729 0x13dc34d4395915e 0x22bc4f283950ef6 0x246c20f406580ca))) (q (q (w 0x1a6e27b88ae872b 0x281a4f2c1e50491 0x25644ec81ef112e 0x225e45785010a0a) (w 0xfdc077869b0eb2 0x1941a688fb0eba 0x1d244b088c5115e 0x43c08b877a954f)) (q (w 0x43c55389ca821f 0x2314032835907ee 0x1832553c8af0632 0x1d72306c9eb132a) (w 0x2af63a484a911f6 0x7bc35c810f1395 0x19ac55e849703ca 0x25644ec895d0c1a))))) (q (q (q (q (w 0x28401e85010a0a 0xf34209877b0eb6 0x258455383cf0832 0x22bc4628359069a) (w 0x1d6403289bf13c2 0x16fc1fb4aa78d36 0x16fe45788c506b2 0x125433486a3140d)) (q (w 0x11e4575895d0952 0xc7c3aa4a07891e 0xc4c1fc875d140e 0x246c1e3841f0b7e) (w 0x1d244b08aa70622 0x1941a689bf0e9e 0x1a6c3ac88af118a 0x1941cd88ae954f))) (q (q (w 0xf345158a90968f 0x1d7c3ae896f0eb6 0x19e4336849692df 0x11e447d896e9457) (w 0xcfc3a48961091e 0x278445788c5069a 0x1a6c3ac8065137e 0x10642df4479954e)) (q (w 0x2d1c5a2895908f2 0x1963a788c500ca 0x22bc5a083b51105 0x1d7c03286c90e9e) (w 0x258447d875d13c2 0x1e4405844798e92 0x106c2118a110746 0x11e41a680b18a0a)))) (q (q (q (w 0x1d2446288af12c2 0x24ec504447980ca 0x270438b4883876a 0x1d644ec8425087e) (w 0x13dc282841b0846 0x123c3a488c512c2 0xc6419089e10ebe 0x11e41cd88af08f2)) (q (w 0x25ec2874479915e 0x1d744c984a90a3e 0x10e4441450f8b12 0x5743a2871705d2) (w 0x271c3bd81bf02da 0x10841f984010082 0x162447d834d06f2 0x1d3c3a488af12c2))) (q (q (w 0xf3c3af80650d92 0x2792441c759118a 0x283434781290bf6 0x141403b89d907e6) (w 0x22bc2c4834d0746 0x220c47d88c5077e 0xed4287874912c2 0x135c3a780650d92)) (q (w 0x1a6c3ac89e10ebe 0x23141e6875b12ba 0x11e41f88479077e 0x11e627e88ae8253) (w 0x4a645784fd0251 0x11aa287c29d0519 0x162446485f911d2 0x16dc31945f9876a))))))))) (q (q (q (q (q (q (q (q (w 0x136426d8349052a 0x131c28f852503d2 0x19d434882450986 0x136634786830bf6) (w 0x17e403b83370745 0x16b429245f9837a 0x136434882050b5b 0x1cf455e89bb0d06)) (q (w 0x144a33ac75b0ea2 0x17e226cc4d509b2 0x110422287170cea 0xe0c21284151236) (w 0xf341df8749080a 0x83c26c85848bf3 0x17e4210816d0e8a 0x10141c185890086))) (q (q (w 0x1d6c1df87510e7a 0x10226cc3b5079a 0x276426c877b07e6 0x258427b85050eb2) (w 0x194364874f115e 0xf344ae83cf13c2 0x1060948479118a 0x108402a8aab0771)) (q (w 0xf344ae875b13c2 0xf3c190877b08f2 0xc6418881291236 0x23141e388af0082) (w 0x22bc59f874912c2 0x16241da8b188083 0x104c30686851682 0x1d6c4ae80410832)))) (q (q (q (w 0x1b243a788af079a 0x11e44f088c500ca 0x281c3ae40418252 0xc4c18c8a5f0622) (w 0x106c20f834d0b7e 0x23143a788af12c2 0x1043a4812908f2 0x27cc32d40418eb2)) (q (w 0x1c5c0de846b157a 0x1042128441088a 0x162434d8759076a 0x1b243a788c512c2) (w 0x22bc5a1812900ca 0x35c01581d08083 0x5b40b5877a80cb 0x10fc395889f0fae))) (q (q (w 0x106c41f812b084a 0xc641cd89cf0846 0x25842c483f7142a 0x13dc41c87f1118a) (w 0x14144ec804108ae 0x4a645784fd13c2 0x272c47d88971079 0x108c1ac810f0737)) (q (w 0x1fc446289611466 0x115c45784f71072 0xee609480ef0082 0x1e4426cc09d0ef5) (w 0xfd450880b10746 0x115c3f888af12c2 0x105c09480d50082 0xe6a058c3b9118a))))) (q (q (q (q (w 0x255420d810f069a 0x20e409480ef0162 0x2314457896109ee 0x2c602084570fe2) (w 0x135c094c585107d 0x265c28f439b89aa 0x160c41f43b9954a 0x20f41dc85390a76)) (q (w 0x10422b883b077e 0x2c41e684fd12ba 0x22bc2808959118a 0x3c413580ce8773) (w 0x18742db859f01c6 0xd240af86330e56 0x83c10882090fae 0x10141c184c10986))) (q (q (w 0xefc3bc88310fde 0x4ac02084571076 0x25744f0850513b2 0x231405883cd09fa) (w 0x1a64457850112b2 0x160a067c69713c6 0x8461dc80e38ad6 0x9ae2c486890a21)) (q (w 0x25640f281ef016d 0x22bc28289d90a02 0x125c3348b20816f 0x1a5c2928263016e) (w 0x20ec1df858904d6 0x13f44ae804108ae 0x256446280b1079a 0x9122dbc8af0a02)))) (q (q (q (w 0x169c10484c30cee 0xa542a080b70c52 0x33c292851f04c6 0x135c2db84ad0956) (w 0xd8c4e38211107e 0x5c1dc88fb0802 0x20c43f887ef12c2 0x115c41d83bf0ef2)) (q (w 0x14144ec83f30082 0xf3427e895d13c2 0x14044ac88c50162 0x16a409440cf915e) (w 0x1cac19b831106f6 0x5b40ae83a30fae 0x2784067877b00b2 0x141427e895913b2))) (q (q (w 0x1fc445789610a02 0xf1c1e7804108ae 0x2c420c812b07e2 0x17ec12340cf918a) (w 0x23144df84208253 0x22bc1cf84208413 0x28aa108c0cf118a 0xe6c01b84c103ca)) (q (w 0x23ec3bd833b10fe 0xcfc1a683590622 0x25644ae82110842 0x33c10489e1168a) (w 0x115c3f888af12c2 0xf1c1e683cf0082 0x2c41f983f1118a 0x82627b8838819f)))))) (q (q (q (q (q (w 0x10422b88af019e 0x283410789f4819f 0x83c16e87d68423 0x22bc28289d90677) (w 0x33c20a804108ae 0xe6e10288c50162 0x19b424b88fb10fd 0xe8c03b89ad0bea)) (q (w 0x2584480891b0632 0x13dc41c84150fe2 0x27640f7804108ae 0x22bc28089590a0a) (w 0x231405880cf0826 0x126c03b87868773 0x19e42fd866d0496 0x20fc26b84c30cfa))) (q (q (w 0x13dc41c839b0772 0x27640f7804108ae 0x22bc28089590a0a 0x231405880cf0826) (w 0xe6c27e88368737 0xe6e0208457115e 0x20e41dcc2b910fd 0x26c21e3c04108ae)) (q (w 0x1494102820f04c6 0x19ac2fd89950496 0x20ec1df84970ce2 0x25744f080cf082a) (w 0xf34020845708f2 0xfc64ac88c50162 0x16c16f88c70fad 0x149413180b7021e)))) (q (q (q (w 0x19c433585fb132a 0x33c20a883b077e 0xf3423c895d13c2 0x1dc4ac88c50162) (w 0x14144ec804108ae 0x81419d40b7915e 0x2c423c89e1082a 0x10422b80cf118a)) (q (w 0x22bc05084d8821f 0xcee46280b1079e 0x13402280e50301 0xd242f085a70ba2) (w 0x26741b484db0be6 0x1b744ba81af048e 0x18b42f3810f0676 0x2dc24a83150c56))) (q (q (w 0xf1c1f881e903e2 0x141403b883913b2 0xc6439583a309ee 0x258448d8445064e) (w 0x20c43f784050706 0x272c4f084250ef2 0x1fc423c895d0736 0x25641e6804108ae)) (q (w 0x33c20988af0a02 0x1f5a022c8c50162 0x81410786970b5a 0x20ec1df897504d6) (w 0x25744f080cf082a 0xf34020845708f2 0x27644ac88c50162 0xe6c4e583b900ee))))) (q (q (q (q (w 0x135c4ac83cd12ba 0x11e44f08045107e 0x2c446288af0a02 0x22bc104804108ae) (w 0x22bc1dd804108ae 0x231405880cf0826 0x33c50888af0a0a 0x10422b87f112c2)) (q (w 0xc441f3841e8083 0x2c6086893e808b 0x285205bc10d1425 0x5944da40cf94ea) (w 0x1040d481a713ee 0x35c0e840e58fae 0x10841f18b1c821f 0x59c0d341818846))) (q (q (w 0x14b414e82888413 0xf44459426b8a6e 0xe6e0a881a68677 0x69c089816713d9) (w 0x261c02080b70352 0x2ac05889ec8773 0x261c02083b9014e 0xfc61998324878f)) (q (w 0xf3429b441387ee 0x14b414e85368833 0xa2429b4457879a 0xf1a23cc3cd08ae) (w 0x58c4f643c78a0a 0x13664c3804102ce 0x1dda022ca330089 0x261a28fc113021a)))) (q (q (q (w 0x36c4eb45418a02 0x6a40d28903015a 0x261c1e38041022a 0xe841fb45a78a82) (w 0x147c0d285a981ba 0x261c02080a91206 0x16de10782448b5b 0x181c48284fd104e)) (q (w 0x3bc3d081ef0556 0xb422dfc7d50352 0x24d42df45d1933e 0x16b40d481a70226) (w 0x15044fc85a70f7a 0x16b64c383c70082 0x241427e85b7106d 0x242407282ab0c0e))) (q (q (w 0x261c1c18113021a 0x114c3d181ef0082 0x20da072c3c70b5a 0x16a448145bf841e) (w 0x3942d4c1a9034a 0x16a2072c041130e 0x1044c380e501de 0x15044fc85a70f7e)) (q (w 0x266a072c5ad08a6 0x16fc3eb454182ce 0x16a615989a48b4f 0x9240f784fb1069) (w 0x16b61e387a31112 0x20e426983af1571 0x162427d84f308f6 0xaa223dc5ad0d06))))))) (q (q (q (q (q (q (w 0x91c2c4c5f511da 0xf1c3d18a25041e 0x1f5c4d189b301de 0x17402d8a0b05ba) (w 0x2694089810d13da 0xee403b81a5022a 0x203423d80e50082 0x269404d86dd00ee)) (q (w 0x27b402d805d1416 0x45408683b90226 0x11ee0728041034a 0xb4c4d582630b51) (w 0x83c12385f311ea 0x4ac03b83c70f46 0x268c01681690fae 0x136401783f7079a))) (q (q (w 0x1041dc847b0342 0x288412345a981ca 0x23fc27982608b5b 0x16fe1e382e9134e) (w 0x27fc2f0c1ef0491 0x24141e387a309f6 0x9bc2df82cf0c22 0x16a441b8b13134a)) (q (w 0xfdc20a83cd1346 0x1cac04f802d005e 0x58c26c81a10fae 0x11ec095816902aa) (w 0x10407283b900ee 0x9bc49c89aa88f7 0x3944db81a68b53 0x13122f3c0410352)))) (q (q (q (w 0x4340d245f98cee 0x23e407285410c1b 0x11ec2f380ad0152 0x26143b5447b8082) (w 0x198c31282db03de 0x13f428081d10c4e 0xac03b80a9140a 0x21ec15645e7834a)) (q (w 0x16aa319c1ef135a 0x27fc27a8817076a 0x1fa4407820f0c66 0x11541e3879f0ee2) (w 0x254c15645ab88f6 0x289427d89ff03de 0xb743e9826f0b56 0x10c04d805b0db2))) (q (q (w 0x179c3cf87731346 0x36450581150ece 0x11ec22a83c70846 0x3bc07289fd00ee) (w 0x16ae02081a50056 0xe7c02e810d13d9 0x1040d2802b0b56 0x7bc4838610873f)) (q (w 0x13ec2df89ff059e 0x11ec22a83c70f3e 0x289410785ac8b57 0x268c3b3826f0b56) (w 0xfdc20a83cd1626 0x1c9c04f802d005e 0xf1c3cf84d90fa6 0x4ac03b847b08aa))))) (q (q (q (q (w 0x3940b1815502d2 0x11ee020839f0342 0x1d9c10785ad0c4d 0x74c499866308f2) (w 0x281405684fd0ed6 0x59c0b181a108f6 0x1041cf812b02d2 0x1bd21cfc07701ca)) (q (w 0xe7c0d4447b821a 0x16a431344d98082 0x7bc3b58479041e 0x198c312812b02d2) (w 0x74c27e8501034e 0x3bc1048957122a 0x13641dc8113022a 0xe7c07283c70082))) (q (q (w 0x394020839f016e 0x3960ff8b128083 0xe7e0f881e91315 0xee6506865d08d5) (w 0x160c2c0837d0899 0xbb45858314878f 0x13664ca852288d7 0xa9a2d4c5fb0489)) (q (w 0x140442145ab84de 0x16fe0f784708b5b 0x9222f3c4cf1525 0xbc1f84633810e) (w 0xb4589402f87ee 0x7bc41a40e581ca 0x10f41f2839487e3 0xb8c16643e5860e)))) (q (q (q (w 0x17ac0fb466b84ca 0x11bc29046758b3a 0x139e27385808cf3 0x139c342c2f911f5) (w 0x1602273c54d0a5a 0x139e2a684e70916 0x1a4604380950d91 0x1a443a580830db1)) (q (w 0x1a6607b89688d2f 0x92a34dc3af0a29 0xeac59345f78bee 0x2544b447678b2e) (w 0x1e1e0f789168ef7 0x11a21f8c3f10f7d 0x1e462cb83ab1662 0x14b23cfc977009d))) (q (q (w 0x26440d4487b879a 0x23040da874d034a 0x54c0d248838e06 0x1cec0da875f1113) (w 0x220c215842d0e2a 0x165c1d5846108d2 0x21b42c886bc9107 0x163c35e48979106)) (q (w 0x1af2457c839107e 0x22bc44b88170b2e 0x1e7c30488ed11d2 0xa6458086d6912f) (w 0x1954323840d0256 0x1f3c441c42b1106 0x1eec3de87c90f7e 0x217a457c8d50f86)))))) (q (q (q (q (q (w 0x20d442188591106 0x22bc44b8813104a 0x10041f984fd09fe 0x139c46a804110f6) (w 0x37c1df82f904c6 0x1c9a441c52f0a5a 0x225e3e9874b0262 0x1f843ac81310e69)) (q (w 0x22ce21c8464915f 0x220e27984fb1105 0x178a460c3ab071d 0x168c2f748c593e2) (w 0x1c3134215842a 0x1a2f7c84d001a 0x94c36b490384a6 0x34003876a920f))) (q (q (w 0x5a416f49098fb6 0x24e605581a8922f 0xb62484c0111211 0xf8c1ea493b83a2) (w 0x3431143e3882a 0x1d4c0088753000e 0x16041f6855c882b 0x14bc40288ce927f)) (q (w 0x1a96352856692a7 0x101a4abc3390975 0x15c24acc2b301b6 0xd7a49fc4e9127e) (w 0x25762118a33015e 0x13c24b0c9fb0ab9 0x1604112837d09f2 0x8924b7c8d70b06)))) (q (q (q (w 0x161411c84f109f2 0x25be4b7830b07da 0x156a4bac29905b1 0xed440b455b92c2) (w 0x10b439d4961875a 0x58447c49778856 0xba4bdc7d702ca 0xf340bb498594ca)) (q (w 0x262e08a81a8930f 0x1c7638e81bb0ded 0x222a4c8c6ad0a5d 0xe324cbc1bf076a) (w 0xd0c1c7499b8686 0x267e1e88412933b 0x18324d1c2550da5 0x28cc1af49a582c2))) (q (q (w 0x2ac0d5435f8846 0x257405b49a78226 0x27f44d381cf079e 0x2576110821f02d2) (w 0x1a4d3c1151265 0x27c49949ab857a 0x26124d6c1150136 0x5a449980ad14ea)) (q (w 0x5a416e49b182ca 0xc1418584029367 0x1ca421c882e936f 0x280c40c497792ee) (w 0x1bb429d86e89377 0x59456281a6937f 0x13cc27a86a09383 0x272e27987c8938f))))) (q (q (q (q (w 0xb6a4ecc29905ad 0x1f12032c1a700ca 0x270403249e188de 0x279604386d080cb) (w 0x25d24f6c0ab1599 0xdf427849f1849a 0x160c2c0822113e7 0x2aa24fac2a112ea)) (q (w 0x27441af49f78a72 0x25dc4b649d18016 0x27e626b875692db 0x27ce2c089f30b05) (w 0x119a4fdc4f90f91 0x12a428849ff8756 0x28161a1840e9407 0x255a503c15f083d))) (q (q (w 0x83c261456d8ada 0x2886215874c9427 0x252c41f859510e5 0x11bc453858a944b) (w 0x28ae09d8ab0914f 0x105252fc2530829 0x42c4ac4aa7856a 0x14a406f828e8217)) (q (w 0xd0c433428f853a 0x2aa6350853692b3 0x1052555c25b0829 0x6b45724ab1857a) (w 0x340088662957b 0x2b9615e88471356 0x2a0434184251631 0x2c8a585c3ab112a)))) (q (q (q (w 0xeac3dd4b1984b6 0x9645914b1d8f92 0x2c9e04a87ba9643 0xfae1f580eb0805) (w 0x2cfe07f81031229 0x1ab223ec2fb08f9 0x3741f146ad85f6 0x2cee15b8b3a87c7)) (q (w 0x2cfa543c2f7150d 0x116c5454105820a 0x28362c78a0c9517 0x2b5a36bc0110dad) (w 0x163c5044ad78b1a 0x2cfe0818abe9413 0x1b0a51bc459146d 0x117455146c385f2))) (q (q (w 0x116e22d88c29547 0x1d9a461c041009d 0x165c4ff476788aa 0x24fe0ee893e93ff) (w 0x290a5a1c009110d 0x25945484a43921a 0x2c5e0028b169523 0x227a452c5971149)) (q (w 0x27f40c0489f8b1e 0x8560e382148303 0x26124fac1dd13e9 0x58c4e849858056) (w 0x29f62c98a7c93a3 0x28e250cc0031431 0x165c5404a398b1a 0x201e22e88069503)))))))) (q (q (q (q (q (q (q (w 0x280253cc45514f1 0x120c26e4a018b2e 0xe7e0e2839e89bb 0xee23b7c4810edd) (w 0x27f402243b98b1e 0x25f62c9897c808b 0x1b5a585c4551615 0x165c34646d783c6)) (q (w 0x230622a88c08d1b 0x2ba24ffc45513fd 0x11043cc4ae98b26 0x1e4622a87908f33) (w 0x1cfa540c4551501 0x164446e473f88b2 0x8462c7821091bb 0x2c2a56ec59315b9))) (q (q (w 0x8e42784b0b8b2e 0x18420b8360968b 0x24263ed8908882f 0x2016402855f0a5d) (w 0x5ba564c02b1591 0x1eea5a3c003000a 0x11bc24b4b498a0a 0x6ac0018aae9697)) (q (w 0x20741d686ec955f 0x1b1c1d68726969b 0x2d4615a8a8e969f 0x21ca203c14f080d) (w 0x20325a9c85f0952 0x6a25aac6dd075e 0x12a44374b578146 0x443124b5990b6)))) (q (q (q (w 0x2d6e1298903001a 0x197a5aec843056a 0x2144003800d0022 0x94c15a82b916bf) (w 0x2d8e26b8a0096c3 0x131a5b2c115126d 0xcf401f4b678686 0x25ac3bf82da807f)) (q (w 0xa0c4a9433d83ba 0x19ee33d84c696d3 0x2be25b5c4ed0b09 0x21525b6c4ed0ab6) (w 0x2dbe428884d0a76 0x445b8c1cf05b1 0x78c00386d7001a 0x3400881d296e7))) (q (q (w 0x1b5a5bac487000e 0xebc40c4b7784f2 0x14ec4344b798dd2 0x14ec3e64b7b90da) (w 0x4bc09685a496fb 0x4be07a85a4825b 0x2a525bfc15f0841 0x2a24269435b86b6)) (q (w 0x2e0614182d89513 0x89216bc15705ad 0x156c2c04b83846a 0x24dc1998a0e8ab7) (w 0x8f42ad4a0f87ee 0x156c1b7855c970b 0x2e1e150836f93e6 0x108a1b7cb8506dd))))) (q (q (q (q (w 0x1aec56b4b85867e 0x27dc2bd46bb8b1a 0x193435889f7881a 0x1d5a56bc6c1112a) (w 0x9bc1544b8989fa 0x2e3615e8b749717 0x8e428184cd0449 0x17c0318a0a971f)) (q (w 0x17462e8824680c7 0x1bd223dc11308f5 0x1c384800d0022 0x1c3314b918e12) (w 0x2e4e4238011001a 0x2e560088007039d 0x2e5e15c8b751009 0x4400680070ee5))) (q (q (w 0x7bc3dd4b999022 0x2cc42314b9b9026 0x1ca2598c0870686 0x2e760cd845b0262) (w 0x17e610785f9118d 0x1a4e29086930489 0x1cca5cfc5fb118d 0xb34167820f0262)) (q (w 0x2e865ce85d511ea 0x118a4f4c20f13d1 0x10b459844639286 0x1f5c3ea86d30fa6) (w 0x2cc602087df0e42 0x2e8e4068343103d 0x7bc5098603054d 0x2a3e27c8a8e8c07)))) (q (q (q (w 0x180a5d2c2bd09da 0x2422301c26f08de 0x13d4312860305b2 0x24f431381cf174a) (w 0x1b5c00880071726 0x2c8c5ba81e3001a 0x122c26a84e309da 0x16da271c2b9057a)) (q (w 0x9bc1538607120a 0x13cc57245b783de 0x17bc16c89090b6e 0x7440e78625127a) (w 0x78c5ba82b91646 0x24a400345b7857a 0x16de27182bd0b6e 0x138c2db89290019))) (q (q (w 0x24a400845b7857a 0x13d415e84e30b6e 0x138e12d82bd151e 0x16de3da820f0f8d) (w 0x28ea301c5951535 0x181e02087d70b2a 0x194c47c842d0eed 0x4400388f89253)) (q (w 0x6ec3624a8f801a 0x165444e4ba5837a 0x4ec0a28716974f 0x2eae4a38a369753) (w 0x2eb60d981b50db9 0x22fe12388bf08b5 0x11825d7c00d0029 0x20cc5474bb18b2a)))))) (q (q (q (q (q (w 0x440038624951f 0x17ba5d9c843001a 0xcfc26245ef8022 0x20c45f4bb589aa) (w 0x2ee62d485e2976f 0x6f43e983ad1661 0x178a598c7210da6 0x283c20f4bbb973e)) (q (w 0x2a1a5dec3cd1466 0xf3420f8a0b0672 0x27fc04a8892950f 0x2f062c7858a977f) (w 0x2e025e1c27f15e1 0xfa44674bc58436 0x2f2601581a4978f 0x20325e5c0ef141d))) (q (q (w 0x1c42254bcd812a 0x215a5e7c189030a 0x92446387c703de 0x2f4e26b8a1297a3) (w 0xbec17c83031521 0x2f5e10c8b8097ab 0x2f662c783af1565 0x66a309c613081d)) (q (w 0x2eda5edc1450106 0x10c43104bb7841e 0x19603281a48c43 0x2f7621a84310c51) (w 0xf1221ac4350c41 0x7c0fb46218cca 0xb6a0fbc245048e 0x8c0fa4bdf84fa)))) (q (q (q (w 0x2f860a9879c83eb 0x125a5f1c14f1259 0x69a5f2c4a903de 0x278c2614be78146) (w 0x2fae215846697d3 0xc5e2d2862d062d 0x16625f6c1510be1 0x2fa45e04bef8282)) (q (w 0xf0c2f14bf189ae 0xe161c284948787 0x103a5f9c3ad1535 0x27da25fc57d097e) (w 0x2f022bec91d128e 0xed45f549f78d12 0x3f42cc4beb8b1e 0x2fde11d818497eb))) (q (q (w 0x2fe62b289ef0a21 0x160a570c94715c1 0xb942d04bfb8a9a 0x2ffe1d5888a97fb) (w 0xa9a600c8bd1545 0x65c1564c0383ce 0x4f45f74c058496 0xb9c0f681e70b42)) (q (w 0x29cc166866b180a 0x178c2d8860b0bf6 0x2fbe07d8bf48cd7 0x8340f681e71439) (w 0x83c4624bf5840e 0x301e03b8248918b 0x75c238853f0a41 0x2242d14c098cca))))) (q (q (q (q (w 0x37c1444c0b811e 0x13ec23e84a4981b 0x10ac0a2857c981f 0x2a2a487c145121e) (w 0x83c1664c118686 0x304e2128a3a859b 0x2bc260ac087071d 0x285c169427b84f6)) (q (w 0x1dc0f281a30256 0x16c410788c7048a 0x25422d41a38bf6 0x279e1a189e6942f) (w 0x9da2e8c20f0ba1 0x10ac416478d8f1a 0x224c2344c1790e6 0x306610f8afc9127))) (q (q (w 0x5362cf85cf0299 0x1e360e480c90f19 0x1b9a60dc3b510d9 0x25864b086d90756) (w 0x202a60ec58f1071 0x1194234842b075a 0x2c9e5938742983f 0x2e52610c0950339)) (q (w 0x5c25cac1e3001a 0xc42611c011001a 0x1b5a612cad915a6 0x2714291425d84ba) (w 0x30a64b2884c984f 0x1cfa2f7c84d0bdd 0xf5c4ff484d8856 0x10ac36d43d78756)))) (q (q (q (w 0x28843af4c2b8dda 0x30b602c81709443 0x30be39a81331051 0x30c636b8b9505bd) (w 0x30ce21b84330c51 0x297261ac5dd1679 0x98c5384c37828a 0x121424085629873)) (q (w 0x30f610d8a629877 0x62a61fc3a50175 0x140b84c4180de 0x445d74c438006) (w 0x140bc4baf800e 0x1afc3e74c458006 0x31260a287b4988f 0x1dca075c0eb0311))) (q (q (w 0x2192625c15d02b2 0x55c47c49a19342 0x9bc5384c4d82b6 0x167c2e7814a989f) (w 0xdfc05d40cb8196 0x173e1d484608297 0xd0620783410819 0x205a628c27f05b5)) (q (w 0x194a629c81509ae 0x315600680070022 0x3400380110c61 0x219c215882698af) (w 0x51c0a485a298b3 0x5261318604828f 0x28da4bfc20f12fd 0x19ec5454c5b885a))))))) (q (q (q (q (q (q (w 0x8d45ca467b841e 0x317e0f78b4a98bb 0x316c0d88c350c9d 0x21842718864986b) (w 0x4cc4034c5b90ce 0x2f6c37241338686 0x1b62403c7df0eae 0x2e725edc74b17b6)) (q (w 0x1d3439480950362 0x2d7a630c7d51016 0x23c459e4c6384b6 0x6dc36348f1885a) (w 0x7744f94c658362 0x2cf659e8c6098cf 0x21b2634c1b70da5 0x2182635c5970b22))) (q (q (w 0x842636c7e1041e 0x203436e8b55010e 0x31c65ec86dc98df 0xe6663283990d91) (w 0x31963e980950e89 0x1d62639ca0d0ebd 0x31d63a2875f0422 0x2e7459ecb3d0e41)) (q (w 0x31e60d7872a98ef 0x2d7a403c807104d 0x1dda63dc259056a 0x31f6008800d000e) (w 0x1b1463fc2591721 0x1bba640c1b7036a 0x1c5a641c1b50362 0x321664186f10376)))) (q (q (q (w 0x19d262bc84b18ad 0x145412484b5038a 0x31f64118c7c8ceb 0x24ac5bb8b9505b1) (w 0x32263708bae990f 0x2e9437781bf0d8d 0x2e440dd8c54974b 0x1d146328b3c9917)) (q (w 0x323621c8738967b 0x323e39384391039 0x11a4232842b1699 0x96412f8c569923) (w 0x323664688729927 0x32560db81bf0de1 0x325436481b50d89 0x202c04386da992f))) (q (q (w 0x207264dc2491933 0x6ec3934c9d98a6 0x28e42f74c9f8e02 0x1c3c0dd87349943) (w 0x2e440dd872e9947 0x265c4094c8b9916 0x1c0440d86d9102e 0x66c3248a04994b)) (q (w 0x62c1f780ec8c93 0x96c4b043ef830a 0x14342b14ca784b2 0x158e35e888114da) (w 0x224e34b89611125 0x30ac62c8b631051 0x24f25b1c56f0856 0x7745b64c598dae))))) (q (q (q (q (w 0xb6415a8b9496db 0x138c5b68ca996ee 0x10945184cab9256 0xfda518c41b0256) (w 0x28c421144a38946 0x32b65768a909463 0x133c46783ed0835 0x106a657c9530a62)) (q (w 0x100c21f8aed099e 0xfdc2098b47063a 0x13ec65782b1177a 0xc761e6896517aa) (w 0x2d1e1e68bc70a61 0xc6c24e8aed0805 0x290a657c2b107ee 0x32c6467830b07da))) (q (q (w 0x13cc3508bc710f5 0xc72659c2b909ea 0x2a4c201431d8572 0xfdc499831b00c2) (w 0xa141588a65177a 0x32c429685310d42 0xae41e68965063a 0xed4108431d8236)) (q (w 0xae45484a938106 0xf3428086a115da 0x318218ec31d09fa 0x19842ee8b3d149a) (w 0x63259ec96d08ca 0x4ac57d4cb580d6 0x32d42128ca7030a 0x74c0778b3d00d6)))) (q (q (q (w 0x198257dc24113ae 0x1a5c4b084691232 0x31dc26f8c60996b 0x198432a85dd0c8e) (w 0x137e4b68b3d08ca 0xacc0f28bcf1969 0x2e5c57d8c45022e 0xad407684f312a6)) (q (w 0x2d7c5ff884295f7 0x2cf636b8b9918ae 0x634225837d06a9 0x134a10ec06b043a) (w 0x8dc039823f06ba 0x2cf410e8179030a 0x3b426f8afb0a56 0xefc1e883c9056a))) (q (q (w 0xae427d84f30236 0x329210ec1b5063a 0x96434b8961096e 0x2dd415883f70626) (w 0xad45e3852d0a62 0x13cc27d82b9043a 0x1e5210ec1b50236 0x31f45cc8b93109a)) (q (w 0x30ac60f882e846f 0x296211fc4651922 0x6d426f4355828a 0xd562158354896f) (w 0xacc07782591125 0x13d44a98b97093e 0xd5448444df856a 0xd560da8c7d0f2a)))))) (q (q (q (q (q (w 0x1b0c426c3390949 0x77c039806b0622 0x66c0958bf680d7 0x119433085dd0d2e) (w 0x1ac12c818d084a 0x137c29582af06aa 0x2f5408d82b501da 0xefc25b83c907a2)) (q (w 0x1ae18e81b50572 0x141c15a825b046d 0xc7410e83bf00d6 0x1b5c5cb406b8482) (w 0xfa42af4237856a 0xad46578531096f 0x137e03582b90236 0x1ac26f86a11959))) (q (q (w 0x14ca035c21d0572 0x2d8c60d421d87d2 0x137e23484651856 0x157e3f38145105d) (w 0x1aa361c6a112a5 0x65c1234afb89ee 0x83c2fd85b105a6 0x6d444d84de96c7)) (q (w 0xefc4b244df863a 0x1b0c12c86d706aa 0x13f457d850109be 0xae415a806b063a) (w 0x1b6c0a286d280d7 0xc760ce81990106 0x2f141aac2b5172d 0x74a361c28309bf)))) (q (q (q (w 0x2f5c16d80d5022e 0xae444dc80516ea 0x2bee14186c3067a 0xae45b4849f0d41) (w 0x1b0c57d8b97943e 0x1ae120806b0d87 0x2d7a517c425145d 0x96457dc7951942)) (q (w 0x2ffe45e831c979f 0x1ba43758a390dd9 0x6d445e819d0106 0x1ac15a8bcf01de) (w 0x57420e4c1b8572 0x20641d686e8983f 0x1f4c5ed880a98c3 0xad412d8afa97b7))) (q (q (w 0x324603582b918ef 0x37c27d84fd0825 0x306c58982b3000a 0x28e44344c1b80d6) (w 0x258444e4ca190da 0x2543c84ca5836a 0x206451c881c8f23 0x1c12c8ca4995f)) (q (w 0x100c27e8309056a 0x13ec0ff86a707c2 0x46c15c82411836 0xad45e743e19922) (w 0x2194549886a9837 0x2a4e3f288730dd6 0x227444c83b5137d 0x6d415c8a931942))))) (q (q (q (q (w 0xf8664883e100d6 0x2a4e3f3820f10cd 0x1ac15c8c1b07c1 0x2c4c0fc893287c3) (w 0x9e613c833c9627 0xae40778c1b1125 0xcf60358c91036a 0x24cc191856d0949)) (q (w 0xb7414082af0432 0x66c652c12b05b6 0x258423486610bba 0x206a65bc47d0d2e) (w 0x96465b4caf995e 0x13ec19e82b515f6 0x6d403583e10572 0x3284435433d9922))) (q (q (w 0xcf6280833c87c3 0x228437389bf1549 0xae460d4afb8dd6 0x2bec22883e09943) (w 0x225447486a31942 0xcf415c889d0d82 0x1ae03581b51922 0xcf665783ab07c1)) (q (w 0x161257dc5011035 0x254276819d145e 0x13b6271881b16be 0x13b41588b050a5d) (w 0x13dc4e3827b01de 0x1b5c00389d689db 0x271c13d825b145f 0x32464958b0589ea)))) (q (q (q (w 0x39a276c24109da 0x16d42e2803903aa 0x5f405f83b70c7e 0x47c08e832f07ba) (w 0x29744b48083011e 0xdac28480ef0ef6 0x28ba01cc6c10b96 0xad42718b6d1222)) (q (w 0x28ec44e84250072 0x1ac276824109ea 0x9645ba4039836a 0x514405417d9126) (w 0x6740cc809518ca 0x16d61f9853689db 0x140415880ef02fa 0x2bac201417d856a))) (q (q (w 0x17161fb8333093a 0x326c403899d17b5 0x1a5c2fd85dd1282 0x964330865512c2) (w 0x3447f842508ca 0x127c0e6852f091a 0x13ec15981e503f2 0xad41e689370a02)) (q (w 0x127e15c85c507a2 0xdf4188831b1099 0x27cc0ef85830b02 0x127c157852b051e) (w 0x5f449b85c50792 0x6d408d84fb0572 0x27ca0bec06b0072 0x133c51842af8f4a)))))))))) (q (q (q (w 0x161224fc3cd0832 0x119421285b50992 0x127c27685d30caa 0x3bc0da82410a0e) (w 0x315c53e8624893f 0x2ffc12c800d16be 0x14e424681170832 0x1a8429b852f0f02)) (q (w 0xae4158849f09fa 0x6d412080ef056a 0x127e0be806b0072 0x133e1fb83330805) (w 0x221418283610069 0x28ba01ac0030806 0x32d4201830904b2 0xd8612082b303ca))) (q (q (w 0xd8459e828f11c5 0xad424f811b0792 0xae403582410a0e 0xd860da803902fa) (w 0xccc2748a230805 0xd844b283f7145e 0xe408d82410a0e 0xad424f817d00d6)) (w 0xd44eb43618572 0x358566 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,657604719695413264),(23,1035943376841785487),(26,337598992569941679322668886115013115445398),(28,4888513848291723699513466741317657),(31,128103306305670),(32,95),(34,1026941125658214554),(39,11677712430),(40,129660024460957366941220875),(49,133605361016971),(50,106665178554522),(53,5111620353931892074176886505463833),(54,923324245609709707),(88,14698143891),(91,120407194755214),(101,1683603422718953213516427619811334),(102,111838108835827811588194388),(103,8929206030203710750855),(104,8117522254519789093004),(113,16980582620),(114,599232499111764944048062873743),(117,990891434361176217),(130,716156463526002742),(133,100616455315603),(135,873796744135131270),(148,238047421874190),(150,123615100178952994481725446),(151,1012654900665982928595003260938),(153,279806791001833856837592784913),(163,122407096840672632358789126),(164,806214708352180246),(165,8154397742011788673160),(166,1825580289944514897476308764278790),(185,981886983952629915),(186,878304192523108507),(190,330792845878511796023112042048912217071641),(192,8412701700842472407194),(195,990879339733221515),(209,130872972197769397162958895),(225,80273610948643),(230,873790146729820294),(231,873792345753075846),(232,873796743799586950),(233,124804368777350),(235,14905419600110310195234),(236,873793445264703622),(237,873797843311214726),(241,13087703212),(250,10847144907794660253719),(251,91284746525816695866867752),(253,100067236438150),(254,126456052433063),(255,126455515504774),(256,10215804678950112822160356924273177021203743819307332139276236253135757384),(260,120407194714251),(264,37783101309046964621795342),(266,163425616307353245215308726278),(270,1094498968560877746),(273,129205166907531),(274,1053937981860438154),(275,1053944578930204810),(276,1053944579064422538),(283,1135040712062460076),(287,7140032168159245697032361563897888),(295,12215181455),(302,1085492866602918033),(309,8966135548799832473746),(314,11289920813158069854226),(315,11289920815357093109778),(316,1053945129424298158),(317,1139544311555612853),(324,837769598330101906),(325,1089973376620331187),(326,1089971177462849682),(327,134704335896755),(343,139104597442794),(358,11585037196439035723823),(363,842270998262947987),(376,1522266157712302098),(382,14794739153262386675778),(394,1468216364308684806),(395,252561531298705554139634548742),(398,5801308944721869864786460504481814),(402,1035941177416278150),(413,133605830647955),(414,623996742129952874400190283857),(416,470969905499491962500187657180306317983750),(420,12175256455500821782538),(421,12175328519691929477130),(426,1135040709042520236),(429,1058466323049701515),(430,981897982156300426),(431,8634062630277010899082),(432,330788692041024968161009217651848840994841),(439,9335169527061636006068),(443,7674768884196946591880),(450,108202698242201285848326219),(458,76472970792326687394119834),(460,711654512695975969),(461,87421711663243),(463,2089335797133173826439968242941962),(476,37783101309056312685494304),(477,950373884477653134),(480,8965991420965225054342),(481,4722789854223926640666),(482,194621209362531),(483,1139544860774793372),(490,1089990970819895442),(491,38689795660256485684404256),(496,9298276038914215903326),(497,133055739748507),(498,9335079442422892609690),(501,1117002670898651285),(503,6641535016349532831884),(504,1035927976296177703),(515,100615985537171),(521,1035943376841785478),(522,98967590518814),(523,1053963822531436699),(524,133605831172274),(538,122408351372412926619615298),(541,2515266406971510306941989988876316),(543,8412710713539151020189),(551,138553297944732),(552,12987016787982039646225),(555,133605831172277),(557,10551947470165694996494),(561,12359755430232475697184),(565,30226244894692669781499910),(568,194620672491619),(569,194621209395299),(570,10551974489564368805902),(572,8966135553747634798738),(573,716155913770188824),(574,16242262243),(591,330785368910126377942787493523010374328345),(593,127007687237782),(600,13208413748962376736809),(603,138555110105268),(605,136355549880520),(607,517286689427102108695301729244003095109658),(615,1117009269914534038),(620,1878064824006098994),(622,2535600817311215543840439949131810),(623,9298253517064232165554),(624,7383693401798483610300883088785451),(625,16980582641),(627,1139547611231772898),(630,47524322924691855586246767918727815190),(632,1080994218401956012),(647,1103514961828012178),(655,981872140075745370),(670,1693423836756598869),(672,986375739971518560),(673,13651153627726985224245),(676,2515308503280075497729613917339700),(677,921139219441970303187357958226),(679,136905506963669),(685,1139547061408858292),(686,1117027414004367540),(687,9298140900131283918875),(689,316950433453554853059087794257),(694,1966313),(696,139103993299117),(699,114852675792886373922201692),(702,69290938346567771454956415572857290778),(703,9335151509363786129602),(708,166579703005206),(709,28455207006),(716,14351864145614343323654),(717,13651153631026661179442),(718,14499438098204019736582),(719,14647012050793696149510),(720,14315123789751604543522),(721,14942159955973048975366),(722,15089733908562725388294),(723,1053944573828915243),(724,238047421874214),(725,1396179110363324454),(726,15369625702),(727,3514655),(728,3547451),(729,779209057533853835),(731,8633913996085943459883),(732,3350797),(735,13060772240176380764199),(736,14794739135668052885538),(738,76473708770187572375912598),(741,3514649),(742,3547417),(743,106390194929471084095463497),(744,3947873480190233624590),(745,3383583),(749,113810125045899),(750,3547423),(752,1360143716006092814),(753,28992077918),(754,13097638680886774136866),(755,1058470721700405458),(756,96217939001483),(758,10884029409635961733186),(759,133052987965554),(760,87421510361227),(763,4722789847075960176654),(764,3984978645767281827854),(765,3547439),(766,3186995),(768,3383607),(769,4464548966684787605536),(770,576512433041326102),(771,837736057318883360),(773,3547447),(774,10671571091),(775,1914089222441615402),(777,232760536037143348928926007322),(778,13208332681418425950255),(781,80273610948709),(782,14647165200672710262850),(783,2028448957264014187361744988487686),(784,222109000056931),(785,711649014735487006),(786,1035908187906162790),(787,1089951383434608754),(788,15052993570294320398402),(791,3187019),(792,1080944184179867760),(793,1360130521329614865),(795,3023183),(796,3481935),(797,3514703),(800,28411786127989469291421710),(803,3383643),(804,2170450588126765901213887908495374),(806,3514715),(808,6715326495144419672203),(809,702641815480746012),(814,3023201),(815,1116972981198831736),(817,1053922586415644778),(820,3383655),(821,1427417850506677007530128195947216313386287135),(822,3449191),(823,3481959),(826,275397879770156433177810635598755673327022054937018374),(827,2973999),(828,13651113095330943262770),(829,264948790484262715057731133471),(832,125903880405126),(834,136904500207820),(836,3481969),(837,134702725243050),(838,13577312604388663763017),(840,711647911263723535),(841,35063091961341453690814502),(842,3449203),(843,927828394320977935),(844,38689094463269564758302734),(845,13577380161131920351249),(847,139104530170037),(848,15705358563),(850,38690090862204860700000288),(851,14094229639),(854,1859759),(855,4169401060405050687502),(857,4722929496601989464124),(858,4722803375466290036753),(859,24764219486),(860,7637699726526800527495),(861,4612231017210527318076),(862,28186771550),(863,68725987041312),(864,28723642462),(865,1135040709310996654),(870,11585118278274758623261),(871,139104530301109),(875,125356406628524),(890,684627416971264024),(909,23287824478),(910,6420169582762187407393),(927,4722848418613416312911),(944,139104932823221),(945,10671595667),(947,4169450606599229530144),(949,837749804301860922),(951,2454431560583041301546289728946210),(953,927821796849270862),(955,981864992377716826),(957,38689094571364202219560982),(959,1053937981860438171),(961,14161502355),(963,4722830405312002252814),(965,576522881958920272),(966,282270278373146871828672757766),(968,34155733428288629485338655),(970,138550546104444),(972,139103993290957),(974,113810125045905),(975,11437765008666241982514),(1000,6862904954082770862138),(1021,133605831188693),(1026,9298276039463032750258),(1027,47524647472956074956047890093449797664),(1082,12322934001327489499206),(1083,196819561537571),(1084,1360112928807968785),(1085,134156727894235),(1086,2941231),(1087,1117019159009239136),(1088,3449209),(1089,9187577560622870315190),(1091,125358017364121),(1092,102815008792726),(1093,36574175471427285135523872),(1094,13872528070710125273191),(1095,8486484160886587252763),(1096,2892063),(1098,27717009502),(1099,7600896314770914394139),(1100,70376865300574),(1101,623996742166607659128545755287),(1102,576514084926259232),(1103,309519165923766777377276010522),(1104,8855473062466563088465),(1105,8855148803293056737310),(1106,111225787599529900205940815),(1107,38689869460746878073749542),(1108,70376865202270),(1109,1058466873409683663),(1110,133605428519114),(1111,8855274911783164182555),(1112,8412670175645416308881),(1113,106390195055573523063111709),(1114,1360143716006092842),(1115,1360189894957424654),(1116,3023151),(1117,8855419025868775497821),(1118,19261292638),(1119,27505239323725785829990414),(1120,12322934001327489499150),(1121,1425454),(1122,38689574254271261716135983),(1123,1360145915297783822),(1124,91280762353413126405472270),(1125,932354533937168400),(1126,8965991420966902775942),(1127,138555110105300),(1128,563016481458970727),(1129,206716307144801),(1130,102266796662930),(1131,139104596893867),(1132,1139547611231568050),(1133,139100771680409),(1134,309517654397566396361548759069),(1135,10671571097),(1136,10671562894),(1137,139104597401773),(1138,113811198828698),(1139,55011991514685236757053486),(1140,3514721),(1141,22482518110),(1142,3449143),(1143,231450888945686),(1144,2596388618048149606709343794995214),(1145,12802616901239355179040),(1146,3416379),(1147,1134987379708313724),(1148,80273610948704),(1149,136904500150466),(1150,38689205256349839109177376),(1151,16980345005),(1152,1139531116141191322),(1153,125356406595719),(1154,3481903),(1155,8412589094907325833362),(1156,102266662387770),(1157,64080595611984007657504902),(1158,14765744323),(1159,567643165151902399124844244688719760023583),(1161,2547999),(1162,819735405792378934),(1163,986391134678106271),(1164,238047421841422),(1165,9335079443522806939842),(1166,3416445),(1167,113812004135051),(1168,12080381998),(1169,138550545711150),(1170,14315123807345938333762),(1171,102815881175164),(1172,8043483057952845250653),(1173,2072805),(1174,87421510426771),(1175,102815008759955),(1176,16309330098),(1177,824241204979908742),(1178,842260551895662682),(1179,1597590),(1180,96217938968711),(1181,7158178967197911695494),(1182,1139547611231699122),(1183,1139547061408850093),(1184,3383631),(1185,2892111),(1186,316941969976585266140543500302),(1187,3416411),(1188,2744607),(1189,16644055165),(1190,136350046101534),(1191,16644964481),(1192,136351656714294),(1193,1135043461848514738),(1194,990912328639307915),(1195,16644964585),(1196,9298212923638247186507),(1197,8633787858466026315806),(1198,986391134476787871),(1199,1053905541636317280),(1200,1080977169931051089),(1201,136354877939814),(1202,16309330130),(1203,8486340030308973068315),(1204,4722789838828884639758),(1205,102816619602090),(1206,138553096110173),(1207,1139539362880774282),(1208,94905289007684416478355482),(1209,136351657074840),(1210,12550840490),(1211,1135026963334570077),(1212,8486484158686758821927),(1213,716157561896435770),(1214,226507516420200),(1215,94904624852840169098043423),(1216,12550840474),(1217,1364647315633487919),(1218,945869183727558791),(1219,73450028905343130795131018),(1220,10671472667),(1221,12282224782),(1222,2170465435547780508135207559380998),(1223,6862832853051513225232),(1224,1099011912761753775),(1225,9298275992726473170974),(1226,3416435),(1227,36574175471427285135073297),(1228,11142315338119445266446),(1229,100949253964441708053258310),(1231,8966153560996902494342),(1232,9150639005139001606187),(1233,102266325909520),(1234,12550660243),(1235,824246152782233734),(1236,990912328639144095),(1237,136904499888263),(1238,824246152782291087),(1239,113810125013127),(1240,599219503048415525505760116879),(1241,120409073991839),(1242,716155363678830688),(1243,16644677784),(1244,13577380161131920498705),(1245,9298248997517256466510),(1246,16980476085),(1247,9298248963432396005392),(1248,12550660235),(1249,837732759052410931),(1250,16980344949),(1251,1974499),(1252,166035852746794),(1253,129204830994486),(1254,94018915745931),(1255,76472970792326687528386754),(1256,1053962723153666195),(1257,136355885498548),(1258,125358017028243),(1260,102816485294234),(1261,648571126053855247),(1262,16979501149),(1263,990912328639144083),(1264,8486321992267675230262),(1265,3481963),(1266,6715263404610951700495),(1267,109411771653779054783848495),(1268,32644945066126123295170586),(1269,3416427),(1270,11745353863),(1271,16979501165),(1272,12550840495),(1273,1139544862251368620),(1274,1139542659670909103),(1275,202868284858462),(1276,8633787863964255625246),(1277,100067303096374),(1278,14698438810),(1279,12987016787981905813536),(1280,4169450602750737121297),(1281,13577380165530571079783),(1282,104576031423286146071388186),(1283,990912328639144093),(1284,14020088508102268911676),(1285,133605361270938),(1286,1657393389933256784),(1287,1026942225169875094),(1288,125359158337730),(1289,13355929156955920621615),(1290,115462613680263),(1291,86441553765684210439553055),(1292,62871522033746114272919691),(1293,166579702906902),(1294,16616688732438838669006218255830958086),(1295,1094477526070509718),(1296,9298140884736309698590),(1298,16913465473),(1299,133603213631642),(1300,1094495670428213395),(1301,38689094629935189449990173),(1302,14094508182),(1303,69521647167396488634794134),(1305,120410617782426),(1306,1094498968359362743),(1307,104576031414278396255133725),(1308,68727597850718),(1309,576514084926357536),(1310,4722789871818260496410),(1311,896342341883292443312474710090),(1312,563003285842837578),(1313,8634067138824709456076),(1314,113810125013137),(1315,10671538203),(1316,13356005721448725102666),(1317,7674741834561635860620),(1318,10551947470165694996502),(1319,38689205256323997699883030),(1320,74962256293718161576476838),(1321,5756068777307792465944),(1322,127007687565462),(1323,12765709902292852490266),(1324,38689205310399632243949594),(1325,120407194837134),(1326,4722789838828884672534),(1327,98967791845406),(1328,106390194929471083222999072),(1329,1089973926376145066),(1330,127007687368839),(1331,27918336094),(1332,4722929486155688968221),(1333,4722929486155689451552),(1334,4722929496601989464156),(1335,932332544376094859),(1336,4722789854223926706202),(1337,4722789853673566847002),(1338,133055538421906),(1339,6715331001493094449206),(1340,37783101309060161311834191),(1341,1950088878576943126),(1342,544999334170386526),(1343,13208413754460270772294),(1344,62128917282895),(1345,139104933011692),(1346,1139547611231781084),(1347,1094502817858281626),(1348,1090000867967975594),(1349,12765561280205473407007),(1350,1058466873409683661),(1351,12081004640),(1352,9298276039463033012434),(1353,9298212957725321977899),(1354,986403780672577675),(1355,8080606234080112173199),(1356,9335174031210213761218),(1357,4722803383716721328160),(1358,10671538315),(1359,576527280341049438),(1360,38689094571355955815170065),(1361,10551893412126692425745),(1362,1693419988130340967),(1363,100616857960478),(1364,1094503367748239538),(1365,132503232036894),(1366,76473192157756421884493998),(1367,65893320073950822701056135),(1368,136900741677086),(1369,4722929494952654913616),(1370,120960977158227),(1371,13577380161131182161997),(1372,1657454963591094352),(1373,139102986543307),(1374,86441664338046867269173273),(1375,87421241925767),(1376,68916852301775236653883546),(1377,12550619187),(1378,102814673133707),(1379,4722911480553876996176),(1380,14094033031),(1381,127007485812883),(1382,10671472775),(1383,1765467133854670854),(1384,136905506963634),(1385,139104395952333),(1386,139104530170069),(1387,4929066279031579845472555744329754),(1388,9335079443521531822237),(1389,16979435613),(1390,1657391190909968464),(1391,601707171482019217629267410998),(1392,15385534868678362488858),(1393,12766097243746845032539),(1394,136904902541418),(1395,123615100291544634567647238),(1396,114852565094406983399596124),(1397,139104530219221),(1398,16309305557),(1399,1058466873409224843),(1400,1139544311555596466),(1401,9335146996966924705946),(1402,127007687123079),(1403,14094483479),(1404,139104597450925),(1405,136354944974926),(1406,102815746990219),(1407,1053945129088696491),(1408,129205167038618),(1409,120960977158219),(1410,76473524293737984946454678),(1411,130306826453197),(1412,4722875442960160907296),(1413,139095805009999),(1414,120407194837142),(1415,995415378108162204),(1416,120957890175124),(1417,73148535320217264954949770),(1418,986403780672577695),(1419,8929264565456209174663),(1420,132503366434870),(1421,102814606041212),(1422,8855364996965891448886),(1423,38689094629935189449990175),(1424,100067638911030),(1425,100067639132214),(1426,120409073991837),(1427,7600878300365559554063),(1428,133606435250389),(1429,120960977551507),(1430,133603213615274),(1431,6899902026121131114550),(1432,4746623651378161906593048486690863),(1433,133603213394067),(1434,1896081971362013287),(1435,1121529913046163637),(1436,12550750355),(1437,11543978038),(1439,87421443252359),(1440,113810057592862),(1441,125358017028231),(1442,1080994218401956011),(1443,1135043461848457394),(1444,100067302817846),(1445,13208386729564038815782),(1446,9298086833846011830353),(1447,7600761199081552486428),(1448,100616992292910),(1449,9298276032309361516649),(1450,927820695659610193),(1451,96217938968721),(1452,9150675058121249792105),(1453,1035953270701809766),(1454,126456119550054),(1455,136351522848888),(1456,12282355832),(1457,130870167842255250965913623),(1458,13087727775),(1459,13355924648408021327914),(1460,9298276039463032807607),(1461,139104395952301),(1462,1139547061408899245),(1463,1135043461781430389),(1464,7158178971595958206598),(1465,125356876398764),(1466,15235186860),(1467,1026923531660058796),(1468,8929151952371149840465),(1469,9298249016208954138736),(1470,9150404784419448447030),(1471,990912328102273181),(1472,133603213631658),(1473,128654538793098),(1474,120410617364555),(1475,76473708779200820958544044),(1476,113810057543710),(1477,1396179110363324438),(1478,16711966892),(1479,130307631440010),(1480,98967590469656),(1481,128654941454442),(1482,125356406571179),(1483,9298253516514476351638),(1484,113261778665550),(1485,8486430115490425069607),(1486,708167594684214036332414230542),(1487,1950117466483318798),(1488,318540520065172189792365734151937308483598),(1489,981897975645864011),(1490,702645114417979425),(1491,544988887534665760),(1492,711654509138894875),(1493,126034464712438064106168349),(1494,79167052046361),(1495,1026919682630877200),(1496,12987052816779059101776),(1497,126455918198886),(1498,1630433370859986986),(1499,32342123247850964247633937),(1500,576512432504389670),(1501,4722848419710780170254),(1502,1094500068474699926),(1503,2292152473993411439342929221771286),(1504,233104854622302),(1505,1139544311555645621),(1506,1094503914618151085),(1507,16913465589),(1508,87421510344839),(1509,1026942225169874967),(1510,927794302950825999),(1511,9298276038910189641822),(1512,91282533493058972573622286),(1513,109412398870107956040917039),(1514,138555110088899),(1515,1094477526070567051),(1516,4612194984015461736465),(1518,123315045737123898500644930),(1519,102816485163155),(1520,932347937874485393),(1521,87421711753363),(1522,108203325476538538166509615),(1523,96217939001489),(1524,1914089222441812010),(1525,871547570758171732196060299281),(1526,87421711687819),(1527,117570471175457090184601610),(1528,4612194984015730294826),(1529,38689205319407381053177873),(1530,2028404386284037923464322595741730),(1531,95118293155988),(1532,113652604986894475242381416),(1533,139104933011676),(1534,960671695881713977011655163933),(1535,4422025850816730609856488833015830),(1536,38689094571355955815202833),(1537,1396146124410445865),(1538,6288294709540321106910483858055195),(1539,166035852746790),(1540,549957784193497929607120731413282958934050),(1541,122406174417886809864421391),(1542,950361788171845811),(1543,1089998668676251814),(1544,104576031414278396255363103),(1545,995365892903387168),(1546,100948774286038799349047313),(1547,9298276025712023183453),(1548,102816082534539),(1549,9298276038910390968414),(1550,131950053400672),(1551,8117553796212875042955),(1552,86441664446142054620454934),(1553,68916815309192501853913243),(1554,76473450448206100000424093),(1555,13651730146204790177842),(1556,15369650290),(1557,9298140877039728304144),(1558,8043492070650799079567),(1559,8855419025868774957083),(1560,1026923531458674842),(1561,123314123386407213708361757),(1562,32342344752912628957028366),(1563,38689094625413994817773590),(1564,6604510890821396422682),(1565,206716776947813),(1566,8929282580404407533741),(1567,653100020690649169),(1568,990887036314665105),(1569,981871590655615111),(1570,981886983952621703),(1571,9297978721614216740896),(1572,6863008500583537827867),(1573,8080601732130087682126),(1574,842259452384034912),(1575,38689869402176441069002778),(1576,133603213615258),(1577,8855491110951476633678),(1578,1026919682630975516),(1579,131953476337776),(1580,76473745663674071601545388),(1581,1053910490579599466),(1582,15302295723),(1583,108203104088588605979025455),(1584,8929151952371149709393),(1585,136355616555128),(1586,7600896314764337471503),(1587,1139544862251368629),(1588,6862837367096501084191),(1589,138554572284001),(1590,8855491099955487432747),(1591,510074822127277783924324393007),(1592,43525941701110665885499471),(1593,111230473275189904399794206),(1594,5111761487559958194503351493967886),(1595,9298276038914283593822),(1596,702614320642777105),(1597,136351723954296),(1598,119858848432218),(1599,98966248235032),(1600,810731502320230431),(1601,702645111263338527),(1602,711654513232846881),(1603,1139513522344329388),(1604,98967590404112),(1605,6641602571443454615585),(1606,9298275991627162722397),(1607,9298086840441269624910),(1608,9335147008509917642902),(1609,12080783472),(1610,711652310518079505),(1611,711652313672720417),(1612,8043708236831480209423),(1613,91281943089141334170525734),(1614,9298240005716868702286),(1615,7600761203479598972961),(1617,8855139800492855271457),(1618,594281042661835871850379526171),(1619,113261308289105),(1620,125356876423340),(1621,1139543762806464695),(1622,1135043461848514770),(1623,9298276038911934054478),(1624,76171477324292764208873678),(1625,1135040712935170231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577457,get4 s2577457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f743f089970da5 0x201c3308b630fca 0x109445e8bff08ca 0x6d44f9858304b2) (w 0xf3401a8263051e 0x13f43508aeb099e 0x5f424f82b906c2 0x1ac01c811b0482)) (q (w 0x274c6098582806b 0xd40da82b50572 0x1e0c267403580d6 0x287c3f581f9039a) (w 0x6640cd80ef012a 0x109423286610bba 0x2e3c4b785851506 0xb6c02f812b09f6))) (q (q (w 0x2e520becb810506 0x141c5e284d104f6 0x5f40e6cb811256 0x5f60da811b0482) (w 0x17c0be84fd1705 0x9041418b8105b6 0x5f603580350072 0xa3e13c82b906dd)) (q (w 0x32a21b0c24109f6 0x24ac1208507127e 0xd401c83610572 0xa3a1b0c17d00d6) (w 0xe40be824109fa 0xd60358361006a 0x1d7c35f8cb30e99 0x28e43ad4039806a)))) (q (q (q (w 0x1d7c15c875d0072 0x2c243ac4039806a 0xe601a874b0072 0xad4035c2590829) (w 0xe464a86c9006a 0x13dc01cc0350236 0x140454f875482fb 0x1182147c7590eba)) (q (w 0xd8636088e90ac6 0xe415c817d051d 0x2e9c3ae4039806a 0x14043a583ab0572) (w 0x5f601a84f50eb2 0x5f464a82590d91 0xd408d82b5082a 0xa3e280874a82fb))) (q (q (w 0x12a429c8af90eb1 0xad44548899082a 0xae43ae817d0eaa 0x2da201ac0350072) (w 0x5f65e280398d42 0x174224fc2351701 0x1cd437382e90106 0x21b43f08861115e)) (q (w 0x1b8415d8bae8ac7 0x8f413045b5836e 0x8e01186748f03 0x26e233ac6b70d35) (w 0x135c50147a58952 0x201e37686e50dce 0x21a44308b7b0cf1 0x50409e80228cf3))))) (q (q (q (q (w 0xed44b4819b0492 0x1b042d781b70106 0x25409485e28047 0x13dc3868701041e) (w 0xd437d86f109e6 0x17ec3d28022909b 0x1b1444a85e30d06 0xae43898b9104b2)) (q (w 0x1bec426870f056a 0xa8c15b86fd0de2 0xae43894023806a 0x135c53646fd806a) (w 0x1bf615b86fc909b 0x9043618a390e21 0xd438a80230dfa 0x1bf610c8afc8d87))) (q (q (w 0x1b0a442c72f18a9 0xed43c546c3856e 0x32ac2ad870f09aa 0xad45c882b9093e) (w 0xd415b86c30046 0x8c12c86c48047 0xd415a82b71722 0xd608a81a48047)) (q (w 0x1b0e5a68439169d 0x176a3c5ca091051 0x1a24506489382a2 0x82604d8208917b) (w 0x327a488c9ad1315 0x25be51d8ca31502 0x265e0118407134d 0x1a01ac1510069)))) (q (q (q (w 0xc14184844b1622 0x2b241e4840301da 0x101c15c82b7056a 0x4440d481a502aa) (w 0xd60118035132e 0xfdc26784a10439 0x1ccc4f387268223 0x181c3f2421d8e52)) (q (w 0x59c4b28bbc8c0f 0x14ac2524997879a 0x133c2f38aec8a57 0x2b2c49945e7879a) (w 0x29924cec0590166 0x1644ce8005130e 0x90408a81a50352 0x42a4ebc0350046))) (q (q (w 0x2b220ffc00503fe 0x5dc49989e7879a 0x4540d281a900b2 0x90401a89d703fe) (w 0x76411b40358046 0x8de34082b917aa 0xa141e881110215 0xae415b81151222)) (q (w 0x2442088c023006a 0x90401a811103fe 0x5440d240358046 0x44620381151626) (w 0x4540d2899d0351 0x8c1208b1713af 0x3940d44a23806a 0x288c072c11503fe)))))) (q (q (q (q (q (w 0x288e01a80230482 0x904518c4f501c9 0x2442532c023006a 0xcf44a24af9880e) (w 0x2b2c1fb8313195e 0x1dc4b680e501ba 0x24440d281a90162 0x288c5328af9022a)) (q (w 0x8c12082b9006a 0xcf61b98416806b 0x2a1a20bc10708f5 0x210c5ad447b8912) (w 0x251622c899a8913 0x29824cdc4e316d9 0x164c5014a2388aa 0x29862298bea9407))) (q (q (w 0x1e922e7c5950b9d 0x7245fa47a58b26 0x4ce0d7813294cb 0x2efa543c9fd1581) (w 0x72450e4ac188aa 0x1dee22e877a943b 0x3002478c45311e1 0x164451d445d88ba)) (q (w 0x114e229890e95fb 0x173a487c5951445 0x1164502445588aa 0xf5e2cb83d68b9f) (w 0x23c2502c58f1565 0x11641a048f18362 0x114e2c884528683 0x6a222cc3ad071d)))) (q (q (q (w 0x26c64d281a51362 0x19e6435867910b1 0xd2511ca751591 0x26c601181151362) (w 0xb6c0fc8161046d 0xd5415c8bd702fa 0x4544d88283143e 0x2e5201ac023006a)) (q (w 0x21c22c417d8472 0x1a8211bc6d30fa6 0x1e9441443558992 0x26c641286db105a) (w 0x2abe0178aaf0825 0x2db2517c92b145d 0x9e427a8a2f160a 0x982517c4f31256))) (q (q (w 0x156c4d2823d135a 0xc3c0084ab3856a 0x37412c82b7099e 0x39458b8b13133a) (w 0x6a402c82b51566 0x1602559c115034a 0xb415985290f02 0x1644d689331592)) (q (w 0xb608a81a50352 0xb41e885c503fd 0x26b615b81151566 0x26b45178c911461) (w 0xd415c89ad822a 0x20da011c2410046 0x57c16d4a2f89ae 0x1d2c26b8b889463))))) (q (q (q (q (w 0x1d7c364869b0a22 0x2ace17c852c8d37 0x1ade26b86b71405 0x231a582cbed11f1) (w 0x21a44318bc1120a 0x291a589c7e310e2 0x17420e4a4781de 0x2ce40ad81d0883b)) (q (w 0xb5a59ec2dd05b2 0x28e45a942818502 0x6cc37242d79152 0x6cc3634b4f8e1a) (w 0x294e52986f096b7 0x2d8e3ac81ad0e69 0x294e52981ad16b5 0x13a40be8b7705b1))) (q (q (w 0x5f6495855b06de 0x7dc1b282f30bd9 0x83c5068bd3098a 0x12a4259854509ae) (w 0x226461d8b53096a 0x225435186831152 0x162c4828a6713d6 0x17b626b8a0283ef)) (q (w 0x227a108c3af0421 0x8d4643489f8276 0x2d62501c2b51702 0x1d3a16bc8a905ae) (w 0x2d661cc86dd18f2 0x2d4216bc2d707c1 0x13cc01c4b5189f2 0x20fc35b88368073)))) (q (q (q (w 0x1ade41c8835107a 0x1ada5adcb630e1d 0x22042b246b78046 0x135c29d85110d0e) (w 0x1ea43d787ab0952 0x1adc3d687b10f66 0x125c013846a8d0f 0x6b60d6872a804f)) (q (w 0x6a4017816914e9 0x4545b289a500ca 0x1d54254869a8d6f 0x1baa34dc7590eba) (w 0x66c16b87130366 0x984580812b0d36 0x16bc44a86830d2e 0xb5c63d469b8d82))) (q (q (w 0x1a1c27e86b70d36 0x9e440242d7809e 0x137c343c2830d42 0x315a16bc2d70506) (w 0x2d844918b9311a2 0xad4120825316ba 0x17b462b44df85ae 0x17b612984891726)) (q (w 0xadc16b84ff09bd 0x315c4fb85ec85af 0x137e12982411246 0x30aa2f6c62d0629) (w 0x7dc42b462d876a 0x137c0278a9f0fba 0x7de15a82d70546 0x1dc041898b0eb1))))))) (q (q (q (q (q (q (w 0x1b9c129804f118e 0x315c2f185fb04b2 0xad40fb88610fc2 0x12445dc41f785ae) (w 0x144402789a117a6 0x278c15a8b5f04a6 0x135c3f28bc10d12 0xa8e439886b10ca)) (q (w 0x1dc041898b0eb9 0x7dc151885c89bf 0x13fc02741f785ae 0xb5e54f88348547) (w 0x2e4234dc2591211 0xb5c41c46b784a6 0x7dc27f804f0046 0x13c011883c83ef))) (q (q (w 0x7dc15a8b5f04a6 0x69454e817683ef 0x1b245ec874a82ef 0x22dc0cd42d78eae) (w 0x178c2fd85dd05ae 0x28e458947a98d2e 0x4c422e47ab8d2e 0x1cec40e875f0dda)) (q (w 0x1eae28087ab0fce 0x140c5cb82791135 0x31d213cc4fb0506 0x1d5c364874b075e) (w 0x10bc2be47ad8d2e 0x2e844b88263104e 0x175447a82e90262 0x135c10e457d973a)))) (q (q (q (w 0x17544f5857d0e66 0x4c4167421d973a 0x10bc44f457d85d2 0x1d143ab87170e9a) (w 0x226e24e83f68f67 0x2d1c65882b10a5a 0x267453a8984913f 0x6940d4891102d2)) (q (w 0x1d7a468c115134a 0x1ea216bc75905ae 0x32923d4c2d714a6 0x1bb4550845d01de) (w 0xf843d48795103a 0xadc15a82d714a6 0x11f428088d1009e 0xad45e781f709f6))) (q (q (w 0x42c06e84a288fb 0x4540d289d71222 0x294c3d544a3962e 0x1aca3d4c50105ae) (w 0x1c5c26b899305d2 0x1d7c3a287570eb6 0x2542e846b38eb2 0x2e6448482e90262)) (q (w 0x174612c88851726 0x1eae280804f056a 0x1eac488c2590f29 0x7dc25187a90d66) (w 0x11f402782b7056a 0x1d6223ec1f709f6 0x261c56446b38f66 0x14ca3d4c059000a))))) (q (q (q (q (w 0xa141fb84a1178e 0x1ea449983d10216 0x4540d281a900b2 0x1f4c5ec86d28217) (w 0x158c10e82858fbe 0x1acc52986b30d2e 0x1bb4099882e843b 0x219c39d875f103a)) (q (w 0x227a099c21d10da 0x1aca10ec4fb079a 0x244402782b50ba2 0x42c280821d0266) (w 0x9e402782b5056e 0x140c0fb847d09f6 0x31c441c410b83ee 0x1172099c837101a))) (q (q (w 0x207438a86ed0366 0xa041f7812b0266 0x98416b823b046a 0x8c46882b5056e) (w 0xad45e784fb009e 0x42c0fb82790a02 0x12d42d18c088267 0x159410682070596)) (q (w 0x3c446382470336 0x1774351899501ea 0x225453389690bf6 0x218c386853b0bc6) (w 0x2eec3c287fd108a 0x3d45dd8b4e81eb 0x3d60278697050a 0x3d44338bbb0fcd)))) (q (q (q (w 0x140434b82d707c2 0x13c0858111091e 0x13ec0fb8133056e 0xaca07acc1b03ee) (w 0x7e4191856d0a56 0x5440d489331592 0x44608a8407034a 0x20da130c7ad0eb1)) (q (w 0x22fa140c7d718de 0x1c54376882f0366 0xa02142c7e71526 0x7dc27d80230a02) (w 0x1a5c15b8285009e 0x4442808261043a 0xa1602781f709f6 0x1b9c41481b3176d))) (q (q (w 0xa143f088610e1e 0xadc280821d04c2 0x7dc08884fb009e 0x2541a185f884c3) (w 0x2e4c5cc8c7d09ae 0x8744848c570f2a 0x9645538501056a 0x3d427d811104c2)) (q (w 0x42c0fb8133009e 0xb7207ac1f70a06 0x177411a8aa30256 0x1c4c5af868f0366) (w 0xebc15a82b7141a 0x21ac27d88650dd6 0x23443ae8c7b1036 0x31ec375410b8a02)))))) (q (q (q (q (q (w 0x206c04a82110223 0x128c43285010eba 0x42c3f287b110d6 0x3d40fb84fb10e6) (w 0x137c1088afa8217 0x9e443287e50222 0x7dc3d8810b09f6 0x140c07a886b10e6)) (q (w 0x42e63b80f583ee 0x4462f181150345 0x16c44bf82631009 0x259436b41338bc6) (w 0x4cc63e83cd0832 0x24245c98111154e 0x1a84027825b056a 0x3d408584f30072))) (q (q (w 0x3d427c80f509ea 0xe415a817c8073 0x42e24f822481eb 0x73416d805f09fa) (w 0xe407a82831702 0x2db415a8c8681eb 0xb6c02f810a8267 0x4cc27982831702)) (q (w 0x25aa07ac03901ea 0x3d427f836f049a 0x85c643410b8072 0xa0c5c086a115e2) (w 0x3d427c810b09fe 0x9644ed40f58072 0x2a3c41b874f118e 0x23243ab410b8fae)))) (q (q (q (w 0x178c2fd810a8267 0x8c15a80e50217 0x2fe2072c0f5009e 0x225425486830d46) (w 0xad462b8bb316be 0x39601c80e5127e 0x207c0bec26312fd 0x159429c887b0a5e)) (q (w 0x178c35e85b11102 0x20f441b874f10fe 0x68e35087d71072 0x67440f80ef0bcd) (w 0x159435585dd142e 0x21fc04a88e30a72 0x20f4406874f151e 0x14ba0d9c7d71072))) (q (q (w 0x16045ba848b0dae 0x7fc01641cd91c6 0x13c01181a3005b 0x68e01c80e501ea) (w 0x6cc38282591759 0xad4011874f151e 0xb415b81a309fa 0xe407a804f01ca)) (q (w 0x2d7c54f8c56805b 0xb415a82531766 0x39609d85ce805b 0x231a0d1c25b151d) (w 0x13dc5cc81b3812a 0x178c08885fb082a 0xad412d8b931212 0xb407a804f09e6))))) (q (q (q (q (w 0xdba016c02d09f2 0x42a07ac2b51406 0x2a3a011c023056a 0x26b4011410b84b2) (w 0xb427d80f5009e 0x13d401685030072 0x6dc2284023805a 0x12a44dc8806805b)) (q (w 0x3d60a980648073 0x4460b081530ca5 0x7de3e98c371015 0x107a0ffc3c90a61) (w 0x2fb432f421d888a 0x9861948498849b 0x9e63ab85cf0e95 0x118452b83650edd))) (q (q (w 0x19544a385470a8a 0x225453388991152 0x1406742858856 0xace0028a22819f) (w 0x7fa16bc16714dd 0xd4c20d41ff8aa6 0xd4e1e789de8653 0x2e2a194c3291485)) (q (w 0x21c108436f81de 0xf260b480648423 0xb7a1f0c113157d 0xf2c521440792ba) (w 0x40c4d743cb8616 0x11f60b38aee88bb 0x1d605d823b00e9 0x1f1c38f89710f69)))) (q (q (q (w 0x5840b286308917 0xbe4009826a893f 0x2ad42cd44a185f6 0x44c05681aa8947) (w 0x14ce08989ae89bf 0x21b22b1c0411129 0x20ba2b6c5930b1a 0x1746433881d0b9e)) (q (w 0x209a2f3c71b0b9d 0x163c43545f98f16 0x21436d46ab8b1a 0x1ace0208c3712d2) (w 0x1d343a5873f0ead 0x10435981f68f17 0x1040a2840c83ef 0x1ea604286ec8d67))) (q (q (w 0x1aca3d5c3bf0e7d 0x3dc55047ad8e36 0x31f410788be8f63 0x1d3a3d9caab1726) (w 0x201e64b8705175a 0x1d7a44fc0950f0d 0x10438d48bf963e 0x184a468c5cf1193)) (q (w 0xd0c020813b05d2 0x173c1648a088c27 0x278c32686b1098a 0x163c5e086c1112a) (w 0x24461a1804109ae 0x248e0208c6b1475 0x24ce4148c110eb1 0x43a45ec8bd0cb5)))))))) (q (q (q (q (q (q (q (w 0x104011495d8226 0x10461c8ad692d7 0x184e1078612930b 0x261e18283070895) (w 0x20745a68c150dd9 0x5144c2498b8082 0x1040f785f6933b 0x1fec1df8a908bef)) (q (w 0x109427a86a10f16 0x20342f388368f17 0x26e612f86d08bcf 0x2d422f3c0410bcd) (w 0xefc3d649d7806a 0x13d435087fb1522 0x275a3d6c041084a 0xaf454749d78082))) (q (q (w 0x4ec4c249db84b6 0x244449949df85d2 0x24ce1e882889223 0x11b42d8817d0a5d) (w 0xd0c2e7867b0c9e 0x3dc560417d828a 0x27e43ac467b836a 0x15b62b6887293ef)) (q (w 0x20e24fcc0411535 0x26743a74a23945e 0x4ac4a385ce933b 0x100c08381a514ce) (w 0x42c1404a2f8082 0xa064ed88390586 0x13c529c253151d 0x203451782bd0502)))) (q (q (q (w 0x1d3a140c041106e 0xf9c2128281163e 0x10440688370686 0x252c4ed88388503) (w 0x261c40f82810b1e 0x299c5708ac88503 0x2b224a5c0410ee6 0x173c2068663077e)) (q (w 0x1044a5871b0082 0x1b6c1d684609297 0x1ddc360809f11d2 0x5440a7894b1016) (w 0x238408381a50256 0x2fbc0a4494b8082 0xefc1d989250a62 0x118429c8545068e))) (q (q (w 0x23a41b08a8b0d66 0x299c3608817128e 0x20543a587bb0f5a 0x203c3f487711036) (w 0x252c011844b06c6 0x16444c383e70806 0x104212844f0502 0x252c3d6878a8293)) (q (w 0x16444c383e70806 0xd86212844f0502 0x2a044a3891110c1 0xd84020859114ce) (w 0xf9c201894b0292 0x113c1408591130e 0x97c36d4149884a 0x2a0451d8829036e))))) (q (q (q (q (w 0x252c0a4880b0e9a 0x261c22784250806 0x104140859107ce 0xaf412d8b988293) (w 0x151612c8b9886c3 0x248c0df878b8db2 0xd8615e870106c2 0x17dc3d6c0870029)) (q (w 0x2e4c003820f1646 0x3402789d71766 0x97c27c825b0022 0x2446020830d09ea) (w 0x23a42308c9312c1 0x248e02086c11502 0x109415e83611222 0xa041f3844b0b22))) (q (q (w 0x6d451d42818802 0x526140814886c3 0x41c0178ae30349 0x702140c04111c2) (w 0x2fbc61b819f010a 0x12c42e085a10bbe 0xd141df8a9108da 0x2a2c35982e305ce)) (q (w 0xa043a7899d028a 0x1af44a385af0cda 0x20f43df8a670d82 0x1fbc3bc880d106a) (w 0x8c08d881f1062 0x20a20e0c041144a 0x1184258c80b0756 0x1b044a388e90502)))) (q (q (q (w 0x170602084f314ce 0x2614142c2e70509 0x1040a287710fd2 0xb9e40d874b1026) (w 0x21640a2828508a5 0x1d6443587891002 0x299c47a82e71502 0x2a0441442858082)) (q (w 0x170427982851016 0x5ec2018a250382 0x43446a85308383 0x14e409581a507e6) (w 0x2474161857b130a 0x1e7a142c04114ce 0x182c1428245058a 0x1efc0f785e30bf6))) (q (q (w 0xae4020804f103e 0x276c27f88390b1e 0x25412a804e850b 0x30dc2d78bad033e) (w 0x5143df80f70d82 0x1d3c38282b90082 0x163c2798838858b 0x203441a8285058a)) (q (w 0x13ec0e08401103e 0xf9c22789870292 0x329c5cc4285884a 0x164436088e908c2) (w 0x164415e89230082 0xd843a542c589e6 0x1d62173c0410e02 0x28ec540870f036a)))))) (q (q (q (q (q (w 0xb1414243618082 0x113c4c384fb0382 0x5260a4842507ce 0x70640f8a170e9d) (w 0x21b2142c7ab1521 0x22fa162ca8109e6 0x20bc43383431296 0x28941628041103a)) (q (w 0x113c40e84250806 0xf9c0a4883f130e 0x191c09585d0858b 0x118403b8655034e) (w 0x244443683ab0d5e 0x219c1a18425057a 0x114e020881d105e 0x1d7c54581b511e5))) (q (q (w 0x219c1a1842508a6 0x114e020881d105e 0x13c0df84631315 0x97c27c8b4d0dda) (w 0xd0c212845318d6 0x10440e882f10ce 0x248a229c4010e2a 0x207441f82bd09e6)) (q (w 0x13cc6354463884a 0xb14229883f08c6 0xf9c0a4883f0896 0x10451d881e8293) (w 0x396072872a858b 0x20dc5d18a8b0e9d 0x2c3a229c0410e36 0xeac3ac4463860a)))) (q (q (q (w 0x5f43a7457b8e96 0x177e41b881f101a 0x253440d817d18b5 0x177c2ca882d0b2a) (w 0x2644499852c82fb 0x206a2efc5030d42 0x2d7a357c80d0b2a 0x20da359ca8f0b2a)) (q (w 0x13c10789a10b2a 0x207a38dc0410586 0x326a45fc82d0b2a 0x147a45cc9b11172) (w 0x147e0bb81071432 0x23ce0f0848d0399 0x1d341d581b10c05 0x20b440f87291052))) (q (q (w 0x2212301c0411016 0x201a488c2bb04a6 0x1eac423492384aa 0x2032499c81112ca) (w 0x299c4a3883701ca 0x1efa072c041084a 0x3bc08a82630c0a 0xefc29c8a0f0a62)) (q (w 0x1094229873f1132 0x10441b880d1066 0xf1c2aa81a2822b 0x20f20d1c14907ce) (w 0x26f41604115822a 0x9ec54744538a2e 0x96c27a84530d42 0x68c2248833110e))))) (q (q (q (q (w 0x253c07241a38292 0x112408a40e58346 0x5240d1894f01ca 0x13ec43f88a881cb) (w 0x13cc41c894f107a 0xe62072c04101ca 0x28ec4a3828104be 0x13d4201842514ce)) (q (w 0x10407283e708c6 0xf1c2aa8c62822b 0xf9c0a481150b2a 0x226c19d411581ca) (w 0x41c0bb81a507a2 0x1c9c540873482ef 0x2ea413c81a38362 0x28ec4a3817704f7))) (q (q (w 0x253c02082c314ce 0x251c140827a8a2f 0x253c28b8a671476 0x118c20181150082) (w 0x45607283e7084a 0x114a13dc25f100d 0x114a140c0410046 0x1eca28bc4f9135a)) (q (w 0x5f40da80950aaa 0x1abc3898517129a 0x109412d82810b2a 0x13c28480e50ade) (w 0x221c020814909f2 0x4540a4892b0892 0xa062aa82ae82fb 0x253c01187b38582)))) (q (q (q (w 0x1124495888702fa 0x4560208149022a 0x11842e081a30af5 0x253c3608a3b11d2) (w 0x118c20184f30082 0x3941f3842509f6 0x132429740e5822a 0xb042aa89bd0532)) (q (w 0x1044a7802302fb 0x112427988f3110e 0x3960a4811501ca 0x147c08383d1155d) (w 0x20a43a686db09ea 0x28ec54081b1037a 0x207c2ca8a11084a 0x1ca440582c3105a))) (q (q (w 0x11341bf84630806 0x104072882307ce 0x20a428b874c822b 0x16541628a81036a) (w 0x221c381882d103e 0x202c21281150892 0x39607281491046 0x138c63382b90bbd)) (q (w 0xf9c1e341158a9a 0x68e07281490a9a 0x68c28bc92b15b1 0x39607283fd0292) (w 0x112a0a4c2b1126d 0x14da0d1c3010606 0xbec17c84a10292 0x299a072c2c301ca))))))) (q (q (q (q (q (q (w 0x14e451f41499756 0x299c426873f13d6 0x4ac51e42b18686 0xac602082b08a3f) (w 0x1aac2b645c18fc2 0x177e0208a9e8adb 0x1aae37181ef0da1 0x32a394cc190781)) (q (w 0x102c2e780470102 0x19544a08647071e 0x1041a183ad08ce 0x1d5c3a3873d0d92) (w 0x32e02086488103 0x1be034806f0449 0x45e0fc8117143d 0x289c02f8157039d))) (q (q (w 0x227c3a741f99702 0x192602088350f7e 0xa123a3c15311bd 0x163427a86a10ff6) (w 0x1f4c3ef87e70fca 0x1032142c0e5084a 0x162c4a38905116e 0x3d4027869714ce)) (q (w 0x2a441df8a2504be 0xa1427a86a10ff6 0x10422784f9084a 0x97c4758236850b) (w 0x13c1a187d70b22 0x1043e987df0fce 0x1eec34c87009137 0x1d3a34cc0410e96)))) (q (q (q (w 0x1efc38286dd0f62 0x201c51d8041100e 0x201c34b86990082 0x20342c8881c8d33) (w 0xe3c4a484748f63 0x1f3c5a687150686 0x276c2c888670ebe 0x13c34b86990f62)) (q (w 0x97c15f842501ea 0xa1407284f91136 0xa1415c8041089e 0x97c64c8786850b) (w 0x13e43d086870f7a 0x20b42c684f5104a 0x39414287d5105e 0x32545f946878082))) (q (q (w 0x164412f86db01ea 0x1f5434382bf103e 0x1094142880b105e 0xa16020844f01ca) (w 0x130a343c3ab10c1 0x1a6640e881518a6 0x226e466815716e1 0x2332394cc190e52)) (q (w 0x227e16c82dd02b6 0xe4c1c883430d0d 0x19ec38646878082 0x20fa45bc7c710c2) (w 0x22dc13c48eb9446 0x45c0fc42798b9e 0x226e0ad889a83f3 0x3dc61048b78782))))) (q (q (q (q (w 0x1043e487590e1e 0xa0e1418ad091e7 0x1f4c3ef85c10fcd 0x24cc00645c18ada) (w 0xf0416e89810432 0x17042b684251136 0x113c21280e5050a 0xf9c08484028783)) (q (w 0x15b428f494b87ee 0xc8c4a583bf084a 0xb7228fc041130e 0xc28f894b9706) (w 0x140c21280e50b82 0x207a1e0c3c1050a 0xf0440588291502 0x8da1e0c285084a))) (q (q (w 0x242434182591282 0x1f4c1d582bd141a 0xd0c28188c30082 0x1f7c3f387e10fae) (w 0x280436c42378fa6 0x203440e8c53102e 0x9fc1f7451f8082 0xb7459982db00ae)) (q (w 0x15e15f889b116e 0x6d428f82591355 0x2034408874b0e02 0x4ac065451f857e) (w 0x8d412c82dd100e 0x20dc3a780951356 0x32e15f84251066 0x1a5c403819b0101)))) (q (q (q (w 0x28343ca40818082 0x324c12c83ab15ca 0x192c2ee86890102 0xaf463582790c9e) (w 0x204095894a8103 0x15c001851f0196 0x230c15f817b084a 0x140c0fc805781ea)) (q (w 0x3d43a64081846e 0x1c0c3d087bd0cf6 0x207c15f850303f2 0x20440587d51052) (w 0x113c07284250782 0x22943eb4081850a 0x12a4205864b0d12 0x1f843f287dd0686))) (q (q (w 0x10943e987df0fce 0x27c448340cb8082 0x109428389531266 0xefc06583d10ada) (w 0x20435087fb1522 0x207a065c0e5050a 0x20b441284a914f2 0x202c41788271052)) (q (w 0x20414284250196 0x1f842c782b08197 0x10943e987df0fce 0x8de10f81ce83f3) (w 0x15a13cc9030e51 0x112c18682790572 0x113c07281f9166e 0x20435087fb050a)))))) (q (q (q (q (q (w 0x9e422740578196 0x15c3ea8b371046 0x20435080cb01ca 0x15e14280810a0e) (w 0xeac563408189fe 0x1f5c3ee84f30fc2 0x1f9c3f2858d09f6 0x10402b80e50fa6)) (q (w 0x7e627980568197 0x10341df88cf0a61 0xf9c21282db0256 0x6dc53542798082) (w 0x192442f87550dc6 0x23b41538b9b03de 0x1f12142c0410d7a 0x1f343e487bf0f4a))) (q (q (w 0x1c12c82850da2 0x9e4131827f119a 0x299c44a89470d06 0x3d40278223144a) (w 0x15c27d81f90082 0x206040844f0196 0x32e186830f0895 0x289406580230101)) (q (w 0x7bc3e440818082 0x2a043f040cb90b2 0x10943e987d709e6 0x20320fcc05701ca) (w 0xd84324427985ce 0x307441f427984f2 0x13c13c828598d6 0x7e407a82bf09e6)))) (q (q (q (w 0x204227842509fe 0x7e6020805709f6 0x7e414184d11701 0xa8a040c0570102) (w 0x1f9c3eb8591006a 0x3940fc80810082 0xaec63e408180ae 0x19ec45c870304b2)) (q (w 0x13cc3d0882903de 0x207c412880b09fe 0x109407a874d09f6 0x3943ea8057089e) (w 0x20a20fcc0810f7a 0x13fc3d0867b09e6 0xafc3a68703103e 0x10943de81f901ea))) (q (q (w 0x1f544058057089e 0xd20fcc0e50102 0x207c27f87a10b22 0x15c040882f03f2) (w 0x238c5c640358082 0x30d202bc54d09ce 0x2063e9874518ca 0x181c0dd81770df5)) (q (w 0x1f54281804f0102 0x10439087d70fbe 0x1408084128103 0xf9c3d5826b0806) (w 0x1f7c21280810d42 0x1f942ca87d30faa 0x20623180e50fae 0x221c54084530fc1))))) (q (q (q (q (w 0x109404084490fb6 0xd407287d30fae 0x13c34d8b308103 0x138c2a68c67022a) (w 0x45602080e5006a 0x20408a844911f5 0x3943eb87db006a 0x17ec60388e08103)) (q (w 0x14540dd868f0df6 0x4563f083ab07ae 0x4543a28c6511e1 0x7bc3f083ab0952) (w 0x109427f804f09e6 0x1f942ca87d30faa 0x13ec3ee87210fae 0x1ed4040804101ca))) (q (q (w 0xffc0be411581ca 0x3943ed808115b2 0x20402b8035022a 0x10435e4057806a) (w 0x4560208a3a8103 0x5243a74177901a 0x526020872b106e 0xeac2bd8a370e69)) (q (w 0x1045338a9b128e 0x7e62ee867c82fb 0x2f0c160825111c1 0x310c0e742798d5a) (w 0x14a416c82db043e 0xa1c483428387a2 0xf1c13c82830a6e 0x24ac35683e71786)))) (q (q (q (w 0x1eca13cc03500ae 0x14ac16c428389ea 0x8d425d83231592 0x270412788db03b2) (w 0x13d414188e1125e 0x2dca127c03500ae 0x1a842838bc304b6 0x2032151c0351256)) (q (w 0x23c20a4c81f0292 0x1d5c43080950756 0x5dc301817d0e66 0x236a0a4c94f0292) (w 0x5245ac817784b2 0xa8c27a824f0f66 0x15c2128279009e 0x13e2318041006a))) (q (q (w 0x132416c85270b01 0x10451e414989a2 0x93e5e182c082fb 0x249c16042798292) (w 0xdcc269821b0ade 0x2f0c575844d06fa 0xd402b804f0292 0x236c11a889e809f)) (q (w 0x24ac22482831686 0x524350824e8293 0x52602b8035009e 0x2d0c46d82351679) (w 0x93c13c8148849f 0x15c495804f0892 0x2dd462c404f806a 0xaf40e682ae80af))))))))) (q (q (q (q (q (q (q (q (w 0xd4027854d09c6 0x5262ca87d6809f 0x39402087e50046 0x280c0274023809e) (w 0x13c15c80350046 0x24dc09284028047 0x14b42a6830305fe 0x8c17d82f90346)) (q (w 0xd64dd881a8047 0x662027c0410d49 0x1040ce40e58082 0x6660208468824b) (w 0x66a0cec04108c9 0x1040cf419b8082 0x68e020840e833f 0x11820e6c04108cd))) (q (q (w 0x104208424f8082 0xa0e020838e84f3 0xe32151c0410721 0x1041c942b18082) (w 0xc0e020896885cf 0x28e21b0c04108a1 0x104445438d8082 0xe460208604871f)) (q (w 0x178a1c9c0411131 0x10453343c18082 0x102e02086c087af 0x29ca206c0410b15) (w 0x10452e440f8082 0x112e02088dc8823 0x1e7a228c0411139 0x10451544538082)))) (q (q (q (w 0x119602088a688c3 0x2af2233c04114f9 0x10453644698082 0x134602086ba8977) (w 0x2b5a269c04114e1 0x1045d844e78082 0x149e0208bd88a3f 0x2f02295c041174d)) (q (w 0x1045f8458b8082 0x12fe02084be8b83 0x28122f1c0411189 0x10433546038082) (w 0x181e0208afc8c0b 0x1e1a324c0411771 0x1041e1466b8082 0x190602086408787))) (q (q (w 0x213233dc041189d 0x10433a467d8082 0x116602084588ceb 0x22ca18ec0410639) (w 0x10411f468f8082 0x1a9602088a8847f 0x29a2276c04109d9 0x1044b746bb8082)) (q (w 0x1b060208b088d7b 0x30da394c041158d 0x10461047878082 0xb6020802c8f3f) (w 0x164443484e310e1 0xbec55940418b2e 0x5d60ba89fc8f43 0x1e523d5cc231861))))) (q (q (q (q (w 0x1ece15e8c570b1e 0x189a426c0850249 0xe6c0d48113021a 0x225628188c29117) (w 0x19543418ab70399 0x10a40e648998762 0x4c40cd489b874e 0x2f7402685a4913b)) (q (w 0x66244fc1cd0506 0xeac452c5d30caa 0x2fc30f48a78f3e 0x250c0e643dd87ba) (w 0x47405f80e48c3f 0x26c31340bf81e2 0x41c38848a9813e 0x2fb437481bf1167))) (q (q (w 0x40c07f8626916f 0x1ba4454888a8207 0x22dc0818711037e 0x6ec4594103821a) (w 0x17ba081c1030e6e 0x22ce12c888b8576 0x6d40db86e90e22 0x1ba2081c1030eb6)) (q (w 0x22e60db88b79166 0x231608181a50eb6 0x231c42d84fb10c5 0x16541e085fb0cd6) (w 0xadc15f87cb10de 0x189c3f180ab0f5e 0x16403b814f02a6 0x6f445b42b78352)))) (q (q (q (w 0x22e43ad82b70e6e 0x6a215bc103118a 0x1cdc0d2814f1152 0x6fc0dd875b0dd2) (w 0x40c15b8711036a 0xade2ee83c08207 0xacc313419f833e 0x22a6280885a8e6f)) (q (w 0x20ea45bc25f10d1 0xdec54441038206 0x22e61d5881886f7 0xa8a462c20f081d) (w 0x23761d581991286 0x1062ca804110dd 0x3660b580d906bd 0xcf231bc6370505))) (q (q (w 0xd7219ec3a309fa 0x17740cd435d86e6 0x25d4531463d8c7a 0x241e27e86a091e3) (w 0x1a4a499c64d0b9d 0xb42349c1ef04de 0xab2119c233045e 0x2524551494184de)) (q (w 0x18f414149438506 0x3c00980148c7b 0x252e041819a9293 0x2f443ee866b0f69) (w 0x259621281cc929b 0x277a4b4c6890819 0x13641eb496f885e 0xd5e1ab842289b3)))))) (q (q (q (q (q (w 0x672307c60f0819 0x1dc61f49858856 0x262e4f1840c930f 0x7324cec42b13fd) (w 0x8e42ad49ad876a 0x2a0c478423991e2 0x6622adc235047a 0x10b40d149bb8756)) (q (w 0x7742ac89f293af 0x276e31d840a8ab3 0x4b2307c3430c1d 0x4b60cd812501fa) (w 0x1dfe16d877f05b1 0x9fc0ee89df89e6 0x28061a1827893e3 0x250a1b2c3650691))) (q (q (w 0x10e44fc4943810a 0x4ec4eb4a038b22 0x281653b81a493af 0x250a25dc53b0975) (w 0x218440b89610686 0x56c31849438dce 0x262c2634a1982ae 0x20a40a287e09317)) (q (w 0x288e53d83c0943f 0x9bc2074a2783de 0xbcc26087fc881f 0x83c32447fd85de) (w 0x144a3f1c7e310c6 0xdc41bb46378c6e 0x5ac3c1835e86ef 0x96c2f747838016)))) (q (q (q (w 0xb744c08c5c9457 0x54c16e4a2f82a6 0x28e606d8c2c946f 0xe3a51dc29918b9) (w 0x2244072438f8756 0x28f61d586029123 0x28fe3ac85970e9d 0x1d5441a81b50e15)) (q (w 0x257e4af883494af 0xdc61de837106f5 0x20e21bdca210e9d 0x1e8a1dec96116aa) (w 0xadc22d471d8e3a 0x2034309872a88b7 0x1f5c40f8837107e 0x1c6c0a4461392da))) (q (q (w 0x138c3d841499342 0x153415746af8d5e 0x315c2c98b5e8e37 0x2686512896a8f63) (w 0x288636e85950dd5 0x138c12d82b50d65 0x74c17c8a34856b 0x5a42034a35839e)) (q (w 0x29760ee8a62880f 0x14b2088c1650221 0x13e44f8452d8a9a 0x1a3e2c8868e93e3) (w 0x26124d6c5971359 0x165c4dd49858b22 0xca64aa83289377 0x36244cc5971131))))) (q (q (q (q (w 0xc3c1f240d98016 0x13b60c784ec87cb 0x19f2027c595009d 0x164435d458f8b1e) (w 0x1ca62c987288cfb 0xe2453c597114d 0x164444f40398b2a 0x15b63d9856c913f)) (q (w 0x23722efc5930bbd 0x163425d47b38b2e 0x1b062cb86c08977 0x1a11cc1dd0471) (w 0xc8c0e948dd8576 0x265c5de83f702c6 0xaec62e4955879a 0x131433b824a932f))) (q (q (w 0x29a609d872a94cf 0x26844b582b5129d 0x25ae27c88c2856b 0xfba4d0c92b16e5) (w 0xae415a4a6b80a6 0xae63d4875e856b 0x78a3d4c6330db9 0x135c22541e384a6)) (q (w 0x25bc395444b8756 0x29b641f87d7103e 0x1b0e22886c30229 0x6b664281ad0e09) (w 0x29be38180f70f79 0x1d3c38280f70721 0x1540c64a718f7e 0x1f4a0b9c17902e6)))) (q (q (q (w 0x5e63a5880b028a 0x14da500c1451401 0x66a539c3d1050e 0xdec4fc42b7856e) (w 0x25664ac882e94f3 0x203441b88eb0c1d 0x1d7253dc285103e 0x452446c755111a)) (q (w 0x1b044354a7d885a 0x2a6e40d883d1517 0x2a7e14188c116a9 0x1d3a452c8a50335) (w 0x2f343a74a7994f2 0x1d6404a88169543 0x38608080e0954f 0x32720b9c1730311))) (q (q (w 0x2abe28a85110756 0x283a559c2bb100d 0xeac3f04ab5877e 0x37406d88d8956f) (w 0x6641d48bdc957b 0x11244434abf833a 0x2b1e15d8aaa9583 0xf0a568c3430505)) (q (w 0xad41604ad7841e 0x2b8e62487bc95c3 0x160a013c0270929 0x144cf4aef8542) (w 0xb7413f8c5c933f 0x11dc19d4afb85b6 0x2b562238ad495fb 0x2c263ef846f0fb9))))))) (q (q (q (q (q (q (w 0x22d24f0c9e10f8d 0xcbc1ee4b0f841e 0x2c5e15f86f89627 0x27e258fc63b15a1) (w 0x6fc2284b319142 0x2f2452d4b3d875a 0x25a428a4b4782aa 0x25a64c9888c8a2b)) (q (w 0x264e37380830eb1 0x2d362ca859118b5 0xe4a5a7c2090ca5 0xe3439c44dd89ba) (w 0x22d4605862096a3 0x2d565e9820f118e 0x25540b1816908f1 0xb741354955977a))) (q (q (w 0x21c5684b5d879a 0x6fc00a4b61875e 0x105e0868113082e 0x74a5b1c0730319) (w 0x28cc089810d02ce 0x255624383cd12aa 0x1e125b2c0dd0825 0x2da60e381cb16ce)) (q (w 0x2db62c8842b13f1 0xad444582bb1879 0x44c0b2862696e3 0x1cda5b9c1a9034e) (w 0x2dcc0d2816902ca 0x2b143134737934a 0x2dcc39b81a10056 0x2694146402b934a)))) (q (q (q (w 0xa32313c299056a 0x19ac45447378532 0x22a42cb883a9153 0x22a604182b50f96) (w 0x22a64548a2b10d1 0x28ae15a86410f95 0x2de42058b1f1055 0x21a443187830b26)) (q (w 0xafc12d8b0110de 0x40c51587111116 0x1ba404188a91032 0x189c3ad82630f5e) (w 0x17ba313c27d01b6 0x182c1e045ef84b2 0x9f42f786269057 0xf0213ec2b50e6e))) (q (q (w 0x164e2ee886f0b26 0x17be13e899b13bd 0x17bc438858d0781 0x1774437859310d2) (w 0x16362c686ba8b27 0x22cc37481031295 0xb6a2c9c7af0b26 0x9f42c985ef8256)) (q (w 0x9f45c182d88b27 0x1d6c46f816516e2 0x31722c9c2bf0b26 0xa7c0c24627857a) (w 0x9f42f784108d77 0x40c15a87cb01ee 0x164c388802b0eb6 0x9f6020883a8057))))) (q (q (q (q (w 0x29941c8402b8056 0xf042fd82470492 0x10408184508b27 0xeac45b8c608083) (w 0x40e41d83830082 0x216c0f784fd0fc5 0xac15a87cb0f5e 0x206428081031032)) (q (w 0x192015c27d0206 0x11145bf410382be 0x109c1d4862884fb 0x23a444d811508a2) (w 0x2c0c46046e98816 0x31c13c4711884a 0x102c326813f0822 0x109430f82828e6f))) (q (q (w 0x187e211841f067e 0xcfc32a89650835 0x4ac0cd863d0ba6 0xeac501461f8c3e) (w 0x1d6e110868a8c7b 0x13e428288b910d1 0xae41d80410056 0x69a020c5730a41)) (q (w 0xba4268457394d6 0x1f2e1c687148f5f 0x1c323f1c9db1289 0x19ac385481989e6) (w 0x216e4ba89a09077 0x2492431c2bd18fd 0x1bd2434c4270852 0x21be5f683e10ec6)))) (q (q (q (w 0x1812438c4450315 0x9b45aa488b841e 0x222c2fd89e304de 0xaa454c3c1081a) (w 0x138c38748b38832 0x22de2ca85970e26 0x160c45cc2a11901 0x22e43784945888a)) (q (w 0x23524b2c70510de 0x283c29880d704fe 0x276e15a8709079a 0x1c3427e8a810e01) (w 0x276c015853b0b1e 0x97c38787050e2a 0x276e22184250e26 0x1c144a287cb0055))) (q (q (w 0x14c450388d493bf 0x276c4ef83cd1452 0x1bc44a282b50e26 0xaf44b2870510de) (w 0x1c1443786f11902 0x12e42cd8712928b 0x303c2118a87077e 0x7940f783130e16)) (q (w 0x18ec34a82ad0546 0x102c040826f0c16 0xb742c886fb0782 0x282c1d687150056) (w 0x1c0407786f710e2 0x6942f4805300ba 0x1bd403b80a900b6 0x2d1c0588a5b02aa)))))) (q (q (q (q (q (w 0x1c244a288070d8a 0xa8e15a86f90e0a 0x8241f080b10de9 0x1c141518c85174a) (w 0x1c3c2cb85148547 0xfc05d83a504be 0x13cc1b8403f894e 0x13d445b8c6a8177)) (q (w 0xe9405d870d0fc6 0x303c189831b1496 0x1c3205dc7010e0a 0x182432685cf09f6) (w 0x1c0405d81e5055a 0x9bc382842d0a02 0x2ee15a86f90056 0x1c3c37b8597144d))) (q (q (w 0xad437c84f309fe 0xdc645b87148637 0x251c2d883d70d9a 0xc6c38685cf0c9e) (w 0xad437c826f085a 0xc6c462870c894f 0x141438786f70b2e 0x1c2c253870109ee)) (q (w 0x3bc02f812b0176 0x59437d826f0352 0xad437c802b007e 0xf8404d81a700aa) (w 0x16441b8403f8e0a 0x1bdc5f2871280bf 0x271c35688d90e1e 0xefc13588d508da)))) (q (q (q (w 0x25bc0be866d0e2a 0x1c2c37d86f90102 0x69c0b2812b056a 0x234438640bb8dea) (w 0x2ec28084fb0e02 0x1c0c216805f007e 0x26c0d3812b0e0a 0x206201fc3e10dea)) (q (w 0x1c0435e84610686 0x43437d81a9014a 0x3214216803f134a 0x1c0c382805f0dde) (w 0x295441d403f8546 0x2aa205dc19f01de 0x98c137802b09fa 0x140438581ef055a))) (q (q (w 0x182c1df80bb032a 0xad437c83c102fa 0x1c0c0a2870500be 0xaf45c840bb8546) (w 0x2a0405d87008637 0x1c3a05dc6f10e0a 0xfc43780bb04be 0xfc437892286e3)) (q (w 0x2ae42c344618dee 0x1c5412f88b90e1e 0xdc4212842b08be 0x17c2b1868308c2) (w 0x1bc415187030e0a 0x261a1b8c03f10de 0x91c37a8513007a 0x55c26a8ad90306))))) (q (q (q (q (w 0x26f42c18223040a 0x27cc38789751302 0x218c57088b90dee 0x201c491825904be) (w 0x17c37f87091906 0x27ca01ec18f0e0a 0x2143dd405f970e 0x165c3df40858da2)) (q (w 0x156c16041578f92 0x20f20c1c1dd056a 0x11863ae86eb036e 0x129e4148597103d) (w 0x169a25cc5950331 0x5242718c6d0b2e 0x165c5a641499186 0x164454945a7906e))) (q (q (w 0x83c12081490fae 0x16443ca41498b4e 0x138c15e8591951e 0x216c51245e984b6) (w 0x298a2f4c25b0bd2 0xa144a785590e36 0x81415a81490bd2 0x17a615f87048293)) (q (w 0x317a017c02f0355 0x22d20d5c8b510fa 0x2c6427a8bb31306 0x98c0a482b50532) (w 0x1b36142864f84b6 0x2e0a377c2bd0515 0x1564531850f0016 0x1bbc38d82b5055e)))) (q (q (q (w 0x90415a894f0e36 0x1aba327c6cd0c9e 0x16543f246af89ee 0xaf451245958fae) (w 0x1b3412d85908d9b 0x1b364a9802a8b23 0xaa377c4f70f75 0x266c3bf45378a6e)) (q (w 0xd0c20c88be8def 0x92c33b84c28833 0xaa33bc1ef08de 0x7bc33b8a670832) (w 0x193c0a486a112c6 0xad44a885a70d5e 0x106627a859109c6 0x19de043825f1441))) (q (q (w 0x14e43bf86930b29 0x13d44b1846f0b02 0x25442d3864f0482 0x1b3c0158149056a) (w 0x106426a825b0d66 0x164427186af0cee 0x164643c86e48833 0x1f5a2cacaff05b1)) (q (w 0x1caa33bc7e10b2e 0x55a357c7350b2e 0x91c15a84190b12 0x87435745898292) (w 0x28fc4bf8131094e 0x4ac1df8589148e 0x19dc13782d30a46 0x253c0ab871b0056)))))))) (q (q (q (q (q (q (q (w 0xabc29c82b50b4e 0x17cc4ca88f50832 0x193c2ca8149048e 0x1c6c01544a78482) (w 0x129c20c82848a47 0x315c2cb8a8e894f 0x19de20c894e8b13 0x130a357c2590b11)) (q (w 0x257c0d589eb0a16 0x24f445a802b0be6 0x203428086a1106a 0x5242cb86dd010e) (w 0x55c2d384a70c9e 0xa142ac86af056a 0x1f820d5c4190cee 0x15fc29c86930b2a))) (q (q (w 0xcfc26a83130746 0x19b426384c30936 0x9142f985f513d6 0x216449e802b08de) (w 0x205c28086a10196 0x212c40186e7010e 0xa142ac86af0356 0x1dc33b85a702ae)) (q (w 0x52412082b5094e 0x1fc20a4c4190c9e 0x5220abc8030b2e 0xaf42c441ab89e6) (w 0x129e46c802a8833 0x1062261c0231509 0x6ac142814909d2 0x15660d584188a17)))) (q (q (q (w 0x113415f80ed17ed 0xd741b9800b00c2 0x8d42c285571512 0x130c2ac81dd11c6) (w 0x52414284fd0a16 0xff448d42358356 0x8d4495850b0b0a 0x55e0d5828502ae)) (q (w 0x55c0a484f3129d 0x13fc15082ae8293 0x230c12b82530f62 0x141446141578292) (w 0x52412988c28357 0x55e0ab84e30832 0xaa11ac14912d5 0x14bc0154285900a))) (q (q (w 0x55c129856c86bb 0x5260a488c3046a 0xad43dd8b2113c9 0x8d64cf802a82af) (w 0xade0a48095056d 0x10521b9c1bf0de9 0x52428a44198b6a 0x34611d80d0889b)) (q (w 0x130e1ac843f183d 0x3262285c9c9034d 0xb0228acc7d04b2 0x14be03b82b511c2) (w 0x1f4c043869b0da5 0x156c29786968aaf 0xad42ab89a104b2 0x155e3d687728a5f))))) (q (q (q (q (w 0x2bec0b08165159a 0x156615a8a6300ee 0x4ac21788c90345 0x2e4c1a182dd0222) (w 0x9645cc80070f2a 0x31744d985150ab2 0xeac41945598292 0x68c3258689141a)) (q (w 0x4ac0a98885085e 0x69c1a1885503be 0x21c28a8c891926 0x1fdc40888470792) (w 0x156603b855903be 0x1564484820f0c1d 0x2e4c26b8b990a2a 0x52412c87951926))) (q (q (w 0x1a241c38a0c8a2b 0x25c4174861113d2 0x69c09581691212 0x135c28a8a5b110a) (w 0x2e6464980771726 0x23ba28ac2590f2a 0x13ec5d9808103de 0x55c03b81a901de)) (q (w 0x14560a4851504b2 0x103c13782431445 0x145420a455b8292 0x2e6404380951912) (w 0x156228ac2c30a5e 0x96434b82c30a5e 0x21c5cd45158a2a 0x77428a452f8d56)))) (q (q (q (w 0x28744c488c48ab3 0x15b6107864903ce 0x1b5437285590da6 0x21c04680930dbe) (w 0x96434b822b00ee 0x15660a481dd02ae 0x1a5c03b856d0fa5 0x1fc40a880f0fd2)) (q (w 0x14540a486d900f6 0x55c12c822b0ab2 0x20ac155407b83ba 0x13ec29781a901de) (w 0x55c03d869700ee 0x52415a825903ba 0xe4c4ee811480f7 0xf3401541578292))) (q (q (w 0x9fe13f802a8457 0xaa1e6c5510055 0x14c401545158aaa 0x14d629a802a8a63) (w 0x157223bc4770055 0x233401545518a32 0xa3628c828c8aab 0x6621eac51907a9)) (q (w 0x5240ce41998292 0x15362a6802a833b 0x159a2a9c5530055 0x5242b445598292) (w 0x15960a485648abb 0xaa1e9c3d30055 0x14a401543d187a2 0x144e0a485128a53)))))) (q (q (q (q (q (w 0x15e2288c1490a21 0x5240e645678292 0x93e0a4824e839b 0xaa145c5190515) (w 0x5241814287850e 0x15a6505802a8607 0x14f22b6c51913a5 0x52408a453d8292)) (q (w 0x15e6548802a822b 0x1ad22bfc14911f9 0x5241c845898292 0x16560a48a4e8723) (w 0xaa2cbc14914b1 0x5242b145a795d6 0xe4e0a483928ac7 0x2021e0c1490781))) (q (q (w 0x5241eb40818292 0x102e0a4840a87af 0x1cfa206c1490819 0x1fec01545b58292) (w 0x10460a484108be7 0xaa2a7c54f0055 0x2bcc01545f59532 0x192e576802a8c23)) (q (w 0xaa327cb290055 0x115c015447988f2 0x19de441802a88af 0xaa228c14908a1) (w 0x2b7c0154693966e 0xf8e28c83e28d5f 0xaa232c14908c9 0x24f401546b39666)))) (q (q (q (w 0x1b3e4c8802a8d6b 0xaa37ac519137d 0x5244fc471b90f6 0x1eb628c8b6e8e7f) (w 0xaa3d8ca830055 0x2f5401547e395e2 0x9ae135802a8ff7 0x134a031c0630055)) (q (w 0x139c01544d38292 0x11ec01544e78292 0x20165de802a88f7 0x12fa40cc5191511) (w 0x5242f144bf8292 0x20ae5fd802a8bc7 0x1922302c1490c09 0x52433546498292))) (q (q (w 0x1dee0a4877a8cd7 0x19ea1e1c1490785 0x52433a467b8292 0x20ee28c893e8ceb) (w 0x19e211fc149047d 0x52435246798a32 0x17162e2802a8d4b 0xaa35ec1490d79)) (q (w 0x5243c341ff83fe 0xace28c82b28f0f 0xaa067c519019d 0x8c015433b8676) (w 0x45e08b802a8047 0xb122fbc1490bed 0xf2c01542c58292 0x2156456802a8797))))) (q (q (q (q (w 0xaa0bec14902f9 0x5244b744a18942 0x5240fb485b8056 0xd628c803483ef) (w 0x303a431c1491135 0x1464478487b8a32 0x220e28c8a6290fb 0xaa44dc1491299)) (q (w 0x1e84015452d8a5a 0x143e28c850e8f43 0x8e2207c149081d 0x52431b42398a32) (w 0x22b60a4898a8c6f 0xaa307c1490c1d 0x52453e48b793e2 0x67e0a4819e9173))) (q (q (w 0x29d245fca350055 0x29b401548c98a32 0x52436148cd8292 0x13660a484d88d87) (w 0x2972468c9310055 0x52445248d98a32 0x238e55e802a914b 0xaa02bc0570055)) (q (w 0x2bec015469f8d3e 0x23160a488c491df 0x22322bbc1490aed 0x524538488d8292) (w 0x116e0a4845a91e3 0x29e247ec149157d 0x29cc01549318292 0x24fe0a48aae927b)))) (q (q (q (w 0xaa4a2cad50055 0x2cb4015494d98a2 0x25460a48ad6929f 0x179a4a9cafd0055) (w 0x52459845e78292 0x1ba60a486e892c7 0x13724b2c14912d1 0x5242c944dd8292)) (q (w 0x25a6656802a8b27 0xaa4b7c1491679 0x2d74015495592aa 0x25d64f3802a92e3) (w 0x1cda30fc1490c3d 0x52444547378292 0x5260a488a89117 0x1bda02fc51900bd))) (q (q (w 0xa0401545198a32 0xab447680808057 0x1acc11b82dc8503 0x2b4420387768d67) (w 0xe441d7863b04c6 0x198c3b986310816 0x26940778915002a 0x69403b80a7015e)) (q (w 0xad44f681a717ce 0x1ac21d7c4f909fe 0x24cc20544078ac6 0x317444146f7885e) (w 0x27d2454c681056a 0x23dc454893384ae 0x24d4088812b0dee 0x14143b984ff0cc6))))))) (q (q (q (q (q (w 0xebc0b089ed02ca 0x1a4c3fd81da8def 0x13e40f181d30056 0xebc0b081650dee) (w 0x24ea0f1c9ed09fe 0x5840b281e3046e 0xd7a0f1c9ed075e 0x269c48a435f8456)) (q (w 0xba425f82d0875f 0x19ea09dc13b085e 0x9bc1c842d185d2 0x10342378be8897f) (w 0x1d3c45185128d27 0x256c50946f78eb2 0x1362454c7550eae 0x16c413482cd052e))) (q (q (w 0x12a45a549358782 0x1f7462f87b49277 0x109408a49838fbe 0x26261f08b04930f) (w 0x1f4a013c50d004d 0x262e3f087d70d82 0x1f244c8c6c10f75 0x266e13788c4932b)) (q (w 0x1d8c5f683e11229 0x2cfc0828a04933f 0xf8436849a797da 0x1efc231896f14ee) (w 0x26ce0dd811488c7 0x1be423181550e3e 0x118e21283ff0f7e 0x1f3420089b30df1)))) (q (q (q (w 0x1ed43df82e909a2 0x5540b487cf0e3e 0x10943dc87c31236 0x173c27987c689a3) (w 0x102c540864d0f92 0x10943dd812b0f7e 0x1f3a268c4d10f7a 0x118c26849bf871a)) (q (w 0x6c408a44638f76 0x1c7c3a187bf09a3 0x6f44dc87c89393 0x1efc08a8a8113a7) (w 0x276e212871f0f76 0x6860d083f50679 0x5f453f851b08cd 0x246c27b87bd0f92))) (q (q (w 0x1ee43e183130666 0x20433687cd084a 0xf8c1fb451b8f8a 0x1f0c3dc8a110342) (w 0x68418f851a8343 0x1f3c09589c913b6 0x1f3438f87b50f5e 0x237c37c41a1884a)) (q (w 0x4540d881bb0e86 0x1c7c21281a10f7e 0x1be44d987be8343 0x10940d0831f8802) (w 0x19f43e741a18e3e 0x1c7c212831e8a37 0x26ce4c387be863f 0x6f437c8b1b0da1))))) (q (q (q (q (w 0x15bc3df89b30376 0x276e0dd867c9393 0xc7c3e689c9137d 0x140c3e2431f8e3e) (w 0x1d6c10287c70d26 0x16142b684d50d16 0x1f3418f89bf0b06 0x6b43608b488d17)) (q (w 0x1efc0f187430802 0x2ab2345c9fb0d16 0x1d841a98799051a 0x1d6e3e187b911f6) (w 0x1d6c4e4c8b90f79 0x1efc0dd868b063e 0x146c38f84010df2 0x100437c87bf0376))) (q (q (w 0x14043dd451b8e3e 0x13d43e4468b8d82 0x237a345c68b0eb7 0x1be436883e1165e) (w 0x6c40dd81bd0e86 0x6a24eec71f0d16 0x1efa4efc1130566 0x119c4e949dd93ba)) (q (w 0x1f3438f8b7d0b1a 0x160c150856c8b1b 0x1f143df858d0f9e 0xc7e18f851b13ba) (w 0xe343e641a18342 0xd943b783848a37 0x1304109820b0a7e 0x1f144f08693019a)))) (q (q (q (w 0x20434a866d0eca 0xbf4321840d13c6 0x1edc3e089250c5e 0xc9c228868b097a) (w 0x13cc27e8994819b 0x160a066c0cd0f8e 0x26dc066831107d2 0x10dc219858509aa)) (q (w 0x4543e78425085a 0x1ee43e187cd13b6 0x6ec08d831f0f6a 0x152a066c71f0f7e) (w 0x106c3cc89e1077e 0xbf41a6869d0a02 0x1f2436083b30f76 0x10b421984e30f7a))) (q (w 0x114434a87cf084a 0x1f0404089db022a 0x1c7c3df81bb0f6e 0x33447d83630ac2) (w 0x66c7c30f72 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,657604719695413264),(17,121510666289266),(19,487303126987262034289143499214978743369800),(21,1139542662825025650),(22,1585329197751197713),(23,8486448143088510779542),(26,9298276019114752237646),(28,7464550728467797449360258563367009),(30,911215152148315544820895703064),(31,702645114484563992),(32,111830250518345513156714546),(34,1026941125658214554),(39,544999333096554528),(40,129660024460957366941220875),(43,9335174022960654942322),(47,9335169525961721217139),(49,120407999996018),(50,106665178554522),(53,98966650888222),(54,923324245609709707),(55,8633859946850014077069),(58,62871669594184056575180936),(61,113261307879439),(64,420),(66,7600878292668978028559),(88,14698143891),(91,120407194755214),(93,391234995764704047039586246680),(95,10552798635651793887251),(101,8855473083357954695207),(102,819740901806358553),(103,981898528287678579),(104,8117522254520862875800),(108,8634062628076712550547),(112,7748434236364347834515),(113,16980582620),(114,1288047087694594070),(117,990891434361176217),(122,106665178554525),(129,986394983572693149),(130,716156463526002742),(133,12080783456),(135,873796744135131270),(136,842260551895662620),(138,6510313504),(139,1040434330541809778),(146,1288047087694561294),(148,238047421874190),(150,8296213649545309759541139105619982),(151,1012654900665982928595003260938),(153,91282533294896197566447630),(157,940939013525403961419945697309),(163,122407096840672632358789126),(164,20771479611373917140677596261455773727),(165,8154397742011788673160),(166,1825580289944514897476308764278790),(171,139096341880864),(185,66498963696977144620155026),(186,986395533261389980),(187,139100771524753),(188,8043708259925788049435),(190,50583642456090),(192,8412701700842472407194),(193,139100771688600),(195,990879339733221515),(204,193520556703776),(205,1288047087694594062),(206,193520556802080),(207,17044175241230),(208,995395583676932150),(209,1558296054712582170),(213,1695790),(214,711654513232322591),(217,11142315349115366924319),(224,708167594758010030823435526176),(225,80273610948643),(230,1585320401323032608),(231,873792345753075846),(232,873796743799586950),(233,124804368777350),(235,14905419600110310195234),(236,873793445264703622),(237,873797843311214726),(241,12550791327),(250,10847144907794660253719),(251,539804123670973299462550839318),(252,2973983),(253,100067236438150),(254,126456052433063),(255,139102516559986),(256,10215804678950112822160356924273177021203743819307332139276236253135757384),(260,120407194738827),(264,37783101309046414865981457),(266,163425616307353245215308726278),(270,1139531116342124698),(273,129205166907531),(274,1053937981860438154),(275,1053944578930204810),(276,1053944579064422538),(277,14698569842),(281,1414190210337841178),(282,1035941174060408946),(283,7158178969948368552070),(284,9335169496821173428339),(287,106394770266998495117058080),(294,74959267587867864047075448),(295,193520556802128),(302,1085492866602918033),(304,13208337187767570735142),(309,8338874179505261527154),(314,11289920813158069854226),(315,11289920815357093109778),(316,1558295504352788506),(317,132501755592737),(318,1139531115805499549),(319,102816485367922),(320,30239925518358),(321,1504246261309063182),(322,9298276030114096889970),(323,102816350888050),(324,837769598330101906),(325,837769598330101875),(326,819754100241612915),(327,127004196847646),(337,120406724059160),(343,139104597442794),(344,1504246261309063238),(345,119856365101171),(346,183),(347,355810211233259546),(348,9297870661063897899023),(354,119852942180384),(358,11585037196439035723823),(360,4612203964823819755546),(363,986402128519151755),(371,1504245711217672206),(376,1522266157712302098),(382,14794739153262386675778),(385,17594266599438),(394,1468216364308684806),(395,252561531298705554139634548742),(397,136900741627928),(398,708167595791243854139286085654),(399,842273196346335286),(402,1035941177416278150),(404,1053963273782313099),(413,124255217016946),(414,8154397743114857177230),(416,57491443542417847953778846112267059206),(420,12175256455500821782538),(421,12175328519691929477130),(425,120960977428627),(426,15906685155),(427,1058466323049865370),(429,1058466323049701515),(430,134155586650226),(431,8634062628074497851506),(432,1585329197751205905),(434,12175256457150223441930),(439,1396198905330753591),(440,684626861913022488),(441,45944568216195854193926161),(443,923349533773119624),(445,1135026963468754974),(454,8389599347),(455,4464621029226963394592),(456,3691397142),(457,991348),(458,76472970792326687394119834),(460,711654512695975969),(461,87421711663243),(463,2089335797133173826439968242941962),(471,716152614362857526),(476,37783101309056312685494304),(477,950373884477653134),(478,131955220938833),(480,432),(481,32989308600346),(482,194621209362531),(483,1139544860774793372),(484,120409543893151),(485,8634067138824910782578),(486,136905640812658),(488,14161174642),(489,120410684416114),(490,981901281160478835),(491,416),(494,16617236399593237087901235419493253126),(496,10671497351),(497,121510196109427),(498,1139531116543754394),(501,1117002670898651285),(503,6641535016349532831884),(504,1035927976296177703),(515,381),(517,428),(518,424),(519,517946396431958042),(520,17594266632214),(521,1035943376841785478),(522,98967590518814),(523,5866744738157469376545),(524,54408008274272532376068129),(526,8117553796209653702795),(538,122408351372412926619615298),(541,2515266406971510306941989988876316),(543,8412710713539151020189),(549,309519165923789306371334471709),(550,7584153680),(551,138553297944732),(552,6510215200),(553,1396211548909133874),(554,12987052816778924777545),(555,124259512262770),(556,12322861933837510909966),(557,409860003831472142),(558,113810125037703),(560,1116979578671136801),(561,66800752412009183996436534),(562,517972787932479526),(563,66528239034471),(564,10551785325185745502233),(565,30226244894692669781499910),(568,194620672491619),(569,194621209395299),(570,10551974489564368805902),(571,129208120270962),(572,8338914711901907861618),(573,128107802738802),(574,1058466873409265803),(580,126455918223462),(581,6369256027706776000641441565368346),(591,8855279415932480438384),(592,107214867447922),(593,916142128071627735384957280306),(595,1139547609016713330),(600,8855419053355559501905),(603,138555110105268),(604,1585333595798110240),(605,563016481593196636),(607,63225878470678),(609,564566854351322172346376364171),(615,1117009269914534038),(616,53332488216605),(617,32989308665882),(620,63779392602162),(622,309521583996843503861906079778),(623,113810125045895),(624,7383693401798483610300883088785451),(625,16980582641),(627,53801811172330366824841242),(630,708167596529302768272017711126),(632,1080994218401956012),(645,1360174508975448106),(647,1103481976277581939),(648,202317723697256),(649,202317723697232),(650,139104664068210),(651,1139532215182966941),(652,76473450475213952392740979),(653,1116992771535560758),(655,1585333595798208592),(657,1139547611030438002),(659,563012083009576977),(660,134704335839346),(661,66526963695648),(662,1139547610090717298),(663,69520835506133846053937167),(664,134154512908402),(665,13892837511),(666,1099002567986659442),(667,124258908258418),(670,206716307136597),(672,986375739971518560),(673,13651153627726985224245),(674,113261778444366),(676,2515308503280075497729613917339700),(678,139104933027954),(679,136904366006386),(680,1117027411990839411),(681,139104664330354),(682,7158178972145177116786),(683,62265066808017147323080719),(684,25233924212),(685,34758794277445106273533967),(686,25233924200),(687,9298140900131283918875),(689,413),(690,206716307144808),(691,1711436585663037500),(692,120410080493682),(694,136355884990579),(696,139103993299117),(697,54407528654423566593441931),(699,14020088509751939129436),(700,9298276030116244635762),(701,8855364983771751915550),(702,11585118260681968443421),(703,3579028681705518579744),(708,436892596644823057),(709,28455182449),(711,563013732679901276),(712,91282533105707622372556831),(713,30225580726326076767387662),(714,3579028655864109285398),(715,3579082731498653351962),(716,14351864145614343323654),(717,13651153631026661179442),(718,14499438098204019736582),(719,14647012050793696149510),(720,14315123789751604543522),(721,14942159955973048975366),(722,15089733908562725388294),(723,139103389261938),(724,238047421874214),(725,1396179110363324454),(726,15369625702),(727,3514655),(728,3547451),(729,779209057533853835),(730,481935743771099215),(731,8633913996085943459883),(732,3350797),(735,13060772240176380764199),(736,563012083009732650),(738,76473708716132828083044466),(741,3514649),(742,3547417),(743,12765628834750780792858),(744,856730678146176996341057290266),(745,3383583),(749,113810125045899),(750,3547423),(751,8121098343),(752,1360143716006092814),(753,481918149437308975),(754,13097638680886774136866),(755,8634004020802041372698),(756,16710893592),(758,1837511533753065478),(759,12550815771),(760,87421510361227),(761,124259646742642),(762,9335174022963272368242),(763,463901001343385614),(764,940906974040123966614305194044),(765,3547439),(766,3186995),(768,3383607),(769,68727060914256),(770,20771215838525594552040946039781605407),(771,68725987049504),(773,3547447),(774,10671571091),(775,486447589735653418),(776,9335043409226081976434),(777,623992510003987374281532899375),(778,13208332681418425950255),(781,80273610948709),(782,14647165200672710262850),(783,542281209391555010140188172302),(784,222109000056931),(785,711649014735487006),(786,1035908187906162790),(787,16711975083),(788,15052993570294320398402),(790,76170370064718250629636177),(792,1080944184179867760),(793,1360130521329614865),(795,4169450593403881996302),(796,3481935),(797,3514703),(798,4612194978516896579613),(800,2029367045683685826574),(803,3383643),(804,3154460710),(805,15168348274),(806,3514715),(807,129208120156274),(808,6715326495144419672203),(809,702641815480746012),(814,3023201),(815,1116972981198831736),(817,1053922586415644778),(820,3383655),(821,56628540203022),(822,3449191),(823,3481959),(826,62129386938385),(827,9187577556224219463794),(828,7505115550093174195750185911320626),(829,517946946456313882),(830,68725986557981),(832,125903880405126),(834,136904500207820),(835,827016490425324027076103684110),(836,3481969),(838,13577312604388663763017),(839,1585335794820972573),(840,711647911263723535),(841,517973337956999210),(842,3449203),(843,927828394320977935),(844,896344759624742151614636867626),(845,102266662166586),(847,139102986346610),(848,15705358563),(850,991336),(851,14094229639),(853,8486322008206566809616),(854,1859759),(855,559615093345517799776568885302),(857,7158178969947227603058),(858,1139547610090455154),(859,98967791796248),(860,7637699726526800527495),(861,99516339667084),(862,8855364982675931406428),(863,68725987041312),(864,62128917176352),(865,9298086840444423774240),(870,1135043460707270770),(871,1098984973653106802),(875,125356406628524),(884,123314123386406114666496032),(887,132503365599286),(890,9297807598024261525520),(891,13577884589031882063902),(894,102815948316811),(904,827010140613364059372920627214),(909,134155586986098),(910,783712107270357025),(916,66528037625936),(923,409868250168680467),(927,53332488618016),(931,102815008792729),(941,127005807738934),(944,139104932823221),(945,10671595667),(947,4169450606599229530144),(949,837749804301860922),(953,927821796849270862),(955,981864992377716826),(957,355810211233259542),(959,1053945129088696492),(960,131957301559440),(961,1053962723153895571),(963,409860003831472150),(965,113261777895440),(966,282270278373146871828672757766),(968,34155733428288629485338655),(970,138550546104444),(974,113810125045905),(975,10551893420373096783894),(976,16376160370),(978,13577348635934461796369),(980,11142481991648770646054),(981,68916815340722098231558300),(982,1135043460908097651),(983,4612231017210392829981),(984,139104932954226),(985,4169401053257620783118),(997,1134990677102190616),(1000,6862904954082770862138),(1009,1139534962686836850),(1021,138555109695602),(1022,199027308986435),(1026,1026941121899708530),(1027,86871620321313),(1036,1062978718233084019),(1045,139104932823154),(1053,1139547060938580083),(1062,10551893412126692392977),(1066,120960977551474),(1069,563012631691485213),(1073,12986944727088460570656),(1076,117269494288334069109948482),(1079,716158662616424472),(1080,1139531112785330316),(1082,12322934001327489499206),(1083,196819561537571),(1084,1360112928807968785),(1085,1044962120431878259),(1086,102816552403059),(1087,1117019159009239136),(1088,3449209),(1089,842273197957398643),(1090,98967590502428),(1091,125358017364121),(1092,102815008792726),(1093,20771357899574858552920570202153041951),(1094,113648177664750485859344414),(1095,8486484160886587252763),(1096,1589788262728417302),(1097,113810125070475),(1098,1892398),(1099,7600896314770914394139),(1100,1855545175393804320),(1101,91282533493061179851268110),(1102,10551803340134145040398),(1103,2158003661430264906565246617357488003359393888857611157510),(1104,8855473062466563088465),(1105,8855148803293056737310),(1106,3579028655864109285390),(1107,34155733428273785071722518),(1108,7342811701979354568379362254905374),(1109,1058466873409683663),(1110,58830449360938),(1111,8855274911783164182555),(1112,8412670175645416308881),(1113,124259512238194),(1114,1360143716006092842),(1115,132503701987442),(1116,53332421115933),(1117,8855419025868775497821),(1118,1589839395522699344),(1119,56524034345510701504708722),(1120,12322934001327489499150),(1121,1425454),(1122,481917599077490714),(1123,1360145915297783822),(1124,119860928594035),(1125,932354533937168400),(1126,9298140900133432082528),(1127,138555110105300),(1128,15369388146),(1129,206716307144801),(1130,102266796662930),(1131,139104596893867),(1132,842273197487636595),(1133,139100771680409),(1134,125355869544583),(1135,10671571097),(1136,10671562894),(1137,1139547605325471858),(1138,113811198828698),(1139,55011991514685236757053486),(1140,3514721),(1141,1135039063197065312),(1142,3449143),(1143,125356876185714),(1144,819742003801358386),(1145,5801363412875189371982506428325920),(1146,3416379),(1147,1134987379708313724),(1148,80273610948704),(1149,136904500150466),(1150,1010265462141132823406800551968),(1151,16980345005),(1152,1139531116141191322),(1153,125356406595719),(1154,3481903),(1155,15436898511),(1156,102266662387770),(1157,64080595611984007657504902),(1158,14765744323),(1159,12987052816778052313120),(1160,96217737666588),(1161,2547999),(1162,819735405792378934),(1163,986391134678106271),(1164,238047421841422),(1165,9335079443522806939842),(1166,3416445),(1167,113812004135051),(1168,12080381998),(1169,96217871876129),(1170,14315123807345938333762),(1171,102815881175164),(1172,8043483057952845250653),(1173,2072805),(1174,87421510426771),(1175,102815008759955),(1176,9298140884735168348190),(1177,139100771754159),(1178,4243233067197262110767),(1179,1597590),(1180,96217938968711),(1181,108203325485551235583762470),(1182,124257364500594),(1183,911200040096166714914433204321),(1184,11437499272096353927190),(1185,39881586467469552325583787078661169178),(1186,139102516387954),(1187,3416411),(1188,107212048482320),(1189,10551749296938616569873),(1190,102816485163122),(1191,102816485294194),(1192,481918149437284378),(1193,1058472916428152946),(1194,69823841890955329526816882),(1195,16644964585),(1196,9298212975317508284491),(1197,8633787858466026315806),(1198,873796744672108682),(1199,1053968764360220768),(1200,1080977169931051089),(1201,72544035327726084820795424),(1202,931007081019862663705517760542),(1203,8486340030308973068315),(1204,1135043460707532914),(1205,1974318),(1206,138553096110173),(1207,53331615752209),(1208,68312389301879434160259186),(1209,136351657074840),(1210,120406120915058),(1211,1135026963334570077),(1212,8486484158686758821927),(1213,716157561896435770),(1214,226507516420200),(1215,94904624852840169098043423),(1216,12550840474),(1217,7261682063565781206096727329161263),(1218,1585335794821455904),(1219,14831853600),(1220,716158662213771360),(1221,1080977172749303840),(1222,2170465435547780508135207559380998),(1223,6862832853051513225232),(1224,7600878275629433667616),(1225,8855148803294063091727),(1227,15302221977),(1228,11142315338119445266446),(1229,4243233054552609906714),(1230,106390084321065885076414496),(1231,819742553893118006),(1232,139100771745964),(1233,102266325909520),(1234,12550660243),(1235,6715331001492960321590),(1236,990912328639144095),(1237,136904499888263),(1238,12987016787981905428497),(1239,113810125013127),(1240,911198831170329092485899100250),(1241,121508249124896),(1242,716155363678830688),(1243,16644677784),(1244,132503365402640),(1245,1585329197751590944),(1246,16980476085),(1247,1135007169776607286),(1248,12550660235),(1249,837732759052410931),(1250,16980344949),(1251,1974499),(1252,8043600124599484022813),(1253,129204830994486),(1254,94018915745931),(1255,76472970792326687528386754),(1256,1053962723153666195),(1258,125358017028243),(1259,12765583798203610259485),(1260,102816485294234),(1263,119857438842995),(1264,8634112154473641828406),(1265,3481963),(1269,3416427),(1270,11745353863),(1271,16979501165),(1273,1139544862251368620),(1275,8855491084563197567006),(1277,100067303096374),(1278,14698438810),(1279,12987016787981905813536),(1280,104576031409769848825667615),(1281,563003285104230429),(1283,990912328639144093),(1284,14020088508102268911676),(1286,1657393389933256784),(1287,1026942225169875094),(1288,125359158337730),(1289,13355929156955920621615),(1290,115462613680263),(1291,86441553765684210439553055),(1292,8855279414832968810608),(1293,166579702906902),(1295,8855419042361449373723),(1302,14094508182),(1303,125356876226717),(1304,120409074057373),(1305,120410617782426),(1307,102815747006621),(1308,8043586647342552670351),(1309,15302287531),(1310,563012083009724495),(1312,563003285842837578),(1313,8634067138824709456076),(1314,113810125013137),(1316,13356005721448725102666),(1318,10551947470165694996502),(1320,74962256293718161576476838),(1321,12081029216),(1323,1035914785915191329),(1325,120407194837134),(1327,98967791845406),(1328,106390084321065885076029457),(1332,702614324535320603),(1335,8043600154838469697559),(1339,6715331001493094449206),(1341,76171182126839191988600874),(1343,13208413754460270772294),(1344,62128917282895),(1349,9150665990447714394144),(1350,1058466873409683661),(1351,12081004640),(1354,986403780672577675),(1355,8080606234080112173199),(1357,1117024662808625184),(1358,10671538315),(1359,100952906644960378473758734),(1360,927828391099752463),(1361,10551893412126692425745),(1362,1693419988130340967),(1363,8855364983772758269967),(1365,132503232036894),(1368,136900741677086),(1369,99516406693921),(1370,1026942224766779475),(1371,8855274878243026100282),(1373,139102986543307),(1376,9335079443521128865945),(1377,12550619187),(1379,132501755600926),(1380,14094033031),(1381,127007485812883),(1382,10671472775),(1383,1765467133854670854),(1385,139104395952333),(1388,9335079443521531822237),(1389,16979435613),(1390,1657391190909968464),(1392,16644472984),(1393,8043618185727237677083),(1394,136904902541418),(1395,123615100291544634567647238),(1396,114852565094406983399596124),(1399,16980345013),(1402,127007687123079),(1403,14094483479),(1404,100615985537169),(1411,130306826453197),(1412,8634112156672665083962),(1413,139095805009999),(1414,120407194837142),(1415,11142315362309506523183),(1416,120957890175124),(1417,136128400686889749762659555718424179056646),(1418,986403780672577695),(1419,136901411913752),(1422,8855364996965891448886),(1424,100067638911030),(1425,100067639132214),(1426,120409073991837),(1427,7600878300365559554063),(1429,120960977551507),(1434,1896081971362013287),(1436,12550750355),(1437,11543978038),(1439,87421443252359),(1440,113810057592862),(1441,125358017028231),(1442,1080994218401956011),(1443,120407194837127),(1447,66194555391158202903085084),(1448,1116978477884399644),(1449,9298276032309361516649),(1451,96217938968721),(1452,86871888756769),(1453,8855148809893817745441),(1455,136351522848888),(1456,100949475383917387656323089),(1457,990904629574475924),(1458,8486430100651850752134),(1459,13355924648408021327914),(1460,1630431714076123171),(1461,139104395952301),(1462,563003285842821152),(1466,15235186860),(1471,990912328102273181),(1473,128654538793098),(1474,120410617364555),(1477,1396179110363324438),(1481,128654941454442),(1484,113261778665550),(1485,8486430115490425069607),(1487,1950117466483318798),(1489,981897975645864011),(1490,702645114417979425),(1497,126455918198886),(1498,1630433370859986986),(1509,1026942225169874967),(1513,109412398870107956040917039),(1518,123315045737123898500644930),(1519,102816485163155),(1520,932347937874485393),(1521,87421711753363),(1526,87421711687819),(1527,117570471175457090184601610),(1534,960671695881713977011655163933),(1537,1396146124410445865),(1538,6288294709540321106910483858055195),(1539,166035852746790),(1540,549957784193497929607120731413282958934050),(1541,122406174417886809864421391),(1542,950361788171845811),(1547,9298276025712023183453),(1554,76473450448206100000424093),(1555,13651730146204790177842),(1556,15369650290),(1557,9298140877039728304144),(1559,8855419025868774957083),(1561,123314123386407213708361757),(1568,990887036314665105),(1570,981886983952621703),(1571,9297978721614216740896),(1573,8080601732130087682126),(1574,842259452384034912),(1579,131953476337776),(1582,15302295723),(1583,108203104088588605979025455),(1586,7600896314764337471503),(1587,1139544862251368629),(1588,6862837367096501084191),(1590,8855491099955487432747),(1593,111230473275189904399794206),(1598,119858848432218),(1602,711654513232846881),(1604,98967590404112),(1605,6641602571443454615585),(1606,9298275991627162722397),(1607,9298086840441269624910),(1609,12080783472),(1611,711652313672720417),(1614,9298240005716868702286),(1617,8855139800492855271457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cea08dc4390f5d 0x13bc59d420b84b2 0x46c3e781a10b0a 0x1be444384010f9a) (w 0xc7c3da87bf019a 0x33638f87b90f86 0x1efc4d981b5162d 0x2b043e7411b8e86)) (q (w 0x4540da86f90a36 0x1ee43e184250236 0x46e3a187bf019a 0x26fc0d0c9c50725) (w 0x1c7a08dc11b0f9a 0x6ec3a186d1133e 0x1be43df81b5037e 0x1b440de87be863f))) (q (q (w 0xc7a105c31f0416 0x1f0c3dc8ad907fe 0x2c82105c20b0e3e 0x2bbc59043858576) (w 0x23fc59d441b8416 0x6fc3df44338df2 0x106c368820b0866 0x6f412c86d08417)) (q (w 0x6ec37c8b3b0e3e 0x245220dc71f0f7e 0x2cea04fc09b013e 0x18da219c41b1622) (w 0x245221bc4d70686 0x2f8c22e8a770bb6 0x1b443df81b70e86 0x237a277c41b070a)))) (q (q (q (w 0x1efc0db874302a2 0x14fe1c286d10836 0x69458684630045 0x1d0c277853f020a) (w 0x106c21987bf036e 0x41609383850da2 0xc7a1c2c2630a61 0x17741e04105820a)) (q (w 0x106e043866a863f 0x207a219c0830cd5 0x7d4153446394d2 0x116c3a141f58552) (w 0x42277c7b50f7a 0x97c403892b0576 0xaec006453f84b6 0x23e40d886528a97))) (q (q (w 0x23e40db80148b1b 0x14fc12f88dd0bb7 0x9ec12d854b04b6 0x14fc563827a8a7f) (w 0x3bc55a427b9256 0xabc29c839109b2 0x82c13784491256 0x1ea26cc27b056a)) (q (w 0x2c3c3aa84150a02 0x17ec52f88c30266 0x1d1426c802b0782 0x1d5c13d82b50416) (w 0x10541ff818280f7 0x9ec03d82af0542 0x111c22487490622 0x13f4011407b9256))))) (q (q (q (q (w 0x297a26cc4450267 0x14fe3a082551566 0x182c317c1ef0b55 0x2a0414746378782) (w 0x1d6421286370eaa 0x13344de428f8e8a 0x14fc147887d18ba 0x82c13d807b09b2)) (q (w 0x3203dc92b056a 0x156c0cf428f853e 0x51449188c3053f 0x63c222881f0fae) (w 0x6b60c781ac89b3 0x26f415084cd055d 0x13640c1887d151e 0x82c13d80f7036a))) (q (q (w 0x60e0c781ad056a 0x1a0c01e80bb0df5 0x1c3c1e085630bf6 0x230c13d84250306) (w 0xe4205dc18f1246 0x28bc3b5826f1796 0x11245f683e10d02 0x1114223876307aa)) (q (w 0x9ee20b88f88307 0x9ea26ccacd0352 0x112426c8a0f1592 0x1114223876307aa) (w 0x9ee15a820b0306 0x20cc38481bf0dc1 0x14c35d8572888f 0x111c13d81510736)))) (q (q (q (w 0xad410587630306 0x60c03d874e8307 0x4344da41838176 0x14fe642874e84f7) (w 0x18de15a83910415 0x8241f080b10ca5 0x291412f86bc8d03 0x9bc31b468b821a)) (q (w 0x6a40b280ef0e42 0x1a2c329809b034e 0x6ec15a820b07c2 0x2ec0c1853f084a) (w 0x82405888f88c6f 0x13ec209468b87c2 0x4ac06e85e70d3b 0x9ec47c8a45034a))) (q (q (w 0x1d06345881f07c2 0x82c38e855b0b25 0x156e3f78831056a 0x4ac4bd80ef04aa) (w 0x1d0404d81a70352 0x14fc212863707c2 0x60c01f80bb0306 0x1c140dc872a8177)) (q (w 0x60c05d8ba50dba 0x2384564897a8177 0x20da0c1c107034a 0x2a3c490883b1336) (w 0xf8c0c182bf0576 0x2ec08381a50256 0x22120c1c2b50416 0x1b4a31bcc89037a)))))) (q (q (q (q (q (w 0x1b9238ec721037a 0x9bc4628733037a 0x230c46f812b0e3a 0x18dc129883b0472) (w 0x82c0c182bf0576 0x60e05d8b59056a 0x2fbc2d081e70491 0x83414f8239832a)) (q (w 0x103c2fd82e505c2 0x9543d183c10cf6 0x20c43f787d70262 0xad410581b10ef2) (w 0x16fc290471d82ee 0x8e433282970b56 0x103c103820d0b46 0x3ec0c888c50cf6))) (q (q (w 0x182c34a84bf01fa 0x9bc1e080810bf6 0x64448888c28323 0x1c6439687230e42) (w 0x5dc15a820b0e3a 0x1ac15d80ba8417 0x1ae0c180bb0416 0x12a455289ef0ecd)) (q (w 0x13ec27e87c50f76 0x196444084f30f92 0x1f340828425033a 0xcec06b88048417) (w 0x1efa11cc4791166 0x41447d87cd009e 0x1f0c38d85390f72 0x107c2128a330d42)))) (q (q (q (w 0x97436844798456 0x1f0c1d583ad0f92 0x175c59a87c884bb 0x132c52180e509ee) (w 0xce425287c50b0a 0x14b43e689b70806 0x192c0778539020a 0x1d0c095871b10aa)) (q (w 0x1abc08480311352 0x1f0c11c841f02da 0x1a3a018c22b07ee 0x1d0c01887cf1122) (w 0x107c4d4871f0256 0xfdc0778105140e 0x1f0c11c87bf0456 0x1ee451988fa8063))) (q (q (w 0x21219cc7c30456 0x66c0778a151642 0x174c3a1810501ca 0x1abc0ce865502d2) (w 0x15e419c812b02da 0x8e422b822b020a 0x100e2f984250f86 0x283c2ee80ef01c9)) (q (w 0x100c0ce84410cc2 0x4140b487430f7e 0x10943e182390456 0x129410584788807) (w 0x201423d86a70066 0xce42bc87bf0f86 0x25c2019c22b0be6 0xa1c019891500c6))))) (q (q (q (q (w 0xce3e182391166 0xce019812b0805 0x1eec3df825d0afd 0x5b418986af0642) (w 0x215420f8031067e 0x22cc22b82390066 0xc611587c3020a 0x1efc2bf83ab1395)) (q (w 0xc4c19187bb0d42 0x8ac08283f7142a 0xce42a833f0062 0x41408984110e85) (w 0x107c095803301de 0x127419240338456 0xccc1f48311069a 0x35406d83f70a62))) (q (q (w 0x107c0308033122a 0x8ac3e187b910aa 0x14e41c240318062 0x109408281148067) (w 0x1f12018c0310f7e 0x16dc28084d70d26 0x1f3c3cb84fd0f8e 0xd34066844316fe)) (q (w 0x82e27b87c880c3 0x9763e187b911f5 0x1f3c12e81570f99 0x4143de87bf0d7e) (w 0x97612e811a850f 0x2d1c1f9841d075d 0x5543b18a5b034a 0x41408a842504ba)))) (q (q (q (w 0x97614387bf019a 0x26dc06689a70235 0x1124071411b84ba 0x38e12e80cd0f9e) (w 0x11441da811b0da1 0x1f3c61287c901c6 0x3343e187b9020a 0x97418583050f7e)) (q (w 0x264208dc51b01c7 0x1ef42b7825d00c2 0x1efc08280e30d7e 0x13cc3ad89e080c3) (w 0x1f12143c0610f92 0x15843e3875b0402 0x20434a866d0236 0x19cc14383d713d6))) (q (q (w 0xea417e8643086a 0x1afc030820b0f76 0x45421887c108a2 0xd8c07187bf020a) (w 0xe0208dc7b704ba 0x1c408d835109ca 0x82c3dd83ad0da2 0x10941d280610f92)) (q (w 0x1afc08a84510f7a 0x9743df80cd020a 0x1b044fd406181c6 0x1efc08285050f76) (w 0x34c146406180c2 0x33616d81890536 0x1daa069c4250339 0x2822071c16302ce))))))) (q (q (q (q (q (q (w 0x135c349411b880e 0x82e2d688108403 0x7844688c0d1851 0x78407a8c8a84bb) (w 0x17c2143c7f703be 0x2cfc497890b02ca 0x1fdc187830d0612 0xa6c14381148537)) (q (w 0x77c49587950856 0x13ec421428783c2 0x2a042ef820a8537 0x1c2415f820b90a2) (w 0x4541438415036a 0x77c49587950856 0x1d1c3a9428783c2 0x1b842238637036e))) (q (q (w 0x1e542158115050e 0xa1e0f081df1256 0x322c0da81030ea5 0x1fdc0ef81e10e12) (w 0x12cc26e85128207 0x82c22f897d096a 0x1df408182bf10a2 0x77c49587950fe6)) (q (w 0x208c2b1868303c2 0x33438d4103850e 0x57c15a848d090e 0x45421284390e5e) (w 0x1e5414388230206 0x212c0f081df1256 0x11bc5e981aa8207 0x162c4f1825d0b5a)))) (q (q (q (w 0x212c49587db0f2a 0x78415a81df0206 0x82c51e88108417 0x7840ef892b0f2a) (w 0x2c343a9420b9096 0x6d464580ef1046 0x2a0436083910856 0x7840ef884b0f2a)) (q (w 0x1f0c12e826f1256 0x1c2408187db056a 0x13f44084287857e 0xa1e1058847050e) (w 0x158c3518aa50535 0x211c14388510f5a 0x212c081825d0416 0x1b82081c92b056a))) (q (q (w 0x2ecc15a87c30836 0x1e9c0f081df09ea 0x40c12f810309f2 0x204427b810283bf) (w 0xe8a081c83303be 0xc0a0efc09d1162 0x40c0ef41e18106 0x82e08188ee83bf)) (q (w 0x1bea12ec5db0c45 0x782143c745036a 0x7863718835036e 0x1b2c37281490dd9) (w 0xa6e36986d50dbe 0xc16506865d14c1 0x1ef438f842d1359 0xc263df87c90da2))))) (q (q (q (q (w 0x20dc41a8b0f0fad 0xf0439f85fb0f7e 0xc161da83048617 0xc3608182590a95) (w 0xc3e081899705b9 0x40c00783ff0985 0x9bc63487d6864b 0xc7408281ef055a)) (q (w 0x23b420585af03c2 0x7bc4a041e18102 0x7843aa87430e8a 0x9aa0f0c08111da) (w 0x140427e81e10d42 0xd3c0ef806d02b6 0xfd4091888707f6 0xfcc28288c3064a))) (q (q (w 0xc08c800f01de 0x8a036c103056a 0x16cc2a5412387aa 0x40c15a80030232) (w 0xad400181190242 0x1d0c082830283c3 0xe441378744863b 0x4840b98023033e)) (q (w 0x5740ad812b01de 0xc08c806d03c2 0xad4077831d056a 0x40c129854a8243) (w 0x230c34b812082e7 0xc08c806d02e6 0xc08c830d056a 0x14bc094406d856a)))) (q (q (q (w 0xc42090c6490782 0x40c44341298206 0x786081891a82e7 0x2d0a186c10313a9) (w 0x40c00843118206 0x36081800c8023 0x23ea003c103000d 0x40c2fa431d8206)) (q (w 0xcce0818a10864b 0x60219cc103087d 0x40c36b41818206 0x1160818044869f) (w 0xe521a8c103139d 0x40c48143858206 0xebe0818684872b 0x283a1eac1031355))) (q (q (w 0x40c40243e98206 0x100e08187aa87eb 0x3172203c103145d 0x40c458441b8206) (w 0x10c60818996883b 0x15a21fc10311b9 0x40c51d40578206 0x111e08186268887)) (q (w 0x8e2147c103051d 0xa6436641038206 0x13d41f84239938e 0x95c461820f0c92) (w 0x115e3eb82b5106e 0x178c2cc82e117f9 0x266c1378139026a 0x2e8a09ac1e703da)))))) (q (q (q (q (q (w 0x28c54f88f90162 0x18ec03b80a70156 0x29e40688370816 0x2e2c46a87e3107d) (w 0x203407780d50a4e 0x1efc28286ad0352 0x1b7454787d7056a 0x20412a825311da)) (q (w 0x4e641b84571072 0x4e441c80af014d 0x20e2057c1e308ae 0x2bc4728457014e) (w 0x29e05781a703c6 0x270a057c2bd14a5 0xad43df802b1266 0x20fc1c686ce8273))) (q (q (w 0xa8414c88f10272 0xad405387f10576 0x13e452980af107a 0x474589811e814f) (w 0x1a8445940af86d6 0x7b61298ab08273 0x103223cc5630ca9 0x11ee0f7849b0cde)) (q (w 0x121e3fc82f305da 0x1fe427c847b0f35 0x11ee17982ed09ea 0x1fba246c0ef07e9) (w 0xbb4206863910ea 0x126e23d880105de 0x126c3f48501090d 0x126e28284878f36)))) (q (q (q (w 0xac428684ff0ff9 0x19b431c89e3092a 0xbbc1768081081a 0x126c3f4848705e6) (w 0xac623d88010ff2 0xac61588503090d 0xac615882b50f6d 0xbb604581430335)) (q (w 0x3c615880f1025d 0xc5a097c0231055 0x30c012832b009a 0x1e4445387b3114a) (w 0x9615883ab012a 0x1d3c061c0f70821 0x2cac0b742ef8e0a 0x35c1f4416f8842))) (q (q (w 0xf8412642f386a6 0xf9c267424d8ec6 0xd4e62387be862f 0xac421484270a91) (w 0x1d7c0da883e87cf 0x3f40f982aa88f7 0x121e01887bc83e7 0xd7224ac6a10205)) (q (w 0x21a224dc2630a72 0x16bc1d482ed17de 0xac42058451022a 0x16741d48ace893b) (w 0x18ec07e828305ce 0xb9e158840b0606 0x1296154891301c9 0x230c41c81b511e5))))) (q (q (q (q (w 0x45c3ac870f0a06 0x44c280831f102e 0x4ac30841178212 0x21b4205864d04f2) (w 0x45c1fb83bf1482 0x218441483430646 0x20e41c1802309f6 0x45c2808816822f)) (q (w 0xef40bb886c822f 0x9e641c852b0d7e 0x41c0d28b3f093d 0xfae1f58c92863f) (w 0x286401180170681 0xfac0c2818d0256 0x1d640d8873500e2 0x21b42158455063e))) (q (q (w 0x20a4424878902ee 0x5cc1ff83831072 0x5e200886b1006 0x6f43ac87470e69) (w 0x9e400b86e7036e 0x20a4205864d11d2 0x100443583831072 0x21644c9866a802f)) (q (w 0x28640af81171186 0x315c16e888304a6 0x1f243a382bb0862 0x86c4414279856a) (w 0x5ac0b686308437 0x1d640d88838863f 0x7ac2d543eb8e6a 0x3f402485990b42)))) (q (q (q (w 0xb841f58411113a 0x103c2d788ed05ca 0x9bc205808109a6 0x4ac4248789017a) (w 0x5ac3f081630eb2 0x1f2442c81590e6a 0x8d205ec2b1056a 0x36c06a88b3120e)) (q (w 0x2a9c44a40bd817a 0x102c2d7889d1596 0x1cd40b587e10eb2 0x2f40b1815907d6) (w 0x20e40da804e817b 0x4a421283fd10d6 0x1c3c298853907da 0x43408080d70eb2))) (q (q (w 0x107c519801307ea 0x21b2027c3d3017a 0xa6414540d7843a 0xbca0acc04f056a) (w 0x2f406f81591466 0x22bc44580d682b3 0x1f8442487890eb2 0x241428540d78562)) (q (w 0x35c46180bd081a 0xad43e4826f1336 0x218402788c318da 0x1f8405e83cf06ae) (w 0x56416d40d78a0a 0x35e05e80d703d7 0x21820f5c0bd03d5 0xaec62b428b88de)))))))) (q (q (q (q (q (q (q (w 0x1c3c07b839085c3 0xb963e4826f0eb2 0x1b9c179c2551185 0x22bc55182b706af) (w 0xb9407080e907d6 0x2f420585af056a 0x7ac3f080d7102e 0xf3c0ac8759009e)) (q (w 0x22ec41c40bd8162 0x35e496814f017a 0x1cd40de8a450dcd 0x35c08a40e19072) (w 0x3fc0a780e11072 0x18ec34340e1925a 0xfdc4a9840b0626 0x2f406e8829046a))) (q (q (w 0x8f41704159902e 0x173c19f88611032 0x103c326820513ae 0x6a403b81590816) (w 0x1f8409580ff1052 0x1cd405e8005093e 0xad43e4892d029e 0x38440b883901ae)) (q (w 0x22ec651819c81af 0x158c32a80e19072 0x35e06b80bd0ec6 0x3fe1a184e116cd) (w 0x261414a832d07cd 0x19542ac855d033a 0x12942eb85d31102 0x1f820a7c0e50b2a)))) (q (q (q (w 0x98c2aa8297059e 0x14e4196853107ce 0x19542ac855d0332 0x175c2e988f51102) (w 0x2c00980050baa 0x10ac43583d11092 0x56605e88291072 0x18fc1768079076d)) (q (w 0x109c434861d17de 0xcb435240798562 0x21243c4819900f2 0x66c23c83631052) (w 0x1c3c009817302b2 0x20e4435814f01ee 0x1d6442480bd1052 0x56615a87c901ae))) (q (q (w 0x5660ac81151071 0x14c20f5c4490319 0xfec0c280db119e 0x6dc373807103d6) (w 0x3a400983d102e6 0x6c439a81b50e1e 0x56441c80d70eb2 0x1094415886c80e3)) (q (w 0x174c32a819d130a 0x3a60da80f701ca 0x1c407484010e1d 0x2f441482b50f92) (w 0x1c641c80d70eb2 0x167a05ec2b11319 0xac400040e98562 0x56615885a28003))))) (q (q (q (q (w 0x10ea0f5c2b10b49 0xac417e42cf8562 0xbf6158892485cb 0x16621b1c2b10c51) (w 0xac42ce43b78562 0xf4e1588ae6879f 0xe7a10ac2b10429 0xac421a439f8562)) (q (w 0x10c61588bdc87db 0x302a21ac2b10c09 0xac45f7443b8562 0x11e61588c3288ab) (w 0x1e320a6c2b10299 0xac40a344b38562 0x130e158889e828f 0x4b21eec2b107b9))) (q (q (w 0xac447e412d8562 0x134e15886e88997 0x52226ec2b10b25 0xac443441498562) (w 0x1396158888a89c3 0x4d20c8c2b10321 0xac405741358562 0x21b44c3882a815f)) (q (w 0xaf464942b18d7e 0x142e39a81bd0dce 0xafc6498153192d 0xac428582bd0416) (w 0xf0430582aa8563 0x127c22182dc8a17 0x35416d450d8006 0x35640186310aaa)))) (q (q (q (w 0x146e18f806305bd 0x6bc37382bb1925 0x3bc28d8c2f0822 0x2c03687350232) (w 0x1b615a875901aa 0x1b406ac2630721 0x3bc15a87c9031e 0x14344e682de80db)) (q (w 0x46606b8631093e 0x1d620d7c05d034d 0xfd2036c11900da 0x22ec2684119863e) (w 0x230c06582ac85bf 0x3dc16d86b304c6 0x1f24401830f0e1e 0xc7e15a83c10c16))) (q (q (w 0x286439a82df1071 0xb7e0368119063e 0x18c42aa85ef00e1 0x86462b40719006) (w 0x1c6038894d05ba 0x1f243878b5b0185 0x205c00b8759056a 0x127c3ac82df0a02)) (q (w 0x464038812b1432 0xde40a5406d80da 0x1b9c1bb885500e3 0x200c0b988390b12) (w 0xa450a881712ea 0x133a014c22b07ee 0x109419285830aa6 0x200c347819d10da)))))) (q (q (q (q (q (w 0x174c32a88390456 0x1f24014870f08d2 0x1042014c06d056a 0x5c41f5802901de) (w 0x1b400280030e6a 0x21aa002c18f0256 0x212415881b5029e 0xa638782b50f92)) (q (w 0x1b407781091072 0x2840fe80368187 0x205a01bc3210a0a 0xec01b8017802e) (w 0xad4036811704f2 0x1c3c07b8028806f 0x20a40618839006e 0xad43e4800502be))) (q (q (w 0x3d407040058256 0x5a420588e91006 0x5a014c0050eb2 0x1d640b4802908ba) (w 0x16105806d000a 0x5e1c980330721 0x2352014c1ad0a7d 0x7740684033856a)) (q (w 0x1b60ee821a806f 0x22e2061c2b512e5 0x142401c40d18362 0x38616181f68073) (w 0x231208bc00b0ae5 0xe94301411984e6 0xc6419b833c8297 0x26b4368414f83c2)))) (q (q (q (w 0x1b220b8c7c90f7e 0xeea0d6c6e70536 0x1414461830b074a 0x1094211850109fa) (w 0x6c615a83590842 0x258c237859112b5 0x14920fbc8c312be 0xb7410281f71586)) (q (w 0x2042fd86950362 0x13dc27e85050782 0x14042108425077e 0xd6421183f305ae) (w 0x6c61ac84230456 0x1d643ab88a318e5 0x10cc41a41f7836e 0x6b434181f70e9e))) (q (q (w 0x2d64222830f0ac6 0x230c0d88105100e 0x13dc21084fd0a0a 0xfcc16b82b50a02) (w 0x1cfa0d8c3590846 0xd642114219874a 0x86c0c083ba8437 0xc640ef418186b2)) (q (w 0xd640078181060e 0x7dc1f841818362 0x1a0c27b81ad180e 0x13f41e085630bf6) (w 0x2d6443882dd0a02 0x16c04e85051186 0x4140c080a900a6 0x4541f8405b856a))))) (q (q (q (q (w 0x14041e085fb180e 0x230c15a8421084a 0xd6402d81810a0a 0x1c5c501875e80b7) (w 0x13f424a409d8e9e 0x2a615a805b02da 0x1f3c26a814f0b09 0x1f1c24587b51426)) (q (w 0x574095800f13c2 0x27ac1e085b100b2 0xad402d816d07ae 0x53e28288c309fa) (w 0x7ac25585ed08c9 0x1f743b4898303de 0x1f7a0aec99b0fc2 0x3ec0ae88570c5e))) (q (q (w 0x19b40cd801d029e 0x20420885af0c16 0xe0c054840b0782 0x1414461812b0086) (w 0x16c0b684fd09ee 0x266c081414f856a 0x1a843a187570e8a 0x57413882ac8303)) (q (w 0x1f743ef808f03de 0xf04305829f033e 0x226a0aec0810cda 0xf042fd815d032a) (w 0x6040a781050152 0x10c1c184fd09ee 0x4ac28288c3056a 0x140402d816702da)))) (q (q (q (w 0x16e115841e8087 0x14f413883b705f9 0x12bc13040a98552 0x57627f88c2829f) (w 0x1c5412c82bb0f29 0x20fc0db86ed036a 0x8bc10a41678ebe 0x6061a18b670982)) (q (w 0x192434184910a21 0x640a641958ac6 0x2fe023811f017e 0xcbc00c842907b9) (w 0x47c08e819d0332 0x11c30485cb11d2 0x6d432082a9094a 0x50c057404781ee))) (q (q (w 0x11d40ce81990032 0x16bc474811f01ca 0x6607b81b50b96 0x50c214851d0b2d) (w 0x17f41db82e504ee 0xf7c07385c30b8e 0x474198801b0182 0x6e14a81b5023e)) (q (w 0x10a419680a90965 0x6740cc8143003e 0x174c33080e508ea 0xa5400d85c90b9a) (w 0x1824469855d0556 0x3dc02380190d52 0x13a402b401b836a 0xaf427187b10a46))))))) (q (q (q (q (q (q (w 0x2a61b98014808f 0x93c1d6825f0d89 0x2a04387840b11d2 0x2be38a87030856) (w 0x201c12d82bb0831 0x1b9c0db87588183 0xab407789368287 0x140c27d8228829b)) (q (w 0x6b615a87b8833f 0x77427d85030449 0x13d40fd8a508363 0xbd417f81d30a06) (w 0x68a0efc2b5039e 0xd0c0958585084a 0x102c3b982db0c9a 0x13ec3318b450a02))) (q (q (w 0x77c27a852d051a 0xc0417c81d30eee 0x6c40cf82b5039e 0x2541d5861e8363) (w 0x230c318858d03bf 0x140c27a827d0ee6 0x23e458a86230a02 0x73c17b82f90362)) (q (w 0x3bc156419f833e 0x13ec2818b828363 0x23b40f7814c83ef 0x135c307414d8102) (w 0x13e433187730c62 0x53446184ff0a0a 0x16120fdc9fd0eee 0x13e42828b450046)))) (q (q (q (w 0x20244fe830109fe 0x14dc13182d503f6 0x7dc31288bf122a 0x73c0e982f9040a) (w 0x7ec0a688c283f7 0x22fc29b891504c6 0x18940e782f903a6 0x7bc32441fb83ee)) (q (w 0x189410dc205042b 0x73c0d688c303ee 0x10944ff88f88453 0x27f4486815f00d6) (w 0x20241a187ed162a 0x102c10088ad11d2 0x198c3b9863108de 0x8a427f850509f2))) (q (q (w 0xbdc17c820503f6 0x1ae0fb8625039e 0x14e4290826f0359 0x204404869511ae) (w 0x1894102846f0402 0x18c4331876b03ee 0x13fc11381cf09f2 0xad425041ad80d6)) (q (w 0x1ac0e781ad03f7 0x2454137814c835b 0x6b446181fb056a 0x18940e7806b0ed6) (w 0x11140ba406b83ee 0x1154270414d921a 0x16bc47482ed121e 0x5d6215879310a6))))) (q (q (q (q (w 0x6b621688e90339 0x7aa0fbc12b02f9 0xc0c2088091027e 0x1d943e084d301e2) (w 0x3c620585af05da 0xe9c14183670e7d 0xd020fdc40b0c76 0x66c03c819b0122)) (q (w 0xe9c1d483ab0822 0x1e6205864d0b5e 0x1d72113c0f70ef5 0x682114c713036a) (w 0x6861c6847b0176 0x1ec117c69f15c1 0x6d411481a1190a 0x295c32783ca80f7))) (q (q (w 0x3bc22984cf062e 0x8ac298801704c6 0x9861e0860b020a 0xdec28f825f0af5) (w 0xe4c32a853904c2 0x201c491807b0ac6 0xad40da82290342 0x6864e3828480f7)) (q (w 0x1af211cc23915c1 0x2a04318426192da 0x25845f683e10ee6 0x1dda139c763049e) (w 0x2fb41f088f70856 0x9cc13bc7631856 0x1ec0df823904c2 0x74a11cc5630caa)))) (q (q (q (w 0x3d4211810300ba 0xad40aa8a5b168e 0x2d3a02ec0b10456 0x1fec02e8ba507c2) (w 0x1ec0dd82390162 0x8c34f8c8a8473 0x6ec5d282590d02 0x48a130c07b0472)) (q (w 0x1454577853100ba 0x2b8401984a1128a 0x8e41308763080e 0x2b8202ec07b056a) (w 0xe4a091c0bb15de 0x23da11cc6eb0dea 0x2fb41268261871a 0x1d8c091823907c2))) (q (q (w 0x1ee02e807b037e 0x1cec29c80bb0b05 0x1ec39c838d0726 0xaaa02ec1bb00ba) (w 0x1cc403dc60b03de 0x141446185010782 0xa45d28a4501de 0x17415a81050376)) (q (w 0xfcc25f80168177 0x2914126876b01de 0x224c3b18be107c2 0x5420b89ae802f) (w 0x1d8c44980170473 0x93615a8105037e 0x14043aa85df1681 0x2ec1268229036a)))))) (q (q (q (q (q (w 0x964558405d80ba 0x1740da80bb900e 0x6560ca85c08453 0x140410784d70c4a) (w 0x324c0068b930f2a 0x93612a88c304b2 0x129c12683cd0a61 0x43401984bf09fa)) (q (w 0xf8452280ef07e6 0x224c11c424d8586 0x1c8211ccba50ec6 0x9340d381110fa2) (w 0x8a411c80a507c2 0x6ec0df82b5020a 0x2e41f7411180ba 0x1d8c15e81a70173))) (q (q (w 0x195412f82728453 0x2c2c62b42398ac6 0x55411c827709c6 0xaf412c8b990452) (w 0x8e602e8111037e 0x17415e82591109 0x105a0ddc2390376 0xda11cc1a90736)) (q (w 0x8c15e8c8907f2 0x2a402c8116806f 0xaf401b82738566 0x2e9408882390ec6) (w 0xde0df805d0376 0x5545a381170151 0x2e9415e8763006e 0x17405d805d0376)))) (q (q (q (w 0x6440824037836a 0xdc18d405d856a 0x5f205dc80704b2 0x11ac0c98aa507b2) (w 0x117c1d583b10042 0x1ca424c866b029e 0x158c35181ef0952 0x2bba088c0810cda)) (q (w 0x97c160802b0266 0x201c01b82a3056a 0xefc0be414f8176 0xa8414c85308327) (w 0x201c1b886fa8377 0xefc0fb41bf806e 0x6fc16081bb1302 0x1c5421582b50176))) (q (q (w 0xdc1518703029e 0x1c1c02e82f2829f 0x1bc40a788070de6 0xf438a41bb806e) (w 0xf041c686830bf6 0x53c0dd82870ac6 0xdc37880bb0e26 0xfe01f8ba4807b)) (q (w 0x2ee38981230f95 0xa8c05d82bd04e5 0xfc43782390ec6 0x2a205dc03d006e) (w 0x2a2091c893015a 0x3b40c38b6307aa 0x1bfc15e83f9063a 0x48c15180bb0046))))) (q (q (q (q (w 0xfc43787630472 0x2ba054c037007a 0x1c0401180a9045e 0x21bc11c80bb0246) (w 0xa8c01e803f0ec6 0x1d8c4c44037806e 0x9ec4d788f8807b 0x45a01fc7631126)) (q (w 0x69c13d80530d76 0x8c1174053834a 0xacc22b85230153 0xfc335883509f6) (w 0x2be05588c300ee 0x20dc22b82111071 0x19ac41a40bb8fae 0x2bc41f80bb09f6))) (q (q (w 0x136405580771186 0x54c0aa815111f2 0x1b743b182b5020a 0xdc01f880d007a) (w 0x23e201fc03700a6 0xb0c4d2897b0be2 0x19ec273405387c2 0x207c39582e9085e)) (q (w 0xf1a057c7d708c6 0x20fc2ad81ff0a2a 0x118c15a8105015e 0x95401980370fae) (w 0x1c1439581b90dba 0x13fc05340af806e 0x1a2c057810a81db 0x6a4077800b00a6)))) (q (q (q (w 0x1cac0dc86dd0136 0x2e01b8705007e 0x13ec30988e30b89 0x20da04dc0dd046a) (w 0x230c04d899b0d3a 0x69452280a301ba 0x2c13d88f90352 0x1a2c02987d708c6)) (q (w 0x1cac0dc86dd07c2 0x1c1415a8105007e 0x27f44ae400b806e 0x26e14c828c807f) (w 0x2be0f7820f0b51 0xa02076c03701d9 0xfc4285411787e2 0x1a414781848247))) (q (q (w 0x1a45ef88f880d3 0x1a612c8a8f189a 0xfc4191895710f5 0xf0430582ab03ca) (w 0x1c143a780f7056a 0xfc450d88b4829f 0x81411284fb106a 0x1a4001814f129e)) (q (w 0x1d3c07b82b5057a 0x1c14461825f151e 0xad4091400384b2 0x52441f40699186) (w 0x20c43bc88370056 0x1a427d87d71072 0x3dc00187d7097e 0x97c12c874f151e))))))))) (q (q (q (q (q (q (q (q (w 0xdc38282b5020a 0xa407688c30016 0xf3c31540038016 0x2c00188068053) (w 0x2e5a8873a8007 0x96420d834f05b1 0x40a01bc0030576 0x242415a81050322)) (q (w 0x340e1861b16ea 0xa12034c0070022 0x3b61a78b75057e 0x2ecc2808b0b1731) (w 0x3b402b8b5f0222 0x70c0348c7d00ba 0x1c0088a8f0c36 0x24246498415001a))) (q (q (w 0x41400180370576 0x9544618259056a 0xde1df8536801b 0xa02bc0ef0555) (w 0x176c3a440698576 0x3b6004800f0026 0x5ca088c1b70dc9 0xc32091c43f00e6)) (q (w 0x48c12e801100e6 0xc0c4818d00aa 0x1a400680ed16b2 0xc1ff833880ab) (w 0x15400680ed16b2 0x96c0608a8e80e7 0x20d428080228183 0x1f5c2ef88c300ba)))) (q (q (q (w 0x2a3c626883904a6 0x1cc3bc88310e9e 0xdfc0c282bf08c2 0x2d6402a80ed02e6) (w 0x3403480030182 0x1954450824e80bb 0x109428085630bbe 0xe34540881c8247)) (q (w 0x1740a181230046 0xffc23085170182 0x3b45ac8003057e 0x1542128069001a) (w 0x4444fb405d80e6 0xef425d806d0c06 0x2092060c4250046 0x4ac21285df02fa))) (q (q (w 0xc8428083f7077e 0x1b447541118212 0x44401180c10976 0x311415f827908c2) (w 0xad411d825b030a 0x59c21f8073084a 0x3b402a83ff0a2e 0xc02e800d16b2)) (q (w 0x1561f681d6801b 0x3600181270019 0x20dc3eb8b9f0781 0x8ac583817280bb) (w 0x541e883f680db 0x41c470845d0742 0x2cc4ba8022802b 0x6f4224865280e7))))) (q (q (q (q (w 0xfdc0b983d111f2 0x16422e83a1002a 0x41c49b88df11c2 0x40a00ac003001a) (w 0x8c03981690d5a 0x238402c82b5002a 0x56006800311be 0xcec060c66b0c49)) (q (w 0x2cc27e85010d42 0x23fc12888c3087e 0x1dc15a8105002a 0x3446f88e100b2) (w 0x140406040158006 0x16403b845d1186 0x2ca076c8df11c2 0x16400880ed087e))) (q (q (w 0x161a076c8df11c2 0x96c15f856d0f02 0x11241f440ed81da 0x41407683e30306) (w 0xaec08388df056a 0x94400a8003001a 0x56001800d11c2 0x231433184fb0181)) (q (w 0xe4c5af40c184de 0x3041ae86b50a72 0x440e9876b0512 0xf840bb82591186) (w 0x41415d801516ae 0x16403b8107056a 0x3446f812b11c2 0xdc0be40158006)))) (q (q (q (w 0x31f4215803783a6 0x23dc0e888f91166 0x4ac02c801103a6 0x238449b83e111be) (w 0xa12060c259020e 0x207a076c1d303a2 0x2d8c4b6817d049e 0x158c32a83bd024e)) (q (w 0xc444ba812b04b6 0x237c02c80c100e6 0xefc0558107135e 0x1ce21f88e11592) (w 0xafc46781930a69 0x23e44598c7d0856 0x440e988f703a2 0x237c09588e100b2))) (q (q (w 0x1cc083893707f6 0x2ae001800d002a 0x36c20084b70a61 0x1cc05581d907a2) (w 0x5446f88e100b2 0xc0068107126e 0xe5c1c0407380d2 0x8ec12980b3073a)) (q (w 0x4a42278259047a 0x3741fd8a2d07ee 0x1640588be30022 0x5403488df11c2) (w 0xc0068107126e 0xafc130865e8023 0x164008801500e6 0xc00688df11c2)))))) (q (q (q (q (q (w 0x1f9416887388023 0xaca034c12b071a 0x20fc0de873b161a 0xf8400a80730dda) (w 0x3408388e10022 0xafc03440158006 0xacc46f816902aa 0x23840398011002a)) (q (w 0xad40828003001a 0x3646483f68007 0x4649b8a2d0251 0x245a00ac1010469) (w 0x276405c403f807e 0x44c5f681a700d6 0x22244d2874702a6 0x4ac019803680d3))) (q (q (w 0x2fb43b181550eee 0x93400b403787c2 0x3b200bcaf9122a 0x1284117807383b6) (w 0x245425f81030046 0xda055c1d30ed6 0x55425f804704ee 0x3bc05a80ab0452)) (q (w 0x5c57c8915020e 0x2fb41f087630ed6 0xf0c1188066802f 0x7ac106834500a2) (w 0x134c07c80f30b72 0x324a01bc40b03f6 0xdc43782bb0d82 0x2d40bd800309ba)))) (q (q (q (w 0x70c30d8af9122a 0x230c1f0876317da 0x1dc05187730eee 0x6a4522812b02aa) (w 0x2fb43b58017034a 0xf400bc3e10ec6 0x151c02a403780d2 0x1463608814808f)) (q (w 0x13d400188610a02 0xeb412f86e480ab 0x13dc001881508a2 0x19c2ef886080cf) (w 0xafc432805510ae 0x19e1d58adc80ab 0x142034c49d0f0d 0x2182051c8610006))) (q (q (w 0xc27c850500a2 0x1b9412c8ae480a3 0xc2b1865506c2 0x1a3a055c4f710c2) (w 0x218205cc5d30caa 0x25bc36086e504be 0x205402a870d0006 0x15457080ab8156)) (q (w 0xe4406483c28183 0x15d42e3820701ce 0x80c16782e5008e 0x1574197836b07b6) (w 0x47c25c819d11a6 0x172432a86a3023a 0x21143c284050ac6 0x219402888c30006))))) (q (q (q (q (w 0x1f1c02a870d0156 0x11e0608291056a 0x157419884bf07cd 0x47c4c2819d11a6) (w 0x158c2e486550d46 0xc4228047104e 0x2ac43282b50f8e 0x30414880550e1a)) (q (w 0x6c2038756808f 0x1f1c4228785104e 0x1c340558865056a 0x6e3ef873300aa) (w 0x1f7c00d80d51461 0x1ccc15a87c7008e 0x14cc4b788148037 0x69437281510cc6))) (q (q (w 0x3dc3ab8763006e 0x1f1c399801b01de 0x6e02a870d056a 0xc33e815710cd) (w 0x6e00d80ab10ca 0x1192023c13f0821 0x230a010c01f0042 0x11143954051842e)) (q (w 0x3061c58a4880ab 0x1c52055c0ab106d 0x1b0442c40c98d7e 0xecc22840d59026) (w 0x71c0e2824a81bb 0x1f142ef87cc81cf 0x1f1c22587c881db 0x3e63dd87b50e3e)))) (q (q (q (w 0x11cc080c1eb0ccd 0x1c7c06887bc820b 0x1cfc1c381a2820f 0x41e08387be8223) (w 0x4763ec849d0f69 0x47e427849d0f99 0x19fc23f80ff1089 0x47608e87d681ff)) (q (w 0xbf41a18737076d 0x16bc17687c10f8e 0x115407f41238816 0x109c487812300d2) (w 0x23a44318111023e 0x24420882ed16d2 0x1a620585af0336 0x3fe13a843b0bfd))) (q (q (w 0x114208fc293018a 0x13944614123875a 0x1094095805a824f 0x492094c1150822) (w 0x5343fd412581fa 0x50e2f3881e827f 0x102c326814500d1 0x109416384a280d3)) (q (w 0x4ac29d84bb0ace 0x193421681108293 0x250c41441118816 0x1f545b687e6829f) (w 0x59e55b87d282a3 0x2072048c0910249 0x5f609781258d7e 0x1e4a0c1c14d0649))))))) (q (q (q (q (q (q (w 0x71c0e587850b82 0x205409d8726830b 0x6644c284b08277 0x293412a86da830f) (w 0x63620086fa8313 0x624461419181ee 0x16bc07084ed016a 0x32438240e18816)) (q (w 0x1dec44a40c994de 0x6663c3880b0327 0x6660cc81930fa5 0x7040d1c0a71185) (w 0x140c0d988c2836f 0x13ec0c781b70036 0xf042fd840b0b5e 0x284c21d86208367))) (q (q (w 0x161428184d51186 0x205422d86bf103a 0x6cc405880d0ee2 0x3ec27d8023091e) (w 0x6ce0cc83d713d6 0x1da43ea811d0fa5 0x66615a81990366 0x2b8c0d9c2b71129)) (q (w 0x66615a81990f76 0x102c2d78a171129 0x6dc2008a6e836f 0xafc38041b9856a) (w 0x38407b81b90377 0x21344d188c281c3 0x64420585af0ef6 0x7d2070c0e10fa6)))) (q (q (q (w 0xbac0ea8c091336 0x203c40680d10d7e 0x185c2f581b71036 0x12422a83cf02b2) (w 0x103c33d81c7045a 0x23b4247814508b6 0x3ec13780810d2a 0x14f41b140d181fa)) (q (w 0x25415b81fb07a6 0x202c48785031186 0x20b43ba8821103e 0x195425f80fd01a2) (w 0x3840cc85630d46 0xedc270811481a3 0x244176811d008e 0x1f5c3ea87d3121e))) (q (q (w 0x3443ec87690fca 0x102c32a85af01c2 0x212023c2b50ac6 0x1ef422d82b705e6) (w 0xad43da8ae30f76 0x49c41b4047808e 0xce40b98a8d014e 0x15f41df872b145a)) (q (w 0x20c43bc87f10b36 0xefc61340d184de 0x4ac3958055043a 0x230c04a82b7113a) (w 0x3bc068883f0a06 0x16c425f87d704de 0xf0447885af0d2a 0x1f5c137840b0102))))) (q (q (q (q (w 0x11c0c782b5107a 0xb9c463834a80ab 0x7ec1e981410c6a 0x225404a80e7056e) (w 0x101424783c10bf6 0x38607e80fb01a3 0x1f6426184f502cd 0x2b4a08ec90f0ed2)) (q (w 0xffc0b9898b03c2 0x319415b811d0fce 0x195431d85031186 0x3ec0c785630816) (w 0x1f94077893701fa 0x11c02a80e10df6 0x40202ac19301ee 0x10d42908471041a))) (q (q (w 0x203c40e803509ca 0x20434a826f0ee2 0x81c21d8c0881c3 0x16bc207819b1336) (w 0x23b460186950816 0x1542080c26f0102 0xf94222858301d6 0x384080812b112e)) (q (w 0x3dc38085031186 0x123c0c780fb01fa 0x1fac407881b008e 0xe4402a87710fa6) (w 0x15602a87d304de 0x11c1fa812b0365 0x323a070c0ef00aa 0x45403684250b0a)))) (q (q (q (w 0x38440687011896 0x8ac1fa83f70646 0x15409f80ef01ee 0x64c036c18f008e) (w 0x384094880c81c3 0x156023805500da 0x102c2d7809101a1 0x3ec07b85e9031a)) (q (w 0x1b60c98055008e 0x2e2c068c0f70375 0x204476806d0fa6 0x7e434c40e180aa) (w 0x4ac27a820f01ca 0x11b423b8a330156 0x8ac0818183063a 0x230c15a84a1031e))) (q (q (w 0x1b406887d30a06 0x156023805501c2 0x154036c2b500c1 0x21612a80848157) (w 0x11c02a80ab0061 0x4ea023c501056a 0x15648e894711ea 0x1f3a023c003008d)) (q (w 0x1f1c3e485b70b82 0x6c41b40ab93c2 0x2104272885e8037 0x266c60281c503de) (w 0x23b410780ab04de 0x2ae1e085fb0102 0xe8a068c4450b09 0x1dc20e8075066a)))))) (q (q (q (q (q (w 0x227421e81e10882 0x1b44068871f02de 0x131c43c84d5067e 0x83c3e289e10d26) (w 0xf042fd840b0b5e 0x2ac0a683d713d6 0x10c0c782b5008e 0x1b8c62084f080eb)) (q (w 0x1cc443c844501a2 0x4ac09881ef1202 0x1d4137899b180a 0x17ec04088ed041e) (w 0xad402380ab0782 0x34438f40758036 0x2c9c349889d09aa 0x83c0c782b50f8a))) (q (q (w 0xfc40f780d481c3 0x384137899b180a 0x102c2d7820f00ea 0xf042fd808111da) (w 0xad4023801b0156 0xbac0ac861880eb 0x23c04480c504d2 0x1e1c4bf89510466)) (q (w 0x2b8c277869302f6 0x1f143b281070f7a 0xf042d8820f031e 0x38602382b50006) (w 0x266c4bf89791809 0xc03a80e104de 0x17ec2d880ab0ade 0xad404083c111da)))) (q (q (q (w 0x1d600d820f008e 0x11140688bb50841 0x1a8415a81028157 0x230c03a804701c3) (w 0x231408f895081d7 0x1d940c784ef0f0e 0x6c15a8ae30f7a 0x1d607588c300ea)) (q (w 0x20a2080c20f0c91 0x223a083c86d0d7e 0x4761e085fb161e 0x104446282a50c91) (w 0x11c03a811d023f 0x3ac461801b041e 0x141404240758006 0x1a840368102810b))) (q (q (w 0x13ba075c2b5008e 0x3ac03a818f010a 0xafc42e4085856a 0x1c2c26b814901d7) (w 0x158c358804710be 0xbc208ec0810d2a 0x49e292852107b2 0xf4c322811d08de)) (q (w 0x20434a80fd01ee 0x614137813d028a 0x47604088ed1716 0xbc432181f30001) (w 0x11bc292852107b2 0x9bc08e88590f12 0x11c040869511da 0x40c09e8141028a))))) (q (q (q (q (w 0x21400d86a1056a 0xd94262411d808e 0x17e439f89ff0592 0x1ac432a86350862) (w 0x20841eb89eb0ac6 0x1f40c4412989ae 0x4a41e980fd0606 0x157c3ba84d70d1a)) (q (w 0x50408e888f143e 0x1d4053801b028a 0x102c2d785630d06 0x159203ec047010a) (w 0x1684075853b096a 0x210442f870b05c6 0x190c093846f10b2 0x71c10983b70002))) (q (q (w 0x19ec137840f045a 0x1a8c15a84050206 0x3ae04086950ac6 0x47641286bf10bd) (w 0x10c44ff89ad0131 0x26607481eb0b7a 0x26402580490989 0x135c35f868d1042)) (q (w 0x27ac2b186830caa 0x102c2d7819b07ae 0xafc2ef887281d3 0x6c0c280e90e2a) (w 0x3f407d80a70482 0x474083841101ee 0x3ec07e80f701d6 0x6c350807d0822)))) (q (q (q (w 0x11c0428075014e 0xdd412984f080fb 0x34622280d10842 0x4ac023818f12ce) (w 0x27fc1b6802681d7 0xcfc21284c10e7e 0xe14211841f064e 0x14841df848507b2)) (q (w 0x1954137846f0a4a 0x20434a866d0ac6 0xad408183d713d6 0x9e095818f029a) (w 0x3ac01380d1115d 0x4ac02386a1031e 0x95401686da804f 0x19540a28027143e))) (q (q (w 0xaec24440278ac6 0x49c237802d8e16 0x71c10980010c86 0x1014081826f081e) (w 0x3460408695056a 0x190c17581ad024d 0x115400082970c2e 0x8b40e382130a42)) (q (w 0x19ec137840f08de 0x3ec20580810d2a 0x202a000c41101fa 0x94c5cc40eb8d82) (w 0x102c32680eb1402 0x20a4034881681d7 0x20ac13583bf01d6 0xac2828023046a)))))))) (q (q (q (q (q (w 0x3dc068802d0002 0x104407780fb01fa 0x27ac03e856f004e 0x1a8415a808507ae) (w 0x1d4053801b008e 0xafc15e86b68003 0x60018000804f 0xc4571402d89fe)) (q (w 0x1dec5cd82ac80d3 0x49c335847080eb 0x39c1e986670c8a 0x1a5425e813d032e) (w 0x3f420283c10bf6 0x9bc00084fd00ea 0xb4461808111da 0x16aa03ec2b5008e))) (q (q (w 0x13f403e82b71736 0x23b44618001056a 0x1f6023802d0102 0xad40a289790b55) (w 0x11c04088ed1186 0x103c12185aa810b 0x230c03e80850336 0x204476840b0b5e)) (q (w 0xb2c45a407d805a 0x13f403a8813010b 0x23b4095848d0ef6 0x1d61e085fb0102) (w 0x22ac54681730e01 0x8ac17d8115084a 0xadc20880f70206 0x65c33540d180ea)))) (q (q (q (w 0x49e023888f01d7 0x25e409380850559 0x23b415a8145111e 0x11c1e085fb0102) (w 0x49e0be880a810b 0x206a082c1cb0209 0x2e6c09384970952 0x2043368813102e)) (q (w 0x22408284fd056e 0x10440cd80fb01fa 0xad403e80d1010a 0x16bc4618001097a) (w 0x346023802d0816 0x11c15a80750109 0xadc27e880c80eb 0x4068807d00ea))) (q (q (w 0x27fa03ac02d1186 0x13f43dd8b270e22 0x230c0c7812b15c6 0xadc27e87ba80fb) (w 0x195431d807d010b 0x1f2446185630816 0x10940b8407d856a 0xb403e87be81a3)) (q (w 0xc15a80750002 0x1a2016c4f90003 0x2ac42f4069856a 0x7bc420896709ca) (w 0x51460281c512f2 0xad44cd826f0256 0x204476820f031e 0xf5c4f583c10bf6))))) (q (q (q (q (w 0x17dc4124075808e 0x1f60958197091a 0x63c15a810302f1 0x1f420585af0f3e) (w 0x11c1078075028a 0x11c350811f09ee 0x2c9a03ac8c3041e 0x63c15a899909ee)) (q (w 0x132c3e7407d9186 0x1c7c31a80ab0692 0x5140a08ae307a6 0x1d943e0812b0262) (w 0x1a4c1b485630caa 0xf5c4f5820f0f8a 0x1bba082c047056a 0x1f40f88105056e))) (q (q (w 0x27841e088ad0bf6 0x1d43e288c3041e 0x1a203ec2b5008e 0x66a034c07d00ea) (w 0x16bc062829301fe 0x102c46289510822 0x1d43b2807d00d2 0xad400d802d1186)) (q (w 0x13cc000402d8002 0x2bc461402d805a 0x6c05380698782 0xb441a82b50f7e) (w 0xc00084f3008e 0xb6282898b0003 0x3f407d80290629 0x9c413380bc8053)))) (q (q (q (w 0x23b418182ad011e 0x1f9432481910102 0x1f644c1893b095a 0x7bc040866d0fbe) (w 0x11c3ee82b50f6a 0x1f9c015869a80eb 0x1f5c08187d50d7e 0x1f7421986d30d42)) (q (w 0x1d415a87b5008e 0x43f0802d1186 0x3194335402d8006 0xb43ee818f09ee) (w 0xad400087b5008e 0x3192016c02d12d6 0x63c075819b09fa 0x102c2d7802d0fba))) (w 0x415a87b5008e 0x8f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12482732063),(1,33),(2,131953945624688),(3,12081004679),(5,1135043456009134108),(6,981893580485443699),(8,116562327077014),(10,1035941174261735538),(11,837756952402600033),(12,1062182780431424849697411686425),(13,1917034),(16,517972787932028935),(17,121510666289266),(18,2292172283452076112097323186913311),(19,16711540760),(20,193140409412957761349448032266),(21,1139542662825025650),(22,15704997919),(23,8486448143088510779542),(24,120408737988662),(25,12483715218),(26,9298276019114752237646),(27,10671595665),(28,911200039874400415334211051617),(30,87421711687776),(31,66195588471883872850862218),(32,111830250518345513156714546),(33,14698537099),(34,120410617741466),(35,837695371361902615),(39,1080984316958097520),(40,102815948431406),(41,102815008694368),(42,1032512722525215793708379258939),(43,170434436194342),(45,120960977158258),(46,1053944573828915214),(47,9335169525961721217139),(48,12214755382),(49,120407999996018),(50,106665178554522),(51,13577348635934461796431),(52,783685165947248695),(53,94018043199622),(54,942134),(55,8633859946850014077069),(56,995408227322675336),(57,76171477094560799264915570),(60,156546506101198065766588267816342144671770),(61,1950115267191627798),(64,420),(66,71031106760422514839773210),(72,10551893424771143294983),(76,32154429971679019530210918059777461275238670090246),(77,100067571810419),(78,9297870667658014490654),(79,6715330995445109481526),(81,1080992567254663265),(83,15704907872),(84,9335169513865214099570),(85,109417121713999877736587306),(88,14698143891),(91,120407194755214),(92,1292601819041890333),(93,70729023199253961954942993),(94,264949393471234821048244518918),(95,3189387694595821976845597281388481575662043151),(96,896306371543924375888534757391),(97,16644415640),(100,623987672972300063407083814935),(101,8855473083357954695207),(102,8117409665628616474739),(103,981898528287678579),(104,106394327558638330830045216),(105,193528878342176),(106,8855473096551423549472),(107,131952066846832),(108,8634062628076712550547),(110,62128917127200),(112,1053968771340255346),(113,8080511661237051899962),(114,1288047087694594070),(115,166029410197518),(116,19914353759033870786507724011041673381374008115206),(117,3800277003004276858903),(118,1117019163639816246),(120,450639494108667310295430193177),(122,106665178554525),(124,39881586467482248629499642078407606304),(128,58827831894054),(129,1017933924792713330),(131,9298239996914467348512),(133,12080783456),(135,873796744135131270),(136,29319808788878137319702543),(138,6510313504),(139,69519949675059811975553046),(140,4243233054552072863763),(141,563012083009683516),(142,9298194960917522554912),(144,8486430115494854254634),(145,53331615809553),(146,9298086808005273829408),(150,1012721392360838498943123038222),(151,1139547609553813618),(153,129207449108594),(154,2332742053813671624023010051375133),(156,1053968771340189810),(161,8634058124470977789978),(163,14942272559708702466054),(165,114907354636395),(167,39881586497198852799296118438804840474),(168,76170370253860637745037344),(171,139096341880864),(174,1925166),(179,8855364999164914704442),(184,106394327382977051152007200),(185,13691797657),(186,583966414772609378673503750622413647503383),(187,139100771524753),(192,60149737269758787654810196241998233606),(195,106394327545140724812750880),(202,37783101313565410608930858),(205,1288047087694594062),(206,193520556802080),(207,9335092926828998901894),(208,9298276038360434098290),(209,15704260654),(213,1695790),(215,111611101790347),(216,1396198901304148006),(230,1585320401323032608),(231,873792345753075846),(232,873796743799586950),(233,124804368777350),(235,14905419600110310195234),(239,542281209981927381693565763615),(240,1139532216458084546),(241,12550791327),(245,1841990940500246534),(246,136900943003678),(254,126456052433063),(256,4612203994514123972650),(260,120407194738827),(261,12550619250),(264,37783101309046414865981457),(266,56628540203050),(268,114905475416096),(269,94015156838447),(273,129205166907531),(275,2914833287466285522969),(277,14698569842),(279,1139547059931775090),(281,1414190210337841178),(283,7158178969948368552070),(287,106394770266998495117058080),(309,8338874179505261527154),(315,76170370132296434296004624),(319,102816485367922),(321,1504246261309063182),(325,8855491060922825105507),(343,139104597442794),(346,183),(347,355810211233259546),(348,9297870661063897899023),(354,119852942180384),(358,11585037196439035723823),(368,131952939311216),(375,5829855727215828008986),(377,1187886),(385,17594266599438),(386,37783101309056312617992209),(388,871582331249684748320582844448),(391,12550619289),(398,16711778498),(402,1139547609620824178),(404,1053963273782313099),(409,14832771266),(413,124255217016946),(414,8154397743114857177230),(423,12081062060),(424,9335038905077705801922),(425,1135007167762841632),(426,15906685155),(427,131948911902736),(429,1058466323049701515),(430,134155586650226),(431,8634062628074497851506),(439,1396198905330753591),(445,1135026963468754974),(455,4464621029226963394592),(456,3691397142),(457,991348),(458,12081029255),(460,711654512695975969),(463,255045873156951779398740230154),(471,16711835852),(476,37783101309056312685494304),(478,131955220938833),(480,432),(482,194621209362531),(483,1139544860774793372),(484,120409543893151),(487,1769933346462318598),(491,416),(496,10671497351),(504,1035927976296177703),(506,120406859235442),(513,8043622688235273306268),(517,428),(518,424),(520,17594266632214),(521,1035943376841785478),(522,98967590518814),(525,1474731),(536,15053106169082507141192),(537,463901001343295505),(539,37783101309053013345296398),(543,11543978119),(545,1466539),(547,2039979),(550,7584153680),(552,6510215200),(555,132506856144992),(556,12322861933837510909966),(558,113810125037703),(562,517972787932479526),(563,66528239034471),(565,30226244894692669781499910),(572,15052993577442286829597),(574,1058466873409265803),(579,100063209275446),(589,124252666609715),(590,2028481148238765635681188743208983),(605,563016481593196636),(607,63225878470678),(613,123323420671525002857275424),(615,1117009269914534038),(617,15052993577442152669216),(623,113810125045895),(625,16980582641),(647,1103481976277581939),(648,202317723697256),(649,202317723697232),(652,76473450475213952392740979),(657,1139547611030438002),(660,134704335839346),(661,66526963695648),(662,1139547610090717298),(665,13892837511),(667,124258908258418),(672,986375739971518560),(673,13651153627726985224245),(674,113261778444366),(678,139104933027954),(679,136904366006386),(681,139104664330354),(682,7158178972145177116786),(683,62265066808017147323080719),(689,413),(691,1711436585663037500),(692,120410080493682),(696,139103993299117),(699,14020088509751939129436),(701,8855364983771751915550),(711,563013732679901276),(723,139103389261938),(725,1396179110363324454),(727,3514655),(728,3547451),(730,481935743771099215),(731,8633913996085943459883),(744,856730678146176996341057290266),(750,3547423),(751,8121098343),(752,1360143716006092814),(754,13097638680886774136866),(765,3547439),(768,3383607),(771,68725987049504),(773,3547447),(774,10671571091),(777,623992510003987374281532899375),(778,13208332681418425950255),(786,1035908187906162790),(790,76170370064718250629636177),(791,11437499296285878313007),(792,1080944184179867760),(793,1360130521329614865),(796,3481935),(797,3514703),(798,4612194978516896579613),(803,3383643),(804,3154460710),(806,3514715),(808,6715326495144419672203),(820,3383655),(821,56628540203022),(822,3449191),(823,3481959),(826,62129386938385),(827,9187577556224219463794),(828,7505115550093174195750185911320626),(830,68725986557981),(836,3481969),(837,120407194738784),(838,13577312604388663763017),(839,1585335794820972573),(840,711647911263723535),(841,517973337956999210),(842,3449203),(843,927828394320977935),(844,896344759624742151614636867626),(847,139102986346610),(848,15705358563),(853,8486322008206566809616),(858,1139547610090455154),(860,7637699726526800527495),(863,68725987041312),(864,62128917176352),(865,9298086840444423774240),(891,13577884589031882063902),(894,102815948316811),(909,134155586986098),(916,66528037625936),(923,409868250168680467),(927,53332488618016),(944,139104932823221),(947,4169450606599229530144),(949,837749804301860922),(953,927821796849270862),(955,981864992377716826),(957,355810211233259542),(959,1053945129088696492),(961,1053962723153895571),(965,113261777895440),(974,113810125045905),(976,16376160370),(978,13577348635934461796369),(980,11142481991648770646054),(984,139104932954226),(1045,139104932823154),(1066,120960977551474),(1069,563012631691485213),(1083,196819561537571),(1087,1117019159009239136),(1088,3449209),(1089,842273197957398643),(1094,113648177664750485859344414),(1098,1892398),(1100,1855545175393804320),(1101,91282533493061179851268110),(1105,8855148803293056737310),(1108,7342811701979354568379362254905374),(1110,58830449360938),(1113,124259512238194),(1115,132503701987442),(1118,1589839395522699344),(1120,12322934001327489499150),(1121,1425454),(1122,481917599077490714),(1123,1360145915297783822),(1125,932354533937168400),(1126,9298140900133432082528),(1132,842273197487636595),(1133,139100771680409),(1135,10671571097),(1136,10671562894),(1139,55011991514685236757053486),(1140,3514721),(1141,1135039063197065312),(1142,3449143),(1144,819742003801358386),(1147,1134987379708313724),(1148,80273610948704),(1151,16980345005),(1154,3481903),(1156,102266662387770),(1162,819735405792378934),(1164,238047421841422),(1166,3416445),(1167,113812004135051),(1171,102815881175164),(1172,8043483057952845250653),(1175,102815008759955),(1176,9298140884735168348190),(1178,4243233067197262110767),(1180,96217938968711),(1181,108203325485551235583762470),(1182,124257364500594),(1183,911200040096166714914433204321),(1188,107212048482320),(1189,10551749296938616569873),(1190,102816485163122),(1194,69823841890955329526816882),(1196,9298212975317508284491),(1197,8633787858466026315806),(1200,1080977169931051089),(1202,931007081019862663705517760542),(1204,1135043460707532914),(1205,1974318),(1206,138553096110173),(1210,120406120915058),(1211,1135026963334570077),(1212,8486484158686758821927),(1213,716157561896435770),(1216,12550840474),(1217,7261682063565781206096727329161263),(1218,1585335794821455904),(1219,14831853600),(1221,1080977172749303840),(1223,6862832853051513225232),(1229,4243233054552609906714),(1230,106390084321065885076414496),(1232,139100771745964),(1234,12550660243),(1238,12987016787981905428497),(1240,911198831170329092485899100250),(1244,132503365402640),(1245,1585329197751590944),(1248,12550660235),(1252,8043600124599484022813),(1256,1053962723153666195),(1263,119857438842995),(1264,8634112154473641828406),(1265,3481963),(1269,3416427),(1270,11745353863),(1273,1139544862251368620),(1275,8855491084563197567006),(1279,12987016787981905813536),(1281,563003285104230429),(1286,1657393389933256784),(1302,14094508182),(1304,120409074057373),(1305,120410617782426),(1307,102815747006621),(1308,8043586647342552670351),(1313,8634067138824709456076),(1314,113810125013137),(1316,13356005721448725102666),(1325,120407194837134),(1328,106390084321065885076029457),(1335,8043600154838469697559),(1341,76171182126839191988600874),(1343,13208413754460270772294),(1349,9150665990447714394144),(1350,1058466873409683661),(1351,12081004640),(1354,986403780672577675),(1355,8080606234080112173199),(1357,1117024662808625184),(1358,10671538315),(1360,927828391099752463),(1361,10551893412126692425745),(1362,1693419988130340967),(1363,8855364983772758269967),(1365,132503232036894),(1368,136900741677086),(1373,139102986543307),(1382,10671472775),(1389,16979435613),(1392,16644472984),(1396,114852565094406983399596124),(1399,16980345013),(1402,127007687123079),(1403,14094483479),(1412,8634112156672665083962),(1415,11142315362309506523183),(1418,986403780672577695),(1422,8855364996965891448886),(1425,100067639132214),(1426,120409073991837),(1429,120960977551507),(1436,12550750355),(1437,11543978038),(1439,87421443252359),(1443,120407194837127),(1449,9298276032309361516649),(1456,100949475383917387656323089),(1458,8486430100651850752134),(1461,139104395952301),(1462,563003285842821152),(1466,15235186860),(1471,990912328102273181),(1474,120410617364555),(1477,1396179110363324438),(1484,113261778665550),(1485,8486430115490425069607),(1497,126455918198886),(1520,932347937874485393),(1547,9298276025712023183453),(1557,9298140877039728304144),(1583,108203104088588605979025455),(1586,7600896314764337471503),(1587,1139544862251368629),(1606,9298275991627162722397),(1614,9298240005716868702286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577457 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x22c0cd804d1181 0xb4023815c809b 0x1d627e802c808f 0xc0c03a8c6502b9) (w 0x4016818f008e 0x15440e40018006 0xf3c2dd402d9016 0x263c0d34047812e)) (q (w 0x230a02ac0010e8a 0x17ec3aa8255161e 0xe0c05a80550782 0x1e7400084fd0eae) (w 0x16a02ac5010256 0x109439f405b930e 0x1d7c27a89f680eb 0x22e28080e080fb))) (q (q (w 0x1d142808b0f0ea9 0x6c1e085fb0002 0x14043ee40978356 0xf0430582ab03de) (w 0x2be52280ef0356 0x11fc1e282330bc9 0x79c02588ad098a 0x231c324801f008e)) (q (w 0x724132826d161e 0x2bc4cd820f118a 0xe0c00081ab012e 0x27ac1e085b10bf6) (w 0x6c02a80b507ae 0x4d4122401f89fa 0x6ac10780ab0e2e 0xf5c4f583c10bf6)))) (q (q (q (w 0x1d14095873d0ea2 0x11bc02040478002 0x1bda020c7551152 0xb3402084f500fa) (w 0x9bc023875f0356 0x158c34183c10b62 0xf5c4f580810d2a 0x16c00d80010e8a)) (q (w 0x43a784fd0256 0x228c2284041803e 0x22c4cd88c304ae 0x1d3c27e801b0082) (w 0x10600f80010e8a 0x382023c53301c5 0x1daa025c50109fa 0x11c0d380ad0162))) (q (q (w 0xdbc0d240478086 0x11c02ac99b0256 0x230c00d83c10c16 0x10402584fd0a0a) (w 0x1cfc56d85128083 0x158c34188a30eb2 0x83c10a8754808f 0x427b80468097)) (q (w 0x16e1bd8114808f 0x7c000874f008e 0x298442f40478082 0x1f60f786ab0196) (w 0x24ec045c4f70fc1 0x11aa04bc7dd0fca 0x26b444c8021084e 0x25c27187e10492))))) (q (q (q (q (w 0x1f7430a84930656 0xe0c15a8b091306 0x17ec20588e90ac6 0x1f543ec80810cda) (w 0x182c46180550da6 0x1543eb85010782 0x182c28288c30036 0xed404540218782)) (q (w 0x1f5c369802102a2 0x230c27e801b00aa 0x7c1e0860b0a0a 0x9aa00fc0470082) (w 0x69c0d4833b07e6 0x8403b889a8043 0xad428288c30d42 0x13f402383c10bf6))) (q (q (w 0x37c019401f803e 0x7a010c6b50a5a 0x1e74068401f8a02 0x10615a81631656) (w 0x1d0c02085331229 0x10602182b50002 0xcfc45689e10061 0x6c20588e90082)) (q (w 0x13f428288c30b6e 0x7c27b8501056a 0x24d420482d28083 0x11e1e085b104d2) (w 0x75c1cf81470231 0x131c26d8347008e 0x1d943e089e10d26 0x7c40f483d713d6)))) (q (q (q (w 0x8407640478f8a 0x652045c2b50f92 0x11c04587cf09ae 0x141446185b70202) (w 0x1f1427e801b0d42 0xad43e487bd0f6a 0x7c02084f70a02 0x1ca4558875c803f)) (q (w 0x10639f842511fe 0x1d1427f862f1185 0x1d5400083c10c16 0x1d8448440478002) (w 0x27fc3f2842511fe 0x1f743f081670e52 0x22e20588e90fa6 0x230c5cd86c10195))) (q (q (w 0x182c04585ab09fe 0x22e00f82b50782 0x3bc0d289390a81 0x16ac1f888c30722) (w 0x1f5c13783c10c16 0x22e02382b50116 0x25e312862f0ed5 0x2ae5a383e10d85)) (q (w 0x82423e83bd00e9 0x2c4055809680eb 0x22c03a83c10c16 0x13fc461801f008e) (w 0x16ac1f8815c808f 0x1f5c1e0860b056a 0x24c2023c4f3008e 0x1d543ac857b0082)))))) (q (q (q (q (q (w 0x692020c0010e9e 0x277c04b810d16ca 0x262a045c3c10c16 0x3bc1e0860b1716) (w 0x13fc461808b153a 0x3bc25f40418082 0x7c02380408117 0xdec39f404189e6)) (q (w 0x13ec02040478af6 0x25e36087588083 0x22c54e40ad8e96 0x2d602a88c2815f) (w 0x27b41df808b0825 0x15423788c30a4a 0x182c3e9881304de 0x2b404086950782))) (q (q (w 0x2bc318408b8002 0x230c4f686c101ae 0x182c045898b00aa 0x10400d80ad0782) (w 0x402045c001003e 0x1f5c05388c307e2 0x104045801b056a 0x182c02a88948117)) (q (w 0x262c00080ad0782 0x7c020801b0116 0x2be00080ac8117 0x1d3c3eb80a70169) (w 0x41e0860b0116 0x25aa045c0410036 0x6c00087450096 0x2d622884568097)))) (q (q (q (w 0x185405a83891135 0x17ec15a84f91186 0x1f4c040866d0782 0x25aa05acb090fba) (w 0x6c02580b500aa 0x7c27a83c10c16 0x1d3a020c08b0082 0x7c025c74b012e)) (q (w 0x206a02ac4f30002 0x7c40988170bbe 0x18c44ba8acc8117 0x23a403a89bb009e) (w 0xb84117404f8816 0x25c0338bb2812f 0x13c011869f11fe 0x19e2b18683003e))) (q (q (w 0x27fc3d2827712d9 0xef400b8734816b 0x20a44368b6d10b6 0x2db442f40cb8fc2) (w 0x32c1d580b5104a 0x10400f804f00ce 0x1a0c20588e900aa 0x22c545808b0ac6)) (q (w 0x1a2c1de844c80cf 0x23fc547408b9072 0x2d604580230d3e 0x233401e86750db9) (w 0x21fc05a808b1072 0x7c0338839101a 0x1ec2033c0550082 0x74a010c02106aa))))) (q (q (q (q (w 0x1d408180b10156 0xaf42a2408b856a 0x202c5b683bd0157 0x13c045c81d0116) (w 0x10402a80670042 0x1f4412404f803e 0x5c043866b0492 0x32c4ff896d04ee)) (q (w 0x17ec20588e9056a 0x7c045804f0782 0x8427f88c300aa 0x2332027c04100ce) (w 0xfc43d4803d0d16 0x230c010804f101a 0x19c1e084ff0bf6 0x154020801f056a))) (q (q (w 0x290a010c4f309f6 0x8ac350895501a6 0xad420588e90206 0x104010801f015e) (w 0x1b0447f8b98809f 0xac01188ff012e 0x148c00f804f00ab 0x172033c0410042)) (q (w 0x42c46186dd010e 0xac03380a7101a 0xae010801f0082 0xb45b680170779) (w 0xf5c3e9881d1016 0xb43608106805b 0x7c0278001015a 0x184a016c02b0042)))) (q (q (q (w 0x2ec36e868b007a 0x29c406883f1186 0x4015802d0e9e 0x2eca015c021003e) (w 0xaec27c890900d2 0x13d4070402d84b6 0xb427180a8807b 0xb600d803d09ea)) (q (w 0x1d7c01e86bf0e99 0xcc09c403d8002 0xb401e89d109ea 0x104010802b08ae) (w 0x5c11f4033803e 0x13e4bb8114802f 0xf420588e9002e 0xac0198457005a))) (q (q (w 0x5e020801f0042 0x109447f8aef1645 0x7c3df8b1d0e7e 0x2452010c2b5002e) (w 0x1c7c5a381550c1a 0x1eec3df863d00ea 0x1ef2015c2b50f92 0x1f3c015802d96da)) (q (w 0x2c7400087430042 0x7c00b82b50f7e 0xeb44dc402189e6 0x5c036402b856a) (w 0x148c01880548067 0x1b4201ec2b50f7e 0x2d1c473809f0422 0xad43dd89d114b6))))))) (q (q (q (q (q (q (w 0x10ac45e89fe8083 0x3e402087bd00ab 0x1f2458e803d0f9e 0x1d0c3dd87bf0f6a) (w 0x600d82b50002 0x23a459d80d3045d 0x1efc271825b0816 0xc201ec001056a)) (q (w 0x10615a80170066 0x1043de802b16d9 0x1f3c00087bb0f7e 0x7c0108033007a) (w 0x1782000c2b5002e 0x1c9c3638731010e 0xefc5c288ac802f 0x7e04086950a4a))) (q (q (w 0x230a010c24103f9 0x904059402b8442 0xf610f88c28067 0x230a020c2410a0d) (w 0x904037405d872a 0x1a6120877e80cf 0x230a036c2410a31 0x78c461406f846e)) (q (w 0x22e0f688c280eb 0x2013c0271185 0xc4c57b40018006 0x180433482ab0c2a) (w 0x126c153409783de 0x20ac1928022813f 0x2a6023874e814f 0xf041c9860b013d)))) (q (q (q (w 0x2b61458858813f 0x1e840e981d106b9 0x960128766815f 0x2072016c02d0f9d) (w 0x2c640687270cfa 0x2059c2c30001 0x14402f4005800a 0x143c4f9405f8002)) (q (w 0x17c46c82d91672 0x4b423c405f8002 0x17a05ac9ff0716 0xcfc5bf40bb82ba) (w 0x135c25d84c5084a 0x7c237885d10be 0x57c51882630cf2 0x20434a840d13c6))) (q (q (w 0x804439401f8002 0x1e4c05a40cb90ba 0x29fc24187cf0ebe 0x1a4c1008699115a) (w 0x17742b1865508de 0x10344f1866f0782 0x18f440940b581ba 0x2d605a80d190be)) (q (w 0x280c45683870259 0x1d6443680ad0996 0x1f243c48849102e 0x17742b18655016a) (w 0x32c43540b58782 0x34e17983988197 0x7c00580cb016a 0x6ac102801b0346))))) (q (q (q (q (w 0x20d44758692803f 0x35e5928000816b 0x158c34184a9127d 0x1a3c43640d181a2) (w 0x3462b1865501a2 0x206c4358c8d13fd 0x35c00580d301a2 0x158c32a81a30356)) (q (w 0x2e0ae80bb003e 0x268200fc1b5004d 0x1cc2013c001057a 0x34610088130c7a) (w 0x9a069c4470015 0x207206fc00111b2 0x34606880e18d82 0xae2071c2dd0001))) (q (q (w 0x262076c81d05e6 0x1c7c396809981f6 0x203c04c40f9803a 0x7407c863d0f76) (w 0xecc50187308133 0x12426b80990d1a 0x1a0c32a80d1038e 0x2a8c1ab40498ac6)) (q (w 0x10440768049102e 0x37c071812b0336 0x7c0d580d301ae 0x1774045801b0346) (w 0x2e005815d0782 0x200fc0b5106d 0xac000404984fe 0x2662aa80008057)))) (q (q (q (w 0x205ac16d0001 0x57c00040d182d6 0x35e0b4800081a7 0x206fc1650001) (w 0x56c00040ed85aa 0x3fe0a9800081f3 0x2080c1610001 0xb6c000410385b2)) (q (w 0x1460288000820b 0x201ec03d0001 0x236c0004107925e 0x43611180008217) (w 0x208cca950001 0x194000411f9382 0x49e059897a80cb 0x2094c9a50001))) (q (q (w 0xd6c000412d9302 0x3d607a80008263 0x209ac4030001 0x36400041399106) (w 0x4ee1e4800081b3 0x209eca370001 0x1a4000413f924e 0x5063c1800080d3)) (q (w 0x20a2c8b70001 0x82c0004147962a 0x53649e80008293 0x20a8c94d0001) (w 0x1bc000406d80da 0x54e187800080df 0x2066c0cd0001 0x5dc000415597c2)))))) (q (q (q (q (q (w 0x1d603a800082b3 0x6020adc91f0001 0x2cc05f415f8166 0x2fe37e80008167) (w 0x201fc03f0001 0x2784292400180a6 0x14e07d80c5018e 0x6ac45980ed06bd)) (q (w 0x2c0ae86a1007a 0x3161158968807b 0x31e4098aa51035 0x1a8c06386c10345) (w 0x1c6c19285390ac6 0x2c0ae86a1000a 0x26ec06340ed8356 0xd42063c6550d46))) (q (q (w 0x28b400881e11576 0xbbc36080b082c3 0x38c09580d30802 0x1a840028031018a) (w 0x6ac01e800b02ba 0x25ac15a800301da 0x30ac57486ec8017 0x2094182885e807b)) (q (w 0x8fa01cc039007a 0xc2b1865505e6 0x8140d5815d003e 0x7e071800b0176) (w 0xb201ec15100b9 0xf4037402d963a 0xac350801f029a 0x5740d1401f81c6)))) (q (q (q (w 0xbcc01c814e8057 0xe62b186b10d06 0x21ac40d8c1713fd 0x6c02f80470072) (w 0x5742b186550256 0xe6005801f0356 0x14e40028563018d 0xe400580230b06)) (q (w 0x5d42e8403d8356 0x21dc074882f103a 0x19bc205864d0952 0x104407e80fb081a) (w 0x1e3c074887280bb 0x104407e80fb00ba 0x11c016811d0146 0xe40ae8005007a))) (q (q (w 0x6ac00f812b0016 0x9a00fc02b0006 0x20a2013c0e300a2 0x1eea01cc80b0d82) (w 0x7a01ec0f701e2 0x1e43804027804e 0x100422886f30e0e 0x39401c803d00c2)) (q (w 0x22c1e085dd0256 0x6ac013812f0356 0x57a00fc01f0016 0x11bc02680910e6e) (w 0x217c433881d12b2 0x17740ae886d105e 0x278c205863b0782 0xb432a8187081a))))) (q (q (q (q (w 0x1b6a013c0470ac6 0xe6405812305e6 0x1401c898501c1 0x6ac01385630caa) (w 0xac001800b003e 0x2e03a82b512d6 0x16bc0cd801d0821 0x2d4312401d8816)) (q (w 0x2254005401f81a2 0x18ec141880c8017 0xfc2013c40b0e7e 0x412015c97900fa) (w 0x10cc37540398886 0x317a01ec75d10ba 0x11e42f886716a6 0x1f3a01cc0390271))) (q (q (w 0x10cc3764047808e 0x1363e7875f10be 0x16bc18180eb0335 0x4b401c40518816) (w 0x1a414e8c668073 0xcac014405d83ba 0x1034482824680bf 0x1e627e881280df)) (q (w 0x2a9c01a84671035 0xadc03c82bd09fa 0x13cc20585af0336 0x1e600580390256) (w 0x1e43ac82bd12c9 0x1e627985630d46 0xadc03c84fd0f15 0x4ac20585af1296)))) (q (q (q (w 0x1d5203ec00b0072 0x1f43a181390436 0x1c0203cc00b00f2 0x252c27e86d902b2) (w 0x102c20885af01ee 0xe4095800b056e 0x15c420a407d80f2 0x27fc3ae8425057a)) (q (w 0x13cc3ac874f02ae 0x102c47484fd0e96 0x21203cc07900fa 0xe400587430256) (w 0x8435c407980f2 0x47441a40218076 0x1c2c010801f00fb 0x252c15b88130dc6))) (q (q (w 0x1dc20880f701de 0x2c20585af0336 0x17c24b401f8256 0x19bc3c480ad0c2a) (w 0x1bca042c1ef081a 0x119425580290802 0x7bc07b801b18be 0x120425680bc8053)) (q (w 0x317c49d80cb0a86 0xa4023801b08de 0x103433784f7010a 0x1a54029801d056e) (w 0x66c04484110102 0x7bc095840b0b5e 0x2c01c8079003e 0x317c02f8464803b)))))))) (q (q (q (q (q (q (q (w 0x7bc00e88150ee2 0xadc206866f003e 0x16bc0cd80890822 0xe409580790816) (w 0x19ac3aa401d8016 0xe8a00fc00b003a 0xcfc00f80770296 0x278c27b87591492)) (q (w 0xc4c3af895b081a 0x7bc03c875708ca 0xa6005801d0eaa 0x2c335825f0d21) (w 0x1d64060801e808f 0x278c014874b008e 0x11943af895b081a 0x1d540f780790eae))) (q (q (w 0x1c2a00ec00b003a 0x26a00fc6e302b2 0x1922014c06d01b6 0xa402e8139040a) (w 0x3dc00f804783de 0x177409584111296 0x1d5200fc00b0782 0xe400e801f008e)) (q (w 0x7603080790016 0x2c02e841b0271 0x7c27a801c803f 0x7200fc01d09f6) (w 0x814037403989f6 0x16bc0cd812b01c6 0x14e005840b008f 0x14c34b80950155)))) (q (q (q (w 0x334393405f8016 0x1b6212812b02fe 0x7ac55080dd0861 0x224036841101f6) (w 0x1dc44078aa7011e 0x158c35880350ace 0x207440d8c9d0976 0x7c02f8053012a)) (q (w 0x7427a800b0072 0x109406980cc806b 0x15ec4ff80a9013a 0x23a43a787590e96) (w 0x13d401a801f0816 0x18400e8501003a 0x3200ec003056a 0x267447c400d8646))) (q (q (w 0x1ddc47b87730c62 0xd608980ce803f 0x41201cca97016d 0x32029c043021e) (w 0x36089810101ae 0x1cfc01587a91019 0x102c474896d0612 0xae1de83c10bf6)) (q (w 0x40a02fc0650039 0x37c0e88061839e 0x19600e805f0202 0xaf409c82050241) (w 0x3400582b507c2 0x1b600e805f00ca 0x1a0c4d8842d0e7d 0xfc4319406f8ac6))))) (q (q (q (q (w 0x1b4037880d0dba 0x13cc1de8309002e 0x17ec20588e901fe 0x3406b800b0782) (w 0x1941f082b500be 0xa40204017803a 0x181c0a14029856a 0x5c014896d0ba2)) (q (w 0x2c006840b0c9a 0x17c06b80ff0256 0x742006c065003a 0x10c02981050072) (w 0x24a408a401789be 0x3fc06f81270053 0x35c01a80d70202 0xc006801d00be))) (q (q (w 0x3dc3bd800a801b 0xd7c06c8650803b 0x1ac01f403587ea 0x4a41fa81310226) (w 0x1efa01cc0d70456 0x6bc1af402d805a 0x4201fc0d70ad2 0x98c294839101de)) (q (w 0x16142c1806909d6 0x34005825b0b4e 0xe8c19988548023 0xc741908975069a) (w 0x10c00688b30132 0x204c0ef88348087 0x1c6a029c00b0eaa 0x133a02fc5810992)))) (q (q (q (w 0x14c2a981ef00ae 0x2c115803100be 0xf0430584f3000a 0x3415a84fb014e) (w 0x3545528a9a80af 0x14e4081826311e2 0x8c2c28583099a 0x29c2b186a300ae)) (q (w 0xad427984fb000a 0x340534057801a 0x19602e8ae080bf 0x15c27a805f0016) (w 0x5142718ae080db 0x2c0368041001a 0x2a84124405780ae 0x19842ec819d120a))) (q (q (w 0x7bc07b807b01ca 0x11b433b406d8016 0x26ec32a856b012e 0x14c15a874b0e9e) (w 0x2c27d84f3000a 0x1c02037c00d0456 0x1bc036870503be 0x114546812b084a)) (q (w 0x8ac02983fd063a 0x13cc002800b09f6 0x1ec4094045801a 0x1b600583c10ef6) (w 0x11405480f709f6 0x142037c05709e6 0x1c043858079812a 0x114054806f010b)))))) (q (q (q (q (q (w 0x13cc00584fb00ae 0x1be018802c808b 0x13cc02b82b5008a 0x3dc0364045801a) (w 0x13ec00580850113 0x1d741c7874e810b 0x13ec042874b0eaa 0x11400684f3000a)) (q (w 0xad400684f300de 0x2e4393404580ae 0xd409580d301ca 0x207402282b5001a) (w 0x2ac36c406f80ae 0x1bc40e880b060a 0x15c40a80f7101a 0x13d400e8817008a))) (q (q (w 0x2c3798024803b 0x1c3c037c4d70e0a 0x7438087150e1a 0x13d4247804500ae) (w 0x1c5c21c83b8803b 0x3415a803501a6 0x11402b875f0eae 0x1d3201ac74b0756)) (q (w 0x1d7c3ab803500aa 0x1d2c1d5804500ae 0xd627a87590e9e 0x1efc3b280250015) (w 0x1f3c3e387c909ae 0xd400e80258f76 0x15c15a848f09ea 0x15ac38d401d808a)))) (q (q (q (w 0x15607b80c8806b 0x15c15a80350ef6 0x2c00e86a1001a 0x2243804035808a) (w 0x3c201ac01d006a 0x1efc15a8487056a 0xd43dd80858df2 0x514555800d056a)) (q (w 0x114006801d0082 0x1bc38a401d8016 0x13d42478005044e 0x15c005801b001a) (w 0x16bc0594035808a 0xc0c208867d0b92 0x3dc2b1840b0032 0x1dc4380881d101a))) (q (q (w 0x9402b8035101e 0x123c0228057056a 0x6627a804b09ea 0x1c1c382849d14dd) (w 0x241407b80e7018a 0x1a84006840d00da 0x2140058095056a 0x640228057001a)) (q (w 0x1eea012c2b5003a 0x6401287010112 0x7bc04f4025856a 0x943a187550eba) (w 0x11400e80190d42 0x6615a800d0016 0x6200ec353090d 0xdf41d740258a02))))) (q (q (q (q (w 0x1a8441587b10a5a 0x20d201ac00d09fa 0x1a2022c85d02ae 0x192025c00b0186) (w 0x9401a800b09ee 0x52201ac01909fa 0x3407b84110256 0x10c35f870280af)) (q (w 0xd402b87150e0a 0x6427e80250d42 0x1d3c021805a80af 0x13f4350803500ae) (w 0xad400e80250032 0x62021c00d006a 0x34062405789fa 0x10c02b86a1006a))) (q (q (w 0x15403d4057804a 0x2c1e0805700fa 0x15615a8025006a 0x1d7427b85df0009) (w 0x6400680550eaa 0xd400e80250086 0xc7200cc2b5001a 0x35c006822b1466)) (q (w 0xe4099822e803b 0x27fc0004025801a 0x158c01586550156 0xe4002896d056a) (w 0x6407a800b014e 0x3427984fd09f6 0x674000802a806b 0x158c32a896d056a)))) (q (q (q (w 0x1562ef883c8087 0x13cc27d84fd0085 0x3d40058039004a 0x9600c8035001a) (w 0x52201ac50100bd 0xf844b04039801a 0x283200fc1cd003e 0x14e405783e1077a)) (q (w 0x1a2448e85d10aee 0x195432d86570c8e 0x4ac06f8101003e 0x14280801b0072) (w 0x3d400e896d09ea 0x10da00fc035001a 0x41de86dd010e 0x7c41f880d103e))) (q (q (w 0x2c0028035003a 0x3428084f50036 0xf1a00ec0250032 0x7e2a7854d0e36) (w 0x3406b8017007d 0x1a8400f804f002f 0x74006801901ea 0x98c08b4035804a)) (q (w 0xefc017853701de 0x207c0a185b50256 0x6c15a8035101a 0x7c00b896d0016) (w 0x3d4012801d0d42 0x13a017c00d0032 0x3cc05e403581ea 0x1444155807f095a))))))) (q (q (q (q (q (q (w 0xa5c47682150cd6 0x163c04086dd0d06 0x23ac00085630236 0x20c441f83f1106a) (w 0x13dc00280350e0a 0x7c00b896d005e 0x6c00c80f5056a 0x74350800d0016)) (q (w 0x2d8436e4017804a 0xb140ce880d0002 0x4032896c8003 0x195400c80f5007e) (w 0x6c20686390ac6 0x600680050016 0xfa00dc4f50a02 0xfc4153401d801a))) (q (q (w 0x7c12f86c2803f 0x8c00881a104c6 0xad40008145003a 0x2c04088ed01ea) (w 0x5c00c801b0d42 0x6c2000c00d004a 0x98c29484cf03de 0x12c15785a7008a)) (q (w 0x1a84005808111da 0x13dc01280170036 0x152008c00d0002 0x44062807d006a) (w 0x1a8400084f7000a 0x6400b800d0036 0xc44e44001804a 0x3400c80f50e3e)))) (q (q (q (w 0x600082b50f7e 0x2008c04900d1 0x5e20080018006 0x8ac0b984411519) (w 0x209200cc001001a 0x202a00dc80b00f2 0x264081401d824a 0x96006819f003f)) (q (w 0x3405a806301c5 0xbc57a8024805f 0x13ec00081410456 0x23fc0854025801a) (w 0x9401180358002 0x15c40854025801a 0x400680190266 0x58408480988033))) (q (q (w 0x4115802f1166 0x4fa017c00d0b4e 0x104017802316d6 0x2c01280190d42) (w 0x6600680010ade 0xf42ef894b1195 0x5c451c833d111a 0x109422483790a72)) (q (w 0xd4157812b0206 0xc0ac81490836 0x5cc002800b00ba 0x177404088810002) (w 0x5c2b186550782 0x1a8401782b509ee 0x3400c84fd0a02 0x106c08f801e804b))))) (q (q (q (q (w 0x13dc02e802508ba 0x34005801909fa 0x445ba40198002 0x314006800b04b2) (w 0x13ec0068019002e 0x109419f80268023 0x2bd40e983290232 0x4001822b018a)) (q (w 0x1a5c27d81410032 0x13d400883bd0016 0x2a32008c017001a 0x25d401d817300e2) (w 0x8ac00a813100e6 0x40088019001a 0x10fc000401f802e 0x1a8400b80c4804b))) (q (q (w 0x7c013c00d0022 0x19c430a401f8032 0x4241fb83131232 0x31403981ef08da) (w 0x54002813100a6 0x3400180310456 0x7c34b80190002 0xad400880170016)) (q (w 0x4600c802709e6 0x412c82bb0269 0x92013c011003f 0x9c086807304b2) (w 0x5c000800d002a 0xaa00ac01909f6 0x960058019056a 0x6c0288b6d1069)))) (q (q (q (w 0x2a41de8697009a 0x2c27d8015005a 0xc15a80190022 0x19c0c5401589e6) (w 0x7200dc00b01c6 0x8c00d812b056e 0x54054800d0016 0x6e01380190022)) (q (w 0xadc102812b01c5 0x2c00d880d14f6 0x6400880150152 0x54a00ac25f0006) (w 0x5434b819b0256 0x4005840b0b5e 0x1d2c1d689308037 0x4400d874f0d92))) (q (q (w 0x4600180150032 0xafc03940158276 0x3447088df00b2 0x640008b3f020e) (w 0x1cfc0a1401b8022 0x6400a896d09f6 0x237c09583bd01ea 0x9400880010036)) (q (w 0x6c00a801101ea 0x1c01940158006 0x237c47080df028a 0x412d800d0016) (w 0x1e00880150036 0x5c06285010d41 0x1c00c800d09fa 0x5628080068023)))))) (q (q (q (q (w 0x1a00dc011003d 0xd3c082401d89fa 0x3407c80bf02a2 0x4240508020803f) (w 0x1a840a6801f00e6 0x34005801b003a 0x1c00c82b50002 0x14aa00ac015002e)) (q (w 0x305c00680050c5a 0x11a002c1150032 0x1d3c36e840b0106 0xafc00a800b000a) (w 0x13dc00180110002 0x2640304005800e 0x1422e810702b6 0x6000800d000e))) (q (q (w 0xbe400040058012 0x2617a8000800f 0x2005c00f0001 0xbdc000400d8026) (w 0x463b68000801f 0x1aa009c7f50001 0x560058005001a 0x18c43f880030d81)) (q (w 0x34002800b0002 0x1dea00bc0010fd6 0x1c3f5800315ee 0x43a480010012) (w 0x1d2457b83028033 0x400480070006 0x644b580168037 0xc01b80288033)))) (q (q (q (w 0x102c31d84591292 0x640a387ed0686 0x1fac00b84f30ffe 0x34002800b0fe2) (w 0x5e00780070002 0x7aa00ec13d1251 0x1c942698111026e 0x1fb43f58003006e)) (q (w 0x443f88019028e 0x3c00380010026 0x5c2ab808d0126 0x34002800b0fd6) (w 0x4600c80750002 0xe943f8800308a1 0x400d80770746 0x4e00780090022))) (q (q (w 0x5541d189290431 0x2c3f88147014a 0x24008800d000a 0x260038001001e) (w 0x1fc40a3801d0e7d 0x34002800b002a 0x1e00780070002 0x1c1da84f71005)) (q (w 0x443f880091292 0x4c00180050002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h59 h61 h80 h94 h95 h96 h107 h108 h111 h112 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s2577457 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4095,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z974 18),(R u108 (R u107 Z2259 107) 108),Z3572⟩,⟨Z307,Z1273,(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨(R u107 Z542 107),(R u98 Z1731 98),(R u127 (R u119 Z2849 119) 127),Z3928⟩,⟨Z693,Z1955,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4004⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4125,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1064,(R (R Z2326 u111 111) u125 125),Z3633⟩,⟨Z333,(R u92 (R u82 Z1329 82) 92),Z2636,Z3854⟩,⟨(R u92 Z594 92),(R u107 Z1790 107),(R (R Z2934 u59 59) u61 61),Z3945⟩,⟨Z761,(R u119 Z2003 119),Z3323,Z4024⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),Z4141,(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,Z1129,Z2363,Z3697⟩,⟨(R u1 Z414 1),(R u92 (R Z1444 u84 84) 92),(R (R Z2721 u55 55) u61 61),Z3885⟩,⟨Z632,Z1854,Z2971,Z3963⟩,⟨(R Z803 u32 32),Z2070,Z3408,Z4042⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4158,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u88 (R Z1231 u84 84) 88),(R Z2456 u44 44),Z3764⟩,⟨Z455,Z1506,Z2779,Z3911⟩,⟨Z656,Z1903,Z3071,Z3981⟩,⟨(R u82 Z914 82),(R u108 (R u98 Z2145 98) 108),Z3488,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4102,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1027,Z2294,Z3578⟩,⟨Z314,Z1282,(R u98 (R u82 Z2583 82) 98),Z3829⟩,⟨(R u107 Z547 107),(R u98 Z1737 98),Z2859,Z3933⟩,⟨(R (R Z720 u80 80) u94 94),Z1965,(R u63 Z3235 63),Z4009⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4129,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1075,Z2331,Z3641⟩,⟨Z341,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2652,Z3863⟩,⟨(R u108 (R u92 Z611 92) 108),(R u34 Z1800 34),Z2948,Z3951⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2016,Z3331,Z4028⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4145,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R Z1154 u24 24) u31 31) u55 55),Z2375,Z3735⟩,⟨(R u1 Z423 1),Z1455,(R u119 Z2727 119),Z3897⟩,⟨Z638,Z1874,Z2990,Z3968⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z2093 107),Z3432,Z4046⟩⟩,⟨⟨⟨Z275,Z4162,Z275,Z275⟩,Z1242,(R Z2460 u44 44),Z3784⟩,⟨Z486,Z1510,Z2788,Z3915⟩,⟨Z660,(R u34 Z1911 34),(R (R (R Z3096 u28 28) u44 44) u59 59),Z3985⟩,⟨Z924,(R u108 (R u98 Z2157 98) 108),Z3496,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4107,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,(R Z2302 u61 61),Z3594⟩,⟨Z318,Z1288,Z2598,Z3833⟩,⟨Z555,(R u98 (R Z1745 u66 66) 98),(R (R Z2881 u24 24) u55 55),Z3937⟩,⟨Z725,(R Z1983 u55 55),(R u63 Z3267 63),Z4014⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4133 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1093 18),Z2341,Z3663⟩,⟨Z347,(R u92 Z1370 92),Z2656,Z3873⟩,⟨Z621,(R u34 Z1815 34),(R (R Z2961 u123 123) u125 125),Z3955⟩,⟨Z781,Z2025,Z3339,Z4032⟩⟩,⟨⟨⟨Z218,Z4150,Z218,Z218⟩,(R u119 (R u88 Z1165 88) 119),(R Z2379 u112 112),Z3745⟩,⟨(R u65 Z437 65),(R (R Z1471 u31 31) u61 61),(R u119 Z2739 119),Z3901⟩,⟨Z646,Z1886,Z2995,Z3973⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 Z2106 107),Z3452,Z4052⟩⟩,⟨⟨⟨Z288,Z4166,Z288,Z288⟩,Z1251,Z2511,Z3792⟩,⟨Z513,(R u34 (R u1 Z1668 1) 34),Z2802,Z3919⟩,⟨Z666,(R u98 Z1932 98),Z3194,Z3993⟩,⟨Z936,(R u108 (R u107 Z2198 107) 108),Z3536,(R Z4086 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4111,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1057,Z2320,Z3603⟩,⟨Z323,(R u92 (R u82 Z1316 82) 92),(R (R Z2619 u55 55) u59 59),Z3840⟩,⟨Z559,(R u107 Z1777 107),Z2912,Z3941⟩,⟨(R Z747 u31 31),(R u119 Z1994 119),Z3317,Z4018⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4137 u112 112),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1109 82),Z2345,Z3684⟩,⟨(R u88 Z382 88),(R u96 (R u92 Z1427 92) 96),Z2681,Z3881⟩,⟨Z626,(R u108 (R u98 Z1839 98) 108),Z2965,Z3959⟩,⟨Z788,Z2041,Z3380,Z4037⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4154,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 (R u88 Z1222 88) 96),(R u63 Z2396 63),Z3760⟩,⟨(R u65 Z447 65),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2756,Z3906⟩,⟨Z651,Z1893,Z3004,Z3977⟩,⟨(R u82 Z902 82),(R u34 Z2125 34),Z3464,Z4057⟩⟩,⟨⟨Z302,Z1262,Z2537,Z3805⟩,⟨Z520,(R u98 (R u65 Z1694 65) 98),(R u127 (R u119 Z2841 119) 127),Z3923⟩,⟨Z670,(R u98 Z1942 98),(R Z3199 u61 61),(R Z3999 u112 112)⟩,⟨Z963,(R u108 (R u107 Z2252 107) 108),Z3542,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4096,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z986 18),(R (R u108 Z2275 108) u112 112),Z3574⟩,⟨Z308,Z1274,(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨Z543,(R u98 Z1732 98),(R u127 (R u119 Z2850 119) 127),Z3930⟩,⟨Z706,Z1958,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4006⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4126,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1069,(R (R Z2328 u111 111) u125 125),Z3635⟩,⟨Z334,Z1341,(R u119 Z2639 119),Z3858⟩,⟨(R u108 Z595 108),(R u107 Z1792 107),(R (R Z2935 u59 59) u61 61),Z3947⟩,⟨(R (R Z771 u80 80) u95 95),(R Z2006 u111 111),Z3325,(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z194,Z4142,Z194,Z194⟩,Z1141,Z2364,Z3703⟩,⟨(R u1 Z417 1),Z1447,(R (R Z2722 u55 55) u61 61),Z3886⟩,⟨Z633,Z1866,Z2972,Z3964⟩,⟨Z830,Z2083,Z3412,Z4043⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4159,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1235,(R Z2457 u44 44),Z3765⟩,⟨Z472,Z1507,Z2781,Z3912⟩,⟨Z657,Z1905,(R (R Z3092 u44 44) u59 59),Z3982⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R u98 Z2148 98),Z3491,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4104,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1032,(R Z2297 u61 61),Z3579⟩,⟨Z315,Z1283,(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨Z550,(R u98 Z1739 98),Z2870,Z3934⟩,⟨(R (R Z721 u80 80) u94 94),Z1971,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4010⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4130,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,Z2332,Z3644⟩,⟨Z343,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2653,Z3864⟩,⟨Z618,(R u34 Z1802 34),Z2958,(R Z3952 u112 112)⟩,⟨(R (R Z776 u95 95) u111 111),Z2019,Z3333,Z4029⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4146,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1155 u31 31) u55 55),(R Z2376 u112 112),Z3738⟩,⟨(R u1 Z424 1),Z1464,(R u119 Z2729 119),Z3898⟩,⟨Z639,Z1877,Z2991,Z3969⟩,⟨(R u18 (R u1 Z840 1) 18),Z2096,Z3437,Z4047⟩⟩,⟨⟨⟨Z281,Z4163,Z281,Z281⟩,Z1245,(R Z2461 u44 44),Z3786⟩,⟨Z497,(R Z1526 u32 32),Z2793,Z3916⟩,⟨Z663,(R u34 Z1916 34),(R u108 (R u92 Z3113 92) 108),Z3986⟩,⟨Z926,(R u108 (R u98 Z2158 98) 108),Z3500,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4108,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1043,Z2307,Z3595⟩,⟨Z319,(R u18 Z1293 18),Z2604,Z3835⟩,⟨(R u107 Z556 107),Z1746,(R (R Z2883 u24 24) u55 55),Z3938⟩,⟨Z726,(R Z1984 u55 55),(R u63 Z3269 63),Z4015⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4134 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1094 18),Z2342,Z3665⟩,⟨Z349,(R (R Z1393 u95 95) u123 123),Z2664,Z3874⟩,⟨Z622,(R u108 (R u98 Z1827 98) 108),(R Z2962 u123 123),Z3956⟩,⟨Z782,Z2028,Z3341,Z4033⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4151,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 (R u88 Z1210 88) 96),(R u63 Z2385 63),Z3756⟩,⟨(R u65 Z440 65),(R (R Z1473 u31 31) u61 61),(R Z2751 u125 125),Z3902⟩,⟨Z647,Z1887,Z2997,Z3974⟩,⟨(R u82 (R u65 Z866 65) 82),Z2109,Z3460,Z4053⟩⟩,⟨⟨⟨Z293,Z4167,Z293,Z293⟩,Z1254,Z2512,Z3799⟩,⟨Z515,(R u34 (R u1 Z1669 1) 34),(R u127 (R u119 Z2834 119) 127),Z3920⟩,⟨Z667,(R u98 Z1936 98),Z3195,Z3994⟩,⟨Z937,(R u108 (R u107 Z2200 107) 108),Z3538,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4112,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1058,(R (R Z2323 u111 111) u125 125),Z3613⟩,⟨Z328,(R u82 Z1322 82),(R (R Z2620 u55 55) u59 59),Z3841⟩,⟨Z565,(R u107 Z1780 107),Z2920,Z3942⟩,⟨(R Z748 u31 31),(R u119 Z1996 119),Z3318,Z4020⟩⟩,⟨⟨⟨Z172,(R Z4138 u112 112),Z172,Z172⟩,(R u88 (R u82 Z1114 82) 88),Z2354,Z3686⟩,⟨(R Z401 u80 80),(R u96 (R u92 Z1432 92) 96),(R Z2699 u84 84),Z3882⟩,⟨Z628,(R u108 (R u98 Z1840 98) 108),Z2966,Z3960⟩,⟨Z790,Z2044,Z3384,Z4038⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4155,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u96 (R u88 Z1223 88) 96),(R u63 Z2398 63),Z3761⟩,⟨(R u65 Z449 65),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2757,Z3908⟩,⟨Z652,Z1898,Z3013,Z3978⟩,⟨(R u82 Z903 82),(R u34 Z2134 34),Z3465,Z4058⟩⟩,⟨⟨Z303,Z1265,Z2538,Z3806⟩,⟨Z524,(R u98 (R u65 Z1695 65) 98),(R u127 (R u119 Z2843 119) 127),Z3924⟩,⟨Z671,(R u98 Z1943 98),(R Z3200 u61 61),(R Z4000 u112 112)⟩,⟨(R Z964 u84 84),(R u108 (R u107 Z2253 107) 108),Z3543,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z2276,Z3575⟩,⟨Z309,Z1277,(R u34 (R u18 Z2561 18) 34),Z3827⟩,⟨Z544,(R u98 Z1735 98),(R u127 (R u119 Z2852 119) 127),(R Z3931 u112 112)⟩,⟨(R (R Z718 u80 80) u94 94),Z1959,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4007⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4127,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1072,Z2329,Z3637⟩,⟨Z335,Z1355,(R Z2644 u123 123),Z3860⟩,⟨(R u108 (R u92 Z601 92) 108),Z1795,(R (R Z2938 u59 59) u61 61),Z3948⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2011,Z3327,Z4026⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4143,(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),Z2365,Z3706⟩,⟨(R u1 Z420 1),Z1452,(R (R Z2724 u55 55) u61 61),Z3895⟩,⟨Z634,Z1867,Z2977,Z3965⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2086 u43 43),Z3415,Z4044⟩⟩,⟨⟨⟨Z247,Z4160,Z247,Z247⟩,Z1236,(R Z2458 u44 44),Z3773⟩,⟨Z478,Z1508,Z2782,Z3913⟩,⟨Z658,(R u34 Z1906 34),(R (R Z3093 u28 28) u59 59),Z3983⟩,⟨Z917,(R u98 Z2151 98),Z3493,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4105 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1037,(R Z2299 u61 61),Z3589⟩,⟨Z316,Z1285,(R u98 (R u82 Z2587 82) 98),Z3831⟩,⟨(R u107 Z551 107),(R u98 Z1740 98),Z2871,Z3935⟩,⟨(R (R Z723 u80 80) u94 94),(R Z1979 u55 55),(R u63 Z3265 63),Z4012⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4131,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1081 18),Z2333,Z3651⟩,⟨Z344,(R (R Z1367 u31 31) u59 59),Z2654,Z3866⟩,⟨Z619,(R u34 Z1811 34),(R (R Z2959 u123 123) u125 125),Z3953⟩,⟨Z778,Z2020,Z3335,Z4030⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4148,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u119 (R u88 Z1159 88) 119),(R Z2377 u112 112),Z3739⟩,⟨(R u1 Z426 1),(R (R Z1469 u31 31) u61 61),(R u119 Z2730 119),Z3899⟩,⟨Z643,Z1880,Z2992,Z3971⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 Z2102 107),Z3439,Z4048⟩⟩,⟨⟨⟨Z282,Z4164,Z282,Z282⟩,Z1247,Z2488,Z3787⟩,⟨(R Z509 u66 66),(R u34 (R u1 Z1663 1) 34),Z2794,Z3917⟩,⟨Z664,(R u34 Z1917 34),(R u108 (R u92 Z3117 92) 108),Z3990⟩,⟨Z934,(R u98 Z2160 98),Z3506,Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4109,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1044,Z2309,Z3596⟩,⟨Z320,(R u18 Z1297 18),(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨(R u107 Z557 107),(R Z1768 u43 43),(R (R Z2884 u24 24) u55 55),Z3939⟩,⟨Z729,Z1985,(R u63 Z3270 63),Z4016⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4135 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u88 (R u82 Z1103 82) 88),Z2343,Z3670⟩,⟨Z353,(R u96 (R u92 Z1421 92) 96),Z2665,Z3875⟩,⟨Z624,(R u98 Z1829 98),(R Z2963 u125 125),Z3957⟩,⟨Z784,Z2031,Z3353,Z4034⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4152,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 (R u88 Z1216 88) 96),(R u63 Z2390 63),Z3758⟩,⟨(R u65 Z443 65),Z1490,Z2753,Z3904⟩,⟨Z648,Z1888,Z2998,Z3975⟩,⟨(R u18 Z891 18),Z2115,Z3462,Z4055⟩⟩,⟨⟨(R Z298 u66 66),Z1259,Z2513,Z3801⟩,⟨Z517,(R u98 (R u65 Z1689 65) 98),(R u127 (R u119 Z2837 119) 127),Z3921⟩,⟨Z668,(R u98 Z1937 98),Z3196,Z3997⟩,⟨Z940,(R u108 (R u107 Z2205 107) 108),Z3539,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4113,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1059,(R Z2324 u111 111),Z3620⟩,⟨Z330,(R u82 Z1323 82),(R u119 Z2632 119),Z3847⟩,⟨(R (R Z588 u28 28) u44 44),(R u107 Z1781 107),Z2922,Z3943⟩,⟨(R Z749 u31 31),Z1997,Z3319,Z4021⟩⟩,⟨⟨⟨Z174,(R Z4139 u112 112),Z174,Z174⟩,(R u88 (R u82 Z1115 82) 88),Z2361,Z3688⟩,⟨Z406,(R u96 (R u92 Z1433 92) 96),Z2700,Z3883⟩,⟨Z630,(R u98 Z1841 98),Z2968,Z3961⟩,⟨Z792,(R Z2058 u112 112),Z3385,Z4040⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4156,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u88 Z1224 88),(R u63 Z2402 63),Z3762⟩,⟨(R u65 Z450 65),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2767,(R Z3909 u112 112)⟩,⟨Z653,Z1900,Z3015,Z3979⟩,⟨(R u82 Z910 82),(R u34 Z2135 34),Z3467,Z4059⟩⟩,⟨⟨Z305,Z1267,Z2539,Z3809⟩,⟨Z529,(R u34 (R Z1729 u2 2) 34),(R u127 (R u119 Z2846 119) 127),Z3926⟩,⟨Z678,(R u98 Z1948 98),(R Z3201 u61 61),Z4002⟩,⟨(R Z965 u84 84),(R u108 (R u107 Z2257 107) 108),Z3553,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4100,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1025,Z2281,Z3577⟩,⟨Z310,Z1280,(R u98 (R u82 Z2577 82) 98),Z3828⟩,⟨(R u107 Z545 107),(R u98 Z1736 98),(R u119 Z2855 119),Z3932⟩,⟨(R Z719 u80 80),Z1962,(R (R Z3229 u94 94) u128 128),Z4008⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4128,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1074,Z2330,Z3639⟩,⟨Z340,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2647,Z3861⟩,⟨(R u108 (R u92 Z607 92) 108),Z1799,Z2947,Z3949⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2013,Z3328,Z4027⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4144,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R (R Z1153 u24 24) u31 31) u55 55),Z2374,Z3733⟩,⟨(R u1 Z421 1),Z1453,(R (R Z2726 u55 55) u61 61),Z3896⟩,⟨Z637,Z1872,Z2978,Z3967⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 Z2091 107),Z3417,Z4045⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4161,(R Z273 u2 2),(R Z273 u2 2)⟩,Z1239,Z2459,Z3774⟩,⟨(R Z484 u2 2),Z1509,Z2787,Z3914⟩,⟨Z659,(R u34 Z1910 34),(R (R (R Z3094 u28 28) u44 44) u59 59),Z3984⟩,⟨Z922,(R u108 (R u98 Z2154 98) 108),Z3495,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4106,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1038,(R Z2300 u61 61),Z3591⟩,⟨Z317,Z1286,Z2594,Z3832⟩,⟨(R u107 Z554 107),(R u98 Z1742 98),(R Z2880 u55 55),Z3936⟩,⟨Z724,(R Z1982 u55 55),(R u63 Z3266 63),Z4013⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1083 18),Z2339,Z3661⟩,⟨Z346,(R u92 Z1369 92),Z2655,Z3868⟩,⟨Z620,(R u34 Z1812 34),(R (R Z2960 u123 123) u125 125),Z3954⟩,⟨Z779,Z2021,Z3337,Z4031⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4149,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u88 Z1161 88),(R Z2378 u112 112),Z3741⟩,⟨Z429,(R (R Z1470 u31 31) u61 61),(R u119 Z2738 119),Z3900⟩,⟨Z645,Z1882,Z2994,(R Z3972 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z2103 107),Z3445,Z4049⟩⟩,⟨⟨⟨Z287,Z4165,Z287,Z287⟩,Z1248,Z2499,Z3789⟩,⟨Z512,(R u34 (R u1 Z1666 1) 34),Z2799,Z3918⟩,⟨Z665,(R u34 Z1922 34),Z3177,Z3992⟩,⟨Z935,(R u98 Z2161 98),Z3524,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4110,Z88,Z88⟩,Z1051,Z2311,Z3598⟩,⟨Z322,(R u18 Z1306 18),(R (R Z2616 u55 55) u59 59),Z3839⟩,⟨(R u107 Z558 107),(R Z1770 u43 43),(R u119 (R u88 Z2889 88) 119),Z3940⟩,⟨Z735,Z1991,(R u63 Z3272 63),Z4017⟩⟩,⟨⟨⟨Z139,(R Z4136 u112 112),Z139,Z139⟩,(R u82 Z1108 82),Z2344,Z3680⟩,⟨(R Z377 u24 24),(R u96 (R u92 Z1426 92) 96),Z2673,Z3880⟩,⟨Z625,(R u108 (R u98 Z1836 98) 108),(R (R Z2964 u123 123) u125 125),Z3958⟩,⟨Z786,Z2034,Z3368,Z4036⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4153,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u96 (R u88 Z1217 88) 96),(R u63 Z2392 63),Z3759⟩,⟨(R u65 Z446 65),(R (R Z1494 u94 94) u95 95),Z2755,Z3905⟩,⟨Z650,Z1892,Z3003,Z3976⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2122 34),Z3463,(R Z4056 u112 112)⟩⟩,⟨⟨Z300,Z1260,Z2525,Z3803⟩,⟨Z518,(R u98 (R u65 Z1692 65) 98),(R u127 (R u119 Z2840 119) 127),Z3922⟩,⟨Z669,(R u98 Z1938 98),(R Z3198 u61 61),Z3998⟩,⟨Z941,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3540,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4124 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1063,(R (R Z2325 u111 111) u125 125),Z3632⟩,⟨Z331,(R u92 (R u82 Z1328 82) 92),(R u119 Z2633 119),Z3848⟩,⟨(R (R Z590 u28 28) u44 44),(R u107 Z1789 107),(R (R Z2933 u59 59) u61 61),Z3944⟩,⟨(R Z750 u31 31),(R u119 Z2000 119),Z3321,Z4022⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4140 u112 112),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u82 Z1121 82),Z2362,Z3691⟩,⟨(R u1 Z411 1),(R u96 (R u92 Z1439 92) 96),Z2710,Z3884⟩,⟨Z631,Z1852,Z2969,Z3962⟩,⟨Z795,Z2064,Z3399,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4157,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u96 (R u88 Z1228 88) 96),Z2450,Z3763⟩,⟨(R u65 Z452 65),(R (R Z1499 u95 95) u125 125),Z2768,Z3910⟩,⟨Z654,Z1901,Z3017,Z3980⟩,⟨(R u82 Z912 82),(R u34 Z2137 34),Z3472,Z4060⟩⟩,⟨⟨Z306,Z1268,(R u34 (R u18 Z2551 18) 34),Z3810⟩,⟨Z539,(R u98 Z1730 98),(R u127 (R u119 Z2847 119) 127),Z3927⟩,⟨Z681,(R u98 Z1949 98),(R (R Z3224 u125 125) u128 128),Z4003⟩,⟨(R Z966 u84 84),(R u108 (R u107 Z2258 107) 108),Z3560,Z4094⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
