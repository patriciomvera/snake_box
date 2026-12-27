import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2521792 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 63225878470707) (lf 128108608643239) (lf 141838208024582)) (node (lf 97317584773263) (lf 4362575925) (lf 134706483716275) (lf 97317584773263)) (node (lf 86322065875085) (lf 14832738507) (lf 1056833) (lf 86322065875085)) (node (lf 11879653543) (lf 7986683927) (lf 113261912113206) (lf 11879653543))) (node (node (lf 13356032135) (lf 1089973376486105234) (lf 132506789159081) (lf 13356032135)) (node (lf 10403111059) (lf 35737953509409) (lf 134706416484532) (lf 10403111059)) (node (lf 6509830173) (lf 122609573945547) (lf 3162419) (lf 6509830173)) (node (lf 128654404575370) (lf 136904298930329) (lf 136351925076026) (lf 128654404575370))) (node (node (lf 10403045515) (lf 12282380454) (lf 1941613) (lf 10403045515)) (node (lf 188423) (lf 6912811079) (lf 136905641238745) (lf 188423)) (node (lf 106113677893785) (lf 114912858316945) (lf 113259361976336) (lf 106113677893785)) (node (lf 3288686607) (lf 1843297) (lf 1884262) (lf 3288686607))) (node (node (lf 918828892453707914) (lf 549472143847866410) (lf 7449927759) (lf 918828892453707914)) (node (lf 972865490711117960) (lf 15638143177) (lf 576527830298230876) (lf 972865490711117960)) (node (lf 1482921) (lf 8855446076609772716176) (lf 131951596797976) (lf 1482921)) (node (lf 62126769446929) (lf 1013431976714698912) (lf 136355146301546) (lf 62126769446929)))) (node (node (node (lf 9799024774) (lf 102816619602099) (lf 127558852821158) (lf 9799024774)) (node (lf 7674566190327676371080) (lf 106115557187757) (lf 1126034063570518226) (lf 7674566190327676371080)) (node (lf 8117414157133615939724) (lf 15906513101) (lf 8657969217) (lf 8117414157133615939724)) (node (lf 15637815465) (lf 1777753) (lf 128655075131446) (lf 15637815465))) (node (node (lf 92919001391241) (lf 12685058227) (lf 1117024664621220008) (lf 92919001391241)) (node (lf 14161240211) (lf 106115557105825) (lf 991351) (lf 14161240211)) (node (lf 4362346513) (lf 999913480378728646) (lf 3293509) (lf 4362346513)) (node (lf 7315365933) (lf 1810525) (lf 126456722931776) (lf 7315365933))) (node (node (lf 13624369291) (lf 100617260679318) (lf 132507057873069) (lf 13624369291)) (node (lf 83573018345606) (lf 127007486173319) (lf 16712007896) (lf 83573018345606)) (node (lf 123708011454621) (lf 132506252353743) (lf 128652524994576) (lf 123708011454621)) (node (lf 7449403407) (lf 576514084523606048) (lf 2031736) (lf 7449403407))) (node (node (lf 5301739535) (lf 103916399648923) (lf 62129856716849) (lf 5301739535)) (node (lf 3959660571) (lf 129206509478091) (lf 1056891) (lf 3959660571)) (node (lf 3691307015) (lf 14228807826) (lf 102265050841116) (lf 3691307015)) (node (lf 106114751733905) (lf 63229100089443) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 9597689991) (lf 133603213615283) (lf 66528037642343) (lf 9597689991)) (node (lf 7674638256168252833928) (lf 106115557138589) (lf 1126033512673722546) (lf 7674638256168252833928)) (node (lf 2147696662) (lf 15906480269) (lf 3227907) (lf 2147696662)) (node (lf 7181017131) (lf 6510288921) (lf 105565599039546) (lf 7181017131))) (node (node (lf 900812294652502150) (lf 16443220149) (lf 138004616011979) (lf 900812294652502150)) (node (lf 117108525703317) (lf 106115489988768) (lf 7986896951) (lf 117108525703317)) (node (lf 35736342732817) (lf 999912930287337614) (lf 3309933) (lf 35736342732817)) (node (lf 15906218155) (lf 123709890928797) (lf 1687630) (lf 15906218155))) (node (node (lf 95117487743115) (lf 35737953558553) (lf 131957301805228) (lf 95117487743115)) (node (lf 1253401) (lf 5436416071) (lf 1007675) (lf 1253401)) (node (lf 123708011454609) (lf 123709085556881) (lf 100065759117336) (lf 123708011454609)) (node (lf 60476361064462) (lf 123710025179345) (lf 133055940280416) (lf 60476361064462))) (node (node (lf 113809185431691) (lf 846779546229620890) (lf 132506990739664) (lf 113809185431691)) (node (lf 102814874558611) (lf 128656686547147) (lf 1007727) (lf 102814874558611)) (node (lf 127005875314855) (lf 16443416787) (lf 123155772080156) (lf 127005875314855)) (node (lf 864788446778294416) (lf 16242229475) (lf 864788446778294416) (lf 864788446778294416)))) (node (node (node (lf 11208351879) (lf 133602945163411) (lf 136904835915977) (lf 11208351879)) (node (lf 10134659219) (lf 864795044787617948) (lf 136905641320661) (lf 10134659219)) (node (lf 1318945) (lf 495439944778072078) (lf 3244315) (lf 1318945)) (node (lf 129205167038635) (lf 123709622493337) (lf 126456320278586) (lf 129205167038635))) (node (node (lf 2885902347) (lf 531455546046595094) (lf 1126029664987136170) (lf 2885902347)) (node (lf 3691192343) (lf 1745097) (lf 66528440393785) (lf 3691192343)) (node (lf 53328528744465) (lf 62128917192781) (lf 85771570872336) (lf 53328528744465)) (node (lf 12684992653) (lf 123160135041180) (lf 131955220676686) (lf 12684992653))) (node (node (lf 95118293082253) (lf 66524816023605) (lf 925807) (lf 95118293082253)) (node (lf 7969714099905612644488) (lf 13490512009) (lf 16846315755) (lf 7969714099905612644488)) (node (lf 1008911880453062800) (lf 132505178546321) (lf 1245208) (lf 1008911880453062800)) (node (lf 4362477609) (lf 123709890961569) (lf 133056342933606) (lf 4362477609))) (node (node (lf 113259362508934) (lf 1126002723126591642) (lf 1990771) (lf 113259362508934)) (node (lf 102265051635850) (lf 1679437) (lf 2048222) (lf 102265051635850)) (node (lf 126456052383911) (lf 14564368533) (lf 133051376877596) (lf 126456052383911)) (node (lf 1080969475564830864) (lf 4353927054535982596166) (lf 1080969475564830864) (lf 1080969475564830864))))) (node (node (node (node (lf 1138823) (lf 63225610002451) (lf 128108608413863) (lf 1138823)) (node (lf 114910844559503) (lf 35738221912093) (lf 134706483585203) (lf 114910844559503)) (node (lf 6936696433977169445004) (lf 15906480331) (lf 8658034785) (lf 6936696433977169445004)) (node (lf 11342766217) (lf 64877092290582) (lf 1490998) (lf 11342766217))) (node (node (lf 7305658333200028598407) (lf 1482805) (lf 136904835670185) (lf 7305658333200028598407)) (node (lf 12013723795) (lf 576496490458316832) (lf 136355885252788) (lf 12013723795)) (node (lf 2214797329) (lf 122609573945543) (lf 3309875) (lf 2214797329)) (node (lf 128655344099466) (lf 136903761928345) (lf 113262583201856) (lf 128655344099466))) (node (node (lf 11476787339) (lf 12282380438) (lf 7584194667) (lf 11476787339)) (node (lf 450583) (lf 6912860231) (lf 136905574121688) (lf 450583)) (node (lf 123705863938201) (lf 123709085573321) (lf 1179664) (lf 123705863938201)) (node (lf 3288653839) (lf 576514084792107088) (lf 1917034) (lf 3288653839))) (node (node (lf 1171471) (lf 549472143847866394) (lf 909415) (lf 1171471)) (node (lf 1269787) (lf 14564270217) (lf 576527830298230844) (lf 1269787)) (node (lf 1482925) (lf 1728595) (lf 133051108442136) (lf 1482925)) (node (lf 106114751766673) (lf 1013431976446263456) (lf 133057014022256) (lf 106114751766673)))) (node (node (node (lf 1105927) (lf 100617462112403) (lf 127558852591782) (lf 1105927)) (node (lf 7674638247921714299016) (lf 106115557187741) (lf 1126034063570518194) (lf 7674638247921714299016)) (node (lf 8117414155484147122316) (lf 14027432077) (lf 8657838145) (lf 8117414155484147122316)) (node (lf 15637749897) (lf 6510288981) (lf 131953610063926) (lf 15637749897))) (node (node (lf 110511187435657) (lf 12148170901) (lf 4501501009324950700074) (lf 110511187435657)) (node (lf 14161436819) (lf 106115489988768) (lf 8121147447) (lf 14161436819)) (node (lf 6509830161) (lf 936862535504150670) (lf 3342661) (lf 6509830161)) (node (lf 11879686315) (lf 6510321749) (lf 128655746220096) (lf 11879686315))) (node (node (lf 13624500363) (lf 35737953558581) (lf 130307900154029) (lf 13624500363)) (node (lf 100065759912082) (lf 126457663258823) (lf 2056315) (lf 100065759912082)) (node (lf 106113677861009) (lf 123709085573265) (lf 131951059927056) (lf 106113677861009)) (node (lf 26391097950222) (lf 123710025212121) (lf 126458870415456) (lf 26391097950222))) (node (node (lf 122891) (lf 138001394393267) (lf 132507057856721) (lf 122891)) (node (lf 3959644179) (lf 113813212455051) (lf 1056887) (lf 3959644179)) (node (lf 6912663591) (lf 6241820755) (lf 105563585773596) (lf 6912663591)) (node (lf 132504104607913) (lf 194621209395299) (lf 132504104607913) (lf 132504104607913)))) (node (node (node (lf 10134560903) (lf 133602810945683) (lf 136905372803303) (lf 10134560903)) (node (lf 1812127763) (lf 106115557073053) (lf 2007157) (lf 1812127763)) (node (lf 2147696654) (lf 8707854109071898132620) (lf 3293443) (lf 2147696654)) (node (lf 7181131819) (lf 8120901657) (lf 113262180548666) (lf 7181131819))) (node (node (lf 900812294652559497) (lf 16443154581) (lf 130307900137643) (lf 900812294652559497)) (node (lf 954862087250813074) (lf 12953452704) (lf 974951) (lf 954862087250813074)) (node (lf 53328528777233) (lf 1712209) (lf 3252619) (lf 53328528777233)) (node (lf 12685025453) (lf 123709890863261) (lf 123159127523406) (lf 12685025453))) (node (node (lf 112709673787531) (lf 66524816023607) (lf 7584211051) (lf 112709673787531)) (node (lf 119307817394327) (lf 14027399367) (lf 8255332459) (lf 119307817394327)) (node (lf 864779649611399312) (lf 132505178579089) (lf 102264782405656) (lf 864779649611399312)) (node (lf 60475958411278) (lf 123710025179297) (lf 136354475212896) (lf 60475958411278))) (node (node (lf 113809185431687) (lf 1126003273486450858) (lf 132506990739632) (lf 113809185431687)) (node (lf 102814874558603) (lf 113263389532298) (lf 974959) (lf 102814874558603)) (node (lf 127004935774343) (lf 14295916693) (lf 126454307012636) (lf 127004935774343)) (node (lf 1080969475564863656) (lf 16242262243) (lf 1080969475564863656) (lf 1080969475564863656)))) (node (node (node (lf 13355835527) (lf 133603213598867) (lf 136904835915945) (lf 13355835527)) (node (lf 10403094675) (lf 851282596235411612) (lf 136905641320629) (lf 10403094675)) (node (lf 2214830105) (lf 495439944778039310) (lf 3178789) (lf 2214830105)) (node (lf 129204227498123) (lf 136903762026649) (lf 128655343566906) (lf 129204227498123))) (node (node (lf 10403029131) (lf 531454995955236886) (lf 1062978719843958954) (lf 10403029131)) (node (lf 204823) (lf 1745101) (lf 66528305946681) (lf 204823)) (node (lf 53330676293657) (lf 62128917192721) (lf 100065222246416) (lf 53330676293657)) (node (lf 15906349229) (lf 121510263619740) (lf 133054732320846) (lf 15906349229))) (node (node (lf 112710479126669) (lf 66524816023577) (lf 7449960551) (lf 112710479126669)) (node (lf 972865490711134356) (lf 14564335817) (lf 16846315707) (lf 972865490711134356)) (node (lf 1008911880453030032) (lf 132506252353681) (lf 123155503644696) (lf 1008911880453030032)) (node (lf 4362477585) (lf 123709622460577) (lf 136354877866086) (lf 4362477585))) (node (node (lf 113259295359110) (lf 1548349) (lf 4501537042520553046066) (lf 113259295359110)) (node (lf 102264984453258) (lf 6241787981) (lf 1056889) (lf 102264984453258)) (node (lf 126455112851590) (lf 16443482325) (lf 136349911810076) (lf 126455112851590)) (node (lf 1466419) (lf 4353927054535982596134) (lf 1466419) (lf 1466419))))) (node (node (node (node (lf 1204359) (lf 11289920813158069854226) (lf 127008828350631) (lf 1204359)) (node (lf 114908697043081) (lf 4362575901) (lf 138005018599603) (lf 114908697043081)) (node (lf 8117288054694580748428) (lf 13758980237) (lf 8658034753) (lf 8117288054694580748428)) (node (lf 15637749927) (lf 64877092192278) (lf 123157516910646) (lf 15637749927))) (node (node (lf 84122371432583) (lf 3825639475) (lf 1080992019110232232) (lf 84122371432583)) (node (lf 14161207443) (lf 576496490458251296) (lf 8121147507) (lf 14161207443)) (node (lf 4362346521) (lf 122609439695047) (lf 3350935) (lf 4362346521)) (node (lf 1417261) (lf 1008925627771322520) (lf 1572928) (lf 1417261))) (node (node (lf 13624270987) (lf 100617260679318) (lf 13429734148749316948012) (lf 13624270987)) (node (lf 100615582834835) (lf 6912794631) (lf 16712106216) (lf 100615582834835)) (node (lf 106113677893777) (lf 132505178595529) (lf 123154966773776) (lf 106113677893777)) (node (lf 7449485327) (lf 576514084792107040) (lf 1966192) (lf 7449485327))) (node (node (lf 139279) (lf 549472143847800858) (lf 909391) (lf 139279)) (node (lf 1946378259) (lf 15638012041) (lf 576527830298099772) (lf 1946378259)) (node (lf 12081004712) (lf 7718199315) (lf 136349643374616) (lf 12081004712)) (node (lf 132504104607917) (lf 1013430876934635680) (lf 136355548954736) (lf 132504104607917)))) (node (node (node (lf 4764852231) (lf 133602945179827) (lf 127008761233574) (lf 4764852231)) (node (lf 7674638256168252850316) (lf 103916399665309) (lf 1126034063570387122) (lf 7674638256168252850316)) (node (lf 8117414157133615890572) (lf 15906611405) (lf 3162371) (lf 8117414157133615890572)) (node (lf 1044931881915957384) (lf 6510288969) (lf 133053121708086) (lf 1044931881915957384))) (node (node (lf 110512261177481) (lf 16443154611) (lf 130307900334283) (lf 110512261177481)) (node (lf 86321931657363) (lf 12953551024) (lf 7986896999) (lf 86321931657363)) (node (lf 6510092321) (lf 999913480378728590) (lf 3318163) (lf 6510092321)) (node (lf 12684992683) (lf 6510321741) (lf 131954281152576) (lf 12684992683))) (node (node (lf 7453250302387237781643) (lf 31339772813337) (lf 132507057627309) (lf 7453250302387237781643)) (node (lf 100065759912070) (lf 113263121064070) (lf 1007731) (lf 100065759912070)) (node (lf 123705863905425) (lf 132505178595473) (lf 136349106503696) (lf 123705863905425)) (node (lf 60476361097254) (lf 123710025212113) (lf 128657893703776) (lf 60476361097254))) (node (node (lf 122887) (lf 102816351084699) (lf 132507057856689) (lf 122887)) (node (lf 3959644171) (lf 129206375243915) (lf 1056879) (lf 3959644171)) (node (lf 56628540137479) (lf 14564368595) (lf 113260167282716) (lf 56628540137479)) (node (lf 132503030800529) (lf 133606435250403) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 11208302727) (lf 102816619585683) (lf 132506789404873) (lf 11208302727)) (node (lf 3422773267) (lf 864795044787683500) (lf 8121131123) (lf 3422773267)) (node (lf 2147663886) (lf 1695823) (lf 3326211) (lf 2147663886)) (node (lf 7181000715) (lf 66526963769417) (lf 1523770) (lf 7181000715))) (node (node (lf 1138699) (lf 1499191) (lf 129207851638955) (lf 1138699)) (node (lf 954862087519248530) (lf 178126521466952) (lf 7986798647) (lf 954862087519248530)) (node (lf 53330676293661) (lf 53331750412361) (lf 3187075) (lf 53330676293661)) (node (lf 11879686285) (lf 123160135106764) (lf 126457662455886) (lf 11879686285))) (node (node (lf 95118293049483) (lf 31339772715033) (lf 7584211047) (lf 95118293049483)) (node (lf 119307817394325) (lf 14564270279) (lf 8255332411) (lf 119307817394325)) (node (lf 1008894837687255184) (lf 132506252353737) (lf 105563317338136) (lf 1008894837687255184)) (node (lf 1450033) (lf 123710025113761) (lf 128658296356966) (lf 1450033))) (node (node (lf 79174434898054) (lf 1126003273486450842) (lf 132506990543024) (lf 79174434898054)) (node (lf 85772310036618) (lf 128656552321162) (lf 70376932425838) (lf 85772310036618)) (node (lf 127005875298439) (lf 14832836821) (lf 128653330300956) (lf 127005875298439)) (node (lf 1080961228892078224) (lf 61029808136231) (lf 1080961228892078224) (lf 1080961228892078224)))) (node (node (node (lf 11208417415) (lf 837769598330101906) (lf 136905372803273) (lf 11208417415)) (node (lf 12013707411) (lf 864795044384964764) (lf 134706483601589) (lf 12013707411)) (node (lf 2214830097) (lf 495439394686681102) (lf 3309861) (lf 2214830097)) (node (lf 129205167022219) (lf 136904298930377) (lf 131953878499386) (lf 129205167022219))) (node (node (lf 11476770955) (lf 100617327796375) (lf 1126029664986939562) (lf 11476770955)) (node (lf 3691192343) (lf 14228750536) (lf 4722911483303528562744) (lf 3691192343)) (node (lf 53330676293649) (lf 123709085573325) (lf 102264245534736) (lf 53330676293649)) (node (lf 15906218125) (lf 15101321423) (lf 136353267253326) (lf 15906218125))) (node (node (lf 112711552966797) (lf 1531963) (lf 7449960527) (lf 112711552966797)) (node (lf 972861642219094152) (lf 15638077641) (lf 16846250171) (lf 972861642219094152)) (node (lf 160532187676712) (lf 8265082710607389065360) (lf 126454038577176) (lf 160532187676712)) (node (lf 7583834161) (lf 1013431976714764496) (lf 131957099724906) (lf 7583834161))) (node (node (lf 1187857) (lf 4362575931) (lf 138005152948451) (lf 1187857)) (node (lf 1286173) (lf 7315529805) (lf 1056881) (lf 1286173)) (node (lf 3825541159) (lf 14832803989) (lf 102266795671606) (lf 3825541159)) (node (lf 32439284441139) (lf 4353927054535982366758) (lf 32439284441139) (lf 32439284441139))))) (node (node (node (node (lf 1204363) (lf 11289920815357093109778) (lf 127558852821190) (lf 1204363)) (node (lf 6493974569610265067656) (lf 106115557187765) (lf 133605898215603) (lf 6493974569610265067656)) (node (lf 8117414157133615939732) (lf 14832771277) (lf 8657969249) (lf 8117414157133615939732)) (node (lf 11879653513) (lf 64876689539094) (lf 126456051843126) (lf 11879653513))) (node (node (lf 110510650499207) (lf 4094107701) (lf 1117020816129196200) (lf 110510650499207)) (node (lf 12013756563) (lf 576496490189815840) (lf 8121147495) (lf 12013756563)) (node (lf 6509830169) (lf 122609439694991) (lf 3178821) (lf 6509830169)) (node (lf 4094009387) (lf 1117012018828214424) (lf 123158187999296) (lf 4094009387))) (node (node (lf 11476885643) (lf 12282282134) (lf 132507057873101) (lf 11476885643)) (node (lf 100615582834823) (lf 127007486189767) (lf 16712106200) (lf 100615582834823)) (node (lf 123705863938193) (lf 114912858284177) (lf 126453501706256) (lf 123705863938193)) (node (lf 7449436199) (lf 576514084792041504) (lf 1982578) (lf 7449436199))) (node (node (lf 5301739535) (lf 103916399648939) (lf 1974385) (lf 5301739535)) (node (lf 1946378251) (lf 1663051) (lf 576527829761228860) (lf 1946378251)) (node (lf 1368103) (lf 133604958691475) (lf 100066027552796) (lf 1368103)) (node (lf 132503030833297) (lf 1859683) (lf 136355683172466) (lf 132503030833297)))) (node (node (node (lf 2617434119) (lf 102816485367955) (lf 1908841) (lf 2617434119)) (node (lf 7674638256168252850312) (lf 103916399599773) (lf 1099011914909499570) (lf 7674638256168252850312)) (node (lf 1812127759) (lf 14832738445) (lf 3187075) (lf 1812127759)) (node (lf 1400875) (lf 8120967257) (lf 136351656640566) (lf 1400875))) (node (node (lf 900812294115631238) (lf 12685058197) (lf 130307900334251) (lf 900812294115631238)) (node (lf 99516339658901) (lf 12953551008) (lf 974963) (lf 99516339658901)) (node (lf 18143888220177) (lf 999913480378695822) (lf 3309923) (lf 18143888220177)) (node (lf 11611234445) (lf 6510321693) (lf 136352327729216) (lf 11611234445))) (node (node (lf 86321394720907) (lf 35737953558569) (lf 130307833036972) (lf 86321394720907)) (node (lf 100065692762246) (lf 126457260597382) (lf 1007723) (lf 100065692762246)) (node (lf 123708011454617) (lf 132506252353741) (lf 85772107743256) (lf 123708011454617)) (node (lf 60476361097230) (lf 123710025212065) (lf 131956428636256) (lf 60476361097230))) (node (node (lf 647183) (lf 138001260109979) (lf 132506789224625) (lf 647183)) (node (lf 10404224881745549475850) (lf 129206509461643) (lf 1007735) (lf 10404224881745549475850)) (node (lf 100616656707719) (lf 14832804051) (lf 1277980) (lf 100616656707719)) (node (lf 132504104607889) (lf 15705358563) (lf 132504104607889) (lf 132504104607889)))) (node (node (node (lf 10134610055) (lf 133603213631667) (lf 132506789404841) (lf 10134610055)) (node (lf 5570256915) (lf 864795044787683484) (lf 7852679221) (lf 5570256915)) (node (lf 1745010702) (lf 495439944778072134) (lf 3350935) (lf 1745010702)) (node (lf 102815948431499) (lf 136904298930389) (lf 123157785346106) (lf 102815948431499))) (node (node (lf 1812062219) (lf 531455546046693398) (lf 1126029664987136202) (lf 1812062219)) (node (lf 1237015) (lf 1679561) (lf 974903) (lf 1237015)) (node (lf 35736342700049) (lf 62127843434513) (lf 83572547584016) (lf 35736342700049)) (node (lf 15906250925) (lf 123160135106716) (lf 128656685744206) (lf 15906250925))) (node (node (lf 112711552835723) (lf 66524279136281) (lf 7584211023) (lf 112711552835723)) (node (lf 720660063086346376) (lf 15638012103) (lf 8255266875) (lf 720660063086346376)) (node (lf 1008911880453062808) (lf 123709085524113) (lf 113259898847256) (lf 1008911880453062808)) (node (lf 4362477613) (lf 123709890961617) (lf 131956831289446) (lf 4362477613))) (node (node (lf 113259362508938) (lf 1126003273486385306) (lf 132506722107568) (lf 113259362508938)) (node (lf 102265051635858) (lf 128656686538890) (lf 2056415) (lf 102265051635858)) (node (lf 100066833784966) (lf 16443449557) (lf 131951865233436) (lf 100066833784966)) (node (lf 1080969475564863632) (lf 65427854647335) (lf 1080969475564863632) (lf 1080969475564863632)))) (node (node (node (lf 13355901063) (lf 1089971177462849682) (lf 136905372803241) (lf 13355901063)) (node (lf 14161191059) (lf 1581121) (lf 136905641074869) (lf 14161191059)) (node (lf 4362346525) (lf 114912858300615) (lf 3326245) (lf 4362346525)) (node (lf 102266125508746) (lf 123709622395033) (lf 133053390143546) (lf 102266125508746))) (node (node (lf 13624254603) (lf 100617260679318) (lf 1126029114627145898) (lf 13624254603)) (node (lf 188435) (lf 1630279) (lf 4722911483303528431672) (lf 188435)) (node (lf 88521223381137) (lf 132505178595533) (lf 105562780467216) (lf 88521223381137)) (node (lf 8707709976289488486540) (lf 15034212558) (lf 1835104) (lf 8707709976289488486540))) (node (node (lf 918828891648401546) (lf 33539064422427) (lf 909419) (lf 918828891648401546)) (node (lf 972865490711134344) (lf 14027399305) (lf 8255152189) (lf 972865490711134344)) (node (lf 1417385) (lf 8855378520966094717072) (lf 128653061865496) (lf 1417385)) (node (lf 7583703057) (lf 1013431976714764448) (lf 133056611369066) (lf 7583703057))) (node (node (lf 114908697059465) (lf 4094124061) (lf 138005152948403) (lf 114908697059465)) (node (lf 51129505521691) (lf 14027432139) (lf 1056865) (lf 51129505521691)) (node (lf 3825606697) (lf 16443416725) (lf 105565330604086) (lf 3825606697)) (node (lf 32439284424723) (lf 4353927053985891008550) (lf 32439284424723) (lf 32439284424723))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14fa2f4c1df0a89 0xc5a2f5c1df03ba 0x115c2da431788ae 0xb6c15e45ed88aa) (w 0x17c625383f88bdf 0x17ce23184590bad 0xffa2fac065039d 0x38c13a45f782d6)) (q (w 0x17ee1f684068bf3 0x10a22fec12d0791 0xbfc2f745ff830a 0xaf2301c32f0c03) (w 0x732302c341068e 0x774153460782d6 0x182e15f832e8c13 0x90a306c0c50485))) (q (q (w 0x135c2ca460f816e 0x12a425985da8c23 0x12a425b858e8c27 0x180e30183308c2b) (w 0x151230bc193039d 0x2230cc12d0252 0x14d4290461b8436 0x8160ae82050a36)) (q (w 0x148616b8403084d 0x4522fcc27b0bf1 0xd241f1461d8172 0x18860f582b28c3f) (w 0x22311c35507c5 0x1654312c0f101e6 0xacc0d9829a8c4f 0x1c07b4629855e)))) (q (q (q (w 0xcf415e40f781f2 0x18ae25b857e81f3 0x18b62c2838f0b1d 0x592317c45903a1) (w 0x13342724631830a 0x18d629382b48c67 0x147a31bc4a90b41 0x9ca28bc15d0a2e)) (q (w 0x147e14482ad0356 0x131c264849b0c61 0x9d402382728c73 0x18f61f684388c77) (w 0x174a31fc3bd09f1 0x592320c4ff09f6 0x131c26482310312 0x79415846438366))) (q (q (w 0x191e27e85608c8b 0xabc15983a10c85 0x11403a4643829e 0xaf2324c32f0652) (w 0x192e1f083290602 0x170a326c2290481 0xcf4325464f8c22 0x194e1f485cc8ca3)) (q (w 0x11c205ac22b0169 0x61423b4655889a 0x8b423f82208caf 0xa1c10482728cb3) (w 0x31410a82428cb7 0xb6c17084768cbb 0xb6c17f83608cbf 0x1772330c32f0662))))) (q (q (q (q (w 0x1732331c45908be 0x6ec21e466588be 0xc242284667835a 0xae415d83608cd3) (w 0x19b624a84be8cd7 0xcba337c0bd0471 0x64c13246718592 0x110c215467384fe)) (q (w 0x160c0b585c08ceb 0x14d629a850c8cef 0x19e60ae80010a36 0xba0c8c191032a) (w 0x1434000419585c6 0xb4c167450d8a1e 0x19ee22184e68a1f 0xcb233ec2570471))) (q (q (w 0xa92287c3310a1e 0x59c11c467f83aa 0x94412985648d03 0x1a1614d82ac8d07) (w 0x1a1e0af816103d6 0x12fa344c1930b41 0xd1415e44bf84ae 0x11c024843e8d17)) (q (w 0x10c022843e8d1b 0x1a460b581d08d1f 0xf72349c27b0549 0x76c2a546958692) (w 0x95c2d7469783ba 0x1a661ba82bc8b5f 0x11c423a8189084d 0x1a6e1ce82bc884f)))) (q (q (q (w 0x7da34ec2d50579 0x73a0fbc1f902be 0x5ac1fd41f980d2 0x1a860c484c88d3f) (w 0x10da07cc34301f1 0x14d4293434389ba 0xaba293c2b50002 0x7fc33c45358452)) (q (w 0xd5415e41fd83fa 0x1a8e10b824883ff 0x1a961f1830707bd 0x9da353c21704f1) (w 0x6cc15746a98512 0xb6c1ef46ab8566 0x5ac11d46ad87c2 0xb601682bc8d5f))) (q (q (w 0xee2358c2d50599 0xf221dbc3b70576 0x85c12143b98676 0x1ad61bd84888d67) (w 0xf1235bc4e90545 0x38c08846b98722 0x1af605d81108d77 0x1afe26d82170921)) (q (w 0xf82360c40507e1 0x13d2361c15106a2 0x3a435e46c5894a 0x141628282a28d8f) (w 0x13d2364c30d089d 0x104c23b46cb8a12 0xe061c083c48d9b 0xaf2367c141055d)))))) (q (q (q (q (q (w 0x1a6a368c39f0732 0xd3c0ff469b872e 0x11c40db86c883ff 0x8c413946c988ee) (w 0x19c08946d3845a 0x1b5e07481108dab 0x153a36cc4db09f1 0xc236dc537023a)) (q (w 0x46048808d0022 0x192619780190c91 0x1b7602480410659 0x122a36fc4a709e9) (w 0x8b425146e1842e 0xe12371c4890922 0x19c08a46e5817a 0x1ba609581148dcf))) (q (q (w 0x442375c0c30709 0x67435346ed8186 0x105c20446ef89b2 0xf22379c1710de3) (w 0x7a41594335866a 0x1bde0c0817a8deb 0x90a37cc3af0789 0x5bc12346fb8142)) (q (w 0x1bfe14586ce8dfb 0x13d2295c52b0569 0x5cc378470189a2 0x13e20b9c16508a2) (w 0xccc1e346f189b2 0x1c1609583c88e07 0xca2383c4b309e9 0x12fa00dc32d0036)))) (q (q (q (w 0x53c15744bf8726 0xca400d82ce8e13 0x1c36167832a8e17 0x904121801d02f5) (w 0x1c460f782b28e1f 0x1322389c0a50485 0x5c420447158836 0x83424547178836)) (q (w 0x8416647198936 0x1c76203871b8812 0x103238fc2c90819 0x130a2ffc4070bfe) (w 0x6419747218826 0x1c96174870a8e47 0x1092393c2bd01f2 0x1cae2648729830a))) (q (q (w 0x1cb624d820d0919 0x17c215ac5290569 0xe2426345298586 0x1cbe24d85f1878a) (w 0xfe2398c39b098d 0x1a6c26347338586 0x14a620885288e6b 0x10e421b804b05e5)) (q (w 0x1ce61d483c68e6f 0x1cee1f0837507c5 0x11c234ac3bd0d29 0x13f427a473d8826) (w 0x141612d85048e7f 0x9023a0c251054d 0x2d23a1c243003a 0x136431e40b5813a))))) (q (q (q (q (w 0x17f628585fc8c7b 0xee237ec0c70df9 0x134433943b98a0e 0x19ce28583c48a0f) (w 0x192a375c4b70dd5 0xadc328464b877a 0x1d161c886e48ca3 0x23a3c4b709e9)) (q (w 0x145400045138a26 0x628880008a2b 0x572288c51b02b9 0x14cc000415d8a3a) (w 0x144e29685128003 0x145215ac52d0569 0x61429045158a4a 0x147625b87448a37))) (q (q (w 0x131a290c0ab06d1 0x540bd4525872e 0x14ce18684748a5b 0xa923a2c0470341) (w 0xa6c157474984fa 0x148e28985228e97 0x124235ac36f0d69 0xbd21b8c48b06e2)) (q (w 0x1d361978329008a 0x11c423b81b7089d 0x1d4601e81048e9f 0x13d23a9c4990e41) (w 0x126426347558996 0x1d6605283688eaf 0x91a3adc0bb0dcd 0x51c1f0475d82ea)))) (q (q (q (w 0x1d861d983510ebf 0x9023b1c1250d79 0x104c36447658802 0x104c33f84768ecf) (w 0x1da606181148cff 0x1d4a3b5c1810481 0xa2c157476d872e 0x1dc605b81108edf)) (q (w 0x10fc3b9c1b108a1 0x1dde22b84f48eeb 0x19b23bcc1fb0c1d 0xad4298466d894a) (w 0x182a0d4c1a9088a 0x13d2222c38500c6 0x6cc0fa453189a6 0x131a305c2b3055e))) (q (q (w 0xa24158477b8926 0x11bc159477d83ca 0x1e0605d81148eff 0x13223c1c4ad09e9) (w 0x26c05947858826 0x91a3c3c10d0212 0x7bc158478982e2 0x13641f686e28f17)) (q (w 0x1e3e1f684368f1b 0xa8a3c8c29102c9 0x132c27c4793825a 0x1e5e014818c8f2b) (w 0x1e6620682d70811 0x128a3cdc15f02ed 0xc0439b479d8462 0x1e861f6878f0f3f))))))) (q (q (q (q (q (q (w 0x1e8e0ce80f304ed 0x13e23d2c1ff07c1 0x12ec27247a789ba 0xd0c0cc84508977) (w 0x66413b47a9887e 0x10543a747ab8512 0x2dc08a47ad856e 0x1ec610b82408f5f)) (q (w 0x10dc21f830d0ee5 0x19fe381867e8ee7 0x1024203802102ed 0x1ed624985f08f67) (w 0xaf23dbc447086d 0xe242fe47b9883a 0x1eee20c84068bfb 0x1ef620382d50e39))) (q (q (w 0x1efe1d1839b0579 0x17be1ba83070bdd 0x11c23e0c41d0991 0x3a413247c3888e) (w 0x1f1e25084c68f8b 0x9d23e4c49f098d 0x12823e5c28d0412 0x58425047cd8462)) (q (w 0xe2433947cf884a 0x1f4e00f86b08fa3 0x131a3e1c1ff0f85 0x1c543d947d58936) (w 0x1f6613e867e8faf 0x1d723edc2db0f59 0x85c13a475d818e 0x126c108848c8fbb)))) (q (q (q (w 0x1224290848a8fbf 0x1f8614482ac8a43 0xaf23f1c2170e1d 0xb5438547e5888e) (w 0xba415e470b8652 0x1fa60d8819e8fcf 0x1fae20f841302f5 0x1fb622481e708e9)) (q (w 0x9d23f7c0a304e9 0x10c19647f18462 0x1ede17487b68fe7 0x812319c4950c65) (w 0xc0434c4205844a 0x1fd624c84888d33 0xca23fbc30308e1 0xcfc34547f985d2))) (q (q (w 0xd1420e874e8d17 0xadc39247fb857a 0x1ff600a802e8e4b 0x79423a81bb0561) (w 0x1fde3fb874e8fff 0x9e2222c4450229 0xb5c3a748018436 0xd1415b84d90e9a)) (q (w 0x1e0e26687829007 0x102a38fc1750e3d 0x1eea402c1750592 0x106c26247bb858e) (w 0x20261bb84c4900f 0x11c2405c37b0579 0x131a406c2bd061a 0x80411d480f86f6))))) (q (q (q (q (w 0x204e19e869a9023 0xabc40ac37b0f99 0xddc2504817898e 0x131240dc4c51033) (w 0xcec1e3481d8462 0x1dee3bd84e4903f 0x19ca410c3ed0bfd 0x96c2c74673875e)) (q (w 0x20961f6843e9047 0xa9233dc4cf0cf5 0xa04151482783ba 0x764288428184b2) (w 0xec415e451183ae 0x7640ae48298766 0xdb4244482b83ae 0xcec382482d86ee))) (q (q (w 0x20be0ed87488e0b 0xda2418c3ed1059 0x1f0c34d483386da 0xdb43ac4835872e) (w 0x20de17f82f48eb3 0x10fc21c830305e5 0x20ee1a583e09073 0x1e4241ec291055d)) (q (w 0x26c086483f8526 0xfb43ba48418212 0x29c13947758f1e 0x59c0e8484384ee) (w 0x13243e784c6908b 0x211e116821e8f9f 0xa72340c6810819 0x872424c1b30452)))) (q (q (q (w 0x212e2488489045a 0x19e241bc837065d 0x6140bb41a7834e 0x1732426c407081a) (w 0xd342a2484f8de2 0x21460ee81db0b9e 0x1fa621f87e9086d 0x90a429c2e10815)) (q (w 0x91c0bd81610442 0x215e0ef853c90ab 0xff242cc1dd0e81 0x7943f0485b82d6) (w 0x217e03481d090bb 0x1142430c19304c1 0x6412348638376 0x59c0e6486590aa))) (q (q (w 0x202640487d690cf 0x19f2434c3b101f1 0x92c33c467d817a 0x214e16388528cf3) (w 0x11ea3f2c65f0fc9 0x1074238447b87d2 0x10e4181843e90d7 0x21be27e870090db)) (q (w 0x1502438c82d0a41 0x452439c06f00ca 0x12dc1c1487580de 0x4ac29f48778186) (w 0x2f411d48798b4e 0x164c074856c90f7 0x1674074857690fb 0x2206224843890ff)))))) (q (q (q (q (q (w 0x131a441c4b70b05 0x186443c487190e2 0x10e4431827690f3 0x1bc2d1486390da) (w 0x9c426d821e910b 0xc24227421f84ee 0x9d2227c47308ee 0x8a443c279035a)) (q (w 0x1e6416648898592 0x22361f6840c9117 0x1022447c2c30b51 0xdbc1b4489187da) (w 0x224e0ff847686df 0x16ea44ac3af0add 0x22541e24897892a 0x226e26e81a09133))) (q (q (w 0xeea44ec287055d 0x16fa1ddc2b70572 0xeec356489f912a 0x10ae1f3842a8d5b) (w 0xaf2450c3a107bd 0xfc21a8c35106ae 0x10ee21e843b09b2 0x131426382e10e51)) (q (w 0xddc15c872a9147 0xd72395c8a30942 0x11c13a48a58576 0x13dc11682310da6) (w 0x229e24083f08da7 0x22a615c81ff0f59 0x13d2455c41308e5 0x7fc1ee48ad8a16)))) (q (q (q (w 0x22c61ac82bc915f 0x17ea459c3a909c9 0x1eca45ac2e105aa 0x141b448b78852) (w 0x91c10e48b9859a 0x22f620c84c89177 0xa6245fc04901f5 0x169a14bc29702c6)) (q (w 0x156a14cc4ff0a02 0x174a460c38f0726 0x230646085650722 0x230e15c82bb06bd) (w 0x882462c22d0481 0x231e12382410146 0x188e15b86d10c45 0x23261a4835b10e5))) (q (q (w 0x113c26283770fc9 0x136443847e58992 0x231c13582409197 0x233e20f844e919b) (w 0x7ac468c1e502c9 0x2356074811291a7 0x59246bc49f0579 0xc2421e48d983d2)) (q (w 0x141e074850691b7 0x98a46ec013005d 0x38246fc27f01d2 0x117c30b48e1815e) (w 0x238e3df88e08c2f 0x1eaa3c7c4d90f1d 0x136441847ab89ba 0x20f60a0883c9063))))) (q (q (q (q (w 0x1e8a472c14b0de9 0x14043a447a389ba 0x200626d880091cf 0x18ca1a2c34510d5) (w 0x13f433d463389f6 0xa0627d82808cf7 0x1942401c4f71005 0x13ec33646518576)) (q (w 0x1ea626e87a88cdb 0x19ca3bac4d90ee9 0x12dc25f4673826a 0x21ae0af88ce897f) (w 0x1c9a362c4fb0d89 0x13643d04727877a 0x1d2627e87488f43 0xf22474c4530e7d))) (q (q (w 0x12ac34048eb8a06 0x1dc00180788d03 0x32c00280cc80ef 0x32e1de865080f3) (w 0x1b12066c50910b1 0x133c4744651899a 0x216628486088d8b 0x19fa3ecc50b0fb1)) (q (w 0x12bc298467f8a16 0xdc4251848a8a63 0x17ec1f6871a91d3 0x23b617f82f28e37) (w 0x23be110800502f5 0x91a478c229119a 0x2a424848f3802e 0x10243cc842891eb)))) (q (q (q (w 0x23e635a852091ef 0x10e421b804b033d 0x23f61bf80b291f7 0x131247fc181118d) (w 0x8b412149018826 0x21b42284903898a 0x222c20649058872 0xc177850e9117)) (q (w 0x241e1ea84f88a1f 0x552484c2e50061 0x113a485c34d0692 0xddc3e6490d830a) (w 0x107c15684c9098a 0x226c13a47cd83d6 0x9c600380a104e2 0x58c32d874504e9))) (q (q (w 0x7ac1564745850e 0x243e26d82729137 0x2446474817107dd 0x1ec2489c2170f62) (w 0x3d248ac7e30302 0x8240b24917800a 0x246e010832e9233 0x9e413b828f1231)) (q (w 0x78c0f48918923b 0x243e10b890e923f 0x91a490c1450561 0x741214923803e) (w 0x90a492c2170f62 0x249e00e816f1232 0x372494c8c10789 0x64479492b818e)))))))) (q (q (q (q (q (q (q (w 0xb7416d84c891e7 0x24be1d080c8925b 0x24c610b82090941 0x2462336c3930cd9) (w 0x24ce121824702e2 0xf1249ac81b0991 0x106c49a4937871e 0x24ee0a782b29273)) (q (w 0x1b8626d87f10dc1 0x104c3eb88090d39 0x118c22f85d48d3b 0x1fc6074856e8faf) (w 0x104c3d948098226 0x24fe03281d0927b 0xff60b584b507f9 0x12d610084b1046d))) (q (q (w 0x25062be81930b11 0x434083803b00bd 0x251605d85529287 0x251e06180bb0aa1) (w 0x252609181270a89 0x14f42cc80650d21 0x64c03285489297 0x117c0c985f4929b)) (q (w 0x25461a68476929f 0x243a4a9c0c30471 0x5ac33e49558332 0xfae1f583fa92af) (w 0x224acc927048d 0x8c40b186d304e2 0x8b41208243003a 0x40c02d83b492b7)))) (q (q (q (w 0x47c2b8495d820e 0x2586032811492bf 0x17ac2d649638a8a 0x117c2db45eb8d2e) (w 0x61c0f9496588ca 0x15720c3c08d0112 0x85c2464967824a 0x25ae0f182b092d3)) (q (w 0x25b616184610635 0x6f60de81b70119 0xad24b7c0650225 0xeac29549718756) (w 0xe5419a43ab875a 0xe561d68970866b 0x13d24b8c0c7048d 0x83c13a497388a6))) (q (q (w 0x25d648c8240841f 0x21ba4bbc0730ce1 0x12e4151486f88a6 0x12e427784e48973) (w 0x3b6076850c8973 0x131a4bcc1d511cd 0x1404151497b8742 0x19d24bfc27d12fb)) (q (w 0xba421e467589e6 0xd2c1f14981888e 0xec41a84983877a 0x1d8436883e307be) (w 0x12441b88368930b 0x2626129897e930f 0xa6a4c5c76d03fd 0x524157498d8462))))) (q (q (q (q (w 0x26461a883e2931f 0x237a19ec33d0da1 0xb7c23b48df89a2 0x540ca499385ca) (w 0x65611780db01ae 0x1322450c1431141 0xe5c1ef49958f7e 0xde408649978f4a)) (q (w 0xf841cc83509333 0x118c27a499b87be 0x267e0ee88e6933b 0xfb42fd87b70d39) (w 0x197c18682bc8d3b 0x136441249a188ea 0x1a7626c869c904b 0x268e0e9810f0475))) (q (q (w 0xaca076c0eb01d9 0xef430f49a582a2 0x3e434d83e28c3f 0x1a6a4d3c3b10766) (w 0x26a61f083e30766 0x26ae036806b0a25 0x1d7a4d6c0ab0439 0x54441d475f86b6)) (q (w 0x26861ba89a0935f 0x1e4a4d8c34908ed 0x12e427a49b38a16 0x6ac0db843c8973) (w 0x142c13e8826936b 0x11dc22687b8936f 0xd4c45847b988ea 0x8124dcc7b91163)))) (q (q (q (w 0x8161328261012a 0x1caa4ddc0590119 0x11da4dec8a3045a 0x13221acc41506b2) (w 0xaf24dfc4190746 0x1a6c1ef44218842 0x266e0a6899a9383 0x270e1d881ff1351)) (q (w 0x8fa4e2c0af0529 0x6561148161032a 0x1c3a11fc7e508e5 0x133c2e147e58826) (w 0x272626685c6938f 0x272e25484af0bcd 0x254a103c523040d 0x1da42c1452384a6))) (q (q (w 0x160c0328768939b 0x59c0e549cf8232 0x2dc13b8247031e 0x44c08a827b01c6) (w 0x1940ed84f7054a 0x274614c85a50397 0x273a4e9c0f31239 0xf124e7c11913a2)) (q (w 0x273c2a149d5913e 0x24740d7810a939f 0x25424ebc28f09ee 0x19cc2b349d9882e) (w 0x9e40d6829c8acf 0x159a4edc4f704ea 0x14640774567871e 0x1ac04a80018002)))))) (q (q (q (q (q (w 0x8dc08a811102d2 0x94c06186f912a6 0x172412e838f0ace 0x5a63d7824281df) (w 0x14661c7829913a9 0x159e0dd81b104ed 0xefa4eec45f0a61 0x9dc14e866705de)) (q (w 0x16f24efc4f7033a 0xf1c03783330656 0x10c387840502d2 0x240b086e10096) (w 0x1ec449289db04f2 0x15ec1d784f7042e 0x85c3b882428087 0x46428c85c88dc3))) (q (q (w 0x273e2df89cf027e 0x13924f0c1c50549 0x25410347b58f6a 0x81e0328542812b) (w 0x76c15249e38ed2 0x279e4f1858293cb 0x160a4f4c119027e 0x38c4b749eb8dda)) (q (w 0x27be3ae800893db 0x27c625984af0bb2 0x4fc08c89ed0a85 0x6640ba87d693db) (w 0x1bf40b28247123a 0x246248ec4f7018e 0x354123818513ae 0x35626384c501a6)))) (q (q (q (w 0x275e37e89d702c9 0x13dc13b803d0215 0x107c34b82a493e7 0x27cc13d828f1232) (w 0x2c426489d70012 0x82406a89311032 0x197409f8119042e 0x34c31884c881ab)) (q (w 0x90c120828d051e 0x13dc4f680d504ea 0x3564f489cf0532 0x1632318c44b0879) (w 0x27aa2c6c4b7095e 0x27aa4ebc0e30232 0xa143da49e981c6 0x17de16185f693d7))) (q (q (w 0x7b44f6c41f047d 0x10f40dd829c93e7 0x15ba14ec4f704e6 0xbe415e49eb93d6) (w 0x18d424c842305f3 0xe341c584c70992 0x6940b286730712 0x92c286851302ba)) (q (w 0x2435b800b049e 0x277c14280e701ca 0x27ac26785c30ade 0xa6439789db0436) (w 0x27aa073c6ed113e 0xa6444f80e71392 0x273c06a89d70232 0x120c24388ca81cf))))) (q (q (q (q (w 0x39e0738582834b 0x18d60dd81b31155 0x13d24ebc2850add 0x44408989e10702) (w 0xe06071889f13ae 0x1f524f0c2990232 0x85c4ed824301a6 0x24012892a93d7)) (q (w 0x1974263893106fe 0x1752495c1190fa2 0x24ac4ef85dd0cfe 0x824231845f08b2) (w 0x56608c889f02b2 0x8c4495c0d3098d 0x13dc4ed82750486 0x12bc2e3415982b2))) (q (q (w 0x5644fbc4f513eb 0x27844f5829913ae 0x85c397829c82b3 0x170c2e380470092) (w 0x46414c889f01ea 0x56426684cf0cba 0xa744f585c6853b 0x18c20acc159099a)) (q (w 0x564073429d8332 0x45206ac9cf01aa 0x3542d240e7910a 0x209442340d58b7e) (w 0x170c2e085c51202 0x278c31683c482b3 0x1722316c89f0c82 0x114c2dc4631926e)))) (q (q (q (w 0x52c4f3445388ba 0x7ac4f6472f8232 0x217420f8918908f 0xcec1c485c50992) (w 0x273e2a183c7078a 0x1aa63f081ab0d51 0x13fc0a58119139d 0x243698164939f)) (q (w 0x31c26484c7030a 0x90c120851f01a6 0x227c4e7865d09ee 0x1aa2369c72f0282) (w 0x61412346a989ee 0x1b4e36980d48e5f 0x18c24e7c38f0b91 0x275e3208631913e))) (q (q (w 0x278623284630b69 0x24377891302c9 0x1b4c4eb49e389ee 0x35606a81410232) (w 0x16fa31dc4f70c75 0x4644f340d581aa 0x1b4c09f83b68da7 0xdec49849d781aa)) (q (w 0x4644e8854293d7 0x3541db813f13ae 0x27440a083b693a3 0x13f42e740d581aa) (w 0x275e1dc85c493a3 0x161e25b84b30b0d 0x27b620f841b0be5 0x27e62e289010b81))))))) (q (q (q (q (q (q (w 0xd3420f81ed08ed 0x27f622c85c493f7 0x154634188230aa1 0x16be34185af0aa9) (w 0x2341c1991101 0x79c3664823812e 0x118c4fe85c1069a 0x13241bb893093ff)) (q (w 0x21d2500c4131202 0x104c34e4a038176 0x28164fe84f48d3b 0xcaa1a1c7e70685) (w 0x1c5c0b247038e06 0x1e8c13b83f3032e 0x12bc4f885d901e6 0x85c32e84f70966))) (q (q (w 0x118c3484a078412 0x79c0f681648d23 0x674177843c9413 0x7b42394a0b89ee) (w 0x11642dc4a0d883e 0x1d0c0044a0f88ca 0x31c4ac4a1184d2 0x22160ee888492b3)) (q (w 0x159a509c37f0169 0xa1425c456789ee 0x285642282468973 0x91a25cc4b90add) (w 0x150a32bc1ed0cae 0x285e2ca882f905e 0x1b5a33fc2850cfd 0x160c2b78a198186)))) (q (q (q (w 0x1b4c09f8a1b8b2a 0x216a369c0d50232 0x25842a1485b8586 0x287e05b8a14943b) (w 0x1702510c0d50b29 0x288e23189fd0826 0x28965108119105d 0x237c0fd860f0dad)) (q (w 0x289409f860f8ade 0x1b4e51086d30232 0x231a510c1db0a85 0x193c27a4a2582e2) (w 0x169414c86d2944f 0x1b4e09689cc8533 0x1da24e6c12d0225 0x81c3694a29825a))) (q (q (w 0x249431d80088da7 0x1e8c4f74a2b842e 0x27be32e85f30cc6 0x24742ea87a30011) (w 0x27bc13a82091402 0x197422f846309ee 0x1b4c0e585428f47 0x160a0e5c12d0a16)) (q (w 0x63c0e74a018186 0x281c31d89f0945b 0x210c0ac463b8cba 0x10bc216828d04e6) (w 0x27ec3d9847102ca 0x288c2e085c3069a 0x116427b89ff13fa 0x6a20acc45f08c6))))) (q (q (q (q (w 0x6a627084e505fa 0xf1a17ec52f07d5 0x142c17e82b50672 0x182219cc38b071a) (w 0xf121f5c12d0a16 0x133c264840f0672 0x4b428588ad099a 0x6a41e3433982d6)) (q (w 0xbf417c82b48353 0x6a44e484cd0932 0x124c0b5812d0a16 0x21da0d4c38b071a) (w 0x10740d442b59046 0x171426484c7081e 0x6a619c88ad099e 0xd0402d844b030d))) (q (q (w 0x1eec24c82bd0686 0x27244e383ed1196 0xbe62e08467115a 0x170417c87850b89) (w 0x160c1e280630352 0xf141c4850b025a 0x220c0ac812d0a16 0xbf62c1812d0ed2)) (q (w 0xa94415824b0d6d 0xce628584df072a 0xce21a1c583071a 0x22b41a183850582) (w 0x442160c583025a 0x18c17c42b5856a 0xb042c1812d0ed2 0x43402d87be85f3)))) (q (q (q (w 0x59414680af0992 0x27ec20986cd03ce 0x170417c85c5069a 0x280417e83a90582) (w 0x26ea0acc1591106 0x4b408a42c183ce 0xbf602d808885f3 0xa438a87bf0682)) (q (w 0x170444a867e8673 0x4b4231856f13fa 0x57414182a48687 0x93c37680e51356) (w 0x4b428583eb0496 0x6a2072c56f03ba 0x15bc44a86730712 0x17041c4878482bb))) (q (q (w 0x3942e2815d0ce6 0x1da42c183430ade 0xa640ac812d1106 0x1722072c5830396) (w 0xe3c15a41598a46 0x3f412e812d0b92 0x62404740fd8186 0x1b403580fc82bb)) (q (w 0x3942c1812d0ed2 0x6a605880da81fb 0x3f4096850b01dd 0x3961df80e50c2a) (w 0x3cc32e8a1113dd 0xb044ac800881df 0x197407980ef069a 0x674177804c81df)))))) (q (q (q (q (q (w 0x198c004804f01fb 0x92c4fd81648497 0x1e8c146828f123a 0x22077c65d01de) (w 0x3bc125c07111e6 0x249400440ef8cba 0xa40c08086849f 0xa341478165009e)) (q (w 0x19743d88a2b049e 0xad64e488ac8507 0xa34147833902c9 0x12cc257863b0bb2) (w 0x18c14182b50583 0x85c15a428381de 0xb0219cc12d02d2 0x197419c89f100e2))) (q (q (w 0xa0c0968169042e 0x3941a180ef81de 0x1b820b4c2990396 0x142c1c04283825a) (w 0xa0c4e442c1825a 0x1312160c0e30582 0x276c1f7895b0802 0x1ec44c3824f0dde)) (q (w 0x27da19cc4f7042e 0xb0419c83439392 0x3bc0b4865d0a16 0x3be14c81cb01ca) (w 0x5a62e184d30b8d 0x9da160c77101b5 0x3c41274339832e 0x19744f1438181e6)))) (q (q (q (w 0x17021f5c1650dfa 0x2222225c6270eba 0x94063807302ea 0x118c12e844a89a7) (w 0x13c03880fc8897 0x170c2e0875d0012 0x246438740fd8cba 0x148e27b87ca89bf)) (q (w 0x117c231844b01f9 0xf24199808881fb 0x37c06b83890202 0x44c0318627004a) (w 0x4b42858111016e 0xfaa080c25d01c6 0x13dc10b8275051e 0x272427a43eb8a46))) (q (q (w 0xfac291c9cb0897 0x3f607e81010a16 0x224360802912e9 0x282c21f832b037a) (w 0xec024834d104a 0x176c2f08071008e 0x197428c80f50bca 0xc48b410189ee)) (q (w 0x4b414c810087d7 0x3f422f846308b2 0xa640e580e501de 0x142c25c85c88203) (w 0x12e609689c9112a 0x40425c80e30505 0x72c07280ef01fa 0x146402141018532))))) (q (q (q (q (w 0x3bc07e812d0a16 0x197408082990396 0x134c004404381ca 0xfc2297c7d70507) (w 0x66421c42838506 0x22304c4f70ace 0x134c26f46278cba 0xa0c30486270dfa)) (q (w 0x197408081cb0a5e 0x1782021c04301ca 0x82413c42838a32 0x10c141819d13be) (w 0x3bc07e812d09ee 0x40414c81cb01ca 0xde405a404388be 0x31c3a180df01ae))) (q (q (w 0x101438140b5804a 0x1bbc13c83ef0096 0x13dc10b87b1130e 0x1c432e88950a16) (w 0x12e409680b50c4e 0x39407780fd0086 0xefc08082990396 0x13dc14783388087)) (q (w 0x3961168164816b 0xefa077c1891269 0x142c50b40fd862a 0x1407d4101825a) (w 0x4b44f441cb8006 0x1b3422487d68507 0x238a19cc1e708ea 0xbf6004802505fa)))) (q (q (q (w 0x41406d83a90fa1 0xbf4001804f019e 0x131a17ec0af025a 0x238c3df802b11ae) (w 0x1c40398008880b 0x1f5a17ec2fd0973 0x16c4c081050ece 0xbf4003819f080a)) (q (w 0xce40b280af09ee 0xefc4fe89fb069a 0xa0c02182990202 0xc04026800885fb) (w 0x40c08480b1076a 0x23401281ab0366 0x12e419cc0590112 0xc9c3338a268a33))) (q (q (w 0x2b408181b3011a 0x16428584f70a32 0x146639c8104864f 0x1464297c0b10579) (w 0xc9c19983470682 0xc9e02c812d0a16 0x2574083839b101d 0x12e625c81868a33)) (q (w 0x24039815d1329 0xa425c805b009e 0x1462027c6d302ca 0x27ec027415d815a) (w 0x59428c80b10c0a 0x1b4c193829502ba 0x13e02188830532 0x2bc081805b0809))))))))) (q (q (q (q (q (q (q (q (w 0x142c4418a0482bb 0x27241f688708a33 0x13dc21285190c9e 0x1c0cf89808a33) (w 0x14841b483ef057a 0x146448082b5091a 0x131c26283a30736 0x5840ae82290462)) (q (w 0x1b4c4418327009e 0x13e021829909ee 0x1b403580eb0cf1 0x4443c981d703b2) (w 0x30c473827d022a 0xbf402785930b02 0x10c096850b0506 0x3ae118810c809f))) (q (q (w 0x1322141c7c10579 0x271408242b5883e 0x3f402742fd8212 0x3f601780e0809f) (w 0x43228cc0a70c19 0xcac0d982d70a5e 0x2c4160452f811a 0xb063df8347057a)) (q (w 0x14bc1dac37b0769 0x1efc26484c70582 0x182647385948a5f 0x14bc1a0808d03aa) (w 0xd04160452f825a 0x24020c3c12d030e 0x1c344c0876701d6 0x59401580af080a)))) (q (q (q (w 0x61c1a689fb0112 0xec02081010a5e 0x146407d88bf008e 0xa6427b80e30396) (w 0x242075c04f0086 0x6cc15e83470056 0x16408281090162 0x61e3df84c7076a)) (q (w 0x178a125c24b0671 0xc9c257859f136e 0x8644dc812d13fa 0x3144ae82430366) (w 0xaec1a0824b015a 0x108c0b24187830e 0x2c41bd81068497 0x1324263824b057a))) (q (q (w 0x92e20287bf052a 0x257412182290529 0x572160c0ad018a 0x1cf438781650452) (w 0xc3416084b913f6 0xaec1a0805b05fa 0x3ac08081870496 0xefc02780430532)) (q (w 0x3ae0c18246809f 0x10c027812d1435 0x57630785948203 0x10c0278101025a) (w 0x7240ac8582809f 0x268a080c5831452 0x1ac0e181c103fa 0x4b408a811100da))))) (q (q (q (q (w 0x239c0ec81d70186 0x4b408085950b06 0x4b4473406d8c2a 0x144411181648203) (w 0x170c22489cd01da 0x30432b81c508be 0x71423a82f9016e 0x20bc1a6810103aa)) (q (w 0x4b428589fd0b2a 0x1b6021804f00da 0x1724254850b0e01 0x1a242f040ed8b2a) (w 0x13c03680ec8203 0x11da021c3bf0086 0x12942dd404f882e 0x3b6268859480db))) (q (q (w 0x2762021c0430b7d 0xa340b2415983da 0x1de41314187851e 0x66422481be8383) (w 0x24c426341c380b2 0x7f627b8838838b 0x4d609a813d0a71 0x17da111c1750011)) (q (w 0x12bc2ec424b896e 0xe6c0d442998966 0xb06058810c8353 0x4120c1c1830a59) (w 0x23ea17cc2950372 0xbf627b8439035a 0x13dc24489ad0915 0xce624d8900864f)))) (q (q (q (w 0xcaa075c0eb01bd 0x10c2d2434180c6 0xd1e24d84c48087 0x15aa1dac4630dbd) (w 0x6ec23944058242 0x14660d581648973 0x4842b4452d8312 0x178e43981d08a5f)) (q (w 0x15bc03781211011 0x14e22fbc5950b62 0x122a306c1210256 0x183e27b82290462) (w 0x17722c0c0c30b01 0x1522313c59d0326 0x7d231dc53d0c2e 0x1c420fac16102c6))) (q (q (w 0x1bc2c946578296 0x19ce42b859c8cbb 0x19e62dc81df0a81 0x183a33fc89d02c9) (w 0x16362c6858707da 0x1b52344c1210dad 0x167a35bc54b10fe 0x5922cfc4d1099a)) (q (w 0xaba360c89d0efa 0x4742b846d38512 0x1d0c06280088dab 0x13fc1e246df8486) (w 0x46426383890dc3 0x464316829b0462 0x1bbe0218141113e 0x11d419984ff078d)))))) (q (q (q (q (q (w 0x50444f86ef0376 0x195c02182b30232 0x18b2377c5bf0086 0xa6c27f82310be2) (w 0x6cc41f889f0c1a 0x16fc02186ef03de 0xf1c19d85428c5b 0x13d21e3c1190296)) (q (w 0x193c27f86ef9106 0x18b631686630b7e 0x7bc37ec60d13cd 0x1c0e3678701855a) (w 0x16fa344c0c30d11 0x1c0e31680430e06 0x1ce62e283c7055d 0x1dc627f86cf113e))) (q (q (w 0x165c2e784b710dd 0x1c0c3b885cd0b0a 0x1bf2316c0430c5a 0x1c0e0218657107e) (w 0x20f43b8c29302c9 0x1c0e38185be8ef3 0x1c0438186cf0085 0x1c062df80430e06)) (q (w 0x1b3a374c2070dd1 0x10c381c83d0ee2 0x5942c684f48ee3 0x17141e382b30366) (w 0x18b402184ff01da 0x16fc3b8889f0e02 0x162c3448576878f 0xf1c22c85cf0b3a)))) (q (q (q (w 0x1ce21e3c7710e02 0xf1c2df889f09fe 0xf1e02187010ee2 0xabc2c6c1b302c9) (w 0x1a2644e82b30c5b 0x10c1e3870181aa 0x1ce6144896a878f 0x50406ac0d50535)) (q (w 0x5840f582b3055a 0x1c142a1477182be 0x62426483890b8a 0x13fc47281410566) (w 0x1bf647287710dfa 0x17242a1838f0e09 0x1dc437e84ff0b8a 0x16fc02183c711ca))) (q (q (w 0x18c63068630878f 0x1bf638181210add 0xf1c381815d0086 0x57602187010086) (w 0x150a380c12b12c1 0x60412380b70dd2 0x1ba647281410566 0x206406987b10e95)) (q (w 0x60426484c5048e 0x1c160af81610312 0x1c1415680d50565 0x18c206ac15f02c2) (w 0x57437480d511ca 0x16fc27f8043078e 0x4b409385548087 0x49c090854e81ab))))) (q (q (q (q (w 0xab40f7815482bb 0x21f408843c7855e 0x20940d8878e8dd3 0x1d2e25485c88e0b) (w 0x1dc608a80650a79 0x1af23c9c0bb12c1 0x15ea3d1c55710fa 0x81c3c043af875e)) (q (w 0x10c0a282078ab2 0x1f2e15781190782 0x10c2ac889f0d71 0x4643e586b98782) (w 0x275c2a147cb855e 0xf0444f85f08fa3 0xa44118889f1252 0x20263e583c10086))) (q (q (w 0x1ed63e5827b0f69 0x1ed2407c90b08e9 0xf040b28293113e 0x1ed640480ed0f96) (w 0xf040b2829313a9 0x10c40487b51182 0x5923dac7cb0782 0x1ed4404c2870512)) (q (w 0x227c31947b58f96 0x1ed441f815c9047 0x1ed63e583c10086 0x7a43e5c1450565) (w 0x1ebe43987ae905f 0x20bc1e08043040d 0x1ec449a48398f6a 0x215e0b081810312)))) (q (q (q (w 0x1ae243bc9bd048d 0x49c29b46b99072 0x57441788398256 0xf0402187b50d72) (w 0x1ed625985c08d73 0x231a43ec4a90bc9 0x1ae42d248898c9a 0x4241be80b28d73)) (q (w 0x5d406441038206 0xdf638782410486 0xe92308c61110c1 0x5144b54895893e) (w 0x22fe0a28710915b 0x11161e483330889 0x235e0938a030b61 0x200c24c83a50991))) (q (q (w 0x1ed42e389f90826 0x12bc1e084f908ce 0x150a471c74b0966 0x20fc15781450772) (w 0xf141e0889f0b8a 0x34446b88e31217 0xb1c3244917824e 0x127c120868b074a)) (q (w 0x22fc49a84c9045a 0x1e2a48ec9010826 0x20bc342478b828a 0x49c3e8468583d2) (w 0x235c47186850722 0x1ae448b816102be 0x3461c880d1053e 0x1ae4342c6d90b8d))))))) (q (q (q (q (q (q (w 0x34606884af053e 0x1ba2471c8750b61 0x24741e346e990ea 0x240420989350462) (w 0x1ae422288d6878f 0x2ec1c88127053e 0x77c30b40d181a2 0x7a40aa444580ca)) (q (w 0x58414d82af055a 0xa4c45648d782be 0x79425c82ac915b 0x7a43e588d68973) (w 0xa4c0dd880e8f97 0x235e3c882ae901f 0x13e248bc8ad028a 0x2444120447f88fe))) (q (q (w 0x129c2ec491182c2 0x12b42f344a5894a 0x247620989348bb3 0x24d2478c22911e2) (w 0xcec2e249299206 0x267219dc3c90a86 0x246c42a4959899a 0x289242ac24710ca)) (q (w 0x217426f486582c2 0x12942ec85da89bf 0x17661048744894b 0x1f1a3a2c8770e1d) (w 0x24d421282b905c2 0x16f23e3c70f0412 0xa2c490406d80da 0x246e0ce843e90ef)))) (q (q (q (w 0x90438781810559 0x257611682209243 0xddc1d28803078d 0x13e420989010992) (w 0x7ac20b844e878f 0x1f3426f480382be 0x11fe23f84c492d7 0x26060b8841b0482)) (q (w 0x4ac30687790a6d 0x5724d1c119055e 0x15624d5c1650522 0x1b3c44c49ad81a2) (w 0xf0441f89d49133 0x14da4dbc9ad1132 0x2dc1e087cb12c2 0x1f424ddc171048e))) (q (q (w 0x50415981eb03d2 0x57c4dd88990536 0x226606889b702c2 0xf0429b87cb1355) (w 0x46415782b30366 0x26ee41e81649357 0x1de415749c58c1a 0x64c43349cd8232)) (q (w 0xa6c2ba85690c9a 0x14f40fd86108ad3 0x5c40f482410a92 0x6cc4d58569139a) (w 0xabc159827b03aa 0x226408c81210256 0xa7c35c86f101a2 0x184622f85c28ad3))))) (q (q (q (q (w 0xa7c35c86f10ad2 0x20fe41f82aa8ad3 0x1562433c29b0555 0x24a411882af01a6) (w 0x104c48084c9126a 0x15a443280d11216 0x15a443289ad0dfa 0x226614982ae8dfb)) (q (w 0x227c2bd86330af1 0x484157827b0ef2 0x1bf42ac89b70232 0x15a443280d10782) (w 0xf1c3de84c88ad3 0x34c15743c78826 0x132449a89290462 0x153a2bcc4131202))) (q (q (w 0x141c29b8633922e 0x154c2b0855f088a 0xe243c289ce8a0f 0x1ae437846fd8ad2) (w 0x2194381490b853e 0x219614f86b90de2 0x24a60fa82310559 0x100c33586490bed)) (q (w 0x242c49488c70942 0x1ae41c484c70992 0x26b443283c1053e 0x26322fbc5690dfa) (w 0x263615982af0366 0x131c2fb89ab8296 0x15a44d688650712 0xebc40f854c8bef)))) (q (q (q (w 0x273c2b443af8bca 0x16522fbc5f7103f 0x17142e18543088a 0xa6a432c5f70dfa) (w 0x52c15982af03c6 0x141c38187d510ca 0x1bf42b483890e2a 0x372432c0d10bee)) (q (w 0x19ac01786490f5e 0x12840ba840306fe 0xf044d18929118e 0x1064263829f0d72) (w 0xe2438a85070992 0x3442fb86fd0ad2 0x141c38189ab10ca 0xe240688715098e))) (q (q (w 0x141e2fb86fd0ad2 0x52c41e88d90565 0x141c40f4569915a 0x7441fb831a8a0f) (w 0xfde0ef846309ea 0x7940b2822d0be1 0x268c44f88f1055a 0x1bc43e687030e1e)) (q (w 0x231a2f8c3c109f2 0x24ac30545f78e56 0x17dc0b089290e8a 0x1ae44d685f11216) (w 0x17c628380d1053e 0x1c3c0fd88df0c65 0x17de1e085530f96 0x1de414d82290e1d)))))) (q (q (q (q (q (w 0xacc15781e903c6 0x3442f885f70296 0x13441da45f18a0e 0x3442a985650aba) (w 0xacc0f58702876b 0xed41e086310282 0x5ea2fbc5070be2 0x23fc15946318042)) (q (w 0x18ce0a0883d0c16 0xed4319860d0675 0x242c28385f70be2 0x18341c783ae8677) (w 0x17dc485833b0c66 0xcee28385f1076a 0xebe2f885070769 0x5840af81e910cd))) (q (q (w 0x1c3c47788c6876b 0x52c41e86f50be3 0x1c3c29a85f08bef 0x242c2fb8535876a) (w 0xcec28383af0296 0x175422285468677 0x15221d7c5d70b32 0x7ec380853d10c2)) (q (w 0x6041238241016e 0x193c36782b304f6 0x5920a0c7030282 0x17de3878445841a) (w 0x26b419d85690281 0x166446f85728283 0x1f5c32787068ae7 0x1c3c0fd85730676)))) (q (q (q (w 0xeba2b9c5070282 0x193c15681eb0e0e 0x5840af829b0fae 0x504283833b0ae6) (w 0xacc0d985f68677 0x52c1da814b055e 0x141c0a089ad0676 0xcec0a58534875f)) (q (w 0x141c4d683af0282 0x52e36b856e8283 0x26042ec851f02c9 0xcee3d384db042e) (w 0x158c26784af12e5 0xcec1f983c70ac2 0x5043d3855f0782 0xcee068829f0d72))) (q (q (w 0x118c36c87830ac5 0x1ae42b2833b0aba 0xcee0a080d1053e 0x15341d7c0b712c1) (w 0x21742bc86571266 0x198c4fb43b58db2 0x5043d38169078f 0x1b641da829f0d72)) (q (w 0xa7c35c81410676 0x13243d38910876b 0x90c0c282b301a6 0x85c3d887e3122a) (w 0xed414f86b909b6 0x112a19dc1410676 0x5044b585f30532 0x179c4ac85da8897))))) (q (q (q (q (w 0xed419d844b094a 0x4643b7815c8677 0xa2442b8164876b 0xabc159844b850e) (w 0x129437f857a894b 0xcec08c8121076a 0xd9400041218282 0x1b6432885628003)) (q (w 0x1e9c2af845f0242 0x34414f86b90282 0x227c49b812081a3 0x50406886ff0782) (w 0x5c40c484088243 0x48437f860c8677 0x2362068c14101a2 0xd9615982870512))) (q (q (w 0x48408c80d1055e 0xddc1d240d18282 0x50633d85c48243 0xba1dac3910ab1) (w 0xc2283c0df01d6 0xc6043808d05be 0x2422043c2930c89 0x136c4b4408d8316)) (q (w 0x2d607980b485bf 0x26ba079c4db0fbd 0x137414e4535877a 0x9c60518270853b) (w 0x24e22aec4b712a5 0x107c3f2456382c2 0x70e0f381c28ae7 0x19f2125c4610495)))) (q (q (q (w 0x135c43045798956 0x17ce09f89848bcf 0x25822fbc12913c9 0x118442d46338252) (w 0x19ae0af89f28c8b 0x269a33ec4dd10c5 0x58448946fd877a 0x1c0e22e873e8e03)) (q (w 0x1cfe1f684d90911 0x70a19ac5030669 0x12cc32241c3851e 0x19160f389b88a07) (w 0x1c0a380c4db0e01 0xae44524703899e 0x1de60d881648e8b 0x16fa221c4430b99))) (q (q (w 0x1e4c2a7478381a2 0x53c10347938a72 0x81e08c878302a2 0x164a332c6f10cc9) (w 0x17023d7c5990586 0x20d43c247cb88c6 0x7423f2c4130fbf 0x152240fc06503be)) (q (w 0x189e0c9862703be 0xe9a360c6210d81 0x16c21d3c3e30e76 0xe9e35683a70692) (w 0x1ab62a181230ab1 0x174242bc1230a71 0x148a411c5d31046 0xa1c0b2485b93fa)))))))) (q (q (q (q (q (q (q (w 0x218e08d86d690c3 0x1b6e36d811b10ad 0x1e961ef83990f49 0x1e4242bc207055d) (w 0x215c2df83a7010e 0x216c103862101a2 0xf821d3c52308ca 0x12542d883491166)) (q (w 0x3442df827b09e2 0x148c1038465055e 0x146c326486590b6 0x177c15e80cb0f86) (w 0x3841cc88650b76 0x8bc0ca80c7005e 0x188c32b86210536 0xacc0d985bf0d82))) (q (q (w 0x117c1d380d1055e 0x81c42d852308ca 0xacc0d989bb0b92 0x216c31083a7055e) (w 0x116427a4195840e 0x173c25784cd045f 0x3ba1ccc0d10ba2 0x245c14d40ef82c2)) (q (w 0x32c03d8088874f 0x1cd41a886c3061e 0x1314046837d000e 0x100c26383970c86) (w 0x193438784c502ea 0x182c1d382290462 0xabc22581b30732 0x65410382b301de)))) (q (q (q (w 0x8c42b984c480f7 0x104c2f840898452 0x3bc03d8089126a 0x65415782b30896) (w 0xb0c2e0407b840e 0x25b20cac385011b 0x1bc4331430f866e 0x17342f3859686fb)) (q (w 0x1ec36c8a268733 0x1a418743a78e96 0xe9c378807a899b 0xdf603d837d074f) (w 0x592291c1bb1209 0x192c0d9851b0c9a 0xf8439d89a10d92 0x2594454861f0692))) (q (q (w 0x18841d386650fae 0x34442b837d0de2 0x2203dc07b040e 0x11842dc4207842a) (w 0xba1bec5ed0bae 0x1b542a2402f9326 0x46c2b843a78c1a 0x177e148898e8b77)) (q (w 0x17b608c81510d6d 0x1732332c06f0c2d 0x2dc43a46b7929e 0x1b560ea88448d87) (w 0x1c3a22ec45d0b69 0x15c18945b58ed6 0x17941c785ce8e6b 0x17b60a485ec8ed7))))) (q (q (q (q (w 0x216242bc0690c2d 0x4e429f485984b6 0x73444281d28273 0x143e038850e90b7) (w 0x1552432ca2d04f1 0x4fc06b41398272 0x11a415340d7815a 0x1012234c4f50792)) (q (w 0x4b42d14405825a 0x221609685a890cf 0x1a9a452c12d0b49 0xdfc08546a789b6) (w 0x1fce02587f29167 0x372055c0ab0e25 0x168a16cc2d505b2 0x11742ea4713911e))) (q (q (w 0x134626887ae88bb 0x117422d84610b6d 0xb3e16c82ce88bb 0x23d2054c0a906d1) (w 0x4ec29b40a7814e 0x4cc29f413b827a 0x155a099c1350ad6 0x24b41af4135824a)) (q (w 0xb6605c84b4827b 0x1ef23d7c0630c2d 0x604435488f8826 0x236649e84130812) (w 0x15fa477c2f50661 0xc0417845af8b5e 0x114c22b85dc85e3 0x5060a085c291e3)))) (q (q (q (w 0x23d627d84fd0bc9 0x47c29c48ff80f6 0x19c2a149058252 0x156a484c5b1022a) (w 0x16ca41cc8391292 0x4b42d5486790ce 0x22942df490b8b9a 0x169c092855a914b)) (q (w 0x47c2b740d581aa 0x15ac08d85549223 0x245e092854e9227 0x5062d2827d0281) (w 0x1512495c49b0e41 0x4de09d855b026e 0x26ca09dc97908e9 0x13e21e2c3c50976))) (q (q (w 0xc1c29944bb8086 0x24de20f81648a67 0x114e22988f10b6d 0x245a2dbc6a10565) (w 0x110c2e746a1823e 0x168c09485408887 0x10144af85a691e3 0x4dc09c85a6880b)) (q (w 0x4e63508912826f 0x1a8643985eb039d 0x155a489c9c709e9 0x16922abc56d0236) (w 0x5ac29d49178a02 0x3c400449398a8e 0x243e48787dd008e 0x5924a4c4ff0b65)))))) (q (q (q (q (q (w 0x38c08940b5816a 0x151c348853a929f 0x254e27f89d08a77 0x217a4acc06f0225) (w 0x90a42fc53f0bd6 0x225c2de47598eb2 0x107c40d82b4912f 0xfba4afc1611037)) (q (w 0x16a24b4c4471202 0x13b4275871307f2 0x10ea389c3e70a02 0x241768313007a) (w 0x5e403b80790046 0xcc0b2820d0426 0xb2c38981ef03ca 0xfbc207841f0e4e))) (q (q (w 0x25a423a873d08e2 0x123424481ff0d36 0xe0a011c3a1073a 0x15cc019c94709d6) (w 0xfbc41a83a10712 0x8c1b184871202 0x1de280857e8047 0x8a40b282890439)) (q (w 0x14042d44079855a 0x8e011852082f3 0xab41ed81bb08e9 0x123a165c1e50566) (w 0xb2c22282ed8eb2 0xca165c4c5083e 0xfbc16583a10712 0xf82243c02309b2)))) (q (q (q (w 0xa6a389c4f70efe 0xab423a82130376 0x15f203cc4db00f2 0x1e40ea814b1296) (w 0xf6c0a88149128e 0x131420f87130232 0xb2c2438363091e 0x13641d084ed07de)) (q (w 0x8e480802309b6 0x248a03cc4eb0dc9 0xd8c1c142138042 0x8e0118916890f) (w 0x14fc38588570b45 0x5940ff81ed0fee 0x113c0ea85ab0b22 0x1b940f581648dcb))) (q (q (w 0x195434d46e5889e 0x6040b2471383fe 0x1c4c22786e50812 0x136426d847d0a02) (w 0x8c260849b09ee 0x16ac30b85908813 0x59433581eb10e6 0x102424d84f9077a)) (q (w 0x8c260844f03aa 0x1e42bf44098a02 0x102c3d88555057e 0x14040b2818103d6) (w 0x126c1d083890812 0x195401184c1089e 0x8c26081ff0d36 0x1a4091878080f3))))) (q (q (q (q (w 0x15542d1853f0813 0x14040b281eb03da 0x113c1de870a889f 0x224c3fb8471089a) (w 0x1e41d081ff0d36 0x20d401184c10936 0xf92011c0230982 0x1f540b2407983fe)) (q (w 0x111c23a81e5089f 0x1e448387c1057a 0x1ee203cc2b509b2 0x126c0b2457f83ca) (w 0x24ac0b246558a42 0x15fc32a83ef0cd7 0x15fe0ff88af09ee 0x79423a81bb0559))) (q (q (w 0x1e415a857e8dcb 0x1a7c03b40798046 0x59424087b90b6a 0x126c27684eb07ce) (w 0x50c374407782f2 0x212c12380b70192 0x1c13b86f706d2 0xc4c17b80490006)) (q (w 0x6ac0d981b510da 0x1dc32a844d0f72 0x1324207841f0826 0xaf41f281190d2a) (w 0x8c03c81ff0f82 0x6ae161831c80ef 0x1cca18ec5010b45 0x14840bc840f07ce)))) (q (q (q (w 0x13ac03b87210986 0x1a5403c831d09da 0x7fc1ee84f70046 0x126429240238046) (w 0x113a011c5c70046 0x171c48b82b50dca 0x171c263849903fe 0x1dc1e584f880ef)) (q (w 0xd8c01940798046 0xe243148229091e 0x13041658829055e 0x136c3b386c907de) (w 0x171c48b807909b2 0xf5c1d083d9073a 0x17c2011c02300ee 0xce26f870f0452))) (q (q (w 0xe1203bc87312d9 0x11ac39b40798586 0xf4c2634179869e 0x15bc3638558863b) (w 0x165408c8149029e 0x594143827087af 0x90c12089270192 0x21743e683d99232)) (q (w 0x54408c8a1c889f 0xf5c0a7844f128e 0x452247c02308f2 0x2dc37344c380c6) (w 0x140646284c689bf 0x91a292c58d0565 0x1bc0e8816709be 0x15fe1f9840c89bf))))))) (q (q (q (q (q (q (w 0x19560ba82c90f4e 0x55a34fc9a107c5 0x1cd20abc08b00b2 0x1c06446c7889a) (w 0x25c29346e58006 0x5f40d3436b86d6 0x73c0498039001e 0x89c08a811303a2)) (q (w 0x23a007c2a7054a 0x105c3cb403982ae 0x6dc366409382e2 0x112445541578e7a) (w 0x69e037811682fb 0x1ea0dbc9a107c1 0x1b441f242278992 0x1164365414d829a))) (q (q (w 0x8540508278854f 0x149e091855484f3 0x20dc19846cb8a7e 0x1ba61a481568dcf) (w 0x169a37bc33311d5 0xfc40bc46b98d72 0x13dc455847308ea 0x6e40484179877a)) (q (w 0xf44264470b8366 0x104c41a87208e27 0x1cce18082f28e4f 0x151239ac4dd1235) (w 0xbac02646b78d6e 0xaf439e87248eb3 0x16ba392c3450d16 0x49450145518aa2)))) (q (q (q (w 0x12d612884b48b5f 0x13d23bfc4130e39 0x52c2ca4781922e 0x8400188ee8297) (w 0xbfc39b47978fd6 0x135427a4837886e 0x22be092874090af 0xb4e38e82d3080d)) (q (w 0x20da477c3bd0b61 0x13f42dc46698cd2 0x24660f489a4920f 0x1d8a44cc1491131) (w 0x49427b82a30bf2 0x17e615989168547 0x93a3b1c4f7110d 0x261a127c2170df6))) (q (q (w 0x8a424646fb814e 0x1aaa443c4f70462 0x132248dc3bf029e 0x11d23e9c2470fa6) (w 0x136c3ee492b869a 0x188c41487a48fbb 0x16c1a980908c47 0x1e9625b85888123)) (q (w 0x10a4a5c0430749 0x1bec13a4969829e 0x84626d82110c1e 0x13d213ac1430c45) (w 0x133e267860f88be 0x19ca231c4630c0d 0x181e0e881d30c4e 0xe2e1c5838d0a55))))) (q (q (q (q (w 0xf221c6c4ff0df1 0xb5434c452b922e 0x23d216ac32d065e 0x16dc0b246239352) (w 0x20bc46b46fb8462 0x1aae3558916905f 0x22f2132c27b04c9 0x24442d248d7873a)) (q (w 0x25ce16a89829223 0x19d24bcc4b109e9 0x111c392467589de 0xb416d808a8e4b) (w 0x2843f7402d857a 0xb6e1b9810a8143 0x13c4265894f10c9 0x10441fe437383ba))) (q (q (w 0x10464bd80c887fb 0x7123f7c0d30191 0x24d421282b905c2 0x252a432c209042e) (w 0x10c0644981925e 0x85c1708934930b 0x71615c81c50412 0x182334c4f70cd1)) (q (w 0xc740a389310576 0x1a84334808f0116 0x27b41f881fd031e 0x57c0c4841b083e) (w 0x82410b8935077a 0x23e4fa87808117 0x7f41f8891d141e 0x4c04581650332)))) (q (q (q (w 0xef44e4820911e6 0x1ea2045c217040e 0x594179841b07e2 0x3d449886a90576) (w 0x113c2528149063a 0xef406382150116 0x82410b8207126a 0x175438185d68117)) (q (w 0xcdc27e83f68baf 0x21cc2eb85430b8a 0x113c25288ef02a2 0xfde14c89c9077a) (w 0x175e1de811911c5 0xf94199896d0b81 0x4e441481950712 0x175c2d8887500de))) (q (q (w 0xfcc206829907ee 0x2dc10b83bd0116 0x81c00f80c7047a 0x247c159408b838a) (w 0x65608c883901aa 0xe0a0e2c6530b95 0x454088806b0002 0x592000c4ff0df2)) (q (w 0x2035c41f0d06 0x12bc2ac85bf0722 0x2dc10b825d0b8e 0x22c06381950016) (w 0x1b9c2d84001840e 0x2dc005c7a710ea 0x654000801f11e6 0x13e2045c207018e)))))) (q (q (q (q (q (w 0xfde00082ad04d6 0x59443287ab0afd 0xabc0a480f501de 0x85c22783f70896) (w 0x31c11e8209042a 0x3d60458207003e 0x20a43b081471381 0xfdc185805e87ef)) (q (w 0x46409c81031352 0x2194005815f0846 0x13e4206826f119a 0x2dc1048215126a) (w 0x7c06388f3047a 0x81c07a808b0002 0x236a02fc21707e6 0x1e9c02f444b85fe))) (q (q (w 0xd3c4e0405f8002 0x46409c89a91052 0x85c49a841d0016 0x31c47980b70412) (w 0x17c10380f5003e 0x2202000c08b0002 0x1efc064400b89ba 0x22e4c084f880bf)) (q (w 0xc10a805f0576 0x82410b8935083a 0xd6c01740f58002 0x4e420283e501c2) (w 0x1a54471402f8232 0x113c25d80c8889f 0x25ac20f80b7005e 0x1c344398116805f)))) (q (q (q (w 0x9dc07180410092 0xbc0f3884908de 0x27ac498837f13a6 0x2dc10a80f5098e) (w 0x5940cb841d0006 0x24744b58935083e 0xbe00082170412 0x17042e3847b0b85)) (q (w 0x7ec26384930532 0x5940cb800b02d2 0x24741f88935083e 0x3d600082170412) (w 0x1b1c08a82eb10e5 0xedc32281bf08de 0xaec02b844d080a 0x3d440c805f0822))) (q (q (w 0x65c00180b7042a 0x25ac49a841f02ca 0xbc4668001123a 0x15e104823d042e) (w 0x454031875910e5 0x17c15d864510f2 0xc05b84c70822 0x27ac459893080bf)) (q (w 0x233402b805500be 0x5940cb802f04de 0x24d448e841f12d6 0x41048215042e) (w 0xf6c330402f847a 0x85c1a14055865e 0xabc48b802f141e 0x1aec13b40578232))))) (q (q (q (q (w 0x3d640c841080bf 0x15c0cbc0b711c5 0xdd4170808a80af 0xc40a84c7098a) (w 0x238c25d81948117 0x65602b826b016e 0x134173806f0631 0x324070807f010a)) (q (w 0xf7c199813d11de 0x22c507811907ca 0x15c133826904d6 0x24c41bf82bb005e) (w 0xc0ca80f5098e 0x85c10a82090002 0x1fe43a88ee80af 0x1e0a02bc057032d))) (q (q (w 0xbc135863f12a6 0x227c270408580ae 0x272406884930886 0x25a44a984c70f4e) (w 0x324367864301a6 0xc10b84a5010a 0x23c10a8001005e 0x1e9c331821702d2)) (q (w 0x23bc4c2402f805e 0xc02b8315005e 0x19f2000c2150002 0xbe27b819d0d1a) (w 0x91c3958401078e 0x85c1de89531392 0xc202bc0010412 0x24d2018c00300a2)))) (q (q (q (w 0x146104821700ae 0x85c123891d02f5 0x206c00180010412 0x82410b805100af) (w 0x85c104805680a3 0x216000824680af 0x22e04289331379 0x27da047c001042e)) (q (w 0x85c48b816908a6 0x75448f85e281eb 0xbc22980f50fc2 0x59c0bd89350802) (w 0x1440018209042e 0x91c02b808f02be 0x206c045402f8002 0x4104821702ca))) (q (q (w 0xbc111824680a3 0x85c000885d0f8e 0x1e0a000c15f042a 0x600080578c82) (w 0x6042a283af048d 0x8240688165123e 0x46415686410002 0x344411408b855e)) (q (w 0xa2c13d8641042e 0x600080510116 0x17640ce82710011 0x13dc0b2865b050e) (w 0x184261802c8117 0xe943728155056e 0x131449084990516 0x5c40c089350992)))))))))) (q (q (q (q (q (w 0x4640458161030a 0x90c05b8743094a 0x90427b851f0086 0x23e2000c0570002) (w 0x834121402d89ee 0x18636b857080af 0x24fa047c5e70b99 0x34207ac5450bd2)) (q (w 0xe6209ec5bf09fe 0xfc447d415581a2 0x8564c58156832b 0x88e35f80ab130d) (w 0x1f52133c481098d 0x9a6106849b05da 0xe92137c3a10991 0x1b341bb865f03fe))) (q (q (w 0x132213bc9010f0a 0xbfc19743198d36 0x2dc50e43438662 0x100c02a43998232) (w 0x15603d84c7098a 0x6cc0f18399055d 0x1d520f1c18102ca 0xaf424c89fd13ea)) (q (w 0x131c20c84030686 0x89e03d84f9044e 0x78c15981510731 0x156c43185708733) (w 0xa4c06883990b2e 0x59411380d3055a 0x5c40f182b3016e 0x173c2f486b6844f)))) (q (q (q (w 0x5140a484d90b2e 0x57c0c2829b126a 0xacc15682270e1e 0x8f4068807b03c6) (w 0x15430541e389f2 0x27d202ac1611252 0x131c262840105da 0x1860308596844f)) (q (w 0xa4e08c8151028a 0xabc118822709e9 0x116427c84cb00f6 0x14d2113c0d10526) (w 0x173c0a8834b12e6 0x5840bd8055044e 0x7405b80d103c6 0x5440304055847a))) (q (q (w 0x173c2f4862e80c3 0x78c32186e483c7 0x18c00e816700ea 0x20415741e381a2) (w 0x4640304227855a 0x452030c0b701a2 0xf842ad85710236 0xca40048699018a)) (q (w 0x100c03082b30106 0x207414884c705c2 0x3440b0817b0462 0x1c4031801d016e) (w 0x1ec02a81e3044e 0xb8637a85248107 0x20c170814500c1 0x1ec02a81e3044e))))) (q (q (q (w 0x22240d9844480ab 0x90437a82af0566 0x22242f3884e80c3 0x182041c59704f6) (w 0x18605b80d10526 0x78e08c80d112c5 0x46436b89610a71 0x52405b81190ee2)) (q (w 0x23cc00f8602844f 0x19642638411072e 0x2dc11381e28527 0x1ea0f1c05500c2) (w 0x20a113c0a30526 0x20e12081fb01a2 0x13941d4881307c1 0x1314249864f0106))) (q (q (w 0x9ec44481890de2 0xabc159860b0b6e 0x1ec02a806103c6 0x19cc313826080ab) (w 0x7344a6860680c3 0x20c49f853c8107 0x1860a880610107 0x18415981810b19)) (w 0x193c0fd816704f6 0xc3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1008928925031030967),(5,8892389113697800659114),(7,4722861914566005358606),(8,515043509127709532471063355532),(13,999913480378728583),(17,1121528813466951794),(22,1099011914909606109),(23,9187482954240879911051),(24,435807186068978857755702050955),(25,73148904453262622925971624),(28,4543774792309250267780996622565512),(33,15034212505),(39,1085494517749383337),(40,1121499123834839212),(42,594278321877792487381476237440),(43,133602945179798),(47,9224218816400467427350),(48,39881586514526086000917973388458516590),(53,619045284167350265664396288180),(54,1117025762320244814),(59,927820694988390479),(60,531481386784776214),(61,1117014766332076160),(63,123710023663638),(65,72544183090852949463007270),(66,1121499123834839206),(67,1085473624679514269),(68,1121528811051475125),(69,552179595091982545331145597062),(70,15435685959),(71,8634085085593186295858),(72,72845344589573134576918664),(73,72846303851798961763590289),(74,34456525915544701768908806),(80,1126003273486229651),(83,1126033512673271955),(84,14228807835),(85,14161469587),(90,8228090128972100378763),(101,1013423729370775712),(102,508942495712018457),(104,106115154051169),(106,123158188458017),(107,5792966772361025167496),(114,134702188298408),(115,927847080649818134),(117,7969817691493806317718),(118,1523835),(119,136905439453353),(121,1121529911972421813),(122,8264789925498010206246),(123,12483526811),(124,123709286916303),(126,534850549461091679044518412422),(128,1117021362931564587),(129,465519862336850895076083253388),(144,1103505068572344472),(153,864776900026572833),(154,927825091357057057),(155,1008911879848984609),(156,105563586494497),(157,8892393607393635164192),(158,15033966775),(160,1080992566315024443),(165,102265050628118),(166,8302025739450220486801),(170,579423645352737370483055886386),(171,1121528813870252205),(172,1085494517682217105),(174,85772108308513),(180,16242262139),(185,71637378225854510466957447),(188,616567288468599684212614488240),(190,9187564045425672847533),(193,15436406921),(195,103916399558813),(200,3947837442596651810822),(202,75566793013024718954381484),(203,13825663008),(210,1121529913650340019),(211,5301813270),(212,9187437903399454187670),(213,495452589161791502),(219,72846082666533005322223776),(222,8744693534779314937998),(224,6752057803121543561239),(225,8892389092256384262289),(226,8634112177563386011744),(229,12483518599),(250,131953543487632),(251,131954281685136),(252,495439392941621265),(254,8670987650768647307402),(255,132506252378321),(258,2474736240110525125179245532102696),(259,842273747645841542),(263,9224218816401206624403),(264,1094498969231777973),(265,13356163207),(266,9187573055923462873261),(271,56826413423925238221193362),(273,9224466535821591634098),(275,41709092459620503613357216362742866048),(279,70376932425841),(287,1121528813937098924),(293,56631426146359),(295,1094477526070419594),(306,851247403742085146),(307,1121529913113510067),(308,1121529913046130869),(311,136904768757913),(312,846779545826812051),(314,1085491220153868441),(315,1121528813869990040),(316,9224214310601817776275),(320,66524815990816),(321,1121528812863652044),(331,105565801365660),(332,16242229367),(334,1058458625931436205),(337,67404514327510250640834585),(339,67078129066049),(346,136905372663977),(352,66498779238544706291048588),(357,5050924179499573091306492118180023),(359,8486398574354947539078),(361,1044962122311278798),(362,8191349783555661750414),(364,517946396499173401),(365,66498779342142890883367052),(367,1099011913835569335),(368,869298644012236945),(376,128657693196491),(380,4462605538907061055616509398958228),(382,8707921672963121193146),(391,508963388043436046),(395,508950743660183622),(396,136904768757964),(398,1121530462735163553),(403,73753441132048326315131060),(410,544988886527975456),(412,1121529914053157045),(413,1040455771018895529),(414,1013429227197423769),(416,936862535504150543),(417,999912930488664206),(418,1121528814205788361),(419,136905507012789),(424,123709286916241),(428,1085494517279621265),(434,869298644481998993),(437,28110587807869520008265734),(439,14832787602),(440,1126033512673747122),(441,56523849661879035453767694),(446,131956832059503),(448,1094477526070435995),(453,224306882355276),(454,53332219789341),(458,222657614946376),(467,123155772473377),(469,224306882388040),(474,10201342041),(476,508960090112655377),(477,14832705692),(482,316949526759104562147468214304),(491,123708011659425),(492,7121285486199063249048),(501,10470252679),(507,9187491980682728808593),(510,4464621033075656671287),(514,123158188490785),(516,5301805073),(528,1085495617529675945),(531,9150670557827942711496),(533,8375371309099063795754),(541,1062978720112394410),(549,1126029113486319786),(553,131957100494959),(558,128658297176175),(561,56628540211242),(564,2596450522304480526742089292513312),(575,1121529913449103539),(579,116006396297238),(583,9187564039925564448897),(594,1121502422638190752),(602,4243043903368260165654),(604,132506721984685),(607,576527280541982745),(614,62129319829521),(615,8590901355),(616,1035941176476131399),(617,8523328107792261324935),(623,6752003770370637430801),(640,1121515066753458342),(641,57181517504567),(642,544971293066526745),(643,534850550014494001255939178630),(646,213856219643910),(647,8671005664617467879563),(648,213309618290737),(649,222652312666118),(650,224851335921670),(651,224853617901608),(652,98967926169768),(653,136355079839911),(654,53331012018201),(656,1126034063570518228),(657,75566719230552023475134634),(659,864774695634083857),(660,4464621033075656900687),(661,864744460675317792),(662,128105185681579),(663,837755299107913761),(664,70376462598251),(665,132505983885488),(666,1013430876330533009),(669,8486322008206633730062),(680,1116998272919207993),(683,927827295346475041),(686,3758546982),(689,136905439895721),(691,1067475719784079514),(692,106113409425553),(697,1121528814004265138),(700,66524144779289),(704,113261912113175),(707,15436529783),(710,103915929870504),(719,16241868923),(727,5302132761),(730,126456119574705),(731,1121515067424448672),(733,1008892084880678937),(751,123708011618461),(753,927820695457890342),(755,58827899101234),(757,131954281414705),(758,72543851081007913249931343),(759,14832836817),(760,8929260061856581976232),(761,1013431972486389905),(762,60476361097233),(763,70373106745361),(764,11812470913),(765,1094503917638443206),(766,119303521828929),(767,9150666051479267770566),(768,119311240405195),(769,8191331766408306016398),(770,116562259992721),(772,102258943852576),(773,1080970024716599440),(774,85771571437601),(775,70376932425835),(776,1917039),(777,16644882551),(778,16644489335),(779,58827831902222),(780,123154966519841),(781,1094477525801844870),(782,30238717452302),(783,1085491219751624864),(784,132504104542368),(785,72543851211624397004841089),(786,102814874558598),(788,869296994744795292),(789,105565331054656),(790,869293696008650912),(791,62125628506126),(792,126457193234599),(793,4362256401),(794,1121528813870096557),(795,136351925067834),(796,1121529912374952103),(797,8633913975194819624974),(798,1094504467595583658),(799,16779059407),(800,16644833409),(801,136904298733721),(802,1121528812594897041),(803,131951596937240),(804,8191291231262276378768),(805,68009899709672679297040544),(806,103916131229862),(807,15704998011),(808,8121114734),(810,73148535482360048163152007),(811,132504104411281),(812,1130538209128112274),(814,113262180384783),(817,16108044399),(818,58829174169648),(819,1126029113016426669),(820,72544220164528519331299500),(821,75264598474125007253766312),(822,66528171458585),(823,531455546046595097),(824,8523395675534191083655),(826,535990485245509674),(827,15436529703),(828,1080977169930895409),(829,62129588371516),(831,869297543963803808),(832,69823804902845401987997718),(834,14899699826),(835,1085473625552003228),(836,106115422814368),(837,132505379938511),(838,1126029114626760843),(839,1126029114626662539),(840,56628540211214),(841,851250702679670816),(842,1085491220020134095),(843,131951059542065),(845,136904298930380),(846,75264598474127207283941558),(847,72846082666535204345479328),(849,1094477526070509718),(850,1013431976446238880),(851,1094477526070542490),(852,1004408832326475930),(853,11611144321),(854,10201727009),(855,531481384569946134),(856,119310837670022),(857,133603213631638),(858,1126033512673812693),(860,1008928924963438656),(862,2147696665),(864,132504104689824),(865,10134085664),(866,7919771755),(868,1085496168627806416),(869,864774701003046945),(870,1121528813870252208),(872,123709622419609),(873,106115422855328),(874,97317987139598),(875,32437740740630),(876,16309272763),(877,85772108693537),(878,999913480378343563),(879,100617260572810),(880,53332488683552),(881,9224489063168194805970),(884,9187564043226247192749),(885,5906153527),(886,3691249690),(887,100064149061742),(888,16309379294),(889,1085494518957400233),(890,106114214789265),(891,941318849084194848),(893,75264672148490418874843296),(894,9187491980133442781341),(895,106115422724249),(896,9150679563924799938729),(898,1094503917571096749),(899,70376932360295),(900,123708011675801),(901,7674696810111240904840),(903,126456119574696),(904,132504104468625),(905,1121523865665396945),(906,136904701575337),(907,1121523315976364201),(908,9224493566767821938869),(909,8966176093294126809288),(910,1044962122311254216),(911,1040455772629557383),(912,1121530463808970968),(913,8191291231262276378759),(914,75264524660122166580863181),(915,9187577559523358728417),(916,1080992019110232231),(917,9187568551774012211367),(918,9224493566766748197045),(919,128105386942614),(920,136905573965977),(921,121509860958346),(922,1058470170803527819),(923,9224435015574619799756),(924,869297544030847121),(925,1013431976244936864),(926,1121528814205984976),(927,1099011915513651410),(928,4722659247085215547417),(929,12282380423),(930,1008923428546789520),(931,70376932360247),(932,508942495980584992),(933,2031735),(934,8634076139976448901318),(935,1085496168627699916),(936,66497229585940075653529739),(937,9187573055923462799573),(939,136905506881749),(941,43432856985617),(942,127005875183751),(943,8892344075504718160017),(945,1004405533187612826),(946,1049465722005545138),(947,9187564044875917402320),(948,3691249678),(949,1117024664016519257),(950,9187573055923462873301),(951,106115422748829),(952,837748699420688406),(953,9224453029973129404618),(954,8966198612941531087050),(955,576527830432489551),(956,130304208887976),(957,9187451396603800944700),(958,1085473625619144864),(959,9187564043226314293448),(960,105561304514670),(961,123158255820928),(962,136905372786904),(963,544757697290793403921059741836),(964,127005875314838),(965,1085473625686122641),(966,9150679564477508780242),(967,1094504467595583690),(968,869298643475431581),(969,702645114417446940),(970,1818747),(971,5050916749138959118962452740759694),(972,127008761258150),(973,100067169329286),(974,136355885252797),(975,75566571647587286406250699),(976,8966180598543021744334),(977,7600896313671134330912),(978,128655075237994),(979,15772401851),(982,1085496168560591049),(983,78622262517808),(984,133603213631654),(985,1044962122311057576),(986,1884279),(987,9224457533572756660429),(988,9187564032779745624237),(989,1121523315976560841),(990,1044962122311344334),(991,136903761952921),(992,136905372664009),(993,8892389116998885998797),(994,549472143847800861),(996,136903694917813),(997,1884271),(998,1121529364297031849),(999,75264561576132710451806408),(1000,1080943081916399648),(1001,9187523497083960484006),(1002,136905506881717),(1003,15705358447),(1004,616566985867583820107105132576),(1005,1085496168560664777),(1006,1094478076094898330),(1007,9187564045425740407009),(1008,106115422879917),(1009,1094501165839081640),(1010,1121528814138876129),(1011,1058462474557808840),(1012,9224430507025579327626),(1013,1121528814004134022),(1014,1085496716772614289),(1015,977369639960068230),(1016,10469466139),(1017,999913480378474635),(1018,9224493566767822184658),(1019,1085496168627699915),(1020,8670969628123868012742),(1021,9187564044874642219212),(1022,900812295659192457),(1023,1085481872359006368),(1024,1094477525197996179),(1025,1085496168560468137),(1026,1044962121035997319),(1027,136905574113449),(1028,106115557187752),(1029,134705007132872),(1030,8892375600151817486536),(1031,596749667968012839111263264920),(1032,4353949547791886106646),(1033,1121520016837714127),(1035,9187568541327712329888),(1038,136904768463029),(1039,62129789255697),(1040,74962367014719950362837190),(1042,1094503917571096746),(1043,576522879072960544),(1044,123709890822301),(1045,222105711312945),(1046,1126033512673779925),(1047,869289296821198993),(1048,1094503917571219669),(1049,14564352146),(1050,9187564045425740357849),(1051,9224435015574619824334),(1052,123155504037921),(1053,8302034753246746378385),(1054,106115020071065),(1055,869291496381350045),(1056,8117414157133615882380),(1057,1126003273486385299),(1058,91816603287566),(1059,1121528811319820457),(1061,75566829861463123251609746),(1062,1040455772025569414),(1064,8265082711149896015921),(1065,1040450824827379878),(1066,4908912643604833284015660507250834),(1067,576525631207882811),(1068,544997681681137689),(1069,7600923311626579689510),(1070,132504104689837),(1071,72542633375180879733194790),(1072,869298644482097320),(1074,75264487744096777625034920),(1075,1008919579114192929),(1076,1013431426220679325),(1077,1121528814071316649),(1078,1126029114627170474),(1079,64878770217019),(1080,1126036812416835810),(1081,13825605647),(1082,5301862422),(1083,869297544232149137),(1084,123158188392481),(1085,531454995955236889),(1086,136355548946544),(1087,1080966175620202523),(1088,9224457533572756381866),(1089,1491063),(1090,1035933474257379361),(1091,1094497319091937461),(1093,1040455772562309254),(1094,1094503917571063974),(1095,9187564043226314383566),(1096,1094503917638443174),(1097,1085495068646342832),(1098,75264672184532410771611800),(1099,1117025762320228430),(1100,123708011552925),(1101,132504104698025),(1102,106115422920864),(1103,15033663581),(1104,9187491980684070985881),(1105,1121530463741853863),(1106,15033958433),(1107,134705611301043),(1108,1085496168560730313),(1109,1121528814205984944),(1110,106114483200145),(1111,576496490122706969),(1112,132505379938449),(1114,1094503917571219657),(1115,74962256293718161576345768),(1116,954879133305340103),(1117,6862999541770311876754),(1118,136904701575369),(1119,132504104444049),(1120,136354475475033),(1121,1080981022584717456),(1122,134702456807590),(1123,1089973376687440038),(1124,132506252353551),(1125,1121530463943221474),(1126,9261355500028149792934),(1127,9187564044872226013353),(1128,1085473625149415592),(1129,132504104632497),(1130,32437740740622),(1131,136904701649097),(1132,9187564044875917443254),(1134,900812294585450633),(1135,3959832605),(1136,7969808679346547925128),(1137,13824688150),(1138,106114214731921),(1139,35738087718944),(1140,9224489063168194543794),(1141,544988887132012576),(1142,114912791191690),(1143,15101321294),(1144,927847086018904097),(1145,12282093703),(1146,16644964481),(1147,9150666051479267508390),(1150,1103480874954039442),(1151,1117024663882965175),(1152,136905574195431),(1153,1121523862846480534),(1154,85771571175457),(1155,131955220815950),(1156,113259361599510),(1157,1053965470992777249),(1158,8892384582609375928487),(1159,75566829690313692826280070),(1160,12886179873),(1161,128651451351150),(1162,1094501165839081649),(1163,1572993),(1164,123708011520145),(1165,1004415979554709657),(1166,1121529364297343156),(1168,1035934029785260210),(1169,109413689245831),(1170,133603213631623),(1171,842273747176317063),(1172,1103513863054598288),(1173,1085497266461343889),(1174,16711819465),(1175,9187491977930661314694),(1178,136905439903924),(1179,1121528814004240556),(1180,1035927979517337616),(1181,123708011577497),(1182,9187564043226314096808),(1184,1053944579600334891),(1185,544755279439118145865691332752),(1186,102264782405655),(1187,12215058455),(1188,123159127793742),(1189,1008928926641848520),(1191,10402136078),(1192,1085495067438088337),(1193,16107962497),(1194,8966176069101918019757),(1195,545000433010532377),(1196,5301862426),(1197,1103504516803125429),(1198,1103514962096447634),(1199,136905439977641),(1200,2147663889),(1201,1008885487810904086),(1202,15705161839),(1203,1035911484024561697),(1206,56630218186766),(1207,2147696657),(1208,100616455266439),(1210,842273747176325286),(1211,8523395675534191108231),(1212,576527830231138359),(1213,136905574064281),(1214,35738154893344),(1215,35738087784480),(1217,1013428677307007121),(1218,1008928922212122758),(1219,1126033512673460370),(1220,544971292999606304),(1222,1103488024061411484),(1224,8302034751048058667153),(1226,136904768585881),(1227,9187564039927511089312),(1228,66498926925102680015872140),(1229,1013431976714248337),(1230,70376932425831),(1231,62126769528864),(1232,1085489020795486384),(1234,123708011577489),(1236,9187491980683265704093),(1240,1085495068646301872),(1242,1126029113016328365),(1246,9187568551774012203175),(1247,136904701452441),(1249,75264524615086170910752925),(1250,58337017233056073467568161),(1251,1917051),(1252,1982587),(1253,16644980855),(1261,67404698835511979269128346),(1262,8590876779),(1264,15436726383),(1270,136904835407983),(1274,1982583),(1275,133049497895022),(1277,1121528812259319953),(1278,1966191),(1280,1490967),(1281,5301862425),(1282,131949986267254),(1284,132503232192657),(1286,1121528814205477009),(1287,16107815023),(1289,134702188167317),(1290,824241202563252238),(1292,32439284269085),(1295,824219208169742350),(1296,9664208945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521792,get4 s2521792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xabc0ea81510105 0x8a40304083855a 0x90c12381670106 0x182a030c66300aa) (w 0x27da041c2b30302 0x18437889c913fa 0xd2c39d864a80c3 0x8a42c641e382a2)) (q (w 0x98615782b30dea 0x15c412181fb11bd 0x90c13081450b2e 0x3d4068806100aa) (w 0x59c03085cf08b2 0x1560688055048e 0x5242b6887311a9 0x15602a85b080c3))) (q (q (w 0xe7440e840303c5 0xacc4c182e10b6a 0x254c1208151055e 0x254a07ac055120e) (w 0x23d407a826102a2 0x19e42f140f580aa 0xab40a4829a83c7 0x57c0b081810106)) (q (w 0xab40c4847e84c3 0x231c0af81490536 0x254c130824102c2 0x188a130c0f500aa) (w 0x18a41cb890701f2 0x1544a982610b6e 0x98602a88f502c2 0x152a149c8f500a9)))) (q (q (q (w 0x4640a4887f12de 0x1b5a170c9530d56 0x1922176c247016e 0x131445188130806) (w 0x4bc1768929098e 0x15842a585df0aee 0x254c17081650c86 0x3d402a85b90b3a)) (q (w 0x15427e829304c2 0xf5c27f896280ab 0xab415781ef0232 0x15412380b70c9a) (w 0xab4069880e81eb 0x3d40b281e50d56 0x91c0518659098e 0x3d602a84f90482))) (q (q (w 0x15342bd806511a9 0x54408c84fb0b42 0xaba097c6410292 0x7940b282618c9a) (w 0x4bc30f83e11342 0x15407a86410692 0x98446882b281eb 0xb2c13d8154825f)) (q (w 0x7943788485055a 0x131c0fd81650442 0x1ec27c80a30cb2 0x7bc11389628147) (w 0x464051864d055a 0x90412380b7025e 0x15427c80f501a2 0x240423788548147))))) (q (q (q (q (w 0x82c106822d1206 0x10c43fb40f5847a 0x1c03a812f865a 0x127c345873d0fde) (w 0x15cc00e87851202 0x7bc07a82430b6a 0x2404387407589f2 0x1d415682290462)) (q (w 0x1bc419f879680eb 0x1fac019847511e6 0x59425c86350376 0xaba019c8d1055a) (w 0xce01980750112 0x4ba03ac8d50f25 0x146c23881d100c6 0x13e40ea81ef0c92))) (q (q (w 0x19041a484ed02ce 0x1d3207ac03300f6 0x146c19483030862 0xd2407a89b108ea) (w 0x28c019807b0c82 0x1c8a019c05509f2 0x2512051c17b0c62 0x1ea03ac11500ea)) (q (w 0x1bc443540f58c82 0x18840a480f512be 0x154019868703d6 0x4640a880608067) (w 0x4be27d85bc80c3 0x224468407b80f6 0x18431082af0566 0xcc2c9805500f6)))) (q (q (q (w 0x16cc4a480d080ab 0x442019c03300aa 0x23bc09e40558382 0x2192019c03300c3) (w 0xab4490891501de 0x22600084f880f7 0x22426d89dd0ba1 0x254c06887a70b9a)) (q (w 0x23fa044c0330002 0x1b12068c08911de 0x1942a5854913ea 0x5943f081d503a2) (w 0x5444948935030a 0x5560b38663094a 0x100c1ed864903c5 0x55445184c7098a))) (q (q (w 0x198c252815102ce 0x22447780d10f4e 0x21412041558066 0xcc0688155010b) (w 0xcc04488ef0db2 0x1b641e980008113 0x217404284a50c72 0x482068c0330112)) (q (w 0x24043ed892f01a6 0x1e9c2da82710f0a 0x5940458287055a 0x249c12180d10f9a) (w 0x1294042885d00a2 0x22e07a80890066 0x2332068c85d07b1 0x58444d81eb121a)))))) (q (q (q (q (q (w 0x53c27c84dd01a2 0x224019885d0116 0x22604480330d82 0xcc04488ef0001) (w 0x403086d88003 0x6b405040018066 0x1084449403384f2 0x226037837280c3)) (q (w 0x14fa045c16f0109 0x286482856b023a 0x1f0a068c13d122d 0x123c48b40d38576) (w 0x2e0cc800a81eb 0x1ae2049c1ed0125 0x136c48740d181a2 0x5561de89848243))) (q (q (w 0xe12018c15f0061 0x12cc03c41c1895e 0x7b6284882683c7 0xf12105c50b08d1) (w 0x142c3bd42218a16 0x8a623284de844f 0x9c614f89170549 0x211a13cc809122d)) (q (w 0x58c48e429382be 0xb8622c885a8597 0x150a176c46510bd 0x4181c5590eb6) (w 0x4f40a8814f0232 0xdce27d85c88653 0xc6a1ccc4fb0a99 0x1bc000408d811a)))) (q (q (q (w 0xe7627d85a08637 0x58c043877d0c51 0x9821dbc329075f 0xc6c14d82b30daa) (w 0x419483b708ca 0xaba14dc329055e 0x188414d88090652 0x177c0b2429b8652)) (q (w 0xca4310813d0536 0xca4369429b876e 0x150c08e856e876f 0xa2c12380b7022a) (w 0x59437a82af0106 0xc6c194889d076e 0xc3c2e040838536 0x592187c5430b8a))) (q (q (w 0x23d427a4329915a 0x20c23280ed0536 0x1712041c74b0002 0x13f42bb429b89fa) (w 0x119418d81d0876f 0x6cc0b2826102ce 0x415981d5055e 0x9860f185c083a3)) (q (w 0x120438b80010712 0x3bc1208189098a 0xacc0c08247016e 0x3be04181d10b6e) (w 0x156074827f00a9 0x3a607785ed0001 0x3a40ef81190451 0x14f2074c00101de))))) (q (q (q (q (w 0x3b4074853900aa 0x3bc0a481510232 0x21cc232884480ab 0x5440418055010a) (w 0x3a6000831501de 0x7463f088610559 0x5c40e881d501d1 0x3a60418055010a)) (q (w 0x3a402a807b0105 0x13241e986d880f7 0xa1c0e8872b030a 0x214074807b0552) (w 0x1e0c04180ef00aa 0x7141fd40558536 0x1c4203dc5d10966 0x1b0c00040e982a2))) (q (q (w 0x21cc50a80ef0232 0x418a81d508ca 0x71602a813d01d2 0x418a887300e9) (w 0x52408c80e90c86 0x20c02a813d01de 0x15442e80508003 0x11da000c0010106)) (q (w 0x3bc02a84c907b6 0x1fac04181c5027a 0x90c120801d00aa 0x7fa000c0830002) (w 0xd3c34d84c70932 0x760dd81b308ea 0x38c13185f70a79 0x7ec48b815b020a)))) (q (q (q (w 0x406880430e1e 0x2cc45882bd0a66 0x13e444080430c9e 0x9ec32c88a70932) (w 0x6cc23a81b9035a 0x86400e82970376 0x57c38781630be2 0x252a028c0010c6a)) (q (w 0x172a02ac4f7105a 0x1d64f087070792 0x13bc2e084d107f1 0x23b203ac9e100ea) (w 0x1d408c81050092 0x10ec190860106f2 0x245c02a83e707de 0x1261c480010666))) (q (q (w 0x41407d80410061 0xaf43df835d06f2 0xd4c2f781b90366 0xc60dd81b31256) (w 0x18642d585e70b21 0x9ec00081190062 0x1061e485968063 0xc402083c9011d)) (q (w 0x245c2f780490de2 0x7ec0dc81ad04f6 0x6cc23a8333081e 0x86400e82970376) (w 0x57c38781630be2 0x131c1c480010c6a 0x172a00ec41d00a2 0xe24113403180f6))))))) (q (q (q (q (q (q (w 0x5a448b889f0786 0x1f5c018800101a2 0x1f8c13d808502ce 0xc60af8635051e) (w 0x1174439808d0b61 0x1ac018834906b6 0x1f8c13583f109f2 0x58c23a8333003a)) (q (w 0x57c38781bb0366 0x6cc239840f0c6a 0x4295401d8376 0x1061e485be8063) (w 0x1260ae85bb0ab5 0x11c2028c4510e6d 0x111c41b84750a5a 0x1a3410f405590da))) (q (q (w 0x432035c4f703fa 0xee07d80f70076 0x10da03ac2f9020d 0x1ee27b8311060a) (w 0x252041c68d01f5 0x2e443a408f844a 0x3a60218838812b 0x3a2077c3770945)) (q (w 0x65c12340e9915a 0x41603785b881ef 0xe9a01dc03b020d 0x10fa09ec839107a) (w 0x10da0aec4370ef2 0xf720b4c3e50f3e 0x1c9c41a88d71016 0x104c1de834901a6)))) (q (q (q (w 0xdd42f7880c81a7 0x169c0988544832f 0x21c2098c1330ae2 0x6e60ae81338936) (w 0x7162d481e30b45 0x7464d4835707ed 0x2440a683b100c1 0x2282014c02906b6)) (q (w 0x65c3c2406189ee 0xe844c140918826 0x77e08c89050272 0x1652022c0450e65) (w 0x4742ba42258fe2 0xe843c242278a92 0x170429485c88453 0x9ae000878084c7))) (q (q (w 0x9fe2ac82510b49 0xa5e2d281290a85 0xaa62d18a030aa9 0x15da17cca0110e9) (w 0x1204035411f823e 0x168a035c2731086 0x5b41ff4135826a 0x5b627684eb058a)) (q (w 0x9ce45583090d99 0x25ba18ac2bb0e49 0x200c468431b8252 0x166c1f4859886a7) (w 0x245c38385a886bb 0xf16199896c8787 0x16b42d4833700ed 0x4a429d40778a7e))))) (q (q (q (q (w 0x23bc063887300ee 0x10644d480df077a 0x17ac05082dd05ca 0x4a42a5407790f2) (w 0x10f44e386ee85cb 0x16b219bc1cf031e 0x59c4b842e585ca 0x283c184862f066e)) (q (w 0xef443988ed06be 0x20a403083e507be 0x1dc1d080030232 0x28408c89170742) (w 0x18617285eb10f2 0x1de29f82750a4d 0x49409482750a6d 0x22d415e407780ee))) (q (q (w 0xe3c37b43c79062 0x41de80d087af 0xf6e00085a487b3 0x3a1f4c00101a9) (w 0x23aa1fcc1db00ca 0xfee2f285cf0ed6 0xffe36c86550531 0xbd2200c6d90ca9)) (q (w 0xc00d8475089a 0x10461fc85468807 0x152a210c00110f1 0x1e9c3eb443180ca) (w 0x10dc4e4826a886f 0xffe20083ff0db2 0xfca200c1750109 0x18ca21bc71f124a)))) (q (q (q (w 0x150c0ed8065143e 0x10ee1ed84370fae 0x10d419583330081 0x1c7c2108001122e) (w 0xffc1de80431182 0xd8221ac43b0592 0xb74225843d08d6 0x10f61de84f70642)) (q (w 0x11d40f881b300bd 0x1f4427b8001082e 0xcac21680431182 0x2dc00b8435087a) (w 0xef421085bf048e 0x5d416483ff100a 0x5d4042871f0876 0x824005872a80bf))) (q (q (w 0x24941f88743124e 0x26742e043ff810a 0x184c00089171392 0x17c1ff8421924a) (w 0x21642ad405f8876 0x23041e483fb0ba6 0xccc1a6834b07d2 0x134c1ed8001122e)) (q (w 0x25d21fdc05f0842 0xa9c2e281590fda 0x10dc44689c91396 0x10840ba82c907f6) (w 0x131a153c05f07b6 0x37c06e813f1426 0xe6c4a58602827f 0x1cc09f83a10746)))))) (q (q (q (q (q (w 0x31c121805f004a 0xe2012c2a70426 0x2c5048403077a 0xfc403989bd069a) (w 0x1c3c4938209002a 0x17c0008925010a 0x100401282a70116 0xc0400d4025854e)) (q (w 0x17e17487e88073 0xaf201cc3070071 0x21649684c706fe 0x28c1a187bf01ba) (w 0x5d400c8043018e 0x25c400a802102de 0x94076826a802b 0x28e20988048117))) (q (q (w 0x1d341b080730661 0x541d282bb05ea 0x201420c82c90006 0x1a4c08540158146) (w 0x91410680b30d2e 0x940e583db122e 0x54c08c8039072e 0x1405180010196)) (q (w 0xc144bb84c112f6 0x5434d88130036 0x20141648175111a 0x544098671002e) (w 0x561648175111a 0xccc1f483890061 0xe9415d82f50656 0x22341de84190eba)))) (q (q (q (w 0x23cc164800302ea 0x1d2200bc805002a 0x5c2cb85cf10a2 0xe9415d82f50656) (w 0xef43ae88f307d2 0x944028419002a 0x223400180a307b6 0x90200ac2c902ea)) (q (w 0x5438f817504ce 0x245c0768a04802b 0x9400a89f50002 0x1f2c04540158146) (w 0x3b200ac0150f6a 0x2943594017804a 0x9610b82228037 0x1712018c007049d))) (q (q (w 0x14142e48a0d104e 0xf644b085430ab2 0x221c217816501aa 0x1d8c05b80c504f6) (w 0xc435987dd0d4e 0x271c1de8001122e 0x132c36c8025042e 0x554359401b8036)) (q (w 0x272400b86d90036 0x4488401781da 0x14c3f9804c8037 0xc603886dd05d6) (w 0xf7a01cc5230871 0x261a026c3e1067a 0x2e44b04053841a 0x22e145878a80e7))))) (q (q (q (q (w 0xf82051c1b70c3d 0x104c4ca40cb8d3e 0xef416a83e281bb 0x54e33a886e827f) (w 0x14da0aac4fb0ac9 0x22342e3416f83b6 0x82637885c6836f 0x12dc3d281930af9)) (q (w 0x8c23c8816841b 0x173407a83a1122e 0x1f240b2421389fe 0xf9448d829303fe) (w 0xe8430f821307be 0x13fc2e680f5122e 0x17540b5887a8427 0xfcc10988d90abe))) (q (q (w 0x13ac01184790402 0x173448b80010b12 0x402109c5dd09fe 0x4062cd821309f6) (w 0x13ec2f080f50d81 0x173448b85dd0202 0x165a080c4fd09fe 0x4040c9821389fe)) (q (w 0xa6c46989168447 0x245c44e89170566 0x93e3108916848b 0x245a133c689122d) (w 0x93c133426b902e 0x99e27e854a849f 0x245c00084fd0b15 0x80c0b68190854f)))) (q (q (q (w 0x8e411d824d04aa 0x5b60b584eb017a 0x164c1f280690789 0x195c30f826b0a7a) (w 0x245c0b685530742 0x16641ce802308f2 0xfcc46c835d0326 0x13f42ce802308f2)) (q (w 0x41228941073a 0x1a60808193122e 0x1a4111824f12a5 0x1584218861c80d3) (w 0x136c2e3416d89fa 0x4640b682a68323 0x245c4a98151029e 0x1dc2101c06902db))) (q (q (w 0x64c48b822302a2 0x40603481190202 0x552111c4ff0b95 0x55648b8641029e) (w 0x916034811912c1 0x7bc126c4ff0a89 0x80c48b8287055a 0x5940f588ce849f)) (q (w 0x190448b885d049e 0x4061018101048a 0x4040a880f50731 0x80c0348917048a) (w 0x91627d858e8203 0x93e48b800101ea 0x93c12ac4ff0b09 0x402127c9170002)))))))) (q (q (q (q (q (q (q (w 0x1a4101824f0186 0x40627f85cc80d3 0x80e48b800104a9 0xe644b080b90489) (w 0x408c80f502aa 0x55615780b9922e 0x10aa122c4ed0be9 0xab448b424f8882)) (q (w 0x24ac0dd816484ab 0x252412681ef13f6 0x245c320806f00ca 0x23641a383f28377) (w 0x15c2126c0010826 0x754231426b89fe 0x956101806904aa 0x9341a9824f08e5))) (q (q (w 0x13b4274841311b2 0x9aa127c9170002 0xa1c14882130f8a 0x95448b827b09d2) (w 0x404320824f0446 0x6ec0e9421380d2 0x88c0b582550426 0x4043208203049e)) (q (w 0x17e2080c06909da 0x25820ddc1010172 0xd240514203928e 0x269448b40a3877a) (w 0xcb20ddc1010376 0x75412242138692 0x236449c80690376 0x404011847907e6)))) (q (q (q (w 0x245c0dd81ef0002 0x6ec0ea84ed039a 0x13ec2f0422380d2 0x4040f78154848b) (w 0x245c0dd81eb04f2 0x93e24885c682ab 0x1a40ea84ed03f1 0x245c0dd81ef0732)) (q (w 0x1ebc16a41f98446 0xef41a4861f07c2 0x5541ce81f9025e 0x7bc05c8223048a) (w 0x245c08081bb03aa 0x40627e85dc8173 0x254c48b815106c9 0x1960328266825f))) (q (q (w 0x4fe1a5813f0a69 0x17e40aac0b902d9 0x1bc09f890682db 0x17d4133861700c6) (w 0x254c034891709da 0x7540aa80b90202 0x4bc157406982da 0x4743b4412f922e)) (q (w 0x1674097826700ca 0x2e415384fd00d2 0x48c323406982aa 0x4bc4a3826712c2) (w 0x55448b80010dfe 0x4be05c8069076e 0x182a039c12300e5 0x1cc2b083a10b6e))))) (q (q (q (q (w 0xa9c47a891700fa 0x1ce0aa80b912a6 0x99c0e8866511dd 0x254c47a859d00e6) (w 0x5b40ea81550202 0x4bc05c8069076e 0x1abc2e0406989fa 0x171c27580bd0402)) (q (w 0x42c1806909b2 0x1a426e8595122e 0x1cc3f2806880e7 0xf2c40b40738536) (w 0x8c23c891709f2 0x794224817880fb 0x104c23681948173 0xacc1578287103a))) (q (q (w 0x188403480b902ca 0x8e0118479122e 0xa6c011807d132d 0x14da011c55900e6) (w 0x54408c80010406 0x1872034c023122e 0x245c0a8811900ca 0xa9c034802301ea)) (q (w 0x171a011c02301ea 0xd6c06540658f42 0x8c1b9406983de 0x1ce0f5893a8047) (w 0x25ea03ec23102c9 0x1aac38483a10df6 0x245c011814f06e6 0x8c27f85be8047)))) (q (q (q (w 0x171a05cc4f50047 0x55c33540bd9002 0x3d6068862a8197 0x2594080c0231225) (w 0x8a413b4123877a 0xa940f681d50b8a 0x1ed43a58023050a 0x15bc48881230b4a)) (q (w 0x276c0b087e28247 0x25642d8412f842e 0x5461de8911027f 0xef42d8891105f1) (w 0x38c097822482ab 0x4fa097c15102aa 0xef44888025044a 0x48c09783ed09ee))) (q (q (w 0x2c20b81648247 0x23ba005c3ed0422 0x2444091812f85f2 0x162c0a9857c8247) (w 0x54625b87a5041a 0x2320a9c49f12f5 0x117419985b11192 0xfe42d14155877a)) (q (w 0x21cc04688f10a82 0xccc1f9877f08ba 0xacc1de88c30572 0x25ea0b6c02307aa) (w 0x16a20b6c16d0932 0x656011896d0822 0x594224875702f1 0x230c15a815302da)))))) (q (q (q (q (q (w 0x13220a9c3d1077a 0xef4461815308de 0x246c03e415387a2 0xef44bd81f70e12) (w 0x1c4c0c4815303fe 0x5b6240876480fb 0x5b4248823d0819 0xb3428380c506d2)) (q (w 0xf441de84f70eba 0x2320ddc2dd07aa 0x12840dd837d10e6 0x23bc4bd81530666) (w 0x3f20ddc3bd04de 0x58411682330e86 0x3f40ff81ba81fb 0xf54137897b05ba))) (q (q (w 0x65207ec15307a2 0x2b4067806110e6 0x48c0c580e101be 0xef43e7837d084a) (w 0xf5403e82b30666 0x13240ff88ef125a 0x1860a980fd07a2 0x13dc43985eb066d)) (q (w 0xc241ea807d0566 0x114c496835f05fe 0xef40a980fd03fe 0xbfc184878f0046) (w 0x24b40a981ff06be 0x38203ec061077a 0x128411980db11ba 0x24b4030871500fa)))) (q (q (q (w 0x54c1ea83d112f6 0x1f623284f480c3 0x2724477846513ed 0x12641a840cf8046) (w 0x33c030897b01c3 0x4240cd80fa80c3 0x48a067c841037e 0x26d433380cf0562)) (q (w 0xc2417f830b053a 0x33e1ea83cd09ee 0x3ee14782890245 0x66407d895500d5) (w 0x1e1a035c3bd09ee 0x8c3bb40fd851e 0x23409a811482a7 0x12640bc845d1192))) (q (q (w 0xccc1de894703fe 0x11ac3c284c700c2 0xf44264846f0566 0x1174046418b87aa) (w 0x7fc24c81791192 0x131c19983bd11e2 0xacc235878506b6 0xf541e884c908de)) (q (w 0x23244a78106811b 0x7404283d5079a 0x132420f834f02ca 0x76046818b07a2) (w 0x58c11982311285 0x131c1ea83cd003a 0x761a7835b07a2 0x74091817902a9))))) (q (q (q (q (w 0x11bc159846b0f0a 0x761e883d50992 0x86414a80b30075 0x9043d881230932) (w 0x161c0b0815f0b6e 0xf3421287290532 0x131c264806107aa 0xee00e892d07a2)) (q (w 0x1d8c06783e702a1 0x27c04282430922 0x2cc04c809d0136 0x13dc0b2801d00c2) (w 0x132401d841b0936 0x2161e884c70932 0x59c31d831b05d9 0x222c04188730bd6))) (q (q (w 0x38c0e580a706a2 0x220c0b6802500ea 0xf541e683bd1132 0x13dc0b2801d11de) (w 0x132401d841b0936 0x2141e884c70932 0x48c36986288107 0xf5424d81650106)) (q (w 0x132401d841b098e 0x23ba01dc9f507a2 0x8c4e4803b00fa 0x20e0a985c480fb) (w 0xf5415985b70c59 0xf44263807d0936 0x17402c835e810b 0x3f4076808280bb)))) (q (q (q (w 0xf341de816500ba 0x23bc496806107aa 0x126424d803b003a 0x21409183d1098e) (w 0x13342a1403b80fa 0x106c47785c50b82 0xf44264803b003a 0x131c070807c803b)) (q (w 0x14da00ec01d07a2 0x171201dc129024a 0x11942d8405d88ae 0x13d203ec3bd00c3) (w 0x21601180838e96 0x3ac06c87fd0491 0x2160768084811b 0x15ba04cc01d00fa))) (q (q (w 0x45408e82970ede 0x2642a180671402 0x1a9a033c8ef07aa 0x31400486250ea2) (w 0x7fc058808d018e 0xf541e883cd06aa 0x26410b80010246 0xda416f408d80ce)) (q (w 0x1acc3ee80c50f3a 0x48c04688c30702 0x404c801d077a 0x119405c408d80ce) (w 0x272c4e488ef0133 0x1552046c01d011a 0x26e000853f0812 0x23404d803b0605))))))) (q (q (q (q (q (q (w 0x170a033c8ef00ce 0x10a4362815f0cd2 0x17141ab801d077a 0x572046c06706b6) (w 0x58c0af831705ce 0xb0c36285c30cd2 0x171404682d30b82 0x23bc19983bd09ee)) (q (w 0xb32046c06706b6 0xb4c2ff851b1246 0x741de86130c2a 0x234033835706b6) (w 0xfb42788262811b 0xf9c4e489c70b8a 0xd6c477808d0106 0x174011801d00ce))) (q (q (w 0x76033835b11de 0x1763c6849d0e7d 0x25e2033c1290a8d 0x18f42e340838046) (w 0x26e0118856811b 0x27626c83ed0265 0x171a058c49b0b8d 0x12242e340b38916)) (q (w 0x36624685c6819f 0x171a070c4d90b8d 0x11e425040eb87da 0x47630d85c681fb) (w 0x171a094c47907e5 0x11f42e341518902 0x55601183c882a7 0x171a0bcc0230979)))) (q (q (q (w 0x120c2e3418b86ce 0x66601184e6832b 0x13920cdc02309c5 0x85c2e341bb8046) (w 0x7b624c85c6837f 0x171a0fbc21b0b8d 0x1b8c2e341f98432 0x80e35185c683ff)) (q (w 0x171a106c0230e8d 0x1e342e342178e5a 0x86e3a985c68433 0x171a111c76d0b8d) (w 0x8c25f42298bf6 0x91635a85c6847b 0x171a124c3710b8d 0x14842e342558f1e))) (q (q (w 0x99e3ea85c684c7 0x171a135c8210b8d 0x232c2e34277905a 0xa16011874084f3) (w 0x171a144c7750b8d 0x23a42e3428f916a 0xa6e01185308523 0x171a14ec71b0b8d)) (q (w 0x24942e342a5922a 0xad638085c6854f 0x171a16ac4790ac5 0x212c2e340f381e6) (w 0xb7e38c85c685bb 0x171a175c9870b8d 0x20942e342ed8d3a 0xc0e23c89ca85eb))))) (q (q (q (q (w 0x171a14cc4790531 0x1c142e34305864e 0xc2e23c85f0860f 0x167a036c47900d9) (w 0x29c2e3431788f2 0x48609085c6814f 0x225a0d2c1a50b8d 0x11e4165431b88f2)) (q (w 0x3e011800e8597 0x22ba193c6a70b8d 0x8442e343318046 0xcde44885c68423) (w 0x171a151c0230545 0x221c2e3433d868e 0xd1e01184ce8687 0x171a19cc3390b8d))) (q (q (w 0x11e44e4402d805a 0xd3e23c89348697 0x171a10ac2150b8d 0x1fd42e3426984d2) (w 0x4ce09985c686a3 0x171a1a9c0230c1d 0x8c1fc41b98372 0x14e02985c686ab)) (q (w 0x8ba1abc3c70b8d 0x11e44ae422f8046 0x9601285c686b7 0x171a011c0230081) (w 0x15c2e340418196 0x2e00585c680af 0x171a065c1230b8d 0x3ec2e3412382da)))) (q (q (q (w 0x1ae03585c681f7 0x171a02ec05d0b8d 0x12cc05c409d813a 0xd7625680b882db) (w 0x11721afc89f0dc1 0x2e21b0c4530826 0xfbc13443658696 0x198c05c42698672)) (q (w 0xdc6220819a86cf 0x19fa1b9c4af06c9 0x744cd437f8e72 0x23941bf414d829a) (w 0xe061d0826686ff 0x2e21cbc5870171 0x124c0bc439981da 0x20e1a5808282f3))) (q (q (w 0x21e21cec8850b95 0x27c127413d827a 0xede32885c88747 0x11942de831b0479) (w 0x4a4203423d876e 0x1dfc44787c08637 0x94c1c7820a876f 0xac614582b08417)) (q (w 0x150c2e28677103d 0x49e0938552871f 0x15607087b700a9 0xaf20bcc40f02f1) (w 0x7427c43c583da 0xf2613b8262878f 0x8721e6c1dd1429 0x87611680e500d6)))))) (q (q (q (q (q (w 0xbcc005c00b0fd1 0x98c15c82bb04d6 0x18fc27c82eb043a 0x8a40c280eb01c2) (w 0xc00281b702ea 0xf7410e82ea84d7 0x130415e82ff0602 0x9e420c81b903da)) (q (w 0x61407580e104d6 0x6dc0ba80050452 0x874075884c843b 0x29c1d1810a84d7) (w 0x2403d82fd03f2 0x7f417987330866 0x1ee07080250fd2 0x29e1b4836f05b5))) (q (q (w 0x424085814311f9 0x20a420c84a28217 0x29c067810b048a 0xfc02588810072) (w 0x1a34029815d02ca 0xef4065807b000e 0x8a40c280eb01c2 0x6dc1358001043a)) (q (w 0x7e400440398412 0xc6410c403f8492 0xda407580e110da 0xb1c16b82f3000e) (w 0x3ac43682f5057a 0xd42025c03901c2 0x3840258249034a 0xbbc14e40a781d6)))) (q (q (q (w 0x23dc21480210012 0x696075845102be 0x1a5417980030599 0xbd4046818b034a) (w 0xae401c886d06ae 0x3ac070804b048a 0x5cc16641b7814e 0xd5c04688810d2a)) (q (w 0x91415c803910da 0x17407080eb0096 0x2340d280a7036e 0xae401c886d05ea) (w 0x29c07580e10096 0x11440af88b680bb 0x1c0fc82f30d2a 0xd5c17a808d00ba))) (q (q (w 0x91412482b910da 0x29c07580e10096 0x17607c88368097 0xa52046c2c70fcd) (w 0xa72053c231035a 0x22e406782190982 0x33e01c80eb01c2 0x14010801f1175)) (q (w 0x22e4166806b049e 0x1c541ee816504c6 0xe407580e10266 0x22e410c401f819e) (w 0x19415b801f803e 0x38402e808d0e6e 0x17612a803901d6 0x1cdc1de831f07b9))))) (q (q (q (q (w 0x17415d8277048a 0xe407580e104aa 0xa74001800a80bb 0xae401c83dd059a) (w 0x10cc15d82890d2a 0x9dc122804b00ba 0x3841e380eb01c2 0xc34184801e8017)) (q (w 0x2c02e8039057a 0x94003819e803f 0x60407287b305d6 0xb5c144889304c6) (w 0x3ac07082b70f32 0x1740d884330072 0x822005c00b0096 0x2e005801f077a))) (q (q (w 0x68c0d080250f35 0x5dc3588714803f 0x26fc0814039909a 0x32c08583cf1052) (w 0xe40008025014e 0xda411681ff09f2 0x1c023803d05d6 0xe31f82630006)) (q (w 0x32a01cc0250345 0x1aa4189803d9052 0x6bc3d98419057a 0x740d0815f0362) (w 0xb74136800b0072 0xbdc175836903fe 0xc01c84f90c7e 0xab406540398016)))) (q (q (q (w 0x7415e83131052 0xe4002801e808f 0xaf2001c00b0006 0x10642a8401f917a) (w 0xafc20382af01b6 0x12dc06183870aba 0x32a01cc8290b06 0x12e01683cf131a)) (q (w 0xea401c827b0375 0x2f40258243138e 0x27c44581670006 0x65405280a9000a) (w 0xef4122836306d2 0xb424983cb079e 0xecc00f40398016 0x7fc12781f70096))) (q (q (w 0x7e1e582450072 0x14640d78799008d 0x3ec10f85670006 0x20a41f5400382ca) (w 0x32a023c7991116 0x12e1e78829055e 0x2d420380210239 0x11c02583bb0832)) (q (w 0x8b40b280fb077a 0xc1e58715005a 0x8b41de82f105ba 0xf2c38a802d049e) (w 0x2c122803903fe 0x22f401e4003803e 0xe40ff80030002 0x83a001c2450796))))))))) (q (q (q (q (q (q (q (q (w 0x106c1a7401f851a 0x440d981f28073 0xf615386248023 0xe0a023c6e10b7d) (w 0x1cbc137404b86d6 0x280c05b8a010ab2 0x544120405d90ea 0x1ed438b8171100e)) (q (w 0x2242d840659106 0x400b81bf0b4a 0x226032822f01da 0x23a03cc38900f1) (w 0x1da411d855d006e 0x28041c282c50dda 0x19411780ed04ba 0x614264838902ce))) (q (q (w 0x2362e080890b06 0x234005828f1295 0x61426484c503da 0x236032822f138e) (w 0xe3a047c41b066d 0x75414285a503d2 0x252c2ac82e3031a 0x27e2c184670086)) (q (w 0x23bc1d0894700f1 0x1e40f6809e80f3 0x17042788089098a 0x8bc4e3808d011e) (w 0x3342c1407980ca 0x1e603c84c8813f 0x150c43b838d0add 0xe4404f83b90b4a)))) (q (q (q (w 0x27e2df80430ab2 0x62404f850311dd 0x22403c8583081e 0x271c046808f0b82) (w 0x1e6032822f01da 0x160c33b827f0cdd 0xa9430440898ab2 0x57c044823f03aa)) (q (w 0xa4c2d2841f00ca 0x13a044c0790b8a 0x60438a87bd0646 0x107c19b80eb0452) (w 0x2260218088809f 0x2241de805d0b61 0x117c027810080bb 0x19402e804f0b86))) (q (q (w 0x1562027c0790b8a 0x20a202ec5a5024a 0xe8426483e50846 0x741d085b70196) (w 0x7a435640658086 0x464032805d0566 0xec365404f809e 0x1960f189668077)) (q (w 0x106c0b887d30815 0x226106858280f3 0x1baa046c4f70791 0x3ac148408f857e) (w 0x29600589c6813f 0x3ac19b81790165 0x8e40fd8167138e 0x29e26584ab046e))))) (q (q (q (q (w 0x5b2059c29f0f01 0x61c09040b588c2 0x336095854a817b 0x9c44be817f0409) (w 0x36e12882d8819f 0x2852072c39f1051 0x2c22940f98d2e 0x39402640fb86fa)) (q (w 0xf8c43483de809b 0x20ea026c143009a 0x7e412140e5877a 0xf4193410b818a) (w 0x8400c832a807b 0x8600080d08033 0xd72012c1910049 0x58c03540d188b6))) (q (q (w 0x4864e1899680d7 0xff2099c4a712ad 0x3840dc417188aa 0x5e6254820a82e7) (w 0x73a0bfc4af0171 0x44e089827104be 0x1de43c80770141 0x78a0c0c0c31021)) (q (w 0x2ac41941858176 0x40a055c267042e 0x61e02c81470e16 0x15620c4c6130731) (w 0xef42d885af0eba 0x2e20c6c0010b4a 0x6462d885c108c2 0x3b40c68613077a)))) (q (q (q (w 0x32c0a180de832b 0x1d0c123835b0306 0x1d744bd80c70742 0x37e0ca80050002) (w 0x50e2c985af0aa5 0x60e47780ed0131 0x1d0c1e5822b020d 0x19344628501063a)) (q (w 0x2422083c1950396 0x2dc00981870076 0x72c1de801d000a 0x60c25780cb01be) (w 0x3e2009c1630002 0x4408140f980de 0x51c0c38059004e 0x23bc07c8163000a))) (q (q (w 0x37c0e5801d042a 0x13c00080cb09e6 0x4c0ca8183095e 0x140838164800b) (w 0x32c02787b502ea 0x6540008183095e 0x262002c0010b4a 0x2642d840118696)) (q (w 0x402e88e28027 0x9e1de80b7018e 0xb840e984750209 0x63c21781cd03aa) (w 0x32c01e816707de 0x740008203004a 0xef40c689e1000a 0xa6405c4005804e)))))) (q (q (q (q (q (w 0x278400280278696 0x1582002c18d077a 0x4b409285cf0be6 0x2662d6811f05ca) (w 0x46404386211389 0x332043c3c11072 0x21e4306808708b2 0x5c05c40878782)) (q (w 0x33623081aa818f 0x37e20982cb047d 0x27a07cca0f0171 0x8bc2e7409f81c2) (w 0x14402281bc8207 0x1161f281690ee6 0xe2c1c282d102a9 0x1c72028c3ad0756))) (q (q (w 0xef4094845d1152 0xbe0178206820b 0x1af2083c3b50b7d 0x1f4083411f81c6) (w 0x2ec03f415586e6 0x12a405c4107820e 0x41e083855882cf 0x1720bac3930b91)) (q (w 0x99c19441838002 0xe2402e86ad0ade 0x46c0aa804f020e 0x41e2ac810702ea) (w 0x42d2825b0cd9 0x95c2c141558b92 0x17240aa866d02eb 0x96c4bf859482ab)))) (q (q (q (w 0xa8a0c3c5c907b6 0x61c010825b037e 0x406a81550b92 0x8430a83988043) (w 0x6360758680830f 0x6342e083f50af1 0x5d42c1851d057e 0x840aa85c9128e)) (q (w 0x61a0c7c18702eb 0x4720c3c18f0c22 0xb24192809f0e6a 0x27e075818d0422) (w 0x95c04f81330b81 0xefc4a385c90b06 0x4040c3802102aa 0x1842010c0210c2a))) (q (q (w 0x862df802102ea 0x176a04fc0bb00fe 0x160a08ec5bd030a 0x841de8183047a) (w 0x4d403281c48267 0x2c00080bb00cb 0x841de809f0266 0x41c0324135820e)) (q (w 0x1712032c947077a 0xb0c2b7808b02e2 0x170435685b10236 0x1942c183bd01da) (w 0x184c08e81350322 0x41c04f81330016 0x1e42032c021077a 0x22b40a482af1232))))) (q (q (q (q (w 0x271c4b281668117 0x19401085c9077a 0xbec02540218ab2 0x1b84168800d006e) (w 0x16fc0e08111022a 0x13dc05540238046 0xaf2032c0210097 0x1eec17482ef007e)) (q (w 0x5427b80eb060e 0x24040f6868a807f 0x267c2e2409f82ae 0x842ca809f023b) (w 0xefc03281650f6a 0x841b9804f01ea 0x13dc055816481eb 0x1fc07a40ab809e))) (q (q (w 0x47c3b140f58176 0x84027806502ca 0x220c1b980f5037e 0x16fc28a805080cb) (w 0xe0c04b8037008e 0x4541c2800d0222 0x19403f800d820e 0x2ec00640378176)) (q (w 0x10b41a08114801b 0xe9423887bb058e 0x1e140f883770c0a 0x8420980df1202) (w 0xdc05d87cb13fa 0x11e01b8611077e 0x11c0b089ed069d 0xdc03e8021006e)))) (q (q (q (w 0xd3c20989fc808f 0x840238163006e 0x11c0af81630616 0x59401f8610808f) (w 0xefc010804f0096 0xdc023807d0f96 0x160c25a8594807f 0x8da023c0bb0b4a)) (q (w 0x3640fd858304a2 0x41c27b838306c6 0x169401080b109e6 0xdc01f80470176) (w 0x1eec17483c48097 0x3ac183830500cb 0x13c0b2809f0cc6 0x12c3e583bf0042))) (q (q (w 0x1f401b803f008e 0x24042e2403f806e 0x11e010845912b6 0x84023803902c9) (w 0x13dc01980c88073 0x4a44da817c8067 0x104c1918321080e 0xe422c85c502ae)) (q (w 0x1f2c01083bf09ee 0x283a01cc03f006e 0x1e40b2895b1202 0xef44f08021077a) (w 0xcc0178242808f 0x8401c8005008e 0x1e12017c03f006e 0x150a019c901112a))))))) (q (q (q (q (q (q (w 0xcc40ea81db12a2 0x8420985830b4a 0xdc4fe83bf005e 0x114a017c0370f96) (w 0xe61de8361020a 0xbe017807d006d 0x84083848701e5 0x3ac2e14047928e)) (q (w 0x27f2025c45f004a 0x12c0238165013e 0x13c01f803709e6 0x1f2c1df8021005e) (w 0x2a40794047806e 0xc440b2881d0212 0x88c20983d30d36 0x10439e8767042a))) (q (q (w 0x3ec00e804f0016 0xef406589e1077a 0x8401f802f008e 0x2662017c05d006e) (w 0x191431a821b06ea 0x12bc011403780b2 0xd7c0a281f48047 0xd0c15682af0b7e)) (q (w 0x106420983a506da 0x8c0108267067a 0xfe0838001128e 0x3ac183806504f1) (w 0x59444180b9138e 0xefc011804f007e 0x840178001128e 0x161c0064023820e)))) (q (q (q (w 0x3601780230002 0xef42d880950b05 0x360178001001a 0x214c216801902ed) (w 0x24f4126892d068a 0xb5400080330f0a 0x341df89fd0042 0x5f418d4019805e)) (q (w 0x104c0ab81e50646 0xb5400c816513fa 0xefc017800d0042 0x117c17685c28033) (w 0xefc00c89fd0002 0x66006802f0042 0x6600c87cb0019 0xe41de87e5141d))) (q (q (w 0x27840108019001a 0x8600c83bd001a 0x2784011c00b12c9 0x3400c83bd0042) (w 0x20e4074882e801b 0x3408c802f0092 0x46c045856e8033 0x64006802f0d5a)) (q (w 0x66021800d8ab2 0x285200fc0f1003d 0x8643a80b71442 0xbe2e283cd0b49) (w 0x62019c5131055 0xfe1b9803980fa 0x592020c001025d 0x238a021c0730ffe))))) (q (q (q (q (w 0x16c2023c2f90b02 0x10a024c225034e 0x10e006814f003a 0x3cc00f883304cd) (w 0xe7200fc03f09ee 0x842d8404b82da 0x641de88730b4a 0x20a4226814c8043)) (q (w 0xbc0ea835908ea 0x7409f810f142a 0x15c0b280210196 0x259447180b70f12) (w 0x641de803f0016 0x75c0674021801a 0x11a017c8e70326 0x8600c83bd0042))) (q (q (w 0x1442023c7b50731 0x19742868a150502 0x641de85910b42 0x172412c803280af) (w 0x15c2d2897f11ce 0x90c0fc8009006a 0x238c05b80bf0182 0x1401f83bd00c2)) (q (w 0xce00c812f0032 0x841de817b01ed 0x64002803f009e 0x8600c812f0066) (w 0x8601080410031 0x1d8c05e80ab0569 0x2c00281bf0c4a 0x39a019c03f0032)))) (q (q (q (w 0x160c25b80c30166 0x841de80a50066 0xd601f80190196 0xf41f7819d0dbd) (w 0xfc0068025037e 0x64065812f004b 0x8601a8021007e 0x8201ac0430031)) (q (w 0x92010c0190082 0x8c01040258066 0x278401f8019077a 0x8600c83bd0042) (w 0x222019c1410b29 0x48c001403d81da 0xe844bd826f07ca 0x3427b803d010a))) (q (q (w 0x46400c801d007e 0x1060c480038042 0x1b4400e8447084d 0x10e0068019073e) (w 0xfc1d884a30059 0x3bc046402d8032 0x1572016c02d07ca 0x17040b586910542)) (q (w 0x15e010806f0b4a 0x6f41e180cd00cd 0x5cc0b4868f05ce 0x1c3c037815100f6) (w 0x8408c83bd003a 0x13c0b283a10196 0x1401f838109ee 0x16006801912f6)))))) (q (q (q (q (q (w 0x14414841d0065 0xfc00180ed0196 0x741d083e50752 0x6413780210232) (w 0x644778041001a 0x1402b8582800b 0xe00c88ef0006 0x641de803f0045)) (q (w 0x641de800313c2 0x12dc05280b88007 0x32c00180250b06 0x82002c019007e) (w 0xa40b24023852e 0x46400c800d1412 0x20a401588e10042 0x3402181c307ca))) (q (q (w 0x640108119003a 0xf9c12585c08053 0x741f283b3008a 0x942c18119077a) (w 0x8c01484f70042 0x640658003000a 0x30c1304023807e 0x942c180230712)) (q (w 0x6401f80cb0006 0x8440164023800a 0x46400c801d007e 0x8c477402d8042) (w 0x32c002802d07de 0x16001803f0032 0x13c0b2806b12f5 0xfc0658003003e)))) (q (q (q (w 0x40400c800d000a 0x32c0128583096e 0x1601f80190006 0x8e00c83bd12c9) (w 0x3ec011800b0051 0x8e00c83bd007e 0x59450483b10f71 0xe84027801f07ca)) (q (w 0x3ec23288f10046 0x740068003000a 0x32c0108119077a 0xe62001c03f0032) (w 0x42c184b70072 0x3fc2b740058006 0x171413d82270cf6 0x45c3b782af06fe))) (q (q (w 0x160c061803f0016 0xd4477806f0002 0x8408c800d113a 0x23ba00ec0190006) (w 0x1bc1bf8019061e 0x3444e803511de 0x6400180210232 0x824001c005003a)) (q (w 0xa041ca882a800b 0x239c13e8221066a 0x16542d285c901da 0x1562006c5bf114a) (w 0x1694488812504ea 0x1d2c05940198006 0x1724328800b0c9e 0x160a006c00d0b4a))))) (q (q (q (q (w 0x64452401d9312 0x36232800c8033 0xbbc029830702c9 0x7e07080eb000e) (w 0xaf416384150451 0x7c00481f90492 0x384379871f0f6e 0x12541b8401f81d6)) (q (w 0x8613e80170276 0x125413e83710275 0x165401085c88047 0x862e485bf07ae) (w 0x172401083490045 0x170a010c595002e 0x9f4010801f005e 0x342d88235002e))) (q (q (w 0x172400e85a50b2a 0x3600c85950b4a 0x7614b85f30ab1 0x7e2e2845906e5) (w 0x143274021801a 0x34010874b01f2 0x21f44cf86368047 0x141b34025801a)) (q (w 0x9401180170042 0x29c0bc4017801a 0x171400580c30b7e 0x2ca011c5c904a6) (w 0x160c011864f0cc6 0x840068017004a 0xc04c400d8b4a 0x244400e88a4802f)))) (q (q (q (w 0x1694001800d024a 0x7618b80b8801b 0x46402680e50075 0x343e540218006) (w 0x145c05d80508047 0xa6001875e804b 0x622016c00304e9 0x5fa011c023001a)) (q (w 0x11240b2402f81da 0x1541ab87370e2a 0xce04e80eb01c2 0xc01ac15309f1) (w 0x1eb4480877f0073 0xb4a019c0230066 0xcc2098721006a 0x17f40018023005e))) (q (q (w 0xbc01983330b7e 0xcc08e85948067 0x38c03a82248067 0xce0198046806b) (w 0xf201fc0ed0419 0x42c1403d8002 0x10e0f687308083 0x13cc3b481c90475)) (q (w 0xf402082010186 0x8242e140418b2a 0xc020803d08be 0xf64fe803c8083) (w 0x42c184b70135 0x71c13282aa808b 0x46441f404f8302 0x12dc08c804e80a3)))))))) (q (q (q (q (q (q (w 0x13e000858309aa 0x7bc02780510449 0x10401e804502b2 0x11404385be809f) (w 0x13c2d840518082 0x1654022846500a2 0x237c026856e809f 0x46405181ef0d5a)) (q (w 0xc00085830402 0x10402284650b62 0xf62ca804f007a 0x170a022c4d70b85) (w 0x160c02284b706a6 0xf410440458002 0x14ba022c003008a 0x4ac29e81270ad2))) (q (q (w 0x11602280410b2e 0x160c25b864f06cd 0x69c2ab404f8002 0x2c0274051844a) (w 0x192a005c045007a 0x1cec3d68389011e 0x160c08c83490c3e 0x122027c0030002)) (q (w 0x13c2c180c304ea 0x104022800b0002 0xa435640498006 0x12402888a91052) (w 0x1042c180c3009e 0x82402280010016 0xe5a005c003007a 0x2c3e5800b0002)))) (q (q (q (w 0x1a2000c0030f2a 0x12c400e400b8006 0xa6001832e803b 0x1a1201ec0030659) (w 0xc35240418006 0x12600187f8808b 0x266a027c0030f4d 0xc4d440518006)) (q (w 0x156001850e80a7 0x264202bc00307ed 0xc0e840598006 0x196001831480bb) (w 0x265a018c0030061 0xc10940678006 0x1ae001812080d3 0x1da026c0030099))) (q (q (w 0x401140038006 0x1d600085a48047 0x8203bc14700b9 0x24da010c1190dfa) (w 0x1efc26384c9093e 0x1efc14180798ab2 0xfa03dc0db0ab2 0x4452407d8f96)) (q (w 0x4006807c80ff 0x216507801c801b 0x169200ec9fd0039 0x34032800100f6) (w 0x3b40098595003a 0x239c03a40138962 0x740be81d50b2a 0x196009807d001a))))) (q (q (q (q (w 0x79c3a280fd1201 0x4c203dc15702fa 0x6d404881370582 0x18d4496868b069a) (w 0x400e815702fa 0x464009807d001a 0x1ec00e406580ca 0x34009816300ca)) (q (w 0x784198401380fa 0x15c026853d0aa6 0x164446b80c30296 0x1f400680130002) (w 0x1342b7401d8b3a 0x1d406d8a190ab2 0x20a00ec01d0026 0x74000801708b2))) (q (q (w 0x4c006807d01a6 0x1f7c0094017810a 0x1f400680170826 0x4e0c58350801b) (w 0xaf2006c00d0009 0x384003801300be 0x4e16382bc800f 0x3601f800d0c21)) (q (w 0x153a00bc129076d 0x342c1401d91aa 0x3e031800e807f 0x1362ca811d00e9) (w 0x1c0ae82ef0011 0x3ac38b87bb05be 0x12415e400781c2 0x6a401582cf0c0a)))) (q (q (q (w 0x2406280d7015a 0x101408c801500aa 0x40a015c0d510f2 0x1d425780ed025a) (w 0xac0038049809a 0x8c01f80150002 0x840ef4007809a 0x134003805580ea)) (q (w 0x4a003c0230002 0x4e30280290062 0x22014c6630095 0x5402680d50216) (w 0x26000803f0046 0x2403880430025 0x8c02680d510f2 0x402480290002))) (q (q (w 0x84026800701da 0x8c01f80010036 0x125c0124007809a 0xaf40cc819b00f2) (w 0x107422084470892 0x7642a189511256 0x16fc0ea81db03ae 0x8c00380ed11ce)) (q (w 0x1f5c1cc400984fa 0x56031803c8027 0x1fdc0ea800f0079 0xd5429e834d12a2) (w 0x42cd859108be 0x12bc00485a4801f 0xba004c0010b2a 0x14004c0090c22)))))) (q (q (q (q (q (w 0xe6200dc7b50026 0x8600480050c22 0x15640ad80350d79 0x86c1cd8379069a) (w 0xea419c87fb0e9e 0x3c2d285bf0fb2 0x104c00480050002 0x9600d80070046)) (q (w 0x7543fb8015039d 0x942098273067e 0x8427985c30326 0x6c2098005001e) (w 0x2601180070012 0xe62007c08103e1 0x19a00ac2990f96 0x4a419d8069001e))) (q (q (w 0x34c36687f70d92 0x400a84130dd2 0x241a48023007e 0x14009400f800e) (w 0x201a002c7b5001e 0xce40b286f30072 0xfc00780050dd2 0x1600380090046)) (q (w 0x10c134864502c9 0xe74015890b01a2 0x2643c89fb01aa 0x8cc02d881d0219) (w 0x24040cb80dd02ca 0x104c0ab89bf0f0a 0x21e41a689fb0012 0x3b400080d5080a)))) (q (q (q (w 0x4640118007007e 0x40028055000a 0x401940058046 0x1bc00e4007800a) (w 0xdec02c40099406 0x4e41d0897b00a2 0x11415e400f80ba 0x14c1d088c3125a)) (q (w 0x443c80a10076 0x1340118119000a 0x3c03f804c8027 0x8c08c80010026) (w 0x2784023400f809a 0x41544013800a 0x1dc0b7401b800a 0x1bc0048a030226))) (q (q (w 0xd5403b85408013 0x6c0a180090f46 0x1a004c023000a 0x1e002807500c2) (w 0x1413780610011 0x3c00980230826 0x16c0864007800e 0x2443df881d015e)) (q (w 0x10144df8785069e 0x1c08c800101aa 0x8c00780150826 0x141db81290fbe) (w 0x3c00a80230826 0x3c00080028013 0x4e05a839c8007 0xce401b809302c9))))) (q (q (q (q (w 0x1ac43380d50026 0x160c00180091222 0x8c07680070232 0x3c002800d0002) (w 0x2001c2870003 0x10400040058516 0x260278000800f 0x1c22000c2b10001)) (q (w 0xd1c2e140038006 0x362c180090962 0x7740378a1f10e9 0x342d88a0f07b6) (w 0x1774507829a801f 0x5a007c009001e 0x9a007c00f0012 0x3e007800912ca))) (q (q (w 0x4600783030021 0x1b4004896506c9 0x340638011001e 0x242e1400d895e) (w 0xdca004c00d08be 0x1c441d3400d941e 0x4f4469400f8232 0x46400788bf0002)) (q (w 0xe00181648003 0x4641d786db00e6 0x3c00282ae801f 0x4642d280010016) (w 0x62002c00d0012 0x240068005053e 0x2400c801e800b 0xe00186da801b)))) (q (w 0x7ac001802d0d59 0xebc00080a30016 0x464002801f001a 0x70012) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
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
  intro h15 h31 h43 h45 h79 h87 h92 h95 h107 h109 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u23 := (R (R (R Z4024 u45 45) u87 87) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u62 := (R (R (R Z4132 u45 45) u109 109) u126 126)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2521792 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1248,Z2624,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z387,(R u62 Z1513 62),Z2947,Z387⟩,⟨Z702,(R u98 Z1936 98),(R u63 (R u62 Z3268 62) 63),Z702⟩,⟨(R u82 Z997 82),(R u43 Z2180 43),Z4038,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1286 u81 81),Z2692,(R u65 Z130 65)⟩,⟨(R u65 Z443 65),Z1623,(R (R Z3016 u114 114) u126 126),(R u65 Z443 65)⟩,⟨(R u15 Z781 15),Z1986,Z3553,(R u15 Z781 15)⟩,⟨(R (R Z1072 u81 81) u87 87),Z2268,Z4063,(R (R Z1072 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2753,(R u65 Z231 65)⟩,⟨(R u43 (R u15 Z530 15) 43),(R u43 Z1754 43),Z3111,(R u43 (R u15 Z530 15) 43)⟩,⟨Z815,Z2041,Z3906,Z815⟩,⟨(R u23 Z1132 23),Z2435,(R (R Z4127 u45 45) u109 109),(R u23 Z1132 23)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1469 u31 31) u157 157),(R u63 Z2823 63),(R Z298 u66 66)⟩,⟨(R Z617 u92 92),(R u98 Z1839 98),(R (R u62 Z3198 62) u190 190),(R Z617 u92 92)⟩,⟨(R u82 Z907 82),Z2063,Z3936,(R u82 Z907 82)⟩,⟨Z1202,(R Z2485 u128 128),Z4160,Z1202⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1262,(R (R Z2642 u119 119) u123 123),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z401,Z1528,(R Z2959 u123 123),Z401⟩,⟨Z721,(R u98 Z1943 98),(R u63 Z3273 63),Z721⟩,⟨(R u82 Z1009 82),Z2223,Z4045,(R u82 Z1009 82)⟩⟩,⟨⟨Z184,(R u82 Z1319 82),(R Z2699 u114 114),Z184⟩,⟨(R u65 Z450 65),Z1646,(R u63 (R u43 Z3024 43) 63),(R u65 Z450 65)⟩,⟨(R u15 Z785 15),(R Z2005 u119 119),Z3639,(R u15 Z785 15)⟩,⟨(R u18 Z1094 18),Z2329,Z4073,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1393 u95 95) u123 123),Z2783,(R u65 Z238 65)⟩,⟨(R (R Z560 u79 79) u107 107),Z1791,(R (R (R Z3122 u92 92) u123 123) u128 128),(R (R Z560 u79 79) u107 107)⟩,⟨Z819,Z2045,Z3913,Z819⟩,⟨(R u23 Z1148 23),(R (R Z2460 u47 47) u176 176),(R (R Z4131 u45 45) u109 109),(R u23 Z1148 23)⟩⟩,⟨⟨(R u23 Z310 23),Z1479,Z2869,(R u23 Z310 23)⟩,⟨(R u15 Z621 15),Z1881,(R u63 Z3232 63),(R u15 Z621 15)⟩,⟨(R u23 Z934 23),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3945,(R u23 Z934 23)⟩,⟨Z1225,Z2499,Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1268,Z2652,(R u65 Z115 65)⟩,⟨Z405,Z1538,(R Z2964 u123 123),Z405⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u98 Z1950 98),Z3321,(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨(R u23 Z1027 23),(R u43 Z2230 43),Z4050,(R u23 Z1027 23)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1332 82),Z2734,(R Z191 u66 66)⟩,⟨Z498,(R (R Z1656 u95 95) u128 128),(R u63 Z3031 63),Z498⟩,⟨Z791,(R Z2010 u119 119),Z3816,Z791⟩,⟨(R u82 Z1109 82),Z2368,(R (R Z4104 u45 45) u109 109),(R u82 Z1109 82)⟩⟩,⟨⟨Z276,Z1400,(R (R Z2805 u114 114) u126 126),Z276⟩,⟨Z565,(R u34 Z1800 34),(R u63 (R u62 Z3128 62) 63),Z565⟩,⟨Z823,Z2052,Z3923,Z823⟩,⟨(R (R (R u23 Z1154 23) u31 31) u151 151),Z2466,Z4138,(R (R (R u23 Z1154 23) u31 31) u151 151)⟩⟩,⟨⟨Z330,(R Z1494 u95 95),(R (R Z2906 u119 119) u128 128),Z330⟩,⟨Z650,(R (R Z1899 u97 97) u109 109),(R u63 Z3238 63),Z650⟩,⟨Z952,(R u98 Z2151 98),Z3952,Z952⟩,⟨(R Z1229 u87 87),(R (R (R Z2538 u81 81) u97 97) u114 114),(R Z1229 u87 87),(R Z1229 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1277,Z2681,(R u65 Z126 65)⟩,⟨(R u65 Z434 65),(R Z1550 u126 126),Z2994,(R u65 Z434 65)⟩,⟨Z777,(R (R Z1982 u47 47) u167 167),Z3445,Z777⟩,⟨Z1058,Z2262,Z4059,Z1058⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1366 u31 31) u155 155),(R Z2748 u119 119),(R u1 Z211 1)⟩,⟨(R u15 Z518 15),(R u98 Z1736 98),Z3075,(R u15 Z518 15)⟩,⟨Z795,Z2025,Z3896,Z795⟩,⟨(R u82 Z1119 82),(R (R Z2379 u109 109) u126 126),Z4110,(R u82 Z1119 82)⟩⟩,⟨⟨Z287,Z1407,(R u63 (R u23 Z2815 23) 63),Z287⟩,⟨Z613,(R u98 Z1829 98),(R u127 Z3161 127),Z613⟩,⟨(R Z827 u79 79),Z2056,(R (R Z3930 u45 45) u109 109),(R Z827 u79 79)⟩,⟨(R u23 Z1187 23),Z2474,Z4155,(R u23 Z1187 23)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R Z1499 u95 95),Z2912,(R (R Z351 u79 79) u87 87)⟩,⟨(R (R Z668 u79 79) u109 109),Z1905,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R (R Z668 u79 79) u109 109)⟩,⟨(R (R Z965 u81 81) u87 87),(R u98 Z2158 98),Z3958,(R (R Z965 u81 81) u87 87)⟩,⟨(R Z1233 u87 87),(R Z2615 u179 179),(R Z1233 u87 87),(R Z1233 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1251,Z2630,(R u65 Z24 65)⟩,⟨Z389,Z1514,Z2948,Z389⟩,⟨Z718,(R u98 Z1937 98),(R u63 Z3270 63),Z718⟩,⟨(R u82 Z999 82),(R (R (R u43 Z2193 43) u47 47) u171 171),(R (R Z4040 u45 45) u109 109),(R u82 Z999 82)⟩⟩,⟨⟨Z139,Z1288,Z2693,Z139⟩,⟨(R u65 Z446 65),(R (R Z1629 u31 31) u160 160),(R (R Z3017 u114 114) u126 126),(R u65 Z446 65)⟩,⟨(R u15 Z782 15),Z1989,Z3560,(R u15 Z782 15)⟩,⟨(R (R Z1075 u81 81) u87 87),Z2269,Z4067,(R (R Z1075 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u62 Z2755 62),(R u65 Z232 65)⟩,⟨(R u43 (R u15 Z531 15) 43),(R u43 Z1763 43),(R (R Z3118 u123 123) u128 128),(R u43 (R u15 Z531 15) 43)⟩,⟨Z816,Z2042,(R (R Z3908 u45 45) u109 109),Z816⟩,⟨(R u23 Z1135 23),(R (R Z2456 u47 47) u176 176),(R (R Z4128 u45 45) u109 109),(R u23 Z1135 23)⟩⟩,⟨⟨Z300,(R (R Z1470 u31 31) u157 157),(R u63 (R u23 Z2824 23) 63),Z300⟩,⟨Z618,(R u98 Z1840 98),(R (R u62 Z3199 62) u190 190),Z618⟩,⟨(R u82 Z910 82),Z2064,Z3937,(R u82 Z910 82)⟩,⟨Z1222,(R Z2486 u128 128),Z4162,Z1222⟩⟩⟩,⟨⟨⟨Z88,Z1264,(R (R Z2645 u119 119) u123 123),Z88⟩,⟨Z402,Z1529,(R Z2960 u123 123),Z402⟩,⟨Z722,(R u98 Z1944 98),(R u63 Z3274 63),Z722⟩,⟨(R u82 Z1012 82),(R u43 Z2224 43),Z4046,(R u82 Z1012 82)⟩⟩,⟨⟨Z185,(R u82 Z1322 82),(R Z2722 u181 181),Z185⟩,⟨(R u65 Z452 65),(R (R Z1653 u92 92) u95 95),(R u63 Z3025 63),(R u65 Z452 65)⟩,⟨(R u15 Z786 15),(R Z2007 u119 119),Z3641,(R u15 Z786 15)⟩,⟨(R u82 Z1103 82),(R u62 Z2341 62),Z4074,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1395,Z2789,(R u65 Z239 65)⟩,⟨(R (R Z561 u79 79) u107 107),(R (R Z1793 u97 97) u107 107),Z3124,(R (R Z561 u79 79) u107 107)⟩,⟨Z820,Z2046,Z3914,Z820⟩,⟨(R (R (R u23 Z1150 23) u31 31) u151 151),Z2462,Z4135,(R (R (R u23 Z1150 23) u31 31) u151 151)⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),Z1480,Z2897,(R u23 (R u15 Z314 15) 23)⟩,⟨(R u15 Z630 15),Z1882,(R u63 Z3233 63),(R u15 Z630 15)⟩,⟨(R u23 Z935 23),(R u34 Z2122 34),Z3946,(R u23 Z935 23)⟩,⟨Z1226,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1226,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1271,Z2678,(R u65 Z116 65)⟩,⟨(R u1 Z417 1),Z1540,Z2965,(R u1 Z417 1)⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),Z1955,Z3325,(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨(R u23 Z1038 23),(R u43 Z2233 43),Z4053,(R u23 Z1038 23)⟩⟩,⟨⟨(R Z193 u66 66),(R u82 Z1334 82),Z2736,(R Z193 u66 66)⟩,⟨(R Z509 u66 66),(R (R (R Z1657 u92 92) u95 95) u128 128),(R u63 (R u43 Z3035 43) 63),(R Z509 u66 66)⟩,⟨Z792,Z2011,Z3854,Z792⟩,⟨(R u82 Z1113 82),Z2370,Z4105,(R u82 Z1113 82)⟩⟩,⟨⟨Z277,Z1401,(R u63 Z2808 63),Z277⟩,⟨Z598,(R u98 Z1826 98),(R u63 Z3135 63),Z598⟩,⟨(R Z824 u79 79),Z2053,Z3924,(R Z824 u79 79)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u151 151),Z2468,Z4139,(R (R (R u23 Z1155 23) u31 31) u151 151)⟩⟩,⟨⟨Z333,(R Z1495 u95 95),(R (R Z2907 u119 119) u128 128),Z333⟩,⟨Z652,(R (R Z1900 u97 97) u109 109),(R u63 Z3241 63),Z652⟩,⟨Z953,(R u98 Z2152 98),Z3955,Z953⟩,⟨(R Z1230 u87 87),(R (R (R Z2539 u81 81) u97 97) u114 114),(R Z1230 u87 87),(R Z1230 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1280,Z2682,(R u65 Z127 65)⟩,⟨(R u65 Z437 65),(R Z1551 u126 126),Z2995,(R u65 Z437 65)⟩,⟨(R u15 Z778 15),(R (R Z1983 u47 47) u167 167),Z3488,(R u15 Z778 15)⟩,⟨Z1059,Z2265,Z4060,Z1059⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1367 u31 31) u155 155),(R Z2749 u119 119),(R u65 Z225 65)⟩,⟨(R u43 (R u15 Z519 15) 43),(R u98 Z1739 98),Z3087,(R u43 (R u15 Z519 15) 43)⟩,⟨Z796,Z2031,Z3901,Z796⟩,⟨(R u82 Z1120 82),(R (R Z2380 u109 109) u126 126),Z4111,(R u82 Z1120 82)⟩⟩,⟨⟨Z288,Z1413,(R u63 Z2817 63),Z288⟩,⟨(R Z614 u92 92),(R u98 Z1836 98),(R u127 Z3163 127),(R Z614 u92 92)⟩,⟨(R Z828 u79 79),Z2057,Z3931,(R Z828 u79 79)⟩,⟨(R u23 Z1190 23),Z2479,Z4156,(R u23 Z1190 23)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z1500,(R Z2934 u185 185),(R (R Z352 u79 79) u87 87)⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1916 34),(R u63 (R u62 Z3265 62) 63),(R (R Z670 u79 79) u109 109)⟩,⟨(R (R Z966 u81 81) u87 87),(R u98 Z2160 98),Z3959,(R (R Z966 u81 81) u87 87)⟩,⟨Z1235,(R Z2616 u179 179),Z1235,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1259 u17 17),Z2636,(R u65 Z25 65)⟩,⟨Z392,(R u62 Z1516 62),Z2956,Z392⟩,⟨Z719,(R u98 Z1938 98),(R u63 Z3271 63),Z719⟩,⟨(R u82 Z1000 82),(R (R (R u43 Z2195 43) u47 47) u171 171),Z4041,(R u82 Z1000 82)⟩⟩,⟨⟨Z172,(R u18 Z1290 18),(R Z2696 u114 114),Z172⟩,⟨(R u65 Z447 65),(R (R Z1630 u31 31) u160 160),(R u63 Z3019 63),(R u65 Z447 65)⟩,⟨(R u15 Z783 15),Z1995,Z3613,(R u15 Z783 15)⟩,⟨Z1076,(R Z2271 u107 107),(R (R Z4069 u45 45) u109 109),Z1076⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1391 u92 92) u123 123),(R Z2776 u50 50),(R u65 Z233 65)⟩,⟨Z541,(R u43 Z1766 43),(R (R (R Z3119 u92 92) u123 123) u128 128),Z541⟩,⟨Z817,Z2043,Z3909,Z817⟩,⟨(R u23 Z1139 23),(R (R Z2458 u47 47) u176 176),(R (R Z4129 u45 45) u109 109),(R u23 Z1139 23)⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),(R (R Z1471 u31 31) u157 157),(R u63 (R u23 Z2826 23) 63),(R u23 (R u15 Z308 15) 23)⟩,⟨(R u15 Z619 15),(R u98 Z1841 98),(R (R u62 Z3200 62) u190 190),(R u15 Z619 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u43 Z2080 43),Z3938,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1223,(R Z2487 u128 128),Z4163,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1265,(R (R Z2646 u119 119) u123 123),(R u1 Z101 1)⟩,⟨Z403,Z1532,(R Z2961 u123 123),Z403⟩,⟨Z723,(R u98 Z1948 98),Z3317,Z723⟩,⟨(R Z1021 u92 92),(R u43 Z2228 43),Z4047,(R Z1021 u92 92)⟩⟩,⟨⟨Z186,(R u82 Z1323 82),Z2732,Z186⟩,⟨Z486,(R (R (R Z1654 u92 92) u95 95) u128 128),(R u63 Z3029 63),Z486⟩,⟨(R u15 Z787 15),(R Z2008 u119 119),Z3756,(R u15 Z787 15)⟩,⟨(R u82 Z1107 82),(R u62 Z2343 62),Z4075,(R u82 Z1107 82)⟩⟩,⟨⟨Z244,Z1397,Z2795,Z244⟩,⟨(R (R Z563 u79 79) u107 107),(R (R Z1794 u97 97) u107 107),(R u63 (R u62 Z3125 62) 63),(R (R Z563 u79 79) u107 107)⟩,⟨Z821,Z2047,Z3916,Z821⟩,⟨(R (R (R u23 Z1151 23) u31 31) u151 151),Z2463,Z4136,(R (R (R u23 Z1151 23) u31 31) u151 151)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),Z1490,Z2898,(R u23 (R u15 Z317 15) 23)⟩,⟨(R u15 Z632 15),Z1888,(R u63 Z3234 63),(R u15 Z632 15)⟩,⟨Z937,(R u98 Z2145 98),Z3949,Z937⟩,⟨Z1227,Z2525,Z1227,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1273,Z2679,(R u65 Z117 65)⟩,⟨(R u1 Z423 1),(R Z1548 u126 126),(R u62 Z2966 62),(R u1 Z423 1)⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z1958,Z3327,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨(R u23 Z1039 23),Z2240,(R (R Z4055 u45 45) u109 109),(R u23 Z1039 23)⟩⟩,⟨⟨Z194,Z1341,Z2745,Z194⟩,⟨(R Z510 u66 66),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3036 63),(R Z510 u66 66)⟩,⟨Z793,Z2016,Z3866,Z793⟩,⟨(R u82 Z1114 82),(R (R Z2376 u109 109) u126 126),Z4108,(R u82 Z1114 82)⟩⟩,⟨⟨Z281,Z1402,(R u63 Z2811 63),Z281⟩,⟨Z604,(R u98 Z1827 98),(R u63 Z3137 63),Z604⟩,⟨(R Z825 u79 79),Z2054,Z3925,(R Z825 u79 79)⟩,⟨Z1182,Z2470,Z4153,Z1182⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z1496 u95 95),(R (R Z2909 u119 119) u128 128),(R (R Z347 u79 79) u87 87)⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1903 u97 97) u109 109),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),(R (R Z666 u79 79) u109 109)⟩,⟨Z963,(R u98 Z2154 98),Z3956,Z963⟩,⟨(R Z1231 u87 87),Z2613,(R Z1231 u87 87),(R Z1231 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1282 u81 81),Z2690,(R u65 Z128 65)⟩,⟨(R u65 Z440 65),(R Z1552 u126 126),Z3001,(R u65 Z440 65)⟩,⟨(R u15 Z779 15),(R (R Z1984 u47 47) u167 167),Z3495,(R u15 Z779 15)⟩,⟨Z1069,Z2266,Z4061,Z1069⟩⟩,⟨⟨(R u65 Z226 65),Z1381,(R Z2750 u119 119),(R u65 Z226 65)⟩,⟨(R u43 Z522 43),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3093 u188 188),(R u43 Z522 43)⟩,⟨Z797,Z2039,Z3902,Z797⟩,⟨(R u82 Z1121 82),(R u127 Z2416 127),Z4112,(R u82 Z1121 82)⟩⟩,⟨⟨Z293,Z1447,(R u63 Z2820 63),Z293⟩,⟨(R Z615 u92 92),(R u98 Z1837 98),(R u127 Z3165 127),(R Z615 u92 92)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2059,Z3934,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u23 Z1191 23),(R Z2482 u128 128),Z4158,(R u23 Z1191 23)⟩⟩,⟨⟨Z353,(R u62 Z1504 62),Z2943,Z353⟩,⟨Z671,(R u34 Z1917 34),(R u63 (R u62 Z3266 62) 63),Z671⟩,⟨(R u18 Z972 18),(R u98 Z2161 98),Z4034,(R u18 Z972 18)⟩,⟨Z1236,(R Z2619 u179 179),Z1236,Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1260 u17 17),(R (R Z2641 u119 119) u123 123),(R u65 Z28 65)⟩,⟨Z400,Z1527,Z2958,Z400⟩,⟨Z720,(R u98 Z1942 98),(R u63 Z3272 63),Z720⟩,⟨(R u82 Z1008 82),(R (R (R u43 Z2196 43) u47 47) u171 171),Z4044,(R u82 Z1008 82)⟩⟩,⟨⟨Z174,(R u18 Z1299 18),(R Z2697 u114 114),Z174⟩,⟨(R u65 Z449 65),(R (R Z1631 u31 31) u160 160),(R u63 Z3023 63),(R u65 Z449 65)⟩,⟨(R u15 Z784 15),Z1999,Z3632,(R u15 Z784 15)⟩,⟨(R u18 Z1081 18),(R Z2273 u107 107),Z4070,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2782,(R u65 Z237 65)⟩,⟨Z546,Z1778,(R (R (R Z3120 u92 92) u123 123) u128 128),Z546⟩,⟨Z818,Z2044,Z3912,Z818⟩,⟨(R u23 Z1142 23),(R (R Z2459 u47 47) u176 176),(R (R Z4130 u45 45) u109 109),(R u23 Z1142 23)⟩⟩,⟨⟨(R u15 Z309 15),Z1478,Z2859,(R u15 Z309 15)⟩,⟨(R u15 Z620 15),Z1852,(R (R u62 Z3201 62) u190 190),(R u15 Z620 15)⟩,⟨Z917,Z2100,Z3944,Z917⟩,⟨Z1224,Z2488,Z4165,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1267,Z2647,(R u1 Z102 1)⟩,⟨Z404,Z1534,(R Z2962 u123 123),Z404⟩,⟨(R u15 Z735 15),(R u98 Z1949 98),Z3318,(R u15 Z735 15)⟩,⟨Z1023,(R u43 Z2229 43),Z4048,Z1023⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1331 82),Z2733,(R Z190 u66 66)⟩,⟨Z497,(R (R (R Z1655 u92 92) u95 95) u128 128),(R u63 (R u43 Z3030 43) 63),Z497⟩,⟨Z788,(R Z2009 u119 119),Z3773,Z788⟩,⟨(R u82 Z1108 82),(R u62 Z2345 62),Z4077,(R u82 Z1108 82)⟩⟩,⟨⟨Z275,Z1399,(R (R Z2804 u114 114) u126 126),Z275⟩,⟨(R (R Z564 u79 79) u107 107),(R (R Z1796 u97 97) u107 107),(R u63 (R u62 Z3126 62) 63),(R (R Z564 u79 79) u107 107)⟩,⟨Z822,Z2051,Z3918,Z822⟩,⟨(R (R (R u23 Z1153 23) u31 31) u151 151),Z2465,Z4137,(R (R (R u23 Z1153 23) u31 31) u151 151)⟩⟩,⟨⟨(R u23 (R u15 Z320 15) 23),Z1492,Z2904,(R u23 (R u15 Z320 15) 23)⟩,⟨(R Z643 u45 45),Z1894,(R u63 Z3237 63),(R Z643 u45 45)⟩,⟨Z951,(R u98 Z2148 98),(R (R Z3951 u45 45) u109 109),Z951⟩,⟨Z1228,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1228,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1274,Z2680,(R u65 Z125 65)⟩,⟨(R u1 Z424 1),(R Z1549 u126 126),(R u62 Z2972 62),(R u1 Z424 1)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R Z1979 u47 47) u167 167),Z3328,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1057,Z2261,Z4056,Z1057⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1364 u31 31) u155 155),(R Z2747 u119 119),(R u1 Z205 1)⟩,⟨Z512,(R u98 Z1735 98),(R u63 (R u43 Z3037 43) 63),Z512⟩,⟨Z794,Z2021,Z3895,Z794⟩,⟨(R u82 Z1115 82),(R (R Z2378 u109 109) u126 126),Z4109,(R u82 Z1115 82)⟩⟩,⟨⟨Z283,Z1404,(R u63 Z2814 63),Z283⟩,⟨(R Z612 u92 92),(R u98 Z1828 98),(R u63 Z3139 63),(R Z612 u92 92)⟩,⟨(R Z826 u79 79),Z2055,Z3928,(R Z826 u79 79)⟩,⟨(R u23 Z1184 23),Z2472,Z4154,(R u23 Z1184 23)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R Z1497 u95 95),(R (R Z2910 u119 119) u128 128),(R (R Z350 u79 79) u87 87)⟩,⟨(R (R Z667 u79 79) u109 109),(R (R Z1904 u97 97) u109 109),(R u127 Z3255 127),(R (R Z667 u79 79) u109 109)⟩,⟨(R (R Z964 u81 81) u87 87),(R u98 Z2157 98),Z3957,(R (R Z964 u81 81) u87 87)⟩,⟨(R Z1232 u87 87),Z2614,(R Z1232 u87 87),(R Z1232 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1285 u81 81),Z2691,(R u65 Z129 65)⟩,⟨(R u65 Z441 65),Z1606,Z3007,(R u65 Z441 65)⟩,⟨(R u15 Z780 15),Z1985,Z3496,(R u15 Z780 15)⟩,⟨(R (R Z1070 u81 81) u87 87),Z2267,Z4062,(R (R Z1070 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1388 u92 92) u95 95),(R Z2752 u119 119),(R u65 Z227 65)⟩,⟨(R u43 (R u15 Z525 15) 43),Z1746,(R Z3094 u188 188),(R u43 (R u15 Z525 15) 43)⟩,⟨Z814,Z2040,Z3903,Z814⟩,⟨Z1126,(R (R (R Z2430 u79 79) u107 107) u109 109),(R (R Z4124 u45 45) u109 109),Z1126⟩⟩,⟨⟨(R Z296 u66 66),Z1455,(R u63 (R u23 Z2821 23) 63),(R Z296 u66 66)⟩,⟨(R Z616 u92 92),(R u98 Z1838 98),(R u62 Z3187 62),(R Z616 u92 92)⟩,⟨(R u82 Z906 82),Z2060,Z3935,(R u82 Z906 82)⟩,⟨(R u23 Z1192 23),(R Z2484 u128 128),Z4159,(R u23 Z1192 23)⟩⟩,⟨⟨Z386,(R u62 Z1510 62),Z2945,Z386⟩,⟨Z675,(R u98 Z1932 98),(R u63 (R u62 Z3267 62) 63),Z675⟩,⟨(R u18 Z981 18),(R u98 Z2163 98),Z4035,(R u18 Z981 18)⟩,⟨Z1247,(R Z2620 u179 179),Z1247,Z1247⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
