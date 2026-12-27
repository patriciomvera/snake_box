import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2577436 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138548935098396) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906218155) (lf 5436448843) (lf 133605831098546)) (node (node (lf 13892722831) (lf 15369453626) (lf 13892722831) (lf 13892722831)) (lf 4094107701) (lf 133605361344659) (lf 3416479)) (node (node (lf 50031738707979) (lf 16241279077) (lf 50031738707979) (lf 50031738707979)) (lf 32439015923739) (lf 68725718556701) (lf 3539279)) (node (lf 56628540153895) (lf 696397) (lf 136904835670185) (lf 3391869))) (node (node (node (lf 4764917767) (lf 1876003) (lf 4764917767) (lf 4764917767)) (lf 11745452199) (lf 8707854109071898132620) (lf 139104664576181)) (node (node (lf 3422773267) (lf 136352327729216) (lf 3422773267) (lf 3422773267)) (lf 1396146124410372118) (lf 14832803989) (lf 3326245)) (node (lf 120409073868939) (lf 35738222026797) (lf 193520355475536) (lf 3473761)) (node (lf 8486285992611741450374) (lf 56630687883271) (lf 130307900137643) (lf 100065222246416))) (node (node (node (lf 900812294652559497) (lf 13087653934) (lf 900812294652559497) (lf 900812294652559497)) (lf 97318524526737) (lf 5436465229) (lf 136904835801273)) (node (node (lf 954862087519273109) (lf 16643981379) (lf 954862087519273109) (lf 954862087519273109)) (lf 66524816023607) (lf 136903762043033) (lf 3506487)) (node (lf 10403111055) (lf 139100906021045) (lf 827491) (lf 3441003)) (node (lf 8560118009301034123400) (lf 5436416071) (lf 139104127393965) (lf 10939990040))) (node (node (node (lf 9887797121270329483274) (lf 117659958689846) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 63225878437907) (lf 50033618231379) (lf 139104127525053)) (node (node (lf 12282159239) (lf 126458199326806) (lf 12282159239) (lf 12282159239)) (lf 136901614297241) (lf 120410684874907) (lf 3547567)) (node (lf 1466531) (lf 175926223011888) (lf 128108608643271) (lf 3424627)) (node (lf 129205167055019) (lf 58829979607051) (lf 202317387923504) (lf 10940022812)))) (node (node (node (node (lf 1597575) (lf 12215148598) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 7315529805) (lf 66528306159669)) (node (node (lf 13892706439) (lf 136351925076026) (lf 13892706439) (lf 13892706439)) (lf 12685058227) (lf 8929206032956583854226) (lf 3547567)) (node (node (lf 12550643867) (lf 16912449637) (lf 12550643867) (lf 12550643867)) (lf 1414162721943142426) (lf 121510733389981) (lf 3424599)) (node (lf 56628540137479) (lf 1745091) (lf 1925227) (lf 3359103))) (node (node (node (lf 10134610055) (lf 15704342563) (lf 10134610055) (lf 10134610055)) (lf 35737416622125) (lf 12322848423588720623686) (lf 9150688575524852891828)) (node (node (lf 12013707411) (lf 14362001475) (lf 12013707411) (lf 12013707411)) (lf 100617327796375) (lf 1540282755446259734) (lf 3309867)) (node (lf 10478164998020038606868) (lf 68723570860085) (lf 23623090256) (lf 3162467)) (node (lf 3825541159) (lf 113812943986823) (lf 129207851638955) (lf 13087408144))) (node (node (node (lf 5033287691) (lf 11677769774) (lf 5033287691) (lf 5033287691)) (lf 106114751733905) (lf 663631) (lf 1121530463204868280)) (node (node (lf 47832447000599) (lf 117661569302606) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023605) (lf 1117012018828214424) (lf 3391803)) (node (lf 1581213) (lf 139101174472885) (lf 1876195) (lf 3244397)) (node (lf 58827831877675) (lf 14564270279) (lf 1925327) (lf 105563317338136))) (node (node (node (lf 1171471) (lf 126456051843126) (lf 1171471) (lf 1171471)) (lf 102816485367955) (lf 50033618214931) (lf 139104060407996)) (node (node (lf 7896026202252887867526) (lf 138552827412566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106115288604825) (lf 990912328639266970) (lf 3293509)) (node (lf 1417379) (lf 12953526449) (lf 15504007335) (lf 3277173)) (node (lf 8633859947400709554314) (lf 113813212455051) (lf 63228563054643) (lf 105563585773596)))) (node (node (node (node (lf 1335443) (lf 12886237248) (lf 1335443) (lf 1335443)) (lf 25841409253391) (lf 15906480331) (lf 68727597867061)) (node (node (lf 10035389090457605750796) (lf 113262583201856) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12685058197) (lf 7852499029) (lf 3244303)) (node (node (lf 120407060603019) (lf 136354877866086) (lf 120407060603019) (lf 120407060603019)) (lf 102816351084699) (lf 995415378645057692) (lf 3359067)) (node (lf 96218610196615) (lf 1745101) (lf 1630362445917470794) (lf 3473791))) (node (node (node (lf 13355901063) (lf 16643981347) (lf 13355901063) (lf 13355901063)) (lf 35737416622097) (lf 14027448523) (lf 66528306077753)) (node (node (lf 14161207443) (lf 1876035) (lf 14161207443) (lf 14161207443)) (lf 828762948696850582) (lf 119311441649815) (lf 3457327)) (node (lf 14832345243) (lf 68723839311925) (lf 106993846205060452603936802) (lf 3408231)) (node (lf 12416524455) (lf 118211393151111) (lf 7315742797) (lf 9664503824))) (node (node (node (lf 13624254603) (lf 133052584837166) (lf 13624254603) (lf 13624254603)) (lf 864788446912512144) (lf 5436448785) (lf 68727329366109)) (node (node (lf 10268893319) (lf 126457662455886) (lf 10268893319) (lf 10268893319)) (lf 94298575369917379513745432) (lf 50033349713947) (lf 3522875)) (node (lf 10537345169) (lf 9298023808194401697948) (lf 1892455) (lf 3408241)) (node (lf 58827831861259) (lf 14027399305) (lf 1695919) (lf 117657945423896))) (node (node (node (lf 43433863536651) (lf 138550679928886) (lf 43433863536651) (lf 43433863536651)) (lf 133602945163411) (lf 102158438020455122562727954) (lf 3162371)) (node (node (lf 14563877013) (lf 128657491050586) (lf 14563877013) (lf 14563877013)) (lf 7084382990303170461848) (lf 6241869901) (lf 3162443)) (node (lf 1876137) (lf 614467) (lf 8121032807) (lf 3375481)) (node (lf 3288703019) (lf 129207314800843) (lf 1666395090623021106) (lf 117658213859356)))) (node (node (node (node (lf 1543626759) (lf 13825761358) (lf 1543626759) (lf 1543626759)) (lf 1360112928808026126) (lf 14027432077) (lf 139104933028083)) (node (node (lf 7674638247921714299016) (lf 15369502784) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 31339772796967) (lf 14832836821) (lf 3178789)) (node (node (lf 12550627467) (lf 138554169589866) (lf 12550627467) (lf 12550627467)) (lf 846779546229620890) (lf 778319) (lf 3318163)) (node (lf 127005875364007) (lf 1630279) (lf 15906726115) (lf 85771570872336))) (node (node (node (lf 92918464454791) (lf 100067235512366) (lf 92918464454791) (lf 92918464454791)) (lf 3288702993) (lf 13893197967) (lf 206716307046456)) (node (node (lf 7748434236364146507923) (lf 15704342595) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737953558581) (lf 118761685827734) (lf 3359031)) (node (lf 8117414155484147122316) (lf 106115557187757) (lf 8634112179769926238370) (lf 3539303)) (node (lf 15637815465) (lf 7896134315035445444742) (lf 8389500973) (lf 136349106503696))) (node (node (node (lf 11476885643) (lf 105565330604086) (lf 11476885643) (lf 11476885643)) (lf 63225878454323) (lf 114912858316945) (lf 1711436585663037500)) (node (node (lf 118209782161559) (lf 138552290541646) (lf 118209782161559) (lf 118209782161559)) (lf 106115288719529) (lf 12765570287405265141786) (lf 3440961)) (node (lf 417827) (lf 1581121) (lf 1612345848116297766) (lf 3506545)) (node (lf 96218878664843) (lf 8560262142083443769480) (lf 7315529777) (lf 128653061865496))) (node (node (node (lf 9731956871) (lf 113262180548666) (lf 9731956871) (lf 9731956871)) (lf 8929061900174174208146) (lf 120410819158163) (lf 3260675)) (node (node (lf 1269787) (lf 15435874405) (lf 1269787) (lf 1269787)) (lf 9150449853405299277976) (lf 8389369941) (lf 3359055)) (node (lf 1026919682631073954) (lf 1663171) (lf 108807751456828358694338600) (lf 3473785)) (node (lf 7315365933) (lf 8043708269824413548682) (lf 134156727894226) (lf 126454307012636))))) (node (node (node (node (node (lf 1138823) (lf 11677319203) (lf 1138823) (lf 1138823)) (lf 12685025453) (lf 6241755211) (lf 2007157)) (node (node (lf 11745222795) (lf 126456320278586) (lf 11745222795) (lf 11745222795)) (lf 7852204085) (lf 8929206034056162730178) (lf 3449251)) (node (node (lf 10404368996933625331722) (lf 16242221170) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 1414163272303001642) (lf 139103053766869) (lf 3162451)) (node (lf 30239724199943) (lf 11953940565911115726914) (lf 1117020816129425608) (lf 3416479))) (node (node (node (lf 4765048839) (lf 1876131) (lf 4765048839) (lf 4765048839)) (lf 11745452175) (lf 1695823) (lf 139104933028053)) (node (node (lf 5570256915) (lf 138551351017536) (lf 5570256915) (lf 5570256915)) (lf 101717107957927) (lf 1761367) (lf 3162407)) (node (lf 8043618171440365453450) (lf 35738222026781) (lf 193520355475536) (lf 3490145)) (node (lf 8486322021408760414342) (lf 98530627489893313900199942) (lf 15772442827) (lf 102264245534736))) (node (node (node (lf 1138699) (lf 113261375242286) (lf 1138699) (lf 1138699)) (lf 106114751783081) (lf 5436465229) (lf 136905574121688)) (node (node (lf 1237015) (lf 16644595832) (lf 1237015) (lf 1237015)) (lf 31339772715033) (lf 136903762026649) (lf 3522871)) (node (lf 10335993998) (lf 103916399599773) (lf 860261) (lf 3457387)) (node (lf 1400875) (lf 7047028807) (lf 1067481769849749676) (lf 95667712540696))) (node (node (node (lf 86321394720907) (lf 119858981978166) (lf 86321394720907) (lf 86321394720907)) (lf 92487031301390908245950482) (lf 63227757764691) (lf 139104597410012)) (node (node (lf 14429642887) (lf 128657222615126) (lf 14429642887) (lf 14429642887)) (lf 106115288703129) (lf 120960977617098) (lf 3178821)) (node (lf 1859747) (lf 175926222979120) (lf 15638257863) (lf 3473779)) (node (lf 129205167022219) (lf 99739700883462732043010058) (lf 202317119488048) (lf 95667980976156)))) (node (node (node (node (lf 1204363) (lf 12482723875) (lf 1204363) (lf 1204363)) (lf 15906218125) (lf 5436448781) (lf 68727329415253)) (node (node (lf 13892968591) (lf 138550948364346) (lf 13892968591) (lf 13892968591)) (lf 16443154611) (lf 8929206034056095482002) (lf 3383707)) (node (node (lf 14698127515) (lf 16913309820) (lf 14698127515) (lf 14698127515)) (lf 103916399648939) (lf 139103053766813) (lf 3473751)) (node (lf 88859811084653856798556166) (lf 1679561) (lf 59930565173291) (lf 3383707))) (node (node (node (lf 11208351879) (lf 15704809578) (lf 11208351879) (lf 11208351879)) (lf 3288719405) (lf 12322848423588720623630) (lf 9298262528114529304756)) (node (node (lf 14161191059) (lf 14362894422) (lf 14161191059) (lf 14161191059)) (lf 828762948696850582) (lf 12617996332616565440534) (lf 3359023)) (node (lf 10478164998020038606860) (lf 33539064438813) (lf 23623073872) (lf 3309923)) (node (lf 3825606697) (lf 127008023060679) (lf 1062978719843958954) (lf 113259361976336))) (node (node (node (lf 2885902347) (lf 15369355310) (lf 2885902347) (lf 2885902347)) (lf 864788446912544936) (lf 5436465169) (lf 136904768684216)) (node (node (lf 47832446984211) (lf 119860592590926) (lf 47832446984211) (lf 47832446984211)) (lf 35737953443865) (lf 1794139) (lf 3440955)) (node (lf 1253521) (lf 139101174472877) (lf 1908965) (lf 3342701)) (node (lf 32438747488267) (lf 15638012103) (lf 1925295) (lf 10201096216))) (node (node (node (lf 25839664226315) (lf 128655075131446) (lf 25839664226315) (lf 25839664226315)) (lf 133603213615283) (lf 63227757748243) (lf 1139544861982818492)) (node (node (lf 1253401) (lf 14630559834) (lf 1253401) (lf 1253401)) (lf 136902151184553) (lf 120410617757850) (lf 3342661)) (node (lf 1482915) (lf 106115490054320) (lf 15503777959) (lf 3309941)) (node (lf 8633913990596238000266) (lf 129207314784459) (lf 1666395641519816786) (lf 10469531676)))) (node (node (node (node (lf 1597587) (lf 1335363) (lf 1597587) (lf 1597587)) (lf 1360113478899417126) (lf 13758980237) (lf 112434528969722038816768052)) (node (node (lf 9731956873) (lf 117660629778496) (lf 9731956873) (lf 9731956873)) (lf 16443220149) (lf 14564368595) (lf 3522833)) (node (node (lf 120409073885339) (lf 138553901154406) (lf 120409073885339) (lf 120409073885339)) (lf 103366643826858) (lf 1135028616360984732) (lf 3391835)) (node (lf 100616656707719) (lf 1876173) (lf 1630362445917470762) (lf 3506559))) (node (node (node (lf 13356032135) (lf 16644333688) (lf 13356032135) (lf 13356032135)) (lf 4362477615) (lf 114912858300559) (lf 206716307144808)) (node (node (lf 12013756563) (lf 1876163) (lf 12013756563) (lf 12013756563)) (lf 101167352037526) (lf 118211661586583) (lf 3506479)) (node (lf 12684861589) (lf 68723839311917) (lf 106994141352965631956762658) (lf 3424615)) (node (lf 15637749927) (lf 127007486173319) (lf 7315742765) (lf 126453501706256))) (node (node (node (lf 10403045515) (lf 136351119769646) (lf 10403045515) (lf 10403045515)) (lf 1466419) (lf 663625) (lf 68727329366077)) (node (node (lf 12282175639) (lf 128656685744206) (lf 12282175639) (lf 12282175639)) (lf 106115288719541) (lf 12765570287955625001034) (lf 3350935)) (node (lf 105563586494608) (lf 9298023808194401632412) (lf 57731273482279) (lf 3441009)) (node (lf 90068884478223274941366282) (lf 15638143177) (lf 128658297176238) (lf 119856968712216))) (node (node (node (lf 9961593089371192508422) (lf 105565599039546) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 133603213598867) (lf 120410953392339) (lf 3187075)) (node (node (lf 14563877001) (lf 133055537627226) (lf 14563877001) (lf 14563877001)) (lf 9150449853405433594008) (lf 8389369947) (lf 3244363)) (node (lf 1482925) (lf 680003) (lf 7047274569) (lf 3408249)) (node (lf 4094009387) (lf 120410416439435) (lf 134706483716275) (lf 119857237147676)))) (node (node (node (node (lf 2617368583) (lf 14362001443) (lf 2617368583) (lf 2617368583)) (lf 11879702699) (lf 15906611405) (lf 136905641320661)) (node (node (lf 3422724115) (lf 126456722931776) (lf 3422724115) (lf 3422724115)) (lf 1396146674501828646) (lf 16443449557) (lf 3227941)) (node (node (lf 14698111115) (lf 136355683172466) (lf 14698111115) (lf 14698111115)) (lf 102816283967642) (lf 6376087639) (lf 3375457)) (node (lf 127005875298439) (lf 56630687899719) (lf 15906726091) (lf 9663963152))) (node (node (node (lf 110511187370119) (lf 102266258800686) (lf 110511187370119) (lf 110511187370119)) (lf 4362477609) (lf 13893165199) (lf 136905641238745)) (node (node (lf 954848893111279762) (lf 15705071722) (lf 954848893111279762) (lf 954848893111279762)) (lf 31339772813337) (lf 118211594469526) (lf 3408183)) (node (lf 1269911) (lf 106115557187741) (lf 8929260084949279064226) (lf 3342697)) (node (lf 12416524425) (lf 8486430125394151096454) (lf 110016824868412175078228012) (lf 138548129792016))) (node (node (node (lf 13624369291) (lf 12214362166) (lf 13624369291) (lf 13624369291)) (lf 32439284424723) (lf 114912858284177) (lf 1711436585662906428)) (node (node (lf 12282159251) (lf 119861129461846) (lf 12282159251) (lf 12282159251)) (lf 136902151184567) (lf 121510733439179) (lf 3473729)) (node (lf 811043) (lf 35738222010417) (lf 1612345848116068390) (lf 3539313)) (node (lf 102815948431499) (lf 1663051) (lf 7047094321) (lf 133051108442136))) (node (node (node (lf 96216999387271) (lf 117660227125306) (lf 96216999387271) (lf 96216999387271)) (lf 8929061901273685835922) (lf 133605361377491) (lf 3293443)) (node (node (lf 32437539397651) (lf 15436914790) (lf 32437539397651) (lf 32437539397651)) (lf 1531963) (lf 6241820701) (lf 3440975)) (node (lf 1368103) (lf 1728707) (lf 136904835915977) (lf 3187075)) (node (lf 11879686315) (lf 8634004080183119200394) (lf 134156727894194) (lf 128653330300956))))) (node (node (node (node (node (lf 1204359) (lf 11678277678) (lf 1204359) (lf 1204359)) (lf 11879686285) (lf 7315497035) (lf 68727597867123)) (node (node (lf 13892706443) (lf 128655343566906) (lf 13892706443) (lf 13892706443)) (lf 7852236853) (lf 8043744303020015894674) (lf 3482023)) (node (node (lf 10537361555) (lf 16643981413) (lf 10537361555) (lf 10537361555)) (lf 1414163272303001626) (lf 121510733455517) (lf 3342675)) (node (lf 56628540203047) (lf 1646787) (lf 1049465172316979368) (lf 3506557))) (node (node (node (lf 11208302727) (lf 15435874339) (lf 11208302727) (lf 11208302727)) (lf 792729753094504590) (lf 44535523139599) (lf 139104933028021)) (node (node (lf 5570453523) (lf 13825065027) (lf 5570453523) (lf 5570453523)) (lf 101717107957911) (lf 1540282755446358086) (lf 3162411)) (node (lf 1286173) (lf 68723839311931) (lf 23623090268) (lf 3514795)) (node (lf 8486322024707295297670) (lf 98531217785703672605851654) (lf 15772442795) (lf 105562780467216))) (node (node (node (lf 1812062219) (lf 117659421818926) (lf 1812062219) (lf 1812062219)) (lf 97318524493969) (lf 5436465225) (lf 136905574121656)) (node (node (lf 30238247673875) (lf 16912449603) (lf 30238247673875) (lf 30238247673875)) (lf 66524279136281) (lf 136903761928345) (lf 3277113)) (node (lf 1286297) (lf 139100906021037) (lf 893029) (lf 3506539)) (node (lf 32438747504683) (lf 7047094345) (lf 1135037413527748780) (lf 100065759117336))) (node (node (node (lf 918828891648401546) (lf 12214640694) (lf 918828891648401546) (lf 918828891648401546)) (lf 102816619602099) (lf 47834460741651) (lf 139104597409980)) (node (node (lf 14429905047) (lf 133055269191766) (lf 14429905047) (lf 14429905047)) (lf 136902151184565) (lf 120960977617050) (lf 3195205)) (node (lf 10773348927599370633250) (lf 12953559225) (lf 15638257831) (lf 3506547)) (node (lf 6862972516324592599178) (lf 99740291233316286277107722) (lf 1990771) (lf 100066027552796)))) (node (node (node (node (lf 1335435) (lf 12483584058) (lf 1335435) (lf 1335435)) (lf 8707709976289488486540) (lf 7315628109) (lf 68727329415221)) (node (node (lf 7600842263877932630150) (lf 12885450816) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12685090997) (lf 6241820755) (lf 3244301)) (node (node (lf 120407060603027) (lf 128658296356966) (lf 120407060603027) (lf 120407060603027)) (lf 103916399648923) (lf 139103053717661) (lf 3490135)) (node (lf 88859811120682653817520134) (lf 1745097) (lf 59930564976683) (lf 3408255))) (node (node (node (lf 13355835527) (lf 16241279011) (lf 13355835527) (lf 13355835527)) (lf 35737416622121) (lf 12322848423588720590862) (lf 9298276040562678857908)) (node (node (lf 10403111059) (lf 14630469699) (lf 10403111059) (lf 10403111059)) (lf 101167352135846) (lf 119311441748167) (lf 3408175)) (node (lf 10537361557) (lf 68723570860077) (lf 1859683) (lf 3342691)) (node (lf 7046897705) (lf 118210990497927) (lf 1941613) (lf 117657408552976))) (node (node (node (lf 5033385995) (lf 126455514972206) (lf 5033385995) (lf 5033385995)) (lf 797232803100295312) (lf 5436465169) (lf 1121530463204868280)) (node (node (lf 47832446984199) (lf 13825253454) (lf 47832446984199) (lf 47832446984199)) (lf 66524816023593) (lf 51133398278219) (lf 3473723)) (node (lf 1581209) (lf 139101174472861) (lf 1941733) (lf 3285391)) (node (lf 58827831894059) (lf 14564335817) (lf 1892559) (lf 13087473688))) (node (node (node (lf 25839664226311) (lf 133053121708086) (lf 25839664226311) (lf 25839664226311)) (lf 102816619585683) (lf 63228026183699) (lf 1139544861982818492)) (node (node (lf 12416393367) (lf 15369715802) (lf 12416393367) (lf 12416393367)) (lf 136902151184537) (lf 1810525) (lf 3162439)) (node (lf 1417385) (lf 1597507) (lf 1044962122311188646) (lf 3342709)) (node (lf 8633913991695749628042) (lf 120410282221707) (lf 1666395641519816754) (lf 13087506460)))) (node (node (node (node (lf 873787397950750854) (lf 1597603) (lf 873787397950750854) (lf 873787397950750854)) (lf 1360113478899417102) (lf 14832771277) (lf 112434676543674628493180980)) (node (node (lf 11879456911) (lf 119859653066816) (lf 11879456911) (lf 11879456911)) (lf 9002857885867424759956) (lf 14832804051) (lf 3277083)) (node (node (lf 12550627475) (lf 133056611369066) (lf 12550627475) (lf 12550627475)) (lf 103366643826842) (lf 778331) (lf 3473755)) (node (lf 127005875314855) (lf 1876181) (lf 1630362445917274154) (lf 3539327))) (node (node (node (lf 7305658333200028598407) (lf 16912449571) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719377) (lf 13893198023) (lf 1693419988130267192)) (node (node (lf 14161240211) (lf 15435874371) (lf 14161240211) (lf 14161240211)) (lf 100617260679318) (lf 118761685926086) (lf 3522863)) (node (lf 14832345237) (lf 68723839311901) (lf 106994141370980030466244642) (lf 3457383)) (node (lf 12416589993) (lf 127008023044231) (lf 68726792478765) (lf 128652524994576))) (node (node (node (lf 11476787339) (lf 138550143057966) (lf 11476787339) (lf 11476787339)) (lf 32439284441139) (lf 5436416017) (lf 68726792364093)) (node (node (lf 14429659287) (lf 133054732320846) (lf 14429659287) (lf 14429659287)) (lf 101717107974297) (lf 12765570287955625000986) (lf 3375425)) (node (lf 319523) (lf 9298010295745849426076) (lf 57731273252903) (lf 3457393)) (node (lf 90068884532266470469812234) (lf 14564270217) (lf 7315726417) (lf 15369175064))) (node (node (node (lf 9731956875) (lf 12482797626) (lf 9731956875) (lf 9731956875)) (lf 6863008549520194945170) (lf 133605092925651) (lf 3195139)) (node (node (lf 14564139161) (lf 136354072559706) (lf 14564139161) (lf 14564139161)) (lf 9150418326558640242840) (lf 6241869853) (lf 3293515)) (node (lf 1876141) (lf 811075) (lf 7047274537) (lf 3424633)) (node (lf 7315234859) (lf 129206509461643) (lf 134706483585203) (lf 10469810204)))) (node (node (node (node (lf 4764852231) (lf 14362632278) (lf 4764852231) (lf 4764852231)) (lf 11879702695) (lf 14832738445) (lf 136905641320629)) (node (node (lf 3422740499) (lf 128655746220096) (lf 3422740499) (lf 3422740499)) (lf 1396146674501828630) (lf 14564368533) (lf 3260709)) (node (node (lf 14698373275) (lf 138554706460786) (lf 14698373275) (lf 14698373275)) (lf 1548349) (lf 6376087631) (lf 3408225)) (node (lf 6715398561535624495238) (lf 56629748359175) (lf 15906726059) (lf 10939924496))) (node (node (node (lf 756688309946753158) (lf 105564793733166) (lf 756688309946753158) (lf 756688309946753158)) (lf 4362477585) (lf 936862535504150670) (lf 136905641238713)) (node (node (lf 954862087250813074) (lf 16241279043) (lf 954862087250813074) (lf 954862087250813074)) (lf 35737953558569) (lf 136903762043093) (lf 3424567)) (node (lf 1269903) (lf 139101174472891) (lf 8929278099347788546210) (lf 3359083)) (node (lf 15637881001) (lf 8486466154191170060422) (lf 139104127639757) (lf 85772107743256))) (node (node (node (lf 13624500363) (lf 13087719478) (lf 13624500363) (lf 13624500363)) (lf 63225878470707) (lf 114912656949392) (lf 1711436585126035516)) (node (node (lf 14429642899) (lf 14362124374) (lf 14429642899) (lf 14429642899)) (lf 101717107875993) (lf 121510733439131) (lf 3506497)) (node (lf 1368227) (lf 1441187618913452080) (lf 1612345298024710182) (lf 3359091)) (node (lf 129205167038635) (lf 58829979623499) (lf 202317388120144) (lf 136349643374616))) (node (node (node (lf 113809185431687) (lf 119859250413626) (lf 113809185431687) (lf 113809185431687)) (lf 3825639475) (lf 120410953375891) (lf 3326211)) (node (node (lf 50031738724379) (lf 15704342629) (lf 50031738724379) (lf 50031738724379)) (lf 33539064487979) (lf 8389369933) (lf 3457359)) (node (lf 30239724216359) (lf 1859779) (lf 136904835915945) (lf 3219847)) (node (lf 12684992683) (lf 8634058123378647646346) (lf 134156727763122) (lf 133051376877596))))) (node (node (node (node (node (lf 1335431) (lf 12214255651) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 6241787981) (lf 66528306159701)) (node (node (lf 11745222791) (lf 133053390143546) (lf 11745222791) (lf 11745222791)) (lf 12416622771) (lf 8929188018558074372242) (lf 3514795)) (node (node (lf 10537361547) (lf 16644874360) (lf 10537361547) (lf 10537361547)) (lf 1414163272302936090) (lf 139103053766861) (lf 3359063)) (node (lf 56628003266567) (lf 1679555) (lf 1117020815994978472) (lf 3539325))) (node (node (node (lf 13355786375) (lf 15436374118) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 43435743043599) (lf 9298276040563618513076)) (node (node (lf 10403094675) (lf 13826023502) (lf 10403094675) (lf 10403094675)) (lf 101717107859607) (lf 1540282755446358038) (lf 3244331)) (node (lf 51131384569869) (lf 33539064504349) (lf 193520355475536) (lf 3539297)) (node (lf 1384489) (lf 118211393167559) (lf 15772246187) (lf 9664225296))) (node (node (node (lf 2885804043) (lf 119858445107246) (lf 2885804043) (lf 2885804043)) (lf 106114751766673) (lf 5436465225) (lf 136905573990584)) (node (node (lf 30238247673863) (lf 16913031292) (lf 30238247673863) (lf 30238247673863)) (lf 35737953542169) (lf 977398781112287384) (lf 3359035)) (node (lf 1286289) (lf 139100906021021) (lf 958565) (lf 3539307)) (node (lf 58827026571307) (lf 14027399367) (lf 1925351) (lf 102264782405656))) (node (node (node (lf 918828892453732493) (lf 15369420854) (lf 918828892453732493) (lf 918828892453732493)) (lf 133602945179827) (lf 63228026216531) (lf 139104597278908)) (node (node (lf 118209782145159) (lf 136353804124246) (lf 118209782145159) (lf 118209782145159)) (lf 136901614280857) (lf 120960977551514) (lf 3260741)) (node (lf 1384611) (lf 12953559217) (lf 15504007367) (lf 3539315)) (node (lf 8633913991695816810658) (lf 120410416455883) (lf 64329148555315) (lf 102265050841116)))) (node (node (node (node (lf 1597579) (lf 12885426211) (lf 1597579) (lf 1597579)) (lf 1433647) (lf 14832738507) (lf 68727597867093)) (node (node (lf 1187857) (lf 13087801408) (lf 1187857) (lf 1187857)) (lf 16443187381) (lf 7852433491) (lf 3211535)) (node (node (lf 102814874558603) (lf 133056342933606) (lf 102814874558603) (lf 102814874558603)) (lf 103916399583387) (lf 139103053652125) (lf 3539287)) (node (lf 100617059377319) (lf 1876169) (lf 58830516477995) (lf 3441023))) (node (node (node (lf 11208417415) (lf 16241680498) (lf 11208417415) (lf 11208417415)) (lf 3288719401) (lf 12322848423038629232654) (lf 2039929)) (node (node (lf 12013723795) (lf 14631329882) (lf 12013723795) (lf 12013723795)) (lf 101167352135830) (lf 119311441748119) (lf 3440943)) (node (lf 12684861595) (lf 68723570860061) (lf 63229100089443) (lf 3359079)) (node (lf 11879653543) (lf 127008023109831) (lf 8389501035) (lf 119856431841296))) (node (node (node (lf 11476770955) (lf 128654538260526) (lf 11476770955) (lf 11476770955)) (lf 864788446912544912) (lf 663629) (lf 2072701)) (node (node (lf 10268893331) (lf 15369617486) (lf 10268893331) (lf 10268893331)) (lf 66524816023577) (lf 51133398212635) (lf 3506491)) (node (lf 1581201) (lf 139100905906333) (lf 2007269) (lf 3375473)) (node (lf 58827026554891) (lf 15638077641) (lf 1892527) (lf 113259898847256))) (node (node (node (lf 43433863553039) (lf 136351656640566) (lf 43433863553039) (lf 43433863553039)) (lf 133603213631667) (lf 102157552558725185994768402) (lf 3129438)) (node (node (lf 14563877015) (lf 126458467762266) (lf 14563877015) (lf 14563877015)) (lf 136901614182553) (lf 6241869909) (lf 3211591)) (node (lf 1482921) (lf 581699) (lf 1908841) (lf 3252619)) (node (lf 1417261) (lf 129206375243915) (lf 1666395641519685682) (lf 113260167282716)))) (node (node (node (node (lf 1105927) (lf 13825064995) (lf 1105927) (lf 1105927)) (lf 1360113478899384334) (lf 15906513101) (lf 112434676557187076642734132)) (node (node (lf 14026940553) (lf 12885729344) (lf 14026940553) (lf 14026940553)) (lf 1499191) (lf 16443416787) (lf 3522845)) (node (node (lf 14698111123) (lf 136355146301546) (lf 14698111123) (lf 14698111123)) (lf 103366643761306) (lf 778327) (lf 3490139)) (node (lf 100617059360903) (lf 1026937276964864194) (lf 1630361895557480490) (lf 83572547584016))) (node (node (node (lf 84122371432583) (lf 16912769148) (lf 84122371432583) (lf 84122371432583)) (lf 4362477613) (lf 113813078204559) (lf 206716307144760)) (node (node (lf 14161436819) (lf 15436636262) (lf 14161436819) (lf 14161436819)) (lf 1515577) (lf 118761685926038) (lf 3162419)) (node (lf 14832607389) (lf 106115557187765) (lf 133606435250403) (lf 3506535)) (node (lf 11879653513) (lf 8486466157489772093634) (lf 8389501005) (lf 133050571571216))) (node (node (node (lf 13624270987) (lf 102266795671606) (lf 13624270987) (lf 13624270987)) (lf 63225610018867) (lf 663569) (lf 1711436585663037532)) (node (node (lf 100615582834823) (lf 136353267253326) (lf 100615582834823) (lf 100615582834823)) (lf 136901614297269) (lf 12765570287955624935450) (lf 3408193)) (node (lf 352291) (lf 9298023808193998979228) (lf 1612345848116297798) (lf 3482023)) (node (lf 102816082665643) (lf 15638012041) (lf 7315726385) (lf 126454038577176))) (node (node (node (lf 113809185431691) (lf 13087752250) (lf 113809185431691) (lf 113809185431691)) (lf 8929043885775664726162) (lf 133605361361107) (lf 3227907)) (node (node (lf 7969822186296669536392) (lf 138553095848026) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9150449853405433495704) (lf 68725718605853) (lf 3342667)) (node (lf 1876149) (lf 1630403) (lf 8121032745) (lf 3449251)) (node (lf 4094042157) (lf 129207314768011) (lf 133605898215603) (lf 15369207836)))) (node (node (node (node (lf 2617434119) (lf 14631067738) (lf 2617434119) (lf 2617434119)) (lf 96218744414351) (lf 15906480269) (lf 139104664576213)) (node (node (lf 5570224147) (lf 133053792796736) (lf 5570224147) (lf 5570224147)) (lf 1396146674501730326) (lf 16443482325) (lf 3309861)) (node (node (lf 120409073868947) (lf 138555109113976) (lf 120409073868947) (lf 120409073868947)) (lf 35738222026805) (lf 6376054863) (lf 3440993)) (node (lf 8486322024707362447522) (lf 56630687948871) (lf 130307900334251) (lf 95667175669776))) (node (node (node (lf 900812294652502150) (lf 11677491246) (lf 900812294652502150) (lf 900812294652502150)) (lf 106114751783085) (lf 1712209) (lf 136905641107641)) (node (node (lf 954862087519248530) (lf 16241942642) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737953558553) (lf 136903762043081) (lf 3473719)) (node (lf 1237135) (lf 103916399665309) (lf 1876069) (lf 3391851)) (node (lf 15637749897) (lf 1646665) (lf 139104127639725) (lf 10200834072))) (node (node (node (lf 7453250302387237781643) (lf 113261912113206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225610002451) (lf 1728595) (lf 139104664395965)) (node (node (lf 118209782145171) (lf 15369683030) (lf 118209782145171) (lf 118209782145171)) (lf 136901614297257) (lf 121510733373595) (lf 3522881)) (node (lf 1400995) (lf 175926223011896) (lf 15638257891) (lf 3391859)) (node (lf 102816082649227) (lf 58829979639883) (lf 202317388120112) (lf 138548666662936))) (node (node (node (lf 11745239183) (lf 12483076154) (lf 11745239183) (lf 11745239183)) (lf 7852171315) (lf 133605092909203) (lf 3350935)) (node (node (lf 50031738707987) (lf 15705350250) (lf 50031738707987) (lf 50031738707987)) (lf 33539064422427) (lf 8389369885) (lf 3490127)) (node (lf 56628003282983) (lf 630857) (lf 128108608430249) (lf 3375485)) (node (lf 11611234445) (lf 1679437) (lf 1099011914909499570) (lf 136349911810076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ea490c47b0969 0x8f441e49238a8a 0x8cc3d24925846a 0x10a2493c9250f3e) (w 0x24ae22489298a32 0x24b61b783750aad 0x24be0aa815b0ab1 0x178a498c3cd072d)) (q (w 0x1e2c3974933924e 0x24de3bb86ae926b 0xc5249cc78b0da9 0x1a2436f493b815a) (w 0x24fe3bb8774927b 0x1ddc3a949418db2 0x25162f189438eea 0x13224a3c23d06c5))) (q (q (w 0x1e2c3554949879a 0x25363bb871e9297 0x253e29487758eea 0x15c431949518c6e) (w 0x25563c9866e92a7 0x255e34587890cdd 0x1e2c3b849598ee2 0x1c6c3c5878892b7)) (q (w 0x257e294895d8cde 0x1b1a4b0c9350ee1 0x115c3d949638f16 0x1ba438c869e92cb) (w 0x18da4b3c38302ca 0x1a1439a496992b2 0xaba4b6c55d12d7 0x25644a9496f8362)))) (q (q (q (w 0x1aae49c86aa92e3 0x138a49cc95b0d71 0xadc157495b87e2 0x25d623d84e292e7) (w 0x1e244bbc78b0e9d 0x25e633785e30f13 0x116c1cb497b8ae2 0x1c6c294497d88b2)) (q (w 0x1a6c3b7874892ff 0x84a2ddc1650b76 0x25144a94981830a 0x25162b8823d08ae) (w 0xd8a4c1c26f0625 0x45418a49858466 0x115c294498784e6 0x145428b88da9313))) (q (q (w 0x24ce2b889329317 0x524c6c1cd0429 0x1ada4c7c16104e6 0x59413186990ef6) (w 0x1ade072814284c7 0x18b24c8c32506b9 0xca432c4993851e 0x15dc2ef49958c22)) (q (w 0xf3425c4577845e 0x25dc3974997878e 0x18e44a185de8e5f 0x12e24a1c5af0ae2) (w 0xa1c13a49778ad6 0x7f410086649333 0x26764b186d49337 0x267e34286b1042d))))) (q (q (q (q (w 0x17f24d0c4c10c95 0xcec44549a38c32 0xb8c0bc49a59146 0xd341a38872934f) (w 0x1e0c38e49a5934a 0x26ae29389a98f02 0x26b6455881d0029 0x1b744d7c7250e45)) (q (w 0x1bf24d9c5271363 0x1c9437f49b58eae 0x1af24dbc6b30dff 0x1e0c36b49b98d06) (w 0x1c424ddc3610f02 0x26f638d87118f16 0x524dfc7830d91 0x1dfa40fc8af103e))) (q (q (w 0x231c00a49c18e22 0x204400a49c3906e 0x203400a49c5911e 0x1e3c337480d90ee) (w 0x269e17489a68f1f 0x139a4e3c3f31121 0x232a4e4c50707ce 0x1ac24e5c81f010a)) (q (w 0x267c36d49cd8d0a 0x23240428014933f 0x146428b88ab103a 0x27464a5877e939f) (w 0x21124e9c5171125 0x174441e49d58a2e 0x208c00a49d79122 0x45c08d80149047)))) (q (q (q (w 0xde41bd84e293b3 0x277628a88ec93b7 0x1ae24efc51511ed 0x278e36a89e18f16) (w 0x1a1c36049e5853e 0x15342a786628d0f 0x27a63bb870893cf 0x1d6a383c78b0e0d)) (q (w 0x27b62f189eb8d12 0x255c36a46df8dbe 0x524f8c36113df 0x1e42404c85d1012) (w 0x1ac633786b10eae 0x1a2435a49f3842e 0x1bee4f486fa93eb 0x224c43082c111cd))) (q (q (w 0x27e60cc82b493ef 0x1c6a4fdc507072d 0x149c25489fd8e0e 0x28063c1878093ff) (w 0x280e34586c70609 0xb841574a058daa 0x242c41b89a6940f 0x5e2504c339067a)) (q (w 0xe0a40ec8df103a 0x5841894a0b8dc6 0x153c3324a0d82be 0x28344d38a0f8a9a) (w 0x242c41b8178934f 0xb8c17489a7106f 0x59433f86a085c7 0x19fe1f984e685d3)))))) (q (q (q (q (q (w 0xc4a350c6190c8d 0x269e19c836b03f6 0x1524506c54f0bf5 0x284e19e83149423) (w 0xc6a50ac95d0a4d 0x145440f4a1780aa 0x286e4d883609433 0x21ea50ec11d0285)) (q (w 0x2144e24a1f8a2e 0x2254448847d1443 0x5740b082b49447 0x46408a881e944b) (w 0x20c0a14a27823a 0x2242515c1191453 0xdec25d4a219442 0x22c0a14a2d86ee))) (q (q (w 0x26a64d4852a945f 0xc52518c6190bf5 0x267c1b04a3384a6 0x1be63c586f8946b) (w 0x1e0c3894a378e36 0x28e630c86428e27 0xef249bc9370d79 0xfcc27143bd86ee)) (q (w 0x243c23388ee9477 0xc941918800947b 0x290619a89f0947f 0x290e44183230ff1) (w 0x291644a8467113d 0x291e3f1833510a9 0x29263fd83351231 0x52525c72f0bc5)))) (q (q (q (w 0x52526c8051082 0x52512ca2d144a 0x17e240cc8a71032 0x682527c5490a9e) (w 0x1c943c941a182ba 0xcdc13283128f27 0x152c2a7864494a3 0x295613682ae94a7)) (q (w 0x18da52bc6850ea9 0x1e2c39e4a598c0a 0xcbc0e683068e7b 0xbdc0b782f294b7) (w 0x5b40b982f485e7 0x2976118836285ef 0x297e118899f06c5 0x29861ed845f09d5))) (q (q (w 0x1b2c3b0c7770ec1 0x1d763c5875c94c7 0x67a3c5c6890ecd 0xec401a4a658362) (w 0x218c0c288ee94cf 0x297e0c28a5e94d3 0x29ae3af87830d75 0x14aa536c4150a25)) (q (w 0x37400a4a6f8eea 0xa3418a4a7181c6 0x28043b94a73850e 0x29d636a835e8ee7) (w 0xa6a502ca0506bd 0x9740e68219126e 0xc6c0fe81e894ef 0x1dec3384a79862a))))) (q (q (q (q (w 0x594000869914f7 0x71e0e381cf14fb 0xa6a53fc7830ebd 0x1d743b849399272) (w 0x17b4535829c9503 0x17b453582a09507 0x22440a687ce950b 0x2a260a687d0950f)) (q (w 0x2a2e48b82c11139 0x2a3610a86ab06c1 0x19c633986710001 0x1d42339c9bf0e61) (w 0x2a4632e8a8f9402 0x84a549c6050bdd 0x2a5e3668a95939a 0xa7c35c868b14e9))) (q (q (w 0x2a663c186ac94eb 0x4dc2894a9b8d92 0x2a7e24a8512953b 0x2a8615f82c10fb9) (w 0xd7c4cec99d060d 0x5740cf4aa3864a 0x299c1e88040833f 0x73442943d1833e)) (q (w 0x146446a4aa59112 0x2aa628c885e954f 0x2362555c51911ad 0x4742724aad8a32) (w 0x145428c88ca955f 0x2ace0c2829e9563 0x86255ac25d0611 0x1a243684ab7830a)))) (q (q (q (w 0x1b46302865a8d13 0x2ae627f832f0cb5 0x2aee4e982bf0fa1 0x29bc55ec2c50c6d) (w 0x2afe061814294df 0x14ea560c1850ab9 0x1dfa29dc1630a92 0x1a1435f4ac392c6)) (q (w 0xa6c53585ee958b 0x2b2628b88c8958f 0x18e2565c2c106c5 0x178a3bac52b0eea) (w 0x18e2566c457046a 0x1a1436d4acf8ae2 0x2b4e301866295a3 0x299a502c3231409))) (q (q (w 0x1d5256ac1af036e 0x2b5e1b18ad195a2 0x2b66301831d0ccd 0x27ea56dc25d1409) (w 0x276427549fb8a06 0x2b7e28c88a695bb 0x18a2564c5191591 0x278c14e4ae18936)) (q (w 0x61453b4ae386be 0x2b96145866694ef 0x2b4a3afca990ebd 0xc5a569c5eb0b5a) (w 0x180c3334ae789ba 0x47c2724ae989da 0x2bb63ab874295d7 0xa6c562cac50e69))))))) (q (q (q (q (q (q (w 0xa4c3144aef8aba 0x2ad2578c6690cc6 0x734579c55d0ce6 0xc1257ac52f030a) (w 0x7342ca4af784ba 0x2bee3c1873e95f3 0x2a2257ec5191031 0x2a2614b89f7058a)) (q (w 0x165a57fc497090d 0x1b241834b018a5e 0x19a2581c681063a 0x1a241814b058b5a) (w 0x85454c873e960f 0x146443c473f8b2e 0x2c2608e831a9533 0x108c04485151395))) (q (q (w 0x61414d49cb9562 0x2c3628a887c9617 0x23ba587c117022a 0x14544784b118a2a) (w 0x2c5624f86689627 0x2c5e1bc837b09d5 0x2a1a58cc51911a1 0x2aac16082c50a32)) (q (w 0x1c0e3bd8702950f 0x1dd622b85710ee9 0x2362378c77b0de1 0x22c5264b1b8c0a) (w 0x57c53c4b1d8112 0x199a58fc31b14f3 0x16bc32e4b21867a 0x2d408d89c49647)))) (q (q (q (w 0xaba592c4e309ce 0xb144504b2784a6 0x17442e681a49653 0x22401781429657) (w 0x11f421b84ba965b 0x3944ec80150286 0x146444a889107e6 0x274c408888f0a2a)) (q (w 0x22542708142965f 0x2cb2599c51d1663 0x224428a889509c2 0xbc01984bb1666) (w 0x2cbe4e98b2f0056 0x228435a89eb1265 0x54c0e684c10426 0x139c08e810b10e6))) (q (q (w 0x11644938515112a 0x265c44e8397082a 0x223c21e85c9087e 0xac597817b1132) (w 0x65c41e819b1136 0xcc25c84bb0926 0x2242499c02f13a6 0x24ce49989eb8a32)) (q (w 0x1782599c47b09d5 0x1ddc3994b358b5e 0x50c51184ea8e67 0x204444784cb13b2) (w 0x39428c8933165e 0x25bc0d0477793a6 0x25be28a88949267 0xcbc3f447778eee))))) (q (q (q (q (w 0xbc01984ba9447 0x2cde24c8396965f 0x145444a8b2f15b9 0x2b764e98811111e) (w 0x2ce601580330879 0x14bc361878b0be1 0x224510478b8542 0x1d7c2f84a219122)) (q (w 0x14bc0e682130ebf 0x226c44e8459124e 0x17342e489d7072e 0xbc59c89970ba2) (w 0x117c0bd8899111e 0x97428c84731122 0x11ec44f877710b2 0x274c56e8515112a))) (q (q (w 0x2cae4088b2a95bb 0x2b74439811d1659 0x146428a88951122 0x1ddc28c88911656) (w 0x181432188a08eef 0x10d44f54add8c06 0x139259dc7771657 0x37425d4b3d881e)) (q (w 0x274c28a889508fa 0x50a59dc0151676 0x204459d4b3f822e 0x271c44a4b3b911e) (w 0x2cec4e3c5150a32 0x14545984b3b8eee 0x2cbc017802b0eee 0x177a3bbc9d31676)))) (q (q (q (w 0x2cc610985590b16 0x224a59dc4bb13a5 0x48c28d80b50976 0x138459d4b41912a) (w 0x2cae595805b1682 0x25ba59dc3b10975 0x4744b74b418216 0x2cae0a18b411656)) (q (w 0xe5c5a0c49909c9 0x12ec25b83c91687 0x2d1e49b8212968b 0x10e45954b49853e) (w 0x225423e8a209657 0x5b417c4b4b8a2a 0x27ae59589ea969b 0x181431b8a810bdd))) (q (q (w 0x2cae0e688729503 0x299c22c80f302a5 0x139c59283970216 0x2244510843d132e) (w 0x12e428c847308fa 0x226444789d30976 0x1562079c9eb0eee 0x25ba3bbcacf12c2)) (q (w 0x12541cb40f381e6 0x223c20a84bb132e 0x12ea079c0f31132 0x2244079843d1696) (w 0x3ce4e9851913d6 0x190c325828f0c55 0x84c2a9859292c3 0x1d3c35687430bbe)))))) (q (q (q (q (q (w 0x1b3434586810d0a 0x16bc18386c70d92 0x93a340c1cd065e 0x13aa127c25102da) (w 0xec44ec81431696 0x22544f5888f1022 0x3cc28c88910a2a 0x38c59240f393a6)) (q (w 0x2b7453788a084a3 0x54c28588a312c2 0x10541cb83cf08b6 0x12bc24a843d087e) (w 0x39442c88990966 0x227c06a87c9010a 0x944276811b1666 0x20444478a71138e))) (q (q (w 0x13ac07985191122 0x223c53889c70236 0xc6a079c0f31022 0x14bc44e425184a6) (w 0x223c53846c79136 0x2b4c2c847439022 0x271e30186429023 0x2cc24f5c56f0c95)) (q (w 0x1a143a786af0e6a 0x1af435f868b0d06 0xb142b8829f0d72 0x3cc4b74683830a) (w 0x191c0de858481e7 0x1cbc2ad46858c86 0x8d4341468b8bc6 0x3ce07989d28d73)))) (q (q (q (w 0x197235ecaed0b29 0x7342d7821513a2 0x1ad64f686b48e5f 0xad239ac1b10341) (w 0x1f0400a496f9266 0x29ec37147c18f9a 0x14e2371c3830002 0x29f24e8c5cf0b96)) (q (w 0x15624e9c25504b6 0x27b62b881851496 0x292e32f82930c59 0x25820b3c1670029) (w 0xad2537c6430a9e 0x9bc18d4a7184de 0x2b4e19c831694f7 0x198a56ec2b510c1))) (q (q (w 0x1a0c47a4b258936 0x211c3e988ef11e2 0x6145a382a09663 0x2d2e0c287d6968f) (w 0x2d3e32f829306ad 0x234a29cc5490a71 0x14644214b518a32 0xee61e483b896a7)) (q (w 0x198a50dca1b0a49 0x1c943ac4b558bea 0x141c1f584e68eb3 0x2d6624f85f896af) (w 0x190a5adc47709ca 0x191a5aec581097e 0xd8a5afc643037a 0x21524f1c29d13c6))))) (q (q (q (q (w 0x107404c4b618cce 0x2cf42754b63882a 0x2d961378600967b 0x14925b3c60512d1) (w 0x1c4c3c64b6992ba 0x13cc5b5c66f09a6 0x16c1fd4b6d8a2a 0xd7a5b7c4e509c6)) (q (w 0x17d43144b71866a 0x47418a4b738516 0x165c18085f096eb 0x13ac2d4831a8603) (w 0x16bc2c845a9823a 0x12a44fe852896ef 0x11a423086e293fb 0xa2c149831288c3))) (q (q (w 0x15c44a7863888d3 0x253e1d784ba8dc7 0x2de626a89bd0a49 0x17ea391c7590e45) (w 0x114c2ee475984de 0x28dc2144b7b8ae6 0x1a1c3864b7d8a52 0xc7418b4687853a)) (q (w 0x1c244a6852496ff 0x25360f18a7a8e13 0x2da25c0c4490a51 0x1e343374b8389da) (w 0x1e045c2c7830f1b 0x19bc3c9870c970f 0x1e0c38e85248f27 0x2da23c0c6570f02)))) (q (q (q (w 0xd1c3f1478389fe 0x2e2627984f510aa 0x2da25b0c4f316c2 0x13b45b04b8b89e6) (w 0x1bae375838296c3 0x19ba5c6c0850285 0x2e3e3ab87918f22 0x263a386c7250e19)) (q (w 0x1a243ca4b9183c6 0x19725c9c66f0612 0x2e5619783051586 0x2016402884113b1) (w 0x1b0a4ecc93d16e1 0xa743ca86c38dc2 0xc425b4b978cde 0xeec25a4b99896a))) (q (q (w 0x11242934b9b9732 0xcc01882b2973b 0x2e8622485e0973f 0x6825d1c1470fc5) (w 0x2e9615682af005e 0x28525d3c4570a4d 0x26ac32e4ba98892 0x1d5c39085289357)) (q (w 0x210a3aac5dd0eaa 0x1e2433747578b92 0x2eae2b885568f13 0x2eb638f89e9094d) (w 0xc52364cb850d91 0xb6c1594b858526 0x14542798a14975f 0x2ece2768a149763)))))))) (q (q (q (q (q (q (q (w 0x2e2a5dac6190cc5 0x6cc2c24b8b8a2a 0xe0a5dcc64b176f 0xa2c31646e98dd2) (w 0x191a5ddc5f90c02 0x1c9438b4bbd8986 0x1c9624c84e28e2f 0x1bf25dfc12109d5)) (q (w 0x25c442646fd971e 0x1b263648304971f 0x50a5e0c39f0851 0xafc1b14bc3811a) (w 0xabc01782ac978b 0x14ee1be853a978f 0x9e229cc1630a71 0x5740ce427982c2))) (q (q (w 0x6960ae81a4833b 0x18a2242c37b0909 0x153c31546298a9e 0x14f60b1853c8c57) (w 0x9da1dbc377076d 0xdec244427782c2 0x7960af81e48913 0x7aa0f3c15f03cd)) (q (w 0x57c0f441eb82be 0xfe61bc83f883d3 0x121a241c37b0905 0xdec245448786f6) (w 0x68e0ae81a28917 0xeea13dc16104f5 0x153c31343bb86ee 0x9d60b082748c4f)))) (q (q (q (w 0x18b24c9c54f1325 0x57c0f6462d8a9e 0xff61bc83fc83db 0xfea2e1c54d0b85) (w 0x152c2c143fb86f2 0x16162a585848b07 0x17122c3c54b0b0d 0x5844cc45c58a9a)) (q (w 0x2f261ac89269333 0x299258ec0851639 0xdec57f4a6582ba 0x2b862a78ae095ff) (w 0xee24e8c16313a1 0x153c5b943b986ee 0x292e24f8a4a96e7 0x18520e9c15703a5))) (q (q (w 0xdc41f246158a8e 0xf8e1b883e287cb 0x15e20eac15703a9 0x151c30b45798a86) (w 0x184e2a386128c2f 0x11ba238c37308e1 0x5540c6446f86e6 0x62e0aa818a831b)) (q (w 0xe8a1d2c36f0749 0x56c29943a386de 0x14c60ad85308a67 0xb8a29ac15b0a69) (w 0x2a2447342e39412 0x98e0ac82629413 0x27f20e3c157038d 0x14645be49fd8a2e))))) (q (q (q (q (w 0x11861b984609513 0x2de24ffc51713fd 0x19ec0004b798a2a 0x19f633e80008cf7) (w 0x233ac6750001 0x19e400046778cee 0x19e634c81648003 0x59234cc69b02c9)) (q (w 0x1a7c0b2469b8d3a 0x1a76372838282cb 0x19ba1c1c6e70705 0x1b84349466f8f2a) (w 0x1a5e37086968d27 0x1bb234fc77b0e51 0x1dec35146e18ef6 0x1a963bd86a48d47))) (q (q (w 0x1a7233ac77d0ce9 0x1dbc33b469d8efa 0x1a663b786988cef 0x1a6a000c74d0001) (w 0x1d341c1469b8e9a 0x1b9638c86f48707 0x1ba233dc7190cf5 0x1b4c33e46e78e32)) (q (w 0x5760ae80148cfb 0x520b5c16b0029 0x57c00a416382c6 0x5860b0801482bf) (w 0x520b4c1690029 0x209c00a46d39026 0x1bb641780148dd3 0x5237ac7e10029)))) (q (q (q (w 0x20ac00a47199066 0x563ce80148e53 0x5e2003c00702f1 0x440bc400d801a) (w 0x5e640a81788023 0x14c2299c3750a65 0xdd429a453186ea 0x14ce2a085328a6b)) (q (w 0x14d2298c5410a61 0x22cc41145358a82 0x1dbe1be85388e9b 0x274229ec5490a79) (w 0x125c5b9477b8a92 0x1e562a78a4a8efb 0x1b4a0b1c37d02c5 0x22cc0bc436d86da))) (q (q (w 0x1b4e45b86e882f3 0x1bd2374c8bf0dd9 0x230c38c46ed8fda 0x1c6645d87288deb) (w 0x257a00ac7a90029 0xf7c5e04729943e 0x1f8615289988f3b 0x5823f6c02b0569)) (q (w 0xd7a409c00d000e 0xf7c5b548158646 0x121405b85fa9047 0x20ae02c81e8904f) (w 0x20be00280b112dd 0x2c7a419c1fd03d1 0xd82459c00b016a 0x1e242f048bb927a)))))) (q (q (q (q (q (w 0x274656885e08f13 0x292e08e83ed09cd 0x2d625b5c6c30539 0x125c3004b59892a) (w 0x17344214b738bf6 0x199c10485c296fb 0x2f2e08483149783 0x58a5e6c33305d1)) (q (w 0xd8a5e7c0e101b6 0x2c42424bd193de 0x1bf637e842a97a7 0xd825eac05503d1) (w 0x2a3c32c49d193a2 0xd8c4a0863897af 0x2f6622f85fc9283 0x259a5edc0050245))) (q (q (w 0x2b0c1834bdd8392 0x36c1574bdf8cba 0x94c4b94be184e2 0x2f8e19e866892e7) (w 0x19a23c4c5af0f11 0x29e453d4be58822 0xed425d4a7984de 0x2fa638b873697cf)) (q (w 0x10ba5f5c9ef06bd 0x125c3334bed936a 0x2fc618e89f097df 0x139a5f9c0c9094d) (w 0x7453e4bf5823a 0x16e42db896697ef 0x2fee2d785dc97f3 0x188c5e0cbc10cc5)))) (q (q (q (w 0x2ffe311866297fb 0x27c2600c6030c8d 0x1b7c1b14c03864a 0x301605b882e8dbf) (w 0x28ca603c2930c51 0xb425d4a3381f2 0x198c60386689813 0x302e4d78528980f)) (q (w 0x2e262768b890cd1 0xe5a606c0d5096d 0x2c92286c50d0a1e 0xc0426c4b258932) (w 0x303e2d786568603 0x1222608c44912bd 0x304e25c84b50162 0x185631c82830c29))) (q (q (w 0x305630f84750bf1 0x12e230ac6150c65 0x18842fd4c1781b2 0x12400c867c9833) (w 0x59260dc42d0852 0x306c3824c1d859a 0x1294254809f08e2 0x11c620883fa813f)) (q (w 0x306e3318497180d 0x17b42f580a508dd 0x10a402483e4983f 0x39c5f34c21885a) (w 0x1034201859097cf 0x1036174873a8807 0x792611c9b10a49 0x18146074c2583fa))))) (q (q (q (q (w 0x30a61fb84e6984f 0x30ae18d834503d1 0x1492616c33d062d 0x13fc2924bad975a) (w 0x30c61da84b8985f 0x30ce18b828904ed 0x9ac2fd4c358636 0x43c18b4c378c42)) (q (w 0x2d42434c3983c6 0x2cc1574c3b89ce 0x30fe1cf84a4987b 0x121c620c0b71165) (w 0xce40ee83169887 0x16de2db85dc988b 0xab2623c3fb09cd 0x2b641af4c4984de))) (q (q (w 0xba43b64ad992d2 0x142428283969897 0x1a6435381d28a0b 0x30843788a0a83a7) (w 0x1bc61d684b88d4f 0x3002610c2db06d5 0xcbc4d54c01856e 0xf6c40849ab89fe)) (q (w 0x204627284e708be 0xad4159828704f1 0x313e070819b189b 0x314625f84bd072d) (w 0x1482629c0e71861 0x130c1cb4c5589f2 0xa2c3224c57898a 0x316e24f896098b3)))) (q (q (q (w 0x24c624c84151261 0xd7a61dcc3b09c5 0xc941b04c5d864a 0x6c4153819c98bf) (w 0xa9e25c856d005e 0x318631282d70c89 0xeac153c2a70c95 0x16fc1a2866898c7)) (q (w 0x18941a0866698cb 0xc5c059827698cf 0x171c29d4c698626 0xe341e7896098d7) (w 0x31be33e86f698db 0x31c63c787610bd5 0x18aa639c26d0569 0x51c3cf4c758526))) (q (q (w 0x15f416f864a98ef 0x16140b7862a98f3 0x744236867c98f7 0x2e24375883b0602) (w 0x20fc42484f109de 0x16442d685971006 0x1e4c2338c3e8603 0x9bc0ee83128f27)) (q (w 0x30fe24086009713 0x199a63ec9fb1769 0x10442714c7f8412 0x141c5da4c818836) (w 0x11ec6408c509907 0x321e20a8396990b 0x2fea644c26f0629 0x9ac2fe4c8b8892))))))) (q (q (q (q (q (q (w 0x32146414c8d8c3a 0x47418b4c8398a2 0x323e198835e990b 0xe042328c6f07c9) (w 0x27c25280490032 0x1be4383892b085a 0x112429089ff0e36 0x19941a38510813f)) (q (w 0x17e21c0c619176a 0xce41b543e5904e 0x148607e8ba288cb 0x30ea413c1b90b09) (w 0x14bc2ab492b87ce 0x188c34249ff8732 0x9fc30b4ba3871a 0x199213fc5eb0be2))) (q (q (w 0x30445be4c3b8b7e 0x127c24b895a96fb 0x2ff65fe839698df 0xe5a495c3911255) (w 0x19225ffc9fb17fe 0x1c8c2f04c91856e 0x141628284e69927 0x129c25280210749)) (q (w 0xe9660887568043 0x1d5e1c683a71825 0x16cc2ef81f10b25 0x156437381a902ca) (w 0x113c30386090c72 0x21245c7857108a6 0x1d3c2978803107e 0x1e3c39989570ee2)))) (q (q (q (w 0x3256426878d15f6 0x144234ec69d0ddd 0x8ec17446ef871a 0xcf41894c97846e) (w 0x98e13e82629933 0x326e373876b0c25 0x184a64ec40f166d 0x186c2fc4c9f9896)) (q (w 0x9cc18d4ca188ea 0x3296373876a9947 0x31da23cc47909c9 0x1c6c27f87e31312) (w 0x31de42a8b6912ae 0x253a653c4930911 0x155a654c0b5015a 0xc042ea85590046))) (q (q (w 0x325413f84cd0b22 0x1c5c426864f0a5e 0x1e3453f8afb12aa 0x1b9c3b5878f0e66) (w 0x13bc41f884908a6 0x213a180cb6909e2 0x1c6c2948301074a 0x21445be8c7712ae)) (q (w 0x14844934301908e 0x1b5438b836109b2 0x148641e895712aa 0x20ea3b5c70d0ec9) (w 0x11ac19e867d03a2 0x8c1b08c1f107a 0x155c2ac831d0c06 0x17642ea86690cc6))))) (q (q (q (q (w 0x1c0c2cb85910b5a 0x138c3758a0b07b6 0x20fc424845f091a 0x100c26584ed1006) (w 0x329413f40238a5e 0x114c01185eb0922 0x1ccc2948403192a 0x1b5438d8afb14fe)) (q (w 0x14bc4ab878d0f1e 0x20fc42485c9109e 0xc0463b864f16d2 0x2df44268c111086) (w 0x2e3c429402390a2 0xc1213fc6030c32 0x1e3429089bf099e 0xd3441d845f04a6))) (q (q (w 0x2d842fc85fb063a 0x31dc01184ed0cce 0x14e45b484f50fc6 0x9fc63b43019082) (w 0xe442e1434d8046 0x17341a6830088d7 0x211c60888430b92 0x18e42ed83628603)) (q (w 0x26bc49f86d50a52 0xd364aa878f12ae 0x2624246c7230bc5 0x1b2441d44cf88ae) (w 0x170c4e480f9061a 0x17ec18e820904a6 0x304442186630cce 0x2df41d2853904fe)))) (q (q (q (w 0x210463b80230602 0x129a011cb6909da 0x119c252427f88ce 0xe964ac86388603) (w 0x199a290c49b0c89 0x18ec33145578c42 0x1c0e175864a8bab 0x20ec3b3825d16d5)) (q (w 0x117c13b83150bd6 0x12d406180dd0276 0x20e442883c7132e 0x21061038664878f) (w 0x2622421c49b0c55 0x9324acc4571926 0xa4c3224b61829e 0x5bc0b98b6096d7))) (q (q (w 0x2df607e84d496c3 0x2e3e01780b102b9 0x75260fc3b10971 0x180263bc6790d4a) (w 0x51c3d045a98b52 0x32560ef83169927 0x27c2655c1c30429 0x1c6c4c44cad8646)) (q (w 0x10dc2754caf92ae 0x21ba658c47d0976 0xa040b24cb3859e 0x317a65ac1f9059a) (w 0x19724d9c4f31366 0x78c18d4cb7865e 0x32ee5688b349973 0x317a647c2c9191d)))))) (q (q (q (q (q (w 0xd7a4cec325133a 0x59265ec31f058e 0x13aa114c229045a 0xa2418d422d823a) (w 0xb341744cbf862e 0x330e08983169983 0x331624d84930bf1 0x12124d9c2311365)) (q (w 0xa243334cc78926 0x139c05a84e29993 0x2f4e2498bd29997 0x2022666c26b0625) (w 0x10aa667c119022a 0x329430a4a37946e 0x329613983148c2b 0x250611985711281))) (q (q (w 0x68a668c2070cd1 0x18742fd4cd38366 0x2cc1894cd584d6 0x10cc1ec4cd7862e) (w 0x141c27583fb086e 0x2c8a219c4e513f6 0x10de1978a5b1586 0x2b0e1d8807d0879)) (q (w 0x85a66cc9fb09c9 0x29fc4084cdb82f6 0x26a4591481195f6 0x316c32149a988ae) (w 0x258463d868498b7 0x31ee2d6859292c3 0x26a266ec6030c91 0x9da66fc32f09fe)))) (q (q (q (w 0x1a643794ce18516 0x17ac535829e8de7 0x190c3258603056e 0x12d45c784b894d7) (w 0x2cc5a084b6971f 0x2b142ae4b41815e 0x2c0e5818668958b 0x85a671c9f50429)) (q (w 0x2cf45a146b58d6a 0x12ec25b83c91687 0x2cfe06e8b3e99cb 0xd5a571c2bf15c5) (w 0x33a61018ce78512 0xc6a675c32315c5 0xafc4f14ced8552 0x27964f2836293c7))) (q (q (w 0x582677cca70971 0x12546434cf1815e 0x9d2643c4eb09ce 0x33ce30085f90516) (w 0x29d267ac5b50cb1 0xeea53ac323057e 0x12ec25b8cf78792 0x2bf467dc47d19f3)) (q (w 0x173c0418087027e 0x33f62e88ac91562 0x180267fc47b0c01 0x340623d85f90516) (w 0x189452b8b351559 0x126c2f684c90ec6 0x127405d4d038c06 0x12dc1d68d03052a))))) (q (q (q (q (w 0x340e56480e30976 0x27ea682c1f314f9 0x180c25d8667075a 0x14bc2f885ed08be) (w 0x340413a86009a0f 0x3d42644d0988f6 0x12dc24d863f075a 0x9e423d85f90976)) (q (w 0x342e07182b50566 0x164c68385af1559 0x1b343658aed0ec2 0x7f4297825d156a) (w 0x2c645a881eb154e 0x1dec2e785cb1a12 0xc14b8adf119e 0x47443c80f9000a))) (q (q (w 0x145c46480e30286 0x70c28c8ab1010e 0xc8c1b580f29a1b 0xa6c18282b7063a) (w 0x17c43b386c30d12 0x5ec10e8b2f08be 0x1374582421d84ba 0x115c6818a570bc2)) (q (w 0x341c3d580070ec6 0x53c1b4823f0486 0xcbc07988d9029a 0x2b7c467831d0646) (w 0x1fbc08e8879000a 0x232407181430216 0x146455880870a2e 0x340a683c2270a5e)))) (q (q (q (w 0x90c3d5800708ae 0x53c1b38369047e 0xd8422f80f3029a 0x258c3b086d50be2) (w 0x89c68383050d96 0x14bc12e821d044a 0x2c645a88aa704f6 0x173c2e58d0d1a12)) (q (w 0x42c43c87ef0ef6 0x38c0a180f9023a 0x23244678005010e 0x2b7c55885170a32) (w 0x3144323421d852e 0x2a1c22f8603167a 0xa742f885ed056e 0x2b7c55889b90ec2))) (q (q (w 0x90c312800c84f7 0x2a0c0798a87047e 0x19943f7860319d6 0x164446c85ad0a16) (w 0x13ac27283db16ee 0x9ec3a080d50f9e 0x206408d81430186 0x2ac410e8cfd167e)) (q (w 0x2c642e58b510a5e 0x233c28b88c90b9e 0x115c3d543698a32 0x3cc2b7814f0bc6) (w 0xadc54382bf0c96 0x17c43b386c3053a 0x89c1b4845f095e 0xc140e1831d044a))))))))) (q (q (q (q (q (q (q (q (w 0x1d4c06a87cf0612 0x50c061827b0d96 0x33f459f88190236 0x2d442978ab1043a) (w 0x23242e78b190b96 0x164628c88cf0a2e 0x19ec2f1823902c9 0x1fbc3d580fb08ae)) (q (w 0x3cc2b78149029e 0xaec15f81890c96 0xa8415b8a870586 0x17c43b386c3053a) (w 0x2294466845f095e 0x3543e780c3102e 0x3ee28c85171192 0xda4571836701e5))) (q (q (w 0x1742cb822505fe 0x164407d84eb07b6 0x1d0406a87cf0086 0x50c061827b0ea6) (w 0x33f459f88190236 0x2d442978ab1043a 0x23242e78b190b96 0x3ee28c88cf0a2e)) (q (w 0x3ea11cc1df1869 0x46c11c887904ba 0x232467e8b3f1032 0xa5c55885170a32) (w 0x2c8a07dcaa7043a 0x11f4672427b951e 0x16a41fd42ff81ba 0xda608e8b3d131e)))) (q (q (q (w 0xd9c09b8b4f0bf1 0x89418b877b0406 0x13941b4805703be 0xd9e23d811d1666) (w 0xda6005877b1a11 0xda457e80dd1689 0x11ec14b88cf167a 0x2b7c10e80fb06ce)) (q (w 0x145c28c88c91562 0x46c08b8afc81f7 0x32ec62f43679562 0x337c3f74369847a) (w 0x115c1b480f30292 0xbfc0ae45918a32 0x145c28c88c9119e 0xd9c07d8adf1562))) (q (q (w 0x2a1c52c42ff843a 0x16443d545a99556 0x16465a8851910f2 0x51c4488a750fdd) (w 0x13b43ba4753829e 0x19144088aab150e 0x2a1415086030d76 0x2a9c29781b104ba)) (q (w 0x342458c8cd30346 0x164446c877b0b9e 0xa5c56f8ab116a2 0x21e43a987ab0016) (w 0x145c46480d50f9e 0xbfc04181430186 0x8741b380fb02f6 0x2d6a07dc5cb0a32))))) (q (q (q (q (w 0x3cc19e85130ef6 0x139459e8ae3026e 0xc5c23d8253063a 0x3ec0ef82390636) (w 0x50c06180d50f9e 0xd9c17f800b0106 0x14644648297043a 0x3ee56f8ab10a2e)) (q (w 0xad415982871a15 0x50c08e8367032e 0x2ac43bd8cfd167e 0x3ec55480e515be) (w 0x174428b85191192 0x87630088f281f7 0xa8217fc2bf13c9 0x207a2c8c52f158a))) (q (q (w 0x12e2408c0e301ba 0x27961d88b3b0926 0xc1c11481cb0cf5 0x95449e868906ba) (w 0x1574577873904b6 0xad45544229830a 0x9da52cc25304ba 0x29d618b831b066e)) (q (w 0xc0a2e2c41b0b89 0x2a3e10a8a839536 0x61455b89370541 0x2a6e22b87ac926f) (w 0x2b163e880dd0f81 0xe641da82291631 0x11ec68484bb0a5a 0x2aa400b8adb154e)))) (q (q (q (w 0x161432242298646 0x2bbe1d5839695b7 0x1c640e6852f15e5 0x17c2579c1850b92) (w 0x1b2c25d876108be 0x14bc5798ab50732 0x173438c86d3039a 0x2894404825d0b92)) (q (w 0x20345128d090dd2 0x46c08b880502c6 0x2e52402c0f9023a 0x9e41574af389fe) (w 0x6840b781b1168b 0x33bc25d4b95989a 0x2e544318af50732 0x17242e688f11622))) (q (q (w 0x21f442380f90bca 0x201450c81190a2a 0x277a65dc0fb0276 0x84c34086ad1606) (w 0x105c22c87af046a 0x11d44988997072e 0x3e425d84b9087a 0x7344ee813b145a)) (q (w 0x1a2a581c0fb108e 0x1ebc2b88457046a 0x3cc30c814f11ea 0x94c19189df0bf6) (w 0x734184830714b6 0x334e07d8515108e 0x1ebc66fc14f01e5 0x84c672c2350466)))))) (q (q (q (q (q (w 0xe6466986cd139a 0x2c440e681851606 0x17242e688f10a72 0x211c09d8a2d01f2) (w 0x1fcc02d80fb0a2a 0x201428a887d020e 0x33ae08c80fb0276 0x295c0a78acd0f5d)) (q (w 0x281436680f319fb 0xacc12982b70612 0x145409d80f9056a 0x334c339855a9a07) (w 0x73407c8d0302f6 0x19ce07d8515108e 0x18642fc84ad0d09 0xe9c339857111ea))) (q (q (w 0x1a044ef89dd0732 0x211c58880f919ca 0x2d521d3c0fb0a2a 0x5ec1cb82b5082e) (w 0x10f45818931132e 0xe9c60a84bb0972 0x2c44672868113be 0x17242e688f10a72)) (q (w 0x32ec4798ceb10c6 0x145442387f310fa 0x41c4ee8a2d01f2 0x201450c811900b6) (w 0x29f21d3c0fb0276 0x23c2339c18702fe 0x2c0e28a8a7d8b92 0x162457a85390439)))) (q (q (q (w 0x145442388631606 0x2c444b784bb0732 0x32a458780b3016a 0x3e407d8805074e) (w 0x14aa10ec13b145a 0x2c8a1d3cb350e46 0x53c07983351376 0x13fc1d384570f5e)) (q (w 0x7344ce48058a2a 0x4240a4887d01e6 0x339407c88050fe6 0x251447a48058a2a) (w 0x1ebc33386030c32 0x51c097813101e6 0x218a097c5150292 0x180c16085fb04de))) (q (q (w 0x130447a89451282 0x1454423808f02a6 0x14424a2c0f301f6 0x267633386650836) (w 0x25024ddc5fb061a 0x52c3e98af5859e 0x211c07989450f5e 0x1de24a2c0fb0a2a)) (q (w 0x15c44a9894519fa 0x26ec301861911ea 0x20144ef812f0246 0x173447885391622) (w 0x3ec24488470b92 0x27940028003145a 0x8741d884b91676 0x221a097c5150276))))) (q (q (q (q (w 0x14e60e6858b0bd6 0x21b41838a630bd5 0x84c0c2855310ae 0xe8c27d869c8ef3) (w 0x6144d7855d0a56 0x21d442b87e70eca 0x1de40e6858b0a72 0xe8e2a189cd12d6)) (q (w 0x162e443852f0bd5 0x1b343b18539060e 0x2b342f085730746 0x61442b43a3846a) (w 0x1a244fa83070426 0x14e40e6858a8a73 0xe8c3ad874f0eba 0x298c2f743a3846a))) (q (q (w 0x221448a825d060a 0x298c182453990d6 0x162e297825d0bd6 0x1de641c88511076) (w 0x1edc3d1858b0f41 0xabc29c87790746 0xa4c301863f04f2 0x19a43318af1063a)) (q (w 0xe5c1ff8459082e 0x10fc2e4842313ce 0x5340a780408747 0x5cc0cf835314ce) (w 0x5b41e843ff82de 0xd441aa814d029e 0x296c3fb435587fe 0xe5c4b188ff1216)))) (q (q (q (w 0x28fc1af84590daa 0x132416d80f302a6 0x28b415782b701ea 0x97448a43ff932e) (w 0xc1c18281cd10d6 0x8cc1b086d512c6 0x13fc21b4539947e 0x1ed43cc87bb086f)) (q (w 0x242c34087f68b17 0x3cc1cb823311fe 0x280a340c14f08b2 0xd841ff86d504a6) (w 0x9e229cca3f0a72 0xffc16d8bb718b2 0x265c0a684c9189a 0x2b54175836a87ff))) (q (q (w 0x13241ff835507a2 0x8d429c80f3029a 0x1a0422e858b0726 0x265c1d185cd0b92) (w 0x11ec26e84e1087a 0x117c097811d0216 0x27941d884b91676 0x28b410e8005002e)) (q (w 0x3ec25180f90276 0xe9c11a87a286ab 0x22141cb84ff08b2 0xd5444087e71116) (w 0x265c1d1843f0b92 0x11ec26e84e1087a 0x117c097811d0216 0x27941d884b91676))))))) (q (q (q (q (q (q (w 0x28b410e8005002e 0x3ec25180f90276 0x26a422c879e86ab 0x213c19784ff072e) (w 0x1f8c42a884b1076 0x128c07d83a306aa 0x5c0028a2d01f2 0x47425c845f13ca)) (q (w 0x172426e847b0216 0x4bc270843d132e 0x4ec10e83b11676 0x21a412e85ee86ab) (w 0x9e436582af0ec2 0x180c149863f060e 0x19a43318af1063a 0x73420b84371226))) (q (q (w 0x220c48687f9072e 0xd5442688fb121e 0x1451680f901f6 0x47422f84b913ca) (w 0x172426e847b0216 0x138421e89970b9a 0x8741d88b3b025e 0x70c128412f8276)) (q (w 0x71a10ec2130542 0x946109821700da 0x15bc3018bd70bbd 0x29f21aac64b0c8e) (w 0x1ebc27f8457074e 0x14540a4814f0fe6 0x3543e982ff01e6 0xe8e28a80c319ca)))) (q (q (q (w 0xe8a1e8c2c50ee9 0x3ec42388f7030a 0xe8e09781430a2a 0x1b041ffc9af0a55) (w 0x61422b829f086f 0x180c55c81d488b3 0x16e433c86450d4a 0x55c03585430ade)) (q (w 0x84c10b8acd0bc2 0x1c744fa8a571402 0x14ac1d387270e42 0x116415b82c30576) (w 0x20ea15dc457030a 0x19740e1832f14ea 0x1d4439e8a010b26 0x14bc59a84598e9e))) (q (q (w 0x2ccc428884f0b5e 0x115c15d8a4d07e6 0xcbc4d442bb8b92 0x139c2578c5a8a73) (w 0x15bc29c883b177e 0x214429784590bba 0x213c1f985af1666 0xaec11a884b149a)) (q (w 0x3ec09281530b92 0x38c06a80dd0186 0x178215dc457011e 0x19ec52b81650b72) (w 0x97c0c481810db6 0xbfc4a3885104ae 0x249459989e3057e 0x52402183f301e6))))) (q (q (q (q (w 0x20fc3f18803149a 0xe9c3fd44599092 0xbfc07981490b92 0xaec22c8185046a) (w 0x37406180fb08ae 0x29d43d142bb81c6 0x2fda22cc1c3039a 0x8ac117827d04be)) (q (w 0x864150829f0aba 0x1ab435d87310426 0x14bc22c859315f6 0x1ed459985af0f6e) (w 0x542e4804307e6 0x53c3d387b10f36 0x8cc17f427d830a 0x61413e80f308b3))) (q (q (w 0xc6c0f1884e8a73 0x1b5c41d8a011646 0x21445b8825304ba 0x291c59982bf15c6) (w 0x51c1f980f30fc6 0x14e43cf8a4d029e 0x37406180fb0576 0x16b42d542bb81c6)) (q (w 0x2c8c32e81c30fb2 0x1b5c4a58a010426 0x162e11983610daa 0xc540e18253168d) (w 0xc7419287c7062e 0x162e0c282330b16 0x1f62340c56f0ab1 0x172422b8235074e)))) (q (q (q (w 0x14ec2c580f304fa 0x2b143e183f31666 0x154425180fb0576 0x38c06a80dd0186) (w 0x14e411a82fe84fb 0x5240798a4d030a 0x139c1f987c10dda 0x3ec13e84ed09fe)) (q (w 0x35406e80c30d6e 0xe8c097814301c6 0x11cc536843c84fb 0x52415dc4eb0966) (w 0x614273845901e6 0x21543ef83a787e6 0x37406180fb1386 0x4bc0a180e301aa))) (q (q (w 0xe9c42945398746 0x30c07d86f50fba 0x50c07180d501ba 0x14e413e83a3025e) (w 0xaee15d84e6874f 0x1f0438c86b90029 0xaec1f883f3149a 0x30c07d8149029e)) (q (w 0x50c07180d501ba 0x1a961d383a3025e 0x162a35cc9411499 0x2b3a2c5c18508b2) (w 0x21444278c270ee6 0x2ccc27384ed0b16 0x17243b786b907e6 0xe9c35280f31542)))))) (q (q (q (q (q (w 0x38c1d1853904fa 0x50c06180dd01aa 0x9f62a8812f01f6 0x25821d1c2cf1285) (w 0x12cc239843d18da 0xe8c43784eb095e 0x2ccc43385510466 0x21c428a886307e6)) (q (w 0x3cc0a482ba8747 0x17241f9886b0746 0x35407188090f8a 0x20e428a886301ba) (w 0x4bc35b827d01f6 0x1d9213ec12f0286 0x190c30185eb07fe 0x14aa1d1c4ed10da))) (q (q (w 0x21bc2b883a7891a 0x116c3d082350746 0x14bc21e843f079e 0x27ec22f84af0966) (w 0x139c275886d09da 0x17241f9886b1666 0x50c06e80e31012 0x219c41c851510c6)) (q (w 0x4bc35b80fb10ba 0x29d455243a384fa 0x284c444448d8386 0x12345a3825304ba) (w 0x1dda246c6831236 0x1edc2b882c50a5e 0x61424682350f72 0x14e62978a6a891b)))) (q (q (q (w 0x1edc0e682351691 0x9dc18a8539110e 0x192c312865f056e 0x12360c2848d0c86) (w 0x97429cca7f0bdd 0xc5414f88850d76 0x189432f82b704ee 0x245c321864b0c06)) (q (w 0x12343da891507a2 0x3cc0a7845d079e 0x61427680fb08b2 0x1f7411a89ec891b) (w 0xf3c22d8a6b0f2e 0x1f643ed89fb0a5e 0x27240c2848d0faa 0xadc1e3448d887e))) (q (q (w 0x192c30186250cbe 0x1e7c1e888530c86 0x27ec29783cf08b6 0x212c3e18851109e) (w 0x37406180fb091a 0x10f42e484ed01aa 0x13ac22f84af0966 0x1adc1f98b3309ce)) (q (w 0x3c1d1827d025e 0x14546728b30878f 0xf462c4855101f6 0x12362578ba30911) (w 0x95c12f89f504a1 0x157454285750e72 0x1a141cc86030d16 0x6142a88757096a))))) (q (q (q (q (w 0xd2c0f342518a5e 0x1064334805f067a 0xfa421e8931082e 0x162e00784b118a2) (w 0x1544479848d04a1 0x94645688eb0186 0xe2c1b285110ccd 0x52430c86850c8e)) (q (w 0x942246c9dd1746 0x9464ee80dd0a2a 0x942345c9f50425 0x94613e83a308ae) (w 0x942352c5150f5d 0x16241e8858b091a 0x3542a8812f01f6 0x1a9411a827d13ba))) (q (q (w 0x61422c80f3029e 0x2c0c1e383a30186 0x14543e94251878e 0xf4628a884684fb) (w 0x3ec1e3827d04a2 0x7345a3425181aa 0x8d438c86e904ba 0x542e48d09101a)) (q (w 0x57c678814f0636 0x61422c8b1701e6 0x29340b18a190f82 0x37406a80e304a2) (w 0x4bc35b80fb0186 0x97414d42518746 0x4bc128814284fb 0xe8e2e688fa84a3)))) (q (q (q (w 0xf1e12e84370539 0xadc162864b1221 0xf1e1e3890e886f 0x3cc18a825313c5) (w 0x1992246c149026e 0xc542e182770516 0x54c53a833d03b6 0xf1c441848d0576)) (q (w 0x116c3d98235086e 0x10fc20a8c87079e 0x13ac25784b3087a 0x2ccc27384ed0b92) (w 0x21a442687d707e6 0x38c2e686d3116e 0x50c59f80c301aa 0xe8c09786b701f6))) (q (q (w 0x8cc5e2412f84a2 0x4bc2e68b108577 0x1454431412f84a2 0xf1e07d83d084a3) (w 0x23ca1e8c6ab0425 0x146446744378a2a 0xf4c1e584b88b17 0x1f3c0a287ee8d57)) (q (w 0x8cc15d83610646 0x1cc60df80408d73 0x61401a83b51631 0x3ec0978b5302f6) (w 0x1c962d187248ecb 0x1dbc07982db0992 0x342c50283ad01ea 0xadc25d84b717ce)))))))) (q (q (q (q (q (q (q (w 0xacc23d826704a6 0x2aaa3bbcc4d056a 0xb4c16b80f31282 0x1de615b80fb16a6) (w 0x2aaa3cdc0fb0ba5 0x3cc49f82db159e 0xadc1838aa30d96 0x9e455682af065e)) (q (w 0x16740fe81730cd2 0x2f7a3cfc0fb03ca 0x33223d3c4ff065e 0x31443bc82af0efa) (w 0x1de62df85bd000e 0x16ac2d687a711b2 0x2c640c9858b0f3e 0x1e6c56f8033171e))) (q (q (w 0x66c597847b0a76 0x2ac428c88790eee 0x162c56f87788f3f 0x19dc34680608ef3) (w 0x14ac205809b08ae 0x26bc0958129060a 0x1e1c3c286970d12 0x2ab427f832f0cba)) (q (w 0x72c2d585ad0ef2 0x1e6c3cf81c3038a 0x229400b80fb16a6 0x2e3c58c8193102e) (w 0x11ec29d8adf0066 0x21e43bb819b165e 0x138426e8ab10a32 0xd9c07c8777165e)))) (q (q (q (w 0x1fbc08e88790236 0x2ac40a1810b0a32 0x24e45674061825e 0x2a5204dcaab150e) (w 0x2ad43d586cd046a 0x70c0f281fb16c6 0x32041f585ab09c6 0x14ec12e809b18a2)) (q (w 0x2d4c56f8ab1154e 0x2c6443c858b01f6 0x2ed446c4129825e 0x16b427684ff1556) (w 0x115c2f0852b13da 0x3cc0a787ab046a 0x24f44d7874f0d72 0x157439c8737126a))) (q (q (w 0x1d940948d090a5a 0xed40138b190f36 0x2d4c25d84b70732 0x2aa43f7811b01f6) (w 0x474085806110f2 0x50c07c83671562 0x16aa094c12f0a32 0x19140f2862b0b7a)) (q (w 0x67c5db816f02da 0x2ab2095c53b14ca 0x67e2d685bd15e6 0x5b421080970081) (w 0x67c2d581e503fe 0x130425f812b006a 0x2b7c07d84ad18a2 0x1374270811b0b16))))) (q (q (q (q (w 0x1e6c553825d08e6 0x1fbc1b380611552 0x47428c88790216 0x11ec29d814301f2) (w 0x25e0978ab10252 0x67c3348c250b55 0x12e41d6839712c2 0x13742c58adf012e)) (q (w 0x14ec553825d08e6 0x1fbc1b3879b08f6 0x4a427080f90216 0x146443c80611552) (w 0x2ac40a1811d0236 0x61404d80fb025e 0x97407d8b530aa2 0x21e4094847b154e))) (q (q (w 0x2ac40a1811d0a32 0x25e09780611552 0x4ae0e685c716a1 0xa6c35f89cd0426) (w 0x1eac1ea82350eca 0x3cc0a6814f0992 0x3ec5a98a870452 0x1fbc40b88a5119a)) (q (w 0x97423980f90216 0x21e4094847b154e 0x2aa4558811d0a32 0x25c58c8c3100c2) (w 0x67e097814306ce 0x2d440e68a971569 0x53c3d585c7046a 0x8a20e2c0fb16a6)))) (q (q (q (w 0x3ec5a98ab1057e 0x1cc42b642299552 0x171c0bd87650a7a 0x8a4079814f038a) (w 0x67c26084bf0f9e 0x25c58c83b51862 0x2aa4094847b154e 0x205c43c87ef00c2)) (q (w 0x42c28c88cd114a 0x50c07c8367023a 0x2cfc0978adf1562 0x18da030c12f1562) (w 0xa7412985fd0c06 0x2aa40618aab150e 0x25e030812f01ca 0x127c2fe89990c91))) (q (q (w 0x24842b083ab072e 0x1b0c49f809718a2 0x1dbc2cb87470e82 0x162c56f8d090a5a) (w 0xf6c59e84e501ca 0x3ec5a981cd05f6 0x4ec27583f716a2 0x18406e80e315fa)) (q (w 0x1f3a04bc12f1562 0xadc32341298a32 0x2bb42d78594833f 0x127c0cf829d0d7e) (w 0xeac66c8397155a 0x73409d80c31562 0x2a9c12e80fb16a6 0x12d403080e51552)))))) (q (q (q (q (q (w 0x4bc56f858b18a2 0x2c640c28590833f 0x314425a8399033e 0x162c07d8b5315be) (w 0x2aa4553825d0186 0x67e097806101ca 0x16a430186651559 0xc0c2d6831d0c6e)) (q (w 0x2bb44df87710b2a 0xa7435f86bb13c2 0x9740cf8aab150e 0x2d4c0e68097154e) (w 0x39455480c301f6 0x2d441ed8b3d09ca 0x2bf409d84eb07ee 0x2ac403080dd01c6))) (q (q (w 0x159c3b74097825e 0x144c24c8b591242 0x9dc57180f3067a 0x94c144831d026e) (w 0x25c54c831b062e 0x139459e83f700ba 0x4ec0618ab109d6 0x38c57e80e51552)) (q (w 0x18406a812901ba 0x181429c4097825e 0x199414e8aad0d76 0x15ec2e18aab150e) (w 0x39455480c30ada 0x2a9c03084b308be 0x162c1cb847b0a7a 0x2b7c558809708e6)))) (q (q (q (w 0x6143c5419f825e 0xe2c3238586838b 0x71458c856d033e 0xc5c0f18b510a7a) (w 0xa24143828b033a 0x94c13b816f02e6 0x30c07d8b5315be 0x2bf40728aa90276)) (q (w 0x12bc22f80dd01c6 0x11ec55380610966 0x67e0978ab1012e 0x3cc19e86d11559) (w 0x278450086d506be 0x32114c31d0d76 0xd9e4fd83410afe 0x181436887730c69))) (q (q (w 0x15b42b78367155a 0x2a1c114829f02f6 0x162c56f8ab11556 0xbc21b3c4ed063a) (w 0x191c5af828d06ca 0x102e32f8c7487ab 0xd9c1148ab31631 0x3ec5a98aab150e)) (q (w 0x139c20583d509da 0x78c02e81db0a7a 0x2b7c0cf831b062a 0x2aa409d80d50186) (w 0x3740718afd01ca 0x11cc03084b3095e 0x2ac404b847b154e 0xd2c033419f825e))))) (q (q (q (q (w 0x70c556805f0a0e 0x26fc50083030da2 0x2aac543829d0d76 0x13b426d840b07aa) (w 0x3cc0a781491562 0x2a9c12e831d15c6 0xf52114c1291552 0xa742f78a870c06)) (q (w 0xc0c36589b90ec2 0x139c1fb8b51039a 0x2d4c558831d0452 0x2a9c12e845f01f6) (w 0x15ec15342299552 0x194c6038aac854f 0x165418185ef0b5a 0x1aec57689bf14fe))) (q (q (w 0xa9c543829d0d7e 0x14f40e681c51632 0xfb41fb839716a2 0x2d4c56f84e707b6) (w 0x4ec061858b01f6 0x117c06e80e315fa 0x97423984b3095e 0x11ec553819f1532)) (q (w 0x3945548ab1012e 0x17a0e2c12f00c2 0x170a153c2010416 0x17bc3028aad0a0e) (w 0x2a1c14e86bb14fe 0x2a6412e845f0186 0x2aac0728aa9033e 0x136c153847b154e)))) (q (q (q (w 0x2bf45588097038a 0x4ec06e812f01c6 0x14643a9436780c2 0x2c6402f818500ce) (w 0xa9c1b385c70b3a 0x4a407d8b530cca 0x2bf425784730452 0x35409d80dd01c6)) (q (w 0x142c283860309b6 0x29fc2f78605155a 0x30c543829d0d76 0x67c54c825d08be) (w 0x2aac03080e51552 0x2ac404b847b154e 0x2b8a1b3c1c5025e 0x30042f743d5864a))) (q (q (w 0x10864dc8761053a 0xcbc2bfc5190fdd 0x107402f81c30606 0xf5407981490a26) (w 0x15ec58c43d5955a 0xa8415b81850c96 0x164607d8b53053a 0x3417282bb01e5)) (q (w 0x191c5af8665054e 0x1aec53f85ef0c06 0x1b2c1ea89fb0b22 0x136c1b384210db2) (w 0x2a6412e8229038a 0x11ec2398aa7033e 0x2ac404b845f095e 0x162c07d8b5315be))))))) (q (q (q (q (q (w 0x394554813b0186 0x4a406e80e315fa 0x186097806101aa 0xcbc07981490afd) (w 0x16bc2c94097864a 0xc0c3668aed025f 0x25c07d8b53039a 0x2964015896e833f)) (q (w 0x4fc07d819f04a6 0x67e58c852f00c2 0x2aa455b825d1505 0x1a40e68097033e) (w 0x2c6407d8b5300c2 0x165c53085f0833f 0x2adc3568afb14fe 0x2cf454e41c58a5e))) (q (q (w 0x9dc23e8aeb1682 0x70c18d83170512 0x4f40348aa9038a 0x2a9c07d8b5300c2) (w 0xb467b42299562 0x2c8a1b3c4bb096e 0x2bf402b84e709da 0x2ac45568061027a)) (q (w 0xd7c07943d5863a 0xac15982b706ca 0xc5c136831d07aa 0x2a64114813d0636) (w 0x1d9c49e8aad033e 0x117c2f8875d0efe 0x14bc030813f06ce 0x2aaa114caa71632)))) (q (q (q (w 0x4ba1eac0f305b6 0x1d8c57682290386 0x4fc1b3845f0be2 0x2a9c58c852f00c2) (w 0x154419412f955a 0x4bc129831b062a 0x3ec553819f1532 0x16245568061027a)) (q (w 0x179c3408644825f 0x13b4079865b06ca 0xfac09484e70576 0x1b542d48c510982) (w 0x252c500893f0e66 0x61455b86ad0d5e 0xb415a84b91552 0xc7463a8afd0056))) (q (q (w 0xc6c18a81c300aa 0x28b409e806904a6 0x2c642c580fb16a6 0x2ab4553847d08e6) (w 0xd9c23d812f16a2 0x67e5588061027e 0x15cc2ad83c10a55 0xb0c276865d17f2)) (q (w 0x13041f5812909ce 0x1504305860d18a2 0x16a414d815b06ea 0x1ccc4d785f10bde) (w 0x29fc500893f1372 0x2adc35686af0d66 0xad418e8aa9030a 0x28b409e8069062a))))) (q (q (q (w 0x2c642c580fb16a6 0x2d445568aa708be 0x70c0cf847b025e 0x2bf401684b90056) (w 0x2ac41b3847d00aa 0x2b6a094c061027e 0x1abc49f85a9097e 0x2adc0b782870516)) (q (w 0x2d4c0348aa904ee 0x2a9c23e8b1901f6 0x4fc1b3847b155a 0x2aaa114cab100c2) (w 0xadc00382df1502 0x4a411482b304ca 0x2bf4015802d0972 0x162c0e1805503ba))) (q (q (w 0x2ab4553847d08be 0xd9c23d812f16a2 0x67c5588061027e 0x1d743b889528253) (w 0x117c58c86050bde 0x11ec0cf8aad154e 0x184558813f06ce 0x139c20d85aa833f)) (q (w 0x1aac537422987d6 0xfae114839718a2 0x4f4094819f1556 0x14ec239858b145a) (w 0xd9c23d812f16a2 0x4a65588061027e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(16,846849518089057877544720253000),(17,11677712430),(48,14429569119),(75,927810249090900027),(77,74961001338588369279926310),(79,18943649108113574266252607040392806434),(121,12885680192),(125,1433695),(148,9298194959275235172447),(149,8523323555807813296171),(151,76171255895799439049973855),(174,873790146729820294),(175,873792345753075846),(176,873796743799586950),(177,124804368777350),(178,14905419600110310195234),(179,873791246241448070),(180,873793445264703622),(181,873797843311214726),(188,107214464712872),(197,10847144907794660253702),(198,10847144912192706764806),(206,819750800968704134),(208,1035923583082487942),(209,1035927981128999046),(210,1035927981531652230),(226,36390740160449585979576165363712606222),(227,2170465435547780508135207559380998),(233,2150183021712667094620374800023562),(234,10994736881380184383498),(242,837765199746654346),(243,1053944579064430763),(244,1053937981860438154),(245,1053944578930204810),(246,1053944579064422538),(270,6288294749438710112992674367979542),(276,8670987648569556943002),(278,120410617757883),(284,73146911988719982226849931),(295,105564995960976),(296,119858982019126),(305,282280554205729115229634494482),(314,837769598330101906),(315,1089971177462849682),(316,1089973376486105234),(317,1661896989157851196),(318,11437499272096421175334),(319,12618090912057635037206),(339,8744666513181148037259),(349,1441187618577834009),(369,7121285487298574753916),(372,15089887040847405711394),(377,1116998273120780440),(379,1116994424628682904),(383,2398324453952576495638),(384,12618090912057635037254),(422,66526762246200),(426,75263602093181566812913712),(435,8486470663288824971407),(436,4612167947572344217617),(438,80273610948675),(448,626472924476854018960980017339),(449,14794739153262386675778),(465,15369625702),(466,66527433572408),(467,57180779315248),(475,1035945575865450695),(476,977398780709625990),(477,1035941177416278150),(478,1035945575462789254),(483,14630510638),(488,1445681871819456550),(490,7600891824912766591040),(497,12175256455500821782538),(498,9003105606939157643476),(501,23021427560171319901082776575479098873590955851926),(508,981897982156300426),(509,1053955576194228362),(510,1053962173263995018),(511,28790456400),(513,1630361895557636173),(517,1103514964445528253),(518,13318999609771288756258),(537,2821362810461798635241289924951682925940785288),(539,133055537627231),(556,2398324453402820681750),(560,2028466291749516060052333485178886),(562,869297544769175725),(564,134702725243050),(565,130307833110700),(567,12470404365078758055954),(568,1067481768373346442),(572,990912328840200339),(577,1089990970954121427),(578,981902380739747986),(579,1089988771796639890),(580,1089990970819895442),(581,1089990970954113170),(582,4482875559437732340836256847175702),(615,57180913270801),(642,68916852301775236653883546),(646,9335079443521531822237),(656,1121523865128444088),(664,194620672491619),(665,194621209362531),(666,194621209395299),(668,1878064824006098994),(669,16242229475),(670,133056612294850),(683,1139544311153000629),(699,1657391190573965353),(700,13282196222757367775272),(705,136355080093896),(706,128108541313192),(707,136355079848104),(709,15369617503),(731,1657393389329055821),(733,2515288693821595256373964144181282),(737,130307833036972),(738,138554371711148),(746,9335174027362258616537),(777,13724918087124272185396),(778,62476231120297846563905718228315865154),(779,13724936103172250435636),(787,1135043461982863540),(788,1117027414004367540),(789,1135041812513849524),(790,1135043461982617780),(823,3539038),(824,14351864145614343323654),(825,17115838850114959986196219847254360074),(826,14499438098204019736582),(827,14647012050793696149510),(828,14315123789751604543522),(829,14942159955973048975366),(830,15089733908562725388294),(831,990912328437547147),(833,299613832073013721411117850646),(834,9187577553475574890696),(835,1544765462205054998),(836,3547451),(837,1950085030084952102),(841,3547409),(844,14647165183078376472610),(845,14794739135668052885538),(846,12064621030353373036610),(847,3187043),(848,1139547611231617208),(849,3186983),(850,119856431882256),(851,3724368744495445259213762556098501381221564482),(853,128107534688406),(856,2482270),(858,3837283081693209870350),(859,118209782169742),(862,1914089222441615402),(865,3547447),(867,8634112159971199967296),(868,423371354281492506),(872,14020088512500852293692),(873,1035908187906162790),(879,468418346074177584),(880,3187015),(881,544992186069549112),(882,3318091),(883,14942313105852063088706),(884,1089951383434608754),(885,15052993570294320398402),(886,702641815480746012),(887,995415378108162204),(888,972895730502123655),(889,12212194965348715659298),(890,1116972981198831736),(892,3383631),(893,2810191),(894,423382350740144142),(895,3514703),(897,1121523865061171369),(899,3383639),(900,23019110492),(902,3514711),(904,3383643),(905,3416411),(907,3514715),(908,1053922586415644778),(913,3023201),(914,8670992152169989972178),(916,117660227076154),(919,309517351981490918034218803214),(921,3449191),(922,1035929630799093894),(926,3383659),(927,32342381569822541354450958),(929,968379483135492160),(934,125903880405126),(938,59380607991888),(939,8929206035155875651785),(940,1099011914909311159),(942,3383667),(943,1364653915589197874),(944,3449203),(949,3039575),(951,15705358563),(954,544992185935134737),(957,15235301551),(958,136355885244595),(960,563013732344250460),(961,8389378077),(964,563008783602286640),(966,3407966),(967,3440734),(968,3473502),(969,4243215059397970157647),(970,136355885326525),(973,128658297176159),(974,826976288808761382545797021775),(992,684627416971264024),(1008,837771247530205330),(1014,824256598411174023),(1028,819735405792378934),(1030,837749804301860922),(1032,981902926401323098),(1033,68915929865480813025755282),(1034,1441187618846343197),(1036,927821796849270862),(1038,963869287847886934),(1039,981864992377716826),(1041,3948026620722459328591),(1043,128108541313201),(1045,1053937981860438171),(1047,8486452634045029662867),(1051,1135006073687965820),(1056,1139544858761240749),(1057,1135041812513890484),(1113,8634026588833729331347),(1117,238048629981232),(1168,1094495120471548102),(1169,13429788191944845393964),(1171,105564794388529),(1172,1504246261309063238),(1173,8929215044004330725581),(1174,196819561537603),(1175,196819561537571),(1177,69519986937908557633470598),(1178,3383655),(1179,31131869222130632009891854),(1181,846779546229465235),(1182,3547457),(1183,3449209),(1184,544992184123195439),(1188,1117012018828288152),(1189,3383599),(1190,8966176068551893532811),(1191,1040449725517127830),(1192,544999332895129656),(1193,206716307144807),(1194,3506270),(1195,3383390),(1196,59379936526353),(1197,1058466873409683663),(1198,2891870),(1199,770128),(1201,3383611),(1202,126453501706321),(1203,2028448957264014187371642338213922),(1204,66528238878776),(1205,3481959),(1206,1914086473058533414),(1207,8486326530506415587462),(1208,66528238952542),(1209,100615380738099),(1210,1094495670428688586),(1211,1040450275608158358),(1212,57180913532976),(1213,544992186069549104),(1214,8412670175645416308881),(1215,27649622096),(1216,11142297321521979711530),(1217,1094478076094898346),(1218,175926222979119),(1219,133603280773267),(1220,23623090193),(1221,14631485535),(1222,11142315338119512449038),(1223,8965991420966902775942),(1224,11806479192865622130736),(1225,1135043461982617785),(1226,14020088512500382261301),(1228,837771247731761298),(1229,139104596893867),(1230,9335151499467107565724),(1231,1445681871819423758),(1232,1121523864993988761),(1233,1139547611231568050),(1234,851266649557827642),(1235,869297544769192109),(1237,4612172458869559615517),(1238,963850593868234838),(1239,3514721),(1240,2892097),(1241,309513422935773757633802395665),(1242,3481935),(1243,2744623),(1244,3449143),(1245,5132053817913626334644123978662043),(1246,2892123),(1247,3416379),(1248,3121499),(1249,1134987379708313724),(1250,864771402066083904),(1251,136904768684149),(1252,1139531116141191322),(1253,119856566493279),(1254,3481903),(1255,963850594203779167),(1256,486432744583692336),(1257,16616688732438838669006218255830958086),(1258,117659421892654),(1259,105558351282222),(1260,1950127362490695709),(1261,14765744323),(1264,3383607),(1265,2398324455052759212054),(1266,968391031765778567),(1267,16980418780),(1268,3449175),(1269,136903694680169),(1271,2629726),(1272,51681409073200),(1273,423364756406321166),(1274,3547439),(1275,9150548936445525671993),(1276,1040432131183337622),(1277,9335079443522806939842),(1278,47834125090838),(1279,13208765036330985783399),(1280,3416445),(1283,1121496924475826326),(1284,1117010361103884343),(1285,14315123807345938333762),(1286,133606032556210),(1287,16980418748),(1288,16309330098),(1289,1139516821147631770),(1290,6308986960),(1291,842270997189091467),(1293,423388946870272048),(1294,120409073827982),(1295,117660227199034),(1296,864771402401169472),(1297,7084252354570109820987),(1298,7932924192900087103622),(1299,102814740168794),(1300,96217603424395),(1301,102816082477195),(1302,14430003350),(1303,113811198787734),(1304,1139547611231699122),(1305,103366642786331),(1306,2398346971951317434382),(1307,13023824698389683585038),(1308,1139547611231748312),(1309,990912328639307915),(1310,8929260079443331440723),(1311,1134992872366907451),(1312,563001634830286877),(1313,8486340029205837258813),(1314,8929206021953145167936),(1316,9298212941231439749181),(1317,990912328303599755),(1319,16309330130),(1320,869297544702107818),(1321,16711983288),(1322,842274297670189203),(1323,3481969),(1324,62265804704789046468501555),(1326,1441187618644942865),(1327,31132238184038102347161614),(1330,1035929631336022183),(1332,8486484158686758821927),(1334,1135028616361025692),(1335,9298280542513307254996),(1336,1094477526070509718),(1337,102816753819802),(1338,73147133372170714242826386),(1339,284758551601607176909421404174),(1340,73450877460088965743984778),(1341,1094477526070542490),(1343,3416435),(1345,1364623676401926186),(1347,1117005963661353015),(1348,43985767317574),(1349,9150639008432972570679),(1350,2398346971951317467150),(1351,18136064235226508149735438),(1352,1661896989224960060),(1353,13651153631026661179442),(1356,113262180687930),(1357,117657408553041),(1359,1135028616293875868),(1360,1116976274834137143),(1363,133054732320863),(1364,113261912252470),(1365,136353267253343),(1366,138552290541663),(1367,120960977617083),(1368,14631419999),(1373,64684615583706341249065015),(1374,1693419988129865753),(1375,10335928343),(1376,13208332681418425950255),(1377,7933036814230610911367),(1378,5608490317826732245016),(1379,35063091889287158724706342),(1380,14362984543),(1381,1441218405574565936),(1382,202317119217681),(1384,3023169),(1385,869297544030929050),(1387,202864257859632),(1388,96723400612530075793367096),(1390,7896008195550892179510),(1392,1117027414004408500),(1394,1139531664621740211),(1395,8154447284909110681770),(1396,139100838338653),(1398,3481963),(1399,69823878766432928203858114),(1402,544992184123121689),(1403,11585073225236054728730),(1404,13355929156954310008879),(1405,3416427),(1406,927821796849270879),(1407,1103514963975757970),(1408,13355960682153647882282),(1410,139102986403949),(1411,1950091627960090666),(1412,120409074057386),(1413,11437445227251558137903),(1414,119859250454586),(1416,126458467762271),(1417,128657491050591),(1418,1139545411738575036),(1419,14698438810),(1420,126457662455903),(1421,9298086821201158496334),(1422,113809252540462),(1423,8633918497494601515146),(1424,1139544860908855483),(1425,1711436585058926652),(1426,139104060383445),(1427,101167351906355),(1428,9150449786876590481433),(1429,7084387452663326171179),(1430,113810661916807),(1431,118211594215559),(1433,1094495120404332698),(1434,1657393389530382384),(1435,8412710712439907877058),(1436,936862535503896711),(1437,968389382498336903),(1438,120410617782426),(1439,120410952851598),(1441,68916852369334729025536154),(1442,73146875104243433853862034),(1443,31131869222131182101413910),(1444,16926990832651539952484374),(1445,8486186851289478258712),(1446,9150449853405299318936),(1447,9039899997201130422428),(1448,128656685744223),(1449,113261375381550),(1451,1139539913039519898),(1452,133605831188693),(1453,1094498968963555482),(1454,1121530462063894697),(1455,136905573990569),(1456,106115020234926),(1458,1094498968359362743),(1459,563016481593081912),(1460,770140),(1461,1121523863249158325),(1462,68725584314442),(1463,70730278001252019864174786),(1464,1441220604597829661),(1465,133605831123122),(1466,120409141239986),(1467,1630371791766306890),(1468,50583642456090),(1469,202317388111945),(1470,104575551798932480008347677),(1471,102815746965565),(1472,23623090255),(1473,1810526),(1474,1103484725191131290),(1475,3121246),(1476,8966176069101918019757),(1477,1024091),(1478,113809789468811),(1479,7969961822627082592394),(1480,73450914385104509913620614),(1481,423370803921633306),(1482,599232499111764944048062873734),(1483,423369154989801494),(1484,118761685926023),(1485,69521204589670402503540930),(1486,193520355475535),(1487,109413756493959),(1488,202317387915312),(1489,9335174024063388156117),(1490,8486331036855090659496),(1491,193520355475473),(1492,6308986959),(1493,1612355193965133894),(1494,423388948346847254),(1495,1121502422369616022),(1496,8389353552),(1497,14831829072),(1498,1139547611231781084),(1499,1049465172316979367),(1500,75264118800224048238756007),(1501,76171477315282266889027794),(1502,1121530461929537689),(1503,986403780672577675),(1504,1139544861848600780),(1505,62266099870727869073277062),(1507,101167352135815),(1508,95667175825457),(1509,103366643826845),(1510,1012672734756945604285477224482),(1511,124806851911818),(1512,51681409040432),(1513,981904030141407383),(1514,1053937981860438159),(1516,134156727500883),(1517,8043618171440365387911),(1518,145657470096019569166547312004427082432546),(1520,133603012305043),(1521,1139540462862344379),(1522,1139531665762771132),(1524,2941275),(1525,51681409073208),(1526,15680155844453767626766),(1527,1139531666299707580),(1528,103910157590576),(1529,12617996332616565317657),(1530,120960977551547),(1532,2535571101611267883558907536539682),(1533,1657393389530579024),(1534,626472924144776597936163848386),(1535,626472924218563573681246240962),(1537,563001634830377008),(1538,1035943925054292115),(1539,9335169527061367455956),(1540,968389378673074311),(1541,28790472784),(1542,118761685926041),(1543,1711436585663029340),(1544,770127),(1545,8929206035155875692742),(1546,1139544311555875029),(1547,972895730301067417),(1548,1139544311555596466),(1549,9335169527061367455955),(1550,1000292125438272184708288053282),(1551,972895730904776839),(1552,1121502422705299632),(1553,21542715484),(1556,1058466873409224843),(1557,626468389012561405766419038346),(1558,1139516821147566234),(1559,193522435866653),(1560,1040450275608019079),(1561,73146911988722182323912850),(1562,8929066404872709161106),(1563,1139544311555645621),(1564,1058449279075721355),(1565,1139544861915447469),(1566,828762947153215635),(1567,1094498968963268755),(1568,1053958323832209555),(1569,73148646126798443791212718),(1570,1058452027854921882),(1571,70730278001249820706291850),(1572,1094477526137757862),(1573,13761721467540317995042),(1574,8929061901822569136274),(1575,8929264565456209068167),(1576,9187505488733838868674),(1577,1040450275608289415),(1578,1585335794620080208),(1579,9187505488733100589209),(1582,1441220604597854264),(1583,1441220604597854256),(1584,1139547610493149365),(1585,616564265785070719723181252782),(1586,1139539913106481325),(1587,1139547609687875765),(1588,8929070911221921120426),(1589,16242270435),(1591,1103511116020621519),(1592,522480785271013458),(1593,842273746773524627),(1595,2150183023526277184971203076702218),(1596,1121523315305275561),(1597,1630433364417462314),(1598,626472924476854024459007885506),(1599,1139544862049927341),(1600,130306826453197),(1601,626472924476817990714052501698),(1602,120409141239978),(1603,68916852333301533960061082),(1604,1094478076094898330),(1605,1657393389530579023),(1606,1121529911972421813),(1607,1441220608355999797),(1608,1121530463204868153),(1609,100066094661648),(1610,846779546028163211),(1611,15089887047994768236578),(1612,1139516821147631786),(1613,2434178864865468816033824912195636),(1614,8412710712439840768194),(1615,2434178864865468816020628893401122),(1616,1121529913046393045),(1617,1094477525197996179),(1618,1094478076094660755),(1619,1089990971155439762),(1621,1360181098931675150),(1622,423374103060545565),(1623,770065),(1624,66196621656182437750923407),(1625,9150404751430072582169),(1626,1000292125770471208420668547106),(1627,14020088505352482938909),(1628,1058448728715903115),(1630,1441187618846318617),(1631,102816485294234),(1632,1012671525831125987457279295522),(1633,986391685037899933),(1634,133605831155925),(1635,981904030141407378),(1637,120960977551507),(1638,1094478076094881962),(1639,842273196279382070),(1640,1139531664621707437),(1642,1121529913046163637),(1643,103366643761299),(1644,76472970792326687394119834),(1645,1360178899908419598),(1646,1121523865061097589),(1647,9731563584),(1648,1103514961828012178),(1649,1950085030084952078),(1651,9298023808193931870364),(1652,9298023808193931911324),(1654,6899906535768877908119),(1655,73148055835491134084399250),(1656,873796744135131270),(1657,8966135548799832473746),(1658,14020088509751536091181),(1660,8486470663288824971398),(1661,69521315270132641979064454),(1663,1094498968963571890),(1664,1094498968963571893),(1666,16616688737389691836617105506075492358),(1668,73450582456316567458594962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577436,get4 s2577436 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577436 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ec09783eb16a1 0x11cc2c5813d08f6 0x4fc5168ab106ce 0x2a1c563412f80c2) (w 0x3ec5a9818504ba 0x2e540158c4c833f 0x2aac302819e87d7 0x70c5418218833f)) (q (w 0x61412e819f025e 0x2a6404b83eb1552 0x2d4c0348aad0252 0x11f422f8b1901f6) (w 0x4fc1b3847b154e 0x26a094cab100c2 0x9745a98b19030a 0x3ec23e83eb1552))) (q (q (w 0x4fc1b3847b154e 0x26e54c8ab100c2 0x31442f786ab138d 0x1aec5ab8a7f072e) (w 0x1a453b829b16a2 0x117c2c58a2d027a 0x2d4c58c818508e6 0x11f41f58aa904ba)) (q (w 0xd9c23d8aa701f6 0x2a645588061027e 0x192a097c1290136 0x28b41cb8c510d56) (w 0x7160e681c4833f 0xadc0cf8b5716a2 0x2aa412e809b025e 0x4f40348a9907d6)))) (q (q (q (w 0x2c642c580fb16a6 0x11ec553847d08e6 0x4a4030813f06ce 0x102c18b409b9562) (w 0x2bf402b805509ce 0x1aac25c8643005a 0x28b409e839718a2 0x11ec23e84730b16)) (q (w 0x2ac4030813f06ce 0x2d5c2e9412f8136 0x4f407d812f033f 0x4be558812900c2) (w 0x18407d813d033d 0x19920cfcab10252 0xc5c18a859d0efa 0x181c304896687d7))) (q (q (w 0x5fc2a281f50812 0x24b42ef85e30bde 0x1d7452b8253042e 0x1b6c18d894b126a) (w 0xd840ab81c30daa 0xcf40798233151a 0x15c43cd83eb063a 0x3ec5a9813d00d2)) (q (w 0x11ec553845f1632 0x4bc555809b0252 0x162c0cf8397077e 0x28b4558836708e6) (w 0x1eaa04dc061027e 0xc5c54c41298a32 0x12dc1d58b42825f 0x1aca0cfca2d0976))))) (q (q (q (q (w 0x15b40bd821707fe 0x1a44fd86ab0756 0x3ec5a982350b16 0x13b403a812908ae) (w 0x26c2e3853d09ce 0x2ac409e80571666 0xeae030813f145a 0x2c8c0e6831d025d)) (q (w 0x1d444fa8a01042a 0xeac5568b350eb6 0x139c27685c716a2 0x26c558813d00d2) (w 0x2d4c11a805500ae 0x1d4094845701f6 0x4ac547412f80c2 0x2a9c034809714b2))) (q (q (w 0x4a411a802b08f6 0x67c23e8afd00f2 0x4f409f858b0136 0x2d4c030812f1562) (w 0xf54159409781f6 0x17bc13b83610c0a 0xc5c1298289063a 0x1d7410a81c30636)) (q (w 0x1d6c3a7893d13ea 0x16bc2b6856f0bbe 0x2a642e38b510a7a 0x28b40348aad012e) (w 0xac23d8aa708be 0x1e40948235005a 0x26c0cf847d15fa 0x2ac409e813f0b16)))) (q (q (q (w 0x3ec5a98061025e 0x10442ea8c06812f 0x1aac1cb89fb09ce 0xac516853d0ada) (w 0x25c2e38c31005a 0x11ec239847d15fa 0x162c04d812f033e 0x18409f813d1562)) (q (w 0x70c18e8a8c812f 0x4a635585828137 0x61412e875f042d 0x22cc2978251161a) (w 0x2dc11a843712de 0x1a945898b1108fe 0x1a407d83c71396 0x117c2e680890102))) (q (q (w 0x4fc04b843b0976 0x9740e2412b80c2 0x4bc18d880c825f 0x2c7440487190da6) (w 0x1ba4512816102be 0x10e40958b331962 0x4f403485c90b9a 0x224042813f145a)) (q (w 0x2752030c061012e 0x238a095c06101f6 0x2b241b4819f8b92 0x1cbc0cf41c580c2) (w 0x5243f8832f09fe 0x18456481c501e6 0x115c09582350a2e 0x186424384ea838b)))))) (q (q (q (q (q (w 0x46c1f98669093e 0x7b40fe899b0016 0x13b4295425183ce 0x50a1e3c4e30757) (w 0x13742fd86450fc2 0xf562438bb50c32 0xfae08b80b10285 0xfac1ea84931745)) (q (w 0x108630c85f887ab 0xf6c39f852f11ca 0x16b447383d5078e 0x2b342f0856f0ae2) (w 0x1acc4a589af0e9e 0x238c47081cd042a 0x237c2e485cd0ede 0xf1e22b82350a2e))) (q (q (w 0xf56085850b09cd 0x2a3421bc1cd033d 0xf1c474453b8646 0x262c5648a1f038a) (w 0x716095851700c2 0x218452f86a11411 0x54c07780d301da 0x23c095806106b2)) (q (w 0x9bc49b886081db 0x30b418a81c304a6 0x238407680f3067a 0xfac28184870b9a) (w 0x2b241ea84eb09ce 0x4740a180c30256 0x2182076c0611316 0x33c4470893701c2)))) (q (q (q (w 0xc542e681c304a6 0x30c455833d185a 0x2aec62b89ea878f 0x297c50486b5056e) (w 0x18445588df030a 0x15fe079812b046a 0x162e07080db1359 0x15fc2c8c5cd11c1)) (q (w 0xfcc1e3858b10c2 0x4ac56489c901da 0x1844c5811d0286 0xf1e0c2859081db) (w 0x1d6c4fa857f842e 0x16a61f888e3166a 0x1f4421e848d14d9 0x12544d680d10062))) (q (q (w 0x16a427584e707d6 0x50c061812b1592 0x184474898b023a 0x16a60e1805e891b) (w 0x3cc19a841d151a 0x53424a87f10a26 0x2efc07484e7028a 0x1234001800b07e6)) (q (w 0x50c0958ac910c2 0x184474898b023a 0x2cd418e8a90891b 0x9bc47183150b5e) (w 0x13b424a8487129a 0x162c1f98bbf09ce 0x3b4474848d01b6 0x2b240e2811d0286))))) (q (q (q (q (w 0x8d428b80611316 0x20ba076c4570256 0x10e427580b70b9a 0x30ac18a41c5827a) (w 0x2dc1d584e4891b 0x1d3c59a88e9091a 0x8d4359894b135e 0x15fc28b88e308ae)) (q (w 0x4f42e482350a2e 0x273c0e28861010a 0x262c09580ed0112 0x18428b80fb1592) (w 0x1842e48ac88757 0x239409785908aff 0x4be47188610902 0x15fc097843909d5))) (q (q (w 0x273c0e283ab143e 0x3ec076813d0112 0x4ac030898b1592 0x14ec56440ed8a2e) (w 0x4be095823300c2 0x94c4a58cab0635 0x8cc15d89e30daa 0xc5404d831a838b)) (q (w 0x1254243826f0757 0x162c1f98bbf09ce 0x30c0e2886101b6 0x4bc43d811d0286) (w 0x3cc3e887f10466 0x2040a7814b028e 0x262c56480ed0f5a 0x3b628b812b00c2)))) (q (q (q (w 0x17ec097c5cd0edd 0x9bc18a8137169e 0x76c2738495090e 0x36c2c583f3177e) (w 0x84a0e2c11d0286 0xd8436a894b078e 0x2d1c2c843c7863a 0xf1c18a82530a77)) (q (w 0x50c06181c510c2 0x14ea0e2c359023a 0xf1e08e81430186 0x2efc243849509cd) (w 0x162c13783f30a77 0x2bc1e385d590c2 0x50c0e2831b04a6 0x9ec59a41c5823a))) (q (q (w 0xc7419e88e904f7 0x1254243826f062a 0xfcc5df84e709da 0xf1e08e80db0b16) (w 0x1826001800b01d1 0xadc18d89a703d1 0x6145a38b4904a6 0xf1c43086090b22)) (q (w 0x5340a787ad08ae 0x2b2407d81c501e6 0x145c2bf88e30256 0x3b403481430186) (w 0x716030898b023a 0x23a41e3c4571669 0x3cc0a78c2d0f5a 0x278452b86d506c2))))))) (q (q (q (q (q (q (w 0xc5c18e85170d7e 0x164415085d48b23 0x84418d8253015e 0x4ac56481c50386) (w 0x30c28b857f11c6 0x47407680690286 0x1eb20e2c0611316 0x84611a823319be)) (q (w 0xadc16d877511cd 0x8142e6836b11c2 0x107428980670696 0x53c3d681491592) (w 0x19e27680610a2e 0xadc473877511c1 0x7f41b582510b9a 0x2a42102c1e703f6))) (q (q (w 0x23a42d78b35065e 0x17c0f382a7040a 0x139c276849500ce 0x3ec2c583f309d6) (w 0x71450f898b1592 0x5243f8812b0422 0x145c0a787ad08ae 0x3b4034814300c2)) (q (w 0xadc35040678b12 0x6143418b4911ce 0x11741e688e10a26 0xc421e85cd082a) (w 0xfac24a80e9090e 0x262c56484eb09ce 0x5343e8814f0292 0x3b403481430186)))) (q (q (q (w 0x8440e28a1f039a 0x145c03388610256 0x173456440fb80c2 0x16cc2ca420580c2) (w 0xb0c33d8afb02ca 0x2d2412d82550d5a 0x23840c28b470426 0x218407d83db040a)) (q (w 0x22a440d81cd00ce 0x8440e28a1f11ba 0x1ac036814d0fa2 0x18428b814f0f5a) (w 0x1a40a180c30256 0x145c564819f01da 0x61456e406780c2 0x13ec295406b82f6))) (q (q (w 0x15cc2d882e90dd6 0x1d3c56685e10aea 0x84c359894b135e 0x94c193832b00d6) (w 0x22a440d8309060e 0x73422b851711ba 0x239c5d7886080d7 0x84c2b8817b030a)) (q (w 0x1b3452b89cd159a 0x7342e688e100d6 0x3e409d819f0a2e 0x53c3f887ad00ce) (w 0x71450f8ac90292 0x18409585170422 0x258c21b830680cf 0x1fc419183610daa))))) (q (q (q (q (w 0x262c56480f90216 0x145c10881c5143e 0x19c07980610256 0x15bc2b688e080d7) (w 0x178c0bd852d0aa6 0x1cf452b82130b2e 0x1b636a86db1296 0x54a07dc58b0285)) (q (w 0x1cc081808f024a 0x4069868f0d2a 0x11405088610cea 0xc1c181801b030a) (w 0x1b544a589630426 0x262c265851906c2 0x184454881b0256 0xaec430400181e6))) (q (q (w 0x10d422b80fb00da 0x1f443d683db07e6 0x23a40a2814707aa 0x419183250fe2) (w 0x7342e6814311c2 0x3cc035857f11c6 0x8440e28a1f00ce 0x2b2428b80ed00d2)) (q (w 0x609580611316 0xacc15680e119e1 0x19e24a848680c3 0xe342818bef19b1) (w 0x5ec109406b962e 0x954194830280db 0x3ce1e583bc81db 0xad2081c3c90779)))) (q (q (q (w 0x14bc2f641258622 0x67e30c87588257 0xa242d5830b04e9 0x16f43318665081e) (w 0x136c18585aa838b 0x2b9a102c6630cca 0xc3427342118cc2 0x166c2ce82110cce)) (q (w 0xf943228999040a 0xdec1cb8c5107a6 0x17ec2fc80b7038a 0xe02108ccc50c32) (w 0x5dc2a68275040a 0x2dc0e28cc50422 0x71630c85fb0bf2 0x204c2df83450cc9))) (q (q (w 0x190c4cc82870a96 0x2dc0e2864716be 0x18642fd85f906f6 0x23645c588ca838b) (w 0x8461cf842c840b 0x94622b84490f55 0xedc01a42558bc6 0xb0e3588218854f)) (q (w 0xf4c07180d1098d 0x252c3a78254864f 0x1a42b78927042a 0x3314193814300f2) (w 0xca60008022864f 0xc2c1b585c9064e 0x70c0f083111722 0x9d40dc837b0c82)))))) (q (q (q (q (q (w 0x2dc1e9858502de 0x1d52193c5fb0bf2 0x6144f9432b8892 0x16b41958204865f) (w 0xe065c588948657 0x1a410284490df9 0xf6c1f78161006a 0x12b404b832b0b56)) (q (w 0x71411483e5095e 0x16140df8bb70ade 0xe5c2e485fb016e 0x17e41bd8cc507a6) (w 0x4640b340978a96 0x12bc256813d006a 0x9d4662837b07ca 0x17ec2fc80b702de))) (q (q (w 0x2dc0b78275023a 0x6fc5db85fb0bf2 0xf4c1938585012e 0x3d426340978a96) (w 0x8a660586c0840b 0xc9e064868717e5 0xcae47088690fae 0x23242e483270f9d)) (q (w 0x2c2c011432790be 0x315427e86a6877b 0x21944388449013e 0x1c6c1de880710b6) (w 0x1c2c38386c3136a 0x27e1cf84a50e1e 0x21841de84490451 0x17241958327013e)))) (q (q (q (w 0x8141df84c50b96 0x17942c484cb08f6 0x331422f8253038a 0x25c3228001056e) (w 0x1e3a04fc5fb0bf2 0x204a102c3bd1372 0x8a61438c4505d6 0x3e4114898510b1)) (q (w 0x1c6c49e871109aa 0x21c42798b810e4e 0x219c42f88631072 0x226a193c999056e) (w 0x3e4114832b8576 0x1c6c49e871109aa 0x1f5c2798b810e4e 0x23bc42688fb1226))) (q (q (w 0x172c193820511a2 0x27c1f284c10b92 0x191415b89990002 0xdec12981c5012e) (w 0x17ec2fc80b708be 0x95204bc5c7198a 0x16c1fc409f924e 0x4640718160840b)) (q (w 0xc9e4cc8209062e 0x83419c80d505e1 0x171c34286ab064e 0xa1c409899903ba) (w 0xdec05b8b5f0c8e 0x190c2a585fb0bf2 0x81418b4327812e 0x77410382030b56))))) (q (q (q (q (w 0x16ac02883f8840b 0x11ec10283270416 0x171c342838b0b92 0xa1c409899903ba) (w 0xdec05b8b5f0c8e 0x190c2a585fb0bf2 0x11242154051812e 0x22444ec875a840b)) (q (w 0x81412a88d90fde 0x1d3c04f420b924e 0x1e4000820b0df2 0xd0c068803500d2) (w 0x8a418b816105e2 0xadc1ed84e107ee 0xa1c40981dd0ade 0x2dc4cc837b0a96))) (q (q (w 0x8cc448409f94ca 0x82e2ee85df0892 0x27c2d582091909 0xf2c1eb805107ca) (w 0x17242e38685071a 0x152c40981dd0b96 0x2d7c3218999050e 0xdec0e280970c8e)) (q (w 0x1462fd85f9016e 0xc9404bcb070cdd 0x90c11f8812813f 0x34003880c8453) (w 0x173c0d142559102 0x119c5bc41a3844a 0x9560088254864f 0x12221dec119062d)))) (q (q (q (w 0x18a21f7c4dd092a 0x19a420ec665093e 0x3400889c4886b 0xad221bc899000e) (w 0x264a22ec19701ae 0x271227dc5fb16e6 0x4540a1452b810e 0x20c295457f819e)) (q (w 0x164607a8c0c8a57 0x166e08a81191389 0x175644d839f1125 0x3192305c28d0625) (w 0x10761a285bf083a 0x1212340c34518d1 0x22c1fd4683892a 0x18a2343c4eb167a))) (q (q (w 0x106c2e1468d962a 0x1a5e33386650d2b 0x8042e146a59336 0xe4424f86690d4f) (w 0x31fc33146a58d4a 0x182e143860a8d5b 0x1abe0da81b10449 0x2002313c68d0c4d)) (q (w 0x2e3a346c4f309ea 0x57c15a803301ea 0x28b402c81150622 0x11ec09146b981a6) (w 0x117413c81450b22 0x17ea091c2d5000a 0x115c371445d8ef6 0x1aee2e78cf88b23)))))))) (q (q (q (q (q (q (q (w 0x1afe174872d0a65 0x33e2360c3df0851 0x20c00a46cb88fe 0x33ba366c08700fe) (w 0xfea36ccb2f0066 0x50a1fdc4eb167a 0x1cbe071870b810e 0x57c23e8687167d)) (q (w 0x77c08e8b170e5e 0x2fb438a468783c2 0x289238ac4d30732 0x65c15a473181ca) (w 0x1ce605b831a8e6f 0x39403a80791449 0x1d0613b83148e7f 0x1d023a3ccf11785))) (q (q (w 0x13fc47b474194e6 0x2352346c68d0fe6 0x18143db47519636 0x186433247538f76) (w 0x1c26384827e8ebb 0x2cca3afc52f10d1 0x86c305476380ae 0x19940f086948ecb)) (q (w 0xd0418946958cce 0x1dce3018bd88ecf 0x9140c8807b0449 0x191c1e98bb680f7) (w 0xe345dc47758c8a 0x1dde3ba862b0936 0x8cc3bcc5710bbd 0x129437d84288f0b)))) (q (q (q (w 0x1bee1a38cc28853 0x1bf23c3c33d06d5 0x199237ec51d07be 0x17c23c5c6250682) (w 0x45b4479b8ec2 0x1e9e17587868f3f 0x135a3d8c00113dd 0x141dd47c387be)) (q (w 0x1d523eac4891826 0x314466347558b5e 0x6f41e985868fc3 0x7342c941bd8c82) (w 0x1f8e4db82168c83 0xd4a401c4ed0cd1 0x19b21a8c35102e6 0x16121a9c50d069e))) (q (q (w 0xafc5e8466d8b9a 0x14bc4b68790900b 0x20ce16d864a905f 0xa2c2fa80b704f1) (w 0x45c08d815c9073 0x21261ef89189077 0x1772425ca251359 0xf2c5cd45dd8e9e)) (q (w 0x1dbc3004855896a 0xab4057827890cf 0x1dac2f848b38566 0x212a3b5c46704fe) (w 0x39435b8119022a 0x249606d8a549217 0xe542a584c70c85 0x1a32498c38f0a9e))))) (q (q (q (q (w 0x178249ac4ed09ca 0x24de3a784ed160a 0x131a49cc44910bd 0x14f24a1c38b0722) (w 0xdf43bd453d86fa 0x25162578bd28ef7 0xfba205c49f0815 0x152c5db43ef816a)) (q (w 0x162e072858a928f 0x204a4b0c3791939 0x146c13f48138022 0x1cde073873684ff) (w 0x3ea3cec51d0f39 0xdec3f040fb8d6e 0x10760b9841c8fc3 0x2eea4b1c9db16dd))) (q (q (w 0xe545d1496d949e 0x265e0028c4e9317 0x1e4a4ccc5471935 0x2c5c64347938a3a) (w 0x1ae1ca806a9353 0xd4a3baca530ee9 0x14544d9435382ea 0x26de2a28bf89367)) (q (w 0x10a2339c1550ce5 0x3d40a944298a3e 0x272e28c8b80938f 0x2fca409c1791025) (w 0x146c18049cf8a2e 0x1d5e25f87568603 0x1aea102c5190409 0x14645ce46bb8ba2)))) (q (q (q (w 0x8e6005823893ab 0x208a28cc5191751 0xc09148238a3a 0x276628f89568247) (w 0xff24eec2f708c9 0x95226fc05b09be 0x18b42fd42559102 0xa460449df96e6)) (q (w 0x278e0cb8c4c93c3 0x13924f6c069157d 0x7e44b349f389da 0x281629785589407) (w 0x50c50cc00317b5 0x291e17b836a943f 0x29360a784570f41 0x295646c844b0f75))) (q (q (w 0x29663cc844b0fdd 0x271252dc2d306d5 0x156a52fc00f0026 0x26ac4744a61873e) (w 0x2dc67c49ab8fe2 0x2996059827894c7 0x299e13c80050341 0xaca1ddc3bb0971)) (q (w 0x6643ba4a6b8052 0x10dc0ec81688333 0x76652f826704e2 0x50c157828b14c9) (w 0x6660cc82b294bf 0x247a532c0db02bd 0x1eba536c9130ae2 0x10342bc4a7789ea)))))) (q (q (q (q (q (w 0x29f62b485fa881b 0x2d121cdc39b08c1 0x11860d0800501c2 0x2a06030819702b9) (w 0x2a0e322828b055d 0x2a1648785711235 0x2a1e4868571122d 0x1c00680110de9)) (q (w 0x36c61e4a8d920e 0x2a4606d8142951f 0x244d6858b1459 0x2a5e1ef84d8952b) (w 0x12da54cc3df0b2d 0xf5c01f4a9d892e 0x2a8e151831287af 0x2944415c82b0629))) (q (q (w 0x13ea528c33702e6 0x119c2f544fb84de 0x2a9e2b7856c954b 0x58a551caa30449) (w 0x1524003800d0022 0x2aa613288128a93 0x18aa555c01102b9 0x18144374aad892e)) (q (w 0xbac121836a9563 0x18d62b886349567 0x17e255ac0b50c01 0x11ec5cc4ab788f6) (w 0xaae0c982aa9573 0xc5a55dc3f7177d 0x2afe18d8aa90686 0xc6a2d5cc6b0b55)))) (q (q (q (w 0xbc1574ac7815a 0xaba564c26f1892 0x2b3e01781931552 0x2cda56acc970dd5) (w 0x12dc25d8a2d0792 0x7744c1841c95b7 0x1374242441d8672 0x10d4235862895bb)) (q (w 0x2b7e147846b8d2e 0x2b8e31184990c8d 0x192a535c02b14d5 0x10f21e6c3cf079a) (w 0x99431543a98752 0x9b4189462b84de 0x9ee226827a95cf 0x2bae23582070869))) (q (q (w 0xaba578c3db09d5 0x117c4f94af381be 0xacc0ca8aa895fb 0xc2c1b54b03855e) (w 0x1b465c386d0960f 0x196e26a87730cb5 0x1dce32288430c95 0x210e16b82df0a91)) (q (w 0x1d62585c3410629 0x1bfc2174b0d970a 0x38c5624b0f92aa 0x31042fe4ac58946) (w 0x3400387189623 0x335a589c8ff0022 0x1c0af4b1583ae 0x1c40c4b198022))))) (q (q (q (q (w 0x2c6e4678011001a 0x2cc6468818510bd 0x1bc1ef8a370a45 0x28de30c86448a47) (w 0x1e8c43c84f50a45 0x444287e710fa 0x2cde19e86648a47 0x2d0642b81cd10d5)) (q (w 0x2d0e37684f5103d 0x3400880070da5 0x1a2c33748fb91f6 0x21e422585228d17) (w 0x2b6c27245238f46 0x24825a3c47b167a 0x21525a4c3cb07a6 0x1584057816107e6))) (q (q (w 0x2d6455c89210bfa 0x2d241cb8961093e 0x2cf458b8b471666 0x341242ac47b09ca) (w 0x2d2610b8213008e 0xd825a8ccf1096d 0x96c1504b538466 0x2d5616d82ac84b7)) (q (w 0x190a381c57d0e05 0x19025b1c54f0a96 0xb045e84b6f8b5e 0xdec1c4896c96f3) (w 0x16940f44b8186fa 0x5cc5a64b858ef6 0x2e1e0008956969b 0xd7a5c8c4f90dcd)))) (q (q (q (w 0xcc45e64b9d859e 0x2ea60008bea9747 0x1eb22dbc44f0b6d 0x2ede11a8baf829e) (w 0x1baa5dccc970ed9 0x184a5ddc4fd09f2 0x2e425dcc2831772 0x35c15944fd89fa)) (q (w 0x22ca5e2c19b1723 0x6c0c64bcd8bca 0x62a0c6c213042a 0xc7c660401f803e) (w 0x8cc1b089850642 0x19e4351818c8317 0x634248895297a3 0x19e44fa86a316d2))) (q (q (w 0x62c190866f0dd6 0xb341648361039a 0x2bb42c9418b930a 0x2f4e2798526831b) (w 0x1fc25ebc3f11995 0x6343c84bd98292 0x3e45174bdb8b5e 0x2f9e5c3877e97bf)) (q (w 0x2dcc2424beb8cb2 0x1c4c32d4bed8c02 0x115c5e9465b9402 0x115c27f8a1497a7) (w 0x1eb45ec8bef8002 0xda44714bf3829e 0x200a1b4c5cb08ae 0x26bc2f085270b5a))))))) (q (q (q (q (q (q (w 0x200e36d86dd14ae 0x2df256ac44f15a9 0x123c30b4b7d89ea 0x185e3518678891f) (w 0x1f44351c2bf1751 0x2fe6000866e97ef 0x89c3d8c7b106c5 0x1eb411e88049803)) (q (w 0x5143e881470002 0x1782603c89310c2 0x8f46564c0988ae 0x224c43d8c070fe2) (w 0x2fdc0a587ad0002 0x301c3f8832310c2 0x199a5fbc89310f6 0x9743644c078c32))) (q (q (w 0x303622b8a149817 0x1eb2612c4f51429 0x309e000814f195e 0x30343d64bf797ee) (w 0x30362768001029e 0x1f42615c2331805 0x156261ec2bf0296 0x73404b4c458a6a)) (q (w 0x313e1198216812f 0x17c262ac2330425 0x14c4247c5ed091e 0x19e4174869f0eda) (w 0x316e29b81c498b3 0xe341c88b5917f9 0x31b64fd866698d7 0x15e213ac0b704e9)))) (q (q (q (w 0x14f42b64579878a 0x3e43644c758b8e 0x73418146c98286 0x321e0008c0298ff) (w 0xc1c18180a104c5 0x98e61588448143 0x11242d781471355 0xda446488e30f5a)) (q (w 0x23a400085d10b96 0x23a4000826310f6 0x1dda131c89310f6 0x19921b4c7750516) (w 0x17c24d5c28f051a 0x15c41d24c9b8a5e 0x28dc1e98826993b 0xf4c28648278d42))) (q (q (w 0x32a63508a37180e 0x18942c283d30c8d 0xa2434b4cab98c2 0x261265dc1730c4a) (w 0x1bc21549ef93de 0x2fc60008bf09983 0x62a661c1af1165 0x62e4bf844f08a6)) (q (w 0x62a664c23313e1 0x8cc4ab86d50ee2 0x334e1198bf08317 0xba4130876d091d) (w 0x84c0d480490ce6 0x27341b18597131a 0x1e4436a8afb14fe 0x239429789570f1a))))) (q (q (q (q (w 0x73440d88dd1152 0x301c28583e48093 0x1fc4024861918d6 0x27c41908323063e) (w 0x22ac46f88e10ede 0x238c119862f0c9e 0x31ae31286968093 0xc744ab89371429)) (q (w 0x2324119844913e2 0x24de2e585c9108a 0x33662e88c111191 0x22a40c54cdf908a) (w 0x2fdc14b881b11ba 0x238c66f887b11ce 0x33620c5c001126e 0x33244224cd98002))) (q (q (w 0xc74449800119b2 0x126024887a99bf 0x1ac4036c06d1165 0x1ac611986670c4a) (w 0x1c9c63089f500d9 0x13b428689d50af6 0xadc3f88ca90d62 0x200c1b089850646)) (q (w 0x173446482330892 0x21140e68cdf0092 0x24dc471818b19b2 0x2fdc43d88ab11be) (w 0x12613188930002 0x1b6144828d0559 0x62e3f881450fa1 0x2be2131c271187d)))) (q (q (q (w 0x63c459428987be 0x200e31288b28d63 0x21ee3fe86051001 0x24de118806f0429) (w 0x1f921c0c3811145 0xc7445d4af98582 0x22ee29483170e4e 0xd5a087c10f157d)) (q (w 0x30fe18a831b03fa 0x1fba630c3990879 0xe7c5604cdf866a 0x17d42fb805099cb) (w 0x33ae52c852880a3 0x33ac27f8a550a51 0x7ec5694ceb8a4a 0x33de554846588ca))) (q (q (w 0x2972315c49f0c55 0x232a52ec9570daa 0xf4c2634cfd8896 0x340e32386450932) (w 0x1f12682c4c70c95 0x1f223e2caa11966 0x2c62550caa11652 0xf9258cc179001a)) (q (w 0x293c48143e58c32 0x20ae41583129207 0x2852527c25112bd 0xb043d04b2984a2) (w 0x16842384cb38f72 0x8cc5d0447180ba 0x341e0ae82ac9743 0x342e448806f0f49)))))) (q (q (q (q (q (w 0x34365d0872313a9 0x343e3dd84f30f5d 0x26c64ea89b11309 0x1f8e0c287e30421) (w 0x18ca688c1951165 0xaca319c5470a86 0x85c1b1817b056e 0x1c4c20084d69a27)) (q (w 0x1c4e278878d142a 0x2c2a68ac16317d9 0x2eea585c00d1552 0xa2c4094d179746) (w 0x341e0b08d069a33 0xd3e2df834f0eb9 0x2de24ccc3c51331 0xa0c32c4d1b8466))) (q (q (w 0x347e22487889a3b 0x34863b7819b02c5 0xb9e173861d0c8d 0xc5230ec18514c1) (w 0x16bc4694a6184d6 0xcfe19f881c9a47 0x235a57ccaf90ffd 0x1bb2692c85f0582)) (q (w 0x349e00680070022 0xbbe177857d0c89 0x23c2694c50b0cd1 0x19ea695c91909e6) (w 0x13a207fc0ff0202 0x17cc322410188be 0x129c1cd84a889d3 0x17ce27a87e88737)))) (q (q (q (w 0xc1a32bc9c10cad 0x2c4c69381cd01fa 0x1444334430784aa 0x2c4e0fd8b189383) (w 0x11aa693c1851409 0xd2c1834d2d867a 0x18d448b4307863a 0xd242a44635921a)) (q (w 0x73448b4d2f8696 0xd245464d319112 0xd2434b4a8d8696 0x5cc1264d3382e6) (w 0x8d43d54d3582de 0x34e668186669a6f 0x2c6464c4d3b8c4a 0x34fe2b8889a9a7b))) (q (q (w 0x35063f784ff11b1 0x1eba6a1c3fd0751 0x85a6a2c8cb00de 0x351e3d78d45046a) (w 0x23426a4cd2311b1 0x164646b87ab0b22 0x1eae46c8d230cb9 0x19b2691c8131461)) (q (w 0x16042634d4b87a6 0x353651b86a1198a 0x328c5b285a514f1 0x29e60058c05015a) (w 0x301c2638d2f1989 0x28dc3508d0307a6 0x124430a4ca38c32 0x25c42298407127e))))) (q (q (q (q (w 0x257c5b4878f0ae2 0x12ec0198cf88c2b 0x15a43004d2f8566 0x157c2744b5596aa) (w 0x20cc2b1892089d3 0xaa4258856c8ac7 0x13a455b85630c76 0x25b2258c47b16aa)) (q (w 0x31bc4c944e9998a 0x264e637862c8ac7 0x1dba5aac4571a1d 0x11246a04c6f8ad2) (w 0x1fe26a7c5250a52 0x246243dc87b12a6 0x34426a8c88b039a 0x9945284d1182de))) (q (q (w 0x30c40de856c94a3 0xa8c0ed884b076a 0x212e18a831704da 0x254a618cc111635) (w 0x1d4e3dc89650ea6 0x25ba4aec95d1a9d 0x2aaa6a7c813000e 0x5e60068179000e)) (q (w 0x2aae13c834915c9 0xacc2fc84b11289 0x15f42b2855f1946 0x12c630c8a370d42) (w 0xf242b38c150991 0x1a5a2b2c4b70976 0x25142fc48419082 0x30ea572c6190d42)))) (q (q (q (w 0xf242644d538696 0x1dd26aac4b70976 0xff459c4d578c32 0x2e3c26489490716) (w 0x25bc1d8c0030762 0x354a4a4ca2d056a 0x189e1a585bf0c4e 0x189445981b308c1)) (q (w 0x18a20d9c8330c8e 0x2aa2230cae1153a 0x1e1c15782b3035e 0x353a419c33d141e) (w 0x19442ee4a9d85b2 0x15c44b8851912ae 0x276438d45dd8892 0x932328c4490a52))) (q (q (w 0x15c456649d9840e 0x2b8601981a0959b 0x1a6c1c185b916f5 0x183c30882d10d8a) (w 0x16dc3b88953074a 0xb464ab874f0ae2 0xe0e5d28a671165 0x16de3d180970f69)) (q (w 0x2c022dcc235099d 0x1e02307c3db039a 0x115c3a946118b5e 0x1b164ab877112be) (w 0x341a3a9cc090f71 0x29623c0c37907e6 0x1e62533ca5509fe 0x83c2e94b0188ae))))))))) (q (q (q (q (q (q (q (q (w 0x257c3c18b009813 0x353c65787ba9a9f 0x16e43dd4d4f8292 0x66c0304d5994da) (w 0x18144b84d5b9a0e 0x353e0a78d4e8c0b 0x1fcc3fd82890fdd 0x35543928cc48513)) (q (w 0x1fe2392c47b1572 0x137a55cc7ff0dc6 0x6fc1eb44df881e 0xf5e1078926837f) (w 0x2152562c0d51589 0x3c54a48558a96 0x242e251890a952b 0x1b02108c51f0421))) (q (q (w 0x14545be451f8a3a 0x189e0b986268d83 0x24ea541c2d71505 0x994586493b815e) (w 0x2df628a8bd2961b 0x2c42206c5430819 0x2c5c2824b1184e6 0x5660ac89d28a0b)) (q (w 0x1c224e9c517174d 0x294c3bb45158a2a 0x1dde28e8b0e8e13 0x33aa1b4ca5306d1) (w 0x146c1cd45178a2e 0x2a560098a948737 0x1daa28ec51d0f85 0x112c215451b8a36)))) (q (q (q (w 0x84622582108ed7 0x29923e1c0570a75 0x1d444a94a6581c2 0xe44623475191a2) (w 0x2c3e1fd8487092a 0x22a25d3c5cd149d 0x2f4e1b788bd0602 0x4f408e86d91215)) (q (w 0x2242e946d981ca 0x154136884b144a 0x128c18b831517aa 0x33ba425c6b701ca) (w 0x10d2623c9e1005a 0x7ec1328d2d0b3a 0x353c19e8c2d062a 0x10d41038d2c99d7))) (q (q (w 0x1e62528c33d14a2 0x20ca677c7af09ea 0x33ac09d8a51083a 0x29466a78787041e) (w 0x17435384eb1381 0xe141c5806103c6 0x192c57f8623098e 0x9b40d781b90c8a)) (q (w 0x30b418a84651632 0x5340a4833d141e 0x2ce42e949c18f0e 0x10540b08d5b0b56) (w 0x2b8c2888387081e 0xabc10381fb0cd2 0x46408a88330566 0x34d44e0813b023a))))) (q (q (q (q (w 0xcf4107878714a2 0x81e0a781491a9e 0x1ba24e0c2011631 0x289c5a189ad064e) (w 0x29da528c11901f2 0x2da44af8b0108ae 0x10d44e08c8514ef 0x81c16c82d305b6)) (q (w 0xcf45078149029e 0x204c69e42079a9e 0x2b8e69a8aea9383 0x353c1b5814f041e) (w 0x13b4314866695d7 0x1ae53b8b6900d6 0x189c1268d351985 0x353c107836b15d6))) (q (q (w 0x133a126c14f040e 0x1e8c267c2350ae2 0x306a575c8831112 0x257c12889c90b86) (w 0x29dc5b484ed09ca 0x9341a5814f0292 0xfc4527424d9a9e 0x29dc5b484ed09ce)) (q (w 0xb4c1b2806a8697 0x5246a7834b049a 0xaac0b3406b829e 0x45c27689db04f2) (w 0x5bc53b8b690236 0x2aac2e68ba4849b 0x257c08b84ed04a2 0x83c1268a7716d2)))) (q (q (q (w 0x53c0a482071a9e 0x30c2035c06b0276 0x14bc48d424d8b92 0x16b44b486350c82) (w 0x19a457589650c06 0x2bec12885cd0cce 0x1e344af84ed127e 0x81c6a78b690f1e)) (q (w 0x1ac1b282b7029e 0xaac313824c8557 0x353c03582d905a6 0x1394602878080d7) (w 0x174c53b883b09ce 0x3084263865f070a 0x6cc0d781930c46 0x5bc68888b30eea))) (q (q (w 0x5340a782db0292 0xe0c0a78ba68367 0xb6c10782070366 0x296a035cd4f00d6) (w 0x293a0d9c3491a6a 0x6cc03582078b92 0x1ae6a7820f029e 0xad45f685a518dd)) (q (w 0xc5409d811d022a 0x93619e826f1306 0x4ec070805f1a0d 0xe1c208841f027e) (w 0x19a40d785c30566 0x17e0b68be106d6 0x139a155c9890b6d 0x4ec07082d38f02)))))) (q (q (q (q (q (w 0xaac12982af17da 0x1c6c276805f063a 0x79c5f0895716d2 0x83c2e9876f02da) (w 0x353c035824d029e 0xdaa02fc14f174e 0xaac409831d19a2 0x255c276871b13ce)) (q (w 0x83c5d2825316d2 0x353c035824d029e 0x17e0a78ba700be 0x18dc3dc82350ea5) (w 0x199c33486030b5a 0x1e44276893f14ae 0xadc1b28b690f1e 0x6cc6a7814f00be))) (q (q (w 0x81c0a78d4f041e 0x16643b7405f829e 0x340c6a68bb503cf 0xb6c25886191946) (w 0x353c035814d00be 0x1ae0fd81e880bf 0x106c42583ef15b5 0x10d429e866706d6)) (q (w 0x6cc072846115c6 0x174a103c33d141e 0x454512819b0762 0xc5402c86a5023a) (w 0x81c1378a711306 0x128c54a80e5067a 0xaaa103c14d029e 0x199c18e8365164e)))) (q (q (q (w 0x2da427689570e36 0x53c0d980e508c2 0x83c6a7805f040e 0x289404286c8849b) (w 0xc741b282b30762 0x252412985f5133a 0x30546aa847b08fe 0x3943b78aeb0ba6)) (q (w 0x53c0a484a3152a 0x9341078207029a 0xc1a155cd4f00be 0x26746a384c9071e) (w 0x17d40bd819512ee 0x83c0d982af0566 0x159423a847b0b9a 0xa242888b04860f))) (q (q (w 0x351c26486c10716 0x1df415a817b12ee 0x1cf41838365133a 0x1c6c4fa86890e22) (w 0x94429185290e4e 0x173422f847b08ea 0x52407282ab0aca 0x83c103814d029e)) (q (w 0x81e6a7805f049a 0x283c20e8a9d1065 0x2a3c5a2424d867a 0x524618834b05b2) (w 0x53c0d9824d0b92 0x171c313820f01ca 0xa266a7805f040e 0x1ffc3fa86150ff1))))) (q (q (q (q (w 0x11ec6a386c10fd6 0xacc697817b08be 0x1c4439389f50bca 0xaae12885290e36) (w 0x23bc3d78acd11e9 0x11ec3928cf885b3 0xd9c50f8cf8860f 0x2ae436082d88697)) (q (w 0x1c8415b871114ae 0x2bac29482ab0e36 0xc1c1a5845f04a2 0x17242e3824d0512) (w 0x193c10781b3040e 0x52402f80e51a9e 0x1192103c14d029e 0xabc419826d0db2))) (q (q (w 0x12ea126c0e50566 0x2dc35b87470876 0x9e4002800b0166 0xabc2518a95049a) (w 0x53c0d980e505b6 0x6cc2588d568367 0x53410382db0566 0x17c0728d4f041e)) (q (w 0x6ce1bd85f880bf 0x1de2103c52f0a35 0x2d9c536424d94ae 0xe7c4774289874a) (w 0x1afa155c4a904fe 0x2dbc2bb89950a82 0x9b40b042d98b5e 0xe941448a8485b7)))) (q (q (q (w 0xc1e2e888788513 0x8a1a5c6151225 0x8d43d943b180be 0x107607282ae87df) (w 0x1ac2230c5d111ad 0x53c527446582de 0x148e27a88f48963 0xec61d885d10961)) (q (w 0x12c64ea89bd0a39 0x2c622b2c26d15e5 0x16bc3a9459983ae 0x1f022dbc91f122e) (w 0x189e36989c515ea 0x18d64518605113d 0x18de1f9811b09cd 0x13b40a3895d0d1a))) (q (q (w 0x18d444d46b196d2 0x1f5c30287da8c6b 0xa2431a82cf0fbe 0x261469f86388c0b) (w 0x1c9c38f893d127e 0xec430246398a52 0x312411084688c0b 0x1dec22e84fb13be)) (q (w 0x277a35fcb8104de 0x9bc4a6876f161a 0x9bc4998a708d93 0x189c08c86c88e23) (w 0x1afc011871114f2 0x1e92392c6050762 0x2bac601895f08ae 0x1ac40118d5907ae))))))) (q (q (q (q (q (q (w 0x21f461588948d63 0x23141a547539716 0x1dc431987530efb 0xfcc2e9475392ae) (w 0xec4358478187ee 0x2e0c27246b18e4a 0x5bc0d047c18902 0x25742b189930562)) (q (w 0x1dbc3e080ad021a 0x9c424085fd0c02 0x8c3a986b10c4e 0x181439283b10bca) (w 0x1f3c1928b9c815b 0x17444eb887911b2 0x255c36a8c11041e 0x2b61d880ad0e4a))) (q (q (w 0x25ba158c43f18c1 0x21ea2b1c26d01be 0x255c3b8878302a2 0x16cc462896682a3) (w 0x24644b887790c0e 0x54441a8913123a 0x114c31987510b92 0x1dc416682c9089e)) (q (w 0x257c3628c110e9e 0x8c11989570512 0x54605683b10c6a 0x30443b885d10ea1) (w 0x26da0a8c15112ae 0x1c42144c8291172 0x2b40a886bf01a6 0xad405b8c4c8c0b)))) (q (q (q (w 0x16bc2e4889c8c4f 0xb444488a570aee 0x226c45185dd0f22 0x15de4468897101e) (w 0x30ac32a87851105 0x1d3c3b886330efa 0x17944ab8cc916d2 0xa5c1d880eb0aee)) (q (w 0x181405681510046 0x16bc0d5824c8aef 0x22741688c9d0f22 0x225c407889b1146) (w 0x1774183424d911a 0x22945dd42d19106 0x2840ab85d105d2 0x8dc647835f0c66))) (q (q (w 0x1dc434484530476 0x2da44af8c030daa 0xa5c4ab866f1822 0x28616883250bca) (w 0x28446289090695 0xa5c2bb85cb049a 0x18140a885e501d6 0x942050c3b1015a)) (q (w 0x51c2f940ad8296 0x30c07288930a2a 0x9b44998c7281d7 0x2fb432f84e682a3) (w 0xc6c3b7805d0eb2 0x2c2a126c94d062a 0x1452168c317068a 0x1fc0a9430789ea))))) (q (q (q (q (w 0x145660888908697 0xc1c44a853b07e6 0x932183c893113e 0x1fa4183824d84de) (w 0x36c07289c5028e 0x16e43d280c30b36 0xc1e011889b0ae2 0x27142cd80750285)) (q (w 0x15c42dc87a5060e 0x50a2bbc0231136 0x1944448859b0102 0xc1c2bb85631126) (w 0x15c401185b90f4a 0x16e43d243079136 0xb440ed8b0a8aef 0x2841d8830685a3))) (q (q (w 0x16e41678796860f 0x18e22eec5711282 0x17743eb8965059e 0x936005824c8bbb) (w 0xc743c285ad0cd5 0x27c43a7860309da 0x18164ab897116d2 0xb3c4f746358466)) (q (w 0x28401186350fae 0x94445d4639860e 0x5232fc08500aa 0xeac13686d3099e) (w 0x50c0a580690cbe 0xeae011823301a6 0xc5c18a826d02bd 0x18e41d58306899f)))) (q (q (q (w 0x294232fc1190757 0x1c4408a8109144a 0x1814369466f81a6 0xeac32f866f023e) (w 0x8c18382330142 0x42437643078c72 0xf441b043ab822a 0x2234075861487a3)) (q (w 0x15c42dc87a5112e 0x19fa075c0231136 0x19445b4889109da 0x12432780eb112a) (w 0x290c66440eb81ca 0x17740a386350b73 0x8c05083b101d6 0x13b45d640eb860e))) (q (q (w 0x177627584e708be 0x293a075c0d301d5 0x18160a18075010a 0xb3416485451405) (w 0x1e14227892d125e 0x1d3c4bf8733130a 0x255c3c78cc90daa 0x18d401146398ae2)) (q (w 0x3ae07586048c6b 0x50c28a80810aed 0xec44e2802301b6 0x3ac1d8889b0ae2) (w 0x1854303897081d7 0x1e1449686390a8a 0x25ec3a7873308a6 0x15c411989570f1e)))))) (q (q (q (q (q (w 0x51c4b2895e8a2b 0xc1c05086350b72 0x2272075c02301d6 0x22442e4843d13fe) (w 0x257c30a8c11087e 0x1ccc2b88897111a 0x14c44d864f0f1e 0x4143f4405380b6)) (q (w 0x183c44e457789ea 0x15dc44a895b1996 0x185460884ed1122 0x225c446864f16d2) (w 0x27143c68afb016a 0x226c439802300a6 0x1b9c60e898480a7 0xc8418f84ef08a6))) (q (q (w 0x2da44af87130daa 0x23bc2bbc9571992 0x23e445a882501f2 0x3ac02985151106) (w 0x28432780230762 0x4442dc4605860e 0x3ac02985150c0a 0x193c01183b1060e)) (q (w 0x20942bb41118142 0x145444188f9116a 0x16e22bbc64f0046 0x1b4c2bb88ef021a) (w 0x14c07c864f0a2a 0xec4050830701d6 0x2892011c1110046 0x2242029c1170b16)))) (q (q (q (w 0x2342050cc110ba2 0x13d44ea40eb8ba2 0x27c40fc8778821b 0x12443758c9705d2) (w 0x32744b882cd0592 0x1d3c2b8892d125e 0x1dc4319878f0e66 0x2da4227845312ae)) (q (w 0x37c639411192be 0x28608880a0860f 0xec40508c1101d5 0x9b418d40238046) (w 0x3ae2f988948143 0x133a088c50b09c9 0x2a5c4484515868e 0x16a22bbc89d112a))) (q (q (w 0x2ddc2c9807707b6 0x16bc68f852f11ae 0x30e42db891700c6 0x1d3c57d831d0ffe) (w 0x255c3c68cc91482 0x244448f86c91236 0x16cc62540638466 0x245c2978593091e)) (q (w 0x9bc0e181e31236 0xc5418b828104a6 0x2bec53f831d130a 0x255c3c68cc90daa) (w 0xb440d389051062 0x244448380630c9e 0xc74267406390a6 0x214c46180631992))))) (q (q (q (q (w 0x32bc0a387b880c7 0x222465685a98ffe 0x214c1d888a10466 0x8c1d888a100c6) (w 0x16de27a8b6880c7 0x16a601188f50b52 0xd7a031c5d100c5 0x20c35b45b99a3a)) (q (w 0x18c60888d68be7 0x41c3ff40638046 0x18c08d88f50b6e 0x45c2d446058046) (w 0x18c01186050dea 0x45408c86f48047 0xe3424983ba80c7 0x119c64d43bb8912))) (q (q (w 0x181627a87f88b53 0x1f7a1ddc3bb19f1 0x30143004607828a 0x1b5456c460f84e2) (w 0x2c29d463392ae 0x2c5c64284cf00ba 0x133e64a84ce8c6b 0x18e600583f70a75)) (q (w 0x1232328c0550d6d 0x1754448465f82c2 0x14e08d80528cdf 0x14a33fccfd0f5d) (w 0x2cc55a40538946 0x18d43288c848d63 0xd7c4b983048ca3 0x2b2235fc6dd0d9e)))) (q (q (q (w 0x122459d44fb89f6 0x311a362c00513ca 0x28fc63f46c9800a 0x1c9635782f88e27) (w 0x47c3a8c26d0919 0x2c090853a8ea7 0x1df61f684e28a77 0x1f061bd83770969)) (q (w 0xbe223cc11708f1 0x58468382b501a6 0x20ce0b5816702ba 0x267a41dc0df19f5) (w 0x258a425c9850466 0x46450b477d8efa 0x14ea429c90b04de 0x16bc144487b87e6))) (q (q (w 0x22ce343831a8513 0x30a245dc6090285 0xcd459148c58236 0x24843e08aee920f) (w 0xd562d783549243 0x5dc0b882f114a5 0x238c48388e8925b 0x127c2ff49078fe2)) (q (w 0x4c67945ff892a 0x2f2497c37d06f6 0x8cc36f40ab8156 0x24ce04481428dbf) (w 0x2a8442c494181c6 0xb401484b89293 0x149e000852692af 0x26bc4aac00112a9)))))))) (q (q (q (q (q (q (q (w 0x25760718cf092b7 0x1eea4b3c1470f45 0x446c8a551982 0x40c282c292e3) (w 0x25ce0008b288587 0x195e2d786570a39 0x2752342cb630d09 0x15842fc4977935e)) (q (w 0x45d945618c86 0x264e0008a1492ff 0x232a4cac06f0029 0xf7c5bb499f8892) (w 0x26f60008b82936f 0x44a48b9710b1 0x149600085249393 0x1bc2377c38b0ddd))) (q (q (w 0x8cc1ae46f181ce 0x280e0a7897293ff 0x27c250ac7c506c5 0x337c46c49f18002) (w 0x287e0008cc8942f 0x293e3d981850f41 0x1c52528c98f163d 0x425b84b908be)) (q (w 0x1f3c61182ba8e2b 0x2956000889110be 0x296e00084490859 0x1cba53bc5af1a19) (w 0x77c0af4a798212 0x2a5e5c58870950b 0x27524f7c00113dd 0xafc4d84a9d89da)))) (q (q (q (w 0x1e3e000878e9543 0x1ad2555c00116f1 0x1e941eb844d00de 0x164600085908d6b) (w 0x2772501c4ed1405 0x210619e86971082 0x209a1a5c34b0285 0x15246914827836a)) (q (w 0x322402c898293bb 0x2ad61a28b8880b3 0x1dba1d8c0010761 0x44b44ab98b96) (w 0x129600084a492d3 0x2622294c0010a51 0x426b49898002 0x135600084d489af))) (q (q (w 0x12a2269c00109a5 0x425544a98002 0x129e00084a68957 0x10aa26cc00109b1) (w 0x4216442b8002 0x10be000842e885b 0x286a520c0011481 0x45b34a1b8002)) (q (w 0x1b8e00086e295b3 0x1e3256dc001172d 0x43c8478d8002 0x2b8e0008b928f23) (w 0x824acc00112b1 0x44af40218002 0x27e000809e92bf 0x20ba3aac0010ea9))))) (q (q (q (q (w 0x4638482f8002 0x2546000895095d7 0x1b42402c0011009 0x45ed46d18002) (w 0x25e000809695df 0x30aa3c4c0010f11 0x432d4af38002 0x2bfe0008c248cb7)) (q (w 0xcba345c0010d15 0x43f1432f8002 0x2c060008cac8fc7 0x302a585c0011a35) (w 0x430a4b0d8002 0x17e000805e8c2b 0x1842593c0011939 0x415546118002))) (q (q (w 0x1dae000876a8557 0xe92594c001185d 0x43c143a58002 0x25e600089788f07) (w 0x2972011c0010045 0x42bb4a5d8002 0x2d160008c108aef 0x25ea1a6c0010699)) (q (w 0x42ee497b8002 0x16de00085b68bbb 0x2552000c0010c65 0xdf40d946338e2e) (w 0x2d9e38684a88367 0x31a2020c0410069 0x2da63c3833d05ca 0x2da41728a0f0b31)))) (q (q (q (w 0x16663c3833d0f4e 0x15b2364c0290d91 0xee62be8c790772 0x149a5b4c0e7183d) (w 0x892220c44109e2 0x2de60ef812119da 0x2afa355c6ab0b09 0x26bc2944abf8226)) (q (w 0x2e4e0d482129707 0x2eec1748ba30b71 0x146028cf88b73 0x2e7631f8a5e972f) (w 0x2e9e0e68c5f1245 0x24725d6c1ad0819 0xc742d686550cd2 0x2e4c5e84bb389da))) (q (q (w 0x24f44fa8d129727 0xf2c4a382b297b7 0x130417084b90c96 0x251e08c8cb88797) (w 0x2352601c45712a1 0x7345714c0b8892 0x306e19a8b529823 0x25ba60ec1470fd1)) (q (w 0x2b2436c47ed8fda 0x307e13f88948db3 0x12a2563c26d158d 0x139a3b8c7710e0e) (w 0x9345f68357026e 0x936644826f0ede 0x137a610c1950771 0xaca26fc43d0b92)))))) (q (q (q (q (q (w 0x1b6607181150db2 0x339c674816d0345 0x2b9464186a08347 0xb5616a82ae95cb) (w 0x129a611c46709b1 0xe7c4884c2593d2 0xfe620783f89853 0x31a2615c2170651)) (q (w 0xd1418b4c2f8c16 0x1f2406488589863 0x25263e289489873 0x120e31187d50905) (w 0x5600780130029 0x2344b780b30285 0x1f5606d800b000a 0x1352623c11905a1))) (q (q (w 0x119c25544d588ce 0xe5c4fd84789897 0x140708c4c88f3 0x31be3b0878e98c3) (w 0x1e4256bcad70bbd 0x34944484c7194ae 0x320e11e85e098f3 0x12aa32dc4f70cb5)) (q (w 0x1b0c5fc4c8f8e1a 0x14e629c878c992b 0x13aa64dc9b50f21 0x1af43c843f187e2) (w 0xcfe1a1833e8d7b 0x1d725b5c28d16d5 0x16b42d788e9068a 0x15bc15b8ad7193b)))) (q (q (q (w 0x2d7c3218647103a 0x5bc0b9824a8c87 0x7a45ea88ba95af 0x23a43c5881c9947) (w 0x32762d685af193a 0x164c656caed0f21 0x14b413583130386 0x335429b88e3193a)) (q (w 0x2daa29bcbf702de 0x2fdc66a85370abe 0xae42808c9e8a6f 0x8ec5b889070cb2) (w 0x2e1c4f8893d0efe 0xd143f888e917f2 0x207419f8c9d03de 0x18bc2f2881b11ba))) (q (q (w 0xce444988e3063a 0x287c449433982da 0x14062d78bea867f 0xcf432288e90c06) (w 0x15f419f831d05d6 0x171c4718339103a 0x218418e85cf108a 0x16e219cc53717ee)) (q (w 0x1e7c22985af0666 0xadc51b88e90a52 0x1ec449e871b0efe 0x238c50f8bf9170e) (w 0x206c46e82330b8e 0x69e2be81a71152 0x69c19fc5cf0651 0x2a6c3c441a79126))))) (q (q (q (q (w 0x23a4113824911c6 0xbac51b836b0b8e 0x69e19c857d034e 0x9263c48457175d) (w 0x301a2dcc845176e 0x238c2dc88e9181a 0x15e22dcc5c70672 0xaf417485df0e76)) (q (w 0x1e443d8833114ae 0xcc61198789143e 0x15e63508c571a05 0x1cee30c88df1156) (w 0x1cec3218c5705e1 0x1864603875d0836 0x238c64e833111d2 0x16e444982330b8e))) (q (q (w 0x206c46e8bf7108a 0x154446f88611156 0x20740f783390c5e 0x69e2e78537034e) (w 0x1e2422485cd1191 0x8cc19f433191c6 0x1c6c4c443399126 0xce22dccb870a6f)) (q (w 0xcc6474833117e6 0x21043d686031805 0x21840a6814f1412 0xcc40d388e717ee) (w 0x173c58588448663 0x239c43083311126 0x20120d3c5c7034e 0x26c403943318466)))) (q (q (q (w 0x23c33b84f50d22 0x54c02387f111b6 0x50c1098109023a 0x30c06380c51296) (w 0xaec15f82ff0daa 0x1a4454881b0fa2 0x2612047c23306b2 0x1c9c350893d13ee)) (q (w 0x13b43c4852711d2 0x172443d863711c6 0x50c06880ef135a 0x232457f88db023a) (w 0x52c3d6845700de 0x23c0a2857f0fe2 0x21840c283590466 0x23e5fb8069108a))) (q (q (w 0x3164fa86c30439 0x13fc2d68be311d1 0x1d6c29385e109da 0x8d422b80c50e4e) (w 0x1fc4061814f0f5a 0x31608e81490286 0x115c29384f517b1 0x31446d8baf12b6)) (q (w 0x6145fb808f1126 0x23e034884510c2 0x212a062cc570d41 0x21840c28893187a) (w 0x31e047814f108a 0x85c35989af1311 0x23c06387ad046a 0x23e4228861030a))))))) (q (q (q (q (q (w 0x10d4063c5ad12b1 0x126c1e484c68427 0x84c381864518ea 0x31a458981af0372) (w 0xcf43d682271a6a 0x237c0a7814d0f0e 0x2fdc04788e1034e 0x49c03780908427)) (q (w 0x287c4c988c90d26 0x1eb422b85cd17f2 0x1f440a2814b0fe2 0x224c42282330662) (w 0x23c47088610426 0x306c402818a811f 0x2752048c8450466 0x2fcc449412789e6))) (q (q (w 0x23a45fc893d0122 0x9da047c861011e 0x115c2934091816e 0xadc4f788448317) (w 0x25fc5f14213811e 0x1eb422b80c717ee 0x84c4498bb7029e 0x325414d40c7908a)) (q (w 0x21145db868a8427 0x23c15b8ad8843b 0x23a447081a711ca 0x2edc4224339818e) (w 0x77412488e28793 0x239c17582e51632 0x69c1e48c2f0672 0x237c430818511c2)))) (q (q (q (w 0x31c474808f108a 0x69e10e80c797ee 0x218418982530425 0x31c5fb808f056e) (w 0x23c1b281a70386 0x31c4f78892818f 0x23e422808f056e 0x2322063c71b1395)) (q (w 0x336404741a7968a 0x84e19e8b74811f 0xa2c2358ab31631 0x31aa10ec1d70d2e) (w 0x8f41e3424982e6 0xce6162896885d7 0xbda1b2c23113e1 0xf7c35e43c7829a))) (q (q (w 0x18043588adc8793 0x2d4242449b862a 0x15da321c49509ba 0x2f9c32e4577948a) (w 0x100620083e28cbb 0x1baa33bcc9b0f39 0x9da221c4470886 0x1e32223c47d08f6)) (q (w 0x13fc4c94691937e 0x1ace11e89f08d27 0x197235ecb6712a9 0x173c011465d864a) (w 0x1cee65685968e07 0x1d6e44482c110e5 0x30ca3ceca1f0651 0x13923e8c94703c6))))) (q (q (q (q (w 0x97457147958f2a 0x1e5c16287b89037 0x19642488612858b 0x2e1c3bf83250cba) (w 0x20765688ba08c27 0x221c48a81cd0d15 0x47c62083fa9097 0x20745a9411f8016)) (q (w 0xee01d80f6903b 0xc5a07bc3471a51 0x182430c3470212 0x22ae18b8c6900b6) (w 0xef246fc3471795 0x112437143bd83c6 0x239624c899c8dc7 0x2362473c2bf053d))) (q (q (w 0x2a7c2754907840a 0x94c28d491589ce 0x22bc51384ea8a37 0x1b4c38c852f0a36) (w 0x2d1445385cd0b92 0xdec13786e90186 0x162c136816106f2 0x18ae3158d028a37)) (q (w 0x121c374c4930c8d 0x2bf4253495b955a 0x25a63c789e90f3e 0x8924bfc2331669) (w 0x312a114c229160e 0x7fc0f449f7873e 0x307c4494a098132 0x146a54dc89f148b)))) (q (q (q (w 0x4ac478451b81c2 0x81c423412b91e6 0x2144422884f109a 0x21161188a40840f) (w 0x10f418e805d1155 0x257c075843f16a6 0x21400781470f3e 0x14a2423cb870daa)) (q (w 0xc5c02e843d087e 0xf5c54d89f1063a 0x25544f489af108e 0x17c08c80850f1e) (w 0xaa415280c304ca 0x146c001810304de 0x10fc4af484d81ca 0x2a6c1eb89f0909f))) (q (q (w 0x22ac18e805f108e 0x994427843d00ba 0x192c0798085001e 0xaa42e88207109a) (w 0xa94129826f0186 0x3ce072851b0006 0x3cc103c70d12a9 0x17e02f832881e7)) (q (w 0x33da079c5cd01e5 0x211e28d8119054a 0x9b409f82290ba5 0x3c15482a504ca) (w 0x146c00188471842 0x4fe072826f0a7a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139531660124495928),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,107212048482320),(15,10847144907794660253719),(16,103375185313601849316196424),(17,136354878382214),(29,65289410679054060817121415),(32,4056972195766900522854823616430215),(36,117660630597718),(40,9187573052623585460403),(41,986406528176316550),(44,1094478076094898315),(47,12953510062),(48,873799495061913738),(49,1116995522328051832),(51,1089992620221554834),(53,1053939631262097546),(54,103916131229862),(61,788223404620783751),(71,14362787926),(72,1089987120515678387),(75,481918149437308975),(77,6973639411135840378894),(79,562985691509047338),(80,842273747041992851),(85,954879131560116373),(86,13825679441),(98,626472924476817982466171535513),(99,3375183),(117,981890282352779328),(118,11585118260682304167978),(121,616564869768279596783333957783),(123,1139540462795186333),(125,824243403734728790),(127,122407096840672632358789126),(128,990912328102002771),(129,1035947225669755014),(134,193520154042397),(135,68915671624569631903293579),(136,1139531116342124698),(143,8634062628076712738963),(145,532370438769445160685260710023),(146,6899906536318566621334),(147,193522435842127),(148,1117020816129319062),(149,916148777717326163483845935154),(151,15705333967),(159,5050899416164024139421294355964055),(168,69520134534379144305860742),(172,2028404386284037923462673126735878),(174,873790146729820294),(175,873792345753075846),(176,873796743799586950),(177,124804368777350),(178,14905419600110310195234),(179,873791246241448070),(180,873793445264703622),(181,873797843311214726),(188,1026919682631073959),(197,23623073809),(198,1914089222441812010),(204,9187577528183787217046),(206,819750800968704134),(207,9335174031210079281335),(208,1035923583082487942),(209,41874576557865098696580131602163679366),(210,1035927981531652230),(211,14362984534),(217,16376553667),(222,15638143161),(223,128103306305670),(226,9335174031210683580598),(227,2170465435547780508135207559380998),(233,2150183021712667094620374800023562),(234,10994736881380184383498),(236,4929100957977402469016370397888576),(242,837765199746654346),(243,15906685155),(244,1053937981860438154),(245,1053944578930204810),(246,1053944579064422538),(258,183623744045070),(259,343),(261,13577731485333833187375),(264,12322888959833657188366),(265,1139531115201519794),(270,42041744289246902463391488030109196459),(278,120410617757883),(284,8929066404873044705419),(292,1139547610627408053),(294,22199165617246654666798821398578661615708828483723),(295,105564995960976),(296,13825605713),(298,837768498281513018),(301,11437247068317056942099),(305,1094498968963309715),(314,950361788171845811),(315,1089971177462849682),(316,1089973376486105234),(317,37782879880563536007921681),(318,11437499272096421175334),(319,1540294300586926102),(324,70726772624412777812230184),(339,4665484109443757495728421985124487),(341,103371644061172647355605014),(344,932356183070220359),(349,1441187618577834009),(353,463901001343385614),(354,9150269686871960772624),(360,76472970648196653763477643),(361,544759813611972031365770264710),(362,824258249557745814),(364,4237642543515028428393852107909265964690407458),(365,7158178974346951868550),(369,7121285487298574753916),(371,1121529912375025817),(372,15089887040847405711394),(373,1657393389530259473),(375,1121530463137374361),(377,1116998273120780440),(379,1116994424628682904),(383,2398324453952576495638),(384,1540294300586926150),(387,968376736504135827),(403,517964540790104090),(404,1425454),(405,96722551936191447609761817),(407,463901001410535438),(408,35737819275289),(412,66528238559257),(415,1892398),(421,7084337940011500634262),(422,8120705080),(423,9335174031210683146397),(424,1135012671898730652),(425,76473561164692741804105885),(426,75263602093181566745804848),(434,35738154819601),(435,8486470663288824971407),(436,76171514204267911373545639),(438,80273610948675),(448,138553096405056),(449,599232499111769452597506064552),(461,56826586155609843818239467277732888582),(465,15369625702),(466,8121024568),(467,57180779315248),(468,7674777890850203615367),(469,842258351731556380),(472,1581239),(475,1035945575865450695),(476,5050891987919620723782104919621766),(477,599232500292500697545736077446),(478,129205234262155),(483,1116998822876594349),(484,486447589735653418),(485,9187514494831434080406),(486,136903225057464),(488,2398346971951317467174),(490,139102919409821),(491,105562780344367),(497,12175256455500821782538),(498,76473745663672971553325268),(501,120410684416142),(503,1035907085977919535),(504,1058466323049865370),(508,995415378242396298),(509,8634062630277010899082),(510,1053962173263995018),(511,28790456400),(512,12175256457150223441930),(513,1630361895557636173),(517,134706416558269),(518,297137347494716228791800496162),(526,118209849516210),(528,1139547611231699154),(532,3210102807980673679430),(533,1504246261309063182),(534,1504246261309030414),(535,1504245711217672206),(537,2821362810461798635241289924951682925940785288),(538,9335169527061367193780),(539,864790096045736000),(544,193520154042445),(545,15052993570294656000066),(547,8080642294215360282803),(556,2398324453402820681750),(558,1099011912761753775),(560,136351186878542),(562,8929061902373466005673),(564,134702725243050),(565,76473708765685620539818156),(567,12470404365078758055954),(568,130305953980587),(572,76472970792323388859236499),(577,42041886293353041494925658299154677960),(578,981902380739747986),(579,1089988771796639890),(580,1089990970819895442),(581,1089990970954113170),(582,76473192009122789901680778),(583,921139219441970303187357696050),(589,601707171555927807610074914994),(594,188022327492678),(595,188022327492630),(596,188022327394326),(597,1540278906820018198),(600,481935743771074586),(615,58639839069354977142194310),(617,1558296054712647754),(618,12765664863547799822362),(619,1558296054712582170),(620,1558295504352788506),(623,8154397743114857177230),(628,9298276039463033053394),(637,76171477315281164759916679),(638,14942425704639981224002),(640,68727262240828),(642,8412701696994047139994),(646,9335079443521531822237),(650,626456299680560257235109888134),(651,12987642848257789526103),(652,753743),(653,842273747645948042),(654,12765628834750780792858),(655,12322906976431257542726),(656,1121523865128444088),(657,1117012562409136157),(658,2883676),(659,23623073872),(660,2883664),(661,864787345521631296),(664,194620672491619),(665,194621209362531),(666,194621209395299),(667,3375121),(668,63779392602162),(669,8929210537655118815371),(670,16242262243),(676,124806650757288),(683,1139544311153000629),(688,75264635376620353927921863),(689,69521167570066619963170950),(690,968376736571383955),(699,7018312956572696246457826399485978),(700,42041886290877463574036334810712522936),(703,102814606057614),(705,136355080093896),(706,128108541313192),(707,136355079848104),(709,100615448510550),(712,9150621001733594791992),(716,626472924439766858985140256943),(717,864793943195304000),(724,111829881547431942942285874),(725,1090000867967975594),(731,745501),(732,17),(733,2515288693821595256373964144181282),(737,130307833036972),(738,138554371711148),(746,8486466149785069477952),(750,986399379404021782),(761,968374536943911051),(767,1094498969097773234),(770,1035913683048046683),(771,138549002207256),(772,963870386017198219),(773,102816753819818),(775,8966153571994233585811),(776,68727262240860),(777,921065172587917929112461074484),(778,4575337528513956446274),(779,10884029392041627942946),(782,108202698242195238399959087),(787,8929174493463661822102),(788,1117027414004367540),(789,5111783781060832648657714348974232),(790,1135043461982617780),(793,347),(794,599229175598801197092744413318),(795,120960977592459),(796,73148683042805687247913099),(800,13355929156955920621615),(801,121510397894811),(808,599229174639565999459250823302),(811,37783211989518006096617498),(813,1032515441575152628214060523546),(814,563009333223759931),(815,5132029044302060292531397067882630),(822,128106997809320),(823,8486466157489234174016),(824,14351864145614343323654),(825,2089335797133173826439968242941962),(826,14499438098204019736582),(827,3948067152569081397327),(828,14315123789751604543522),(829,14942159955973048975366),(830,15089733908562725388294),(831,981897978128842833),(832,76473487157030168680571050),(833,995415378779332754),(834,1121530463070650568),(835,986406528444915883),(836,3547451),(837,26391433527334),(838,138553096110173),(840,315),(841,8389263389),(842,76473560948512811589664939),(843,1139544861848338604),(844,14647165183078376472610),(845,14794739135668052885538),(846,12064621030353373036610),(847,3187043),(848,1139547611231617208),(849,35738154885145),(850,1139539362880913579),(851,130307833036971),(853,1049465171444301974),(854,139104597278893),(855,833262149740863630),(856,133605830647955),(857,4362567697),(858,58033752472213224987942950),(859,118209782169742),(860,64986662719836433367130265),(861,968389380350853254),(862,5839044630),(863,129361814882671981649944602),(864,1558295504352665629),(865,3547447),(866,8929206034605582499975),(867,8634112159971199967296),(868,1089990971020664967),(869,73450730012249808406995078),(870,96217066496016),(872,563016481593065532),(873,1035908187906162790),(876,7932942225992777425031),(879,468418346074177583),(880,3187015),(881,66527366340664),(882,3318091),(883,14942313105852063088706),(884,1121530461929758904),(885,15052993570294320398402),(886,702641815480746012),(887,121510666248348),(888,972895730502393991),(889,12212194965348715659298),(890,1116972981198831736),(892,3383631),(893,1139531114798727325),(894,481935193277063182),(895,3514703),(897,136351724200070),(899,3383639),(900,76171514204267911373553831),(901,96217603424391),(902,3514711),(904,73450729886136376067539078),(905,777502512753720606170252984367),(906,534855082268526168386226962446),(907,3514715),(908,1053922586415644778),(913,3023201),(914,614076294750996169974489481358),(916,117660227076154),(919,118209245298823),(920,968374534997622918),(921,3449191),(922,1035929630799093894),(923,968374537145409671),(924,950362337122140307),(925,58830449360938),(926,3383659),(927,968374534997680271),(928,73146948904731627220058258),(929,968379483135492160),(931,510089935692546072168654520454),(934,125903880405126),(936,626468388938756412872705859722),(937,626468390119366052937771147402),(938,68726658236496),(939,9187568539678377894089),(940,1099011914909311159),(941,9150449853946866901047),(942,1139547611231781052),(943,8486321992267675230262),(944,3449203),(945,8966104026349072146571),(946,842274847292006575),(947,1139513522210095274),(949,1504245711217238030),(951,15705358563),(952,207263780880406),(953,9298280542513306992820),(954,1121530463070388391),(955,409871001766641678),(956,1657391190574424112),(957,1859759),(958,8634067138824709456011),(960,1035948324442980491),(961,1024029),(962,13577348633185682464815),(963,1139516821147680944),(964,68726658039856),(965,1139547610761617589),(966,416),(967,420),(968,424),(969,517970588104056911),(970,9150688562879261024410),(973,1896078671618916402),(974,11677474876),(975,92),(979,9335174003719671251113),(981,114857251076358489888112700),(984,4362534960),(992,14497276099),(993,599229175598796675348692066443),(994,1116992773347090489),(1000,73148682898672904771354763),(1002,8486430116046624153744),(1008,75264044968212307621019794),(1009,255041945181199821217651351566),(1014,8486326530506415587471),(1025,626472924550667999259517182118),(1026,35737819283481),(1028,819735405792378934),(1030,837749804301860922),(1032,981902926401323098),(1033,1026919683100868776),(1034,1441187618846343197),(1036,927821796849270862),(1037,517946396431958042),(1038,486432194827878447),(1039,981864992377716826),(1041,481935743771099215),(1043,9335174031210347634857),(1045,8633923006042299809964),(1047,517972787932479526),(1049,74960559017599351705911430),(1051,1135006073687965820),(1052,134704335896755),(1053,69521315270132644193656966),(1056,626472622282283582506277453976),(1057,1121521114201645228),(1058,562985690703568913),(1060,9298212923638247186507),(1061,73148646000643767215185958),(1063,209),(1065,8966085996559346000006),(1066,1094502817254269082),(1072,139100771664029),(1075,1094503367748239538),(1085,8929210537655454359691),(1113,8080642281020952273050),(1117,7896026203352466571403),(1122,129207382007947),(1135,139100771729565),(1138,76473561097148644541825180),(1139,11437274089914821189654),(1149,1035926881885814886),(1153,15369650290),(1155,12323560061602097610766),(1157,968376736503939206),(1162,9298145413631751454874),(1168,601708682971479263127449272524),(1169,13429788191944845393964),(1170,102816686727315),(1171,105564794388529),(1172,1504246261309063238),(1173,8929215044004330725581),(1174,1121522214183026840),(1175,133603750527158),(1176,136904567341208),(1177,113809789468807),(1178,1135022565288525917),(1179,11142189240628413808657),(1180,113261912137782),(1181,103366643605651),(1182,3547457),(1183,3449209),(1184,118211392782471),(1185,119311374590104),(1186,119861331779735),(1187,129205167079563),(1188,1116998272919207993),(1189,3383599),(1190,8966176068551893532811),(1191,1040449725517127830),(1192,66528238764088),(1193,206716307144807),(1194,428),(1195,118761685377159),(1196,7248150545),(1197,623997044361290687221790572690),(1198,968380584526274698),(1199,80),(1200,1026942225639629000),(1201,8634067138824709456076),(1202,126453501706321),(1203,102265117949968),(1204,120406858719254),(1205,3481959),(1206,9298276039463033012434),(1207,8486326530506415587462),(1208,100954604024655382099607599),(1209,13825605724),(1210,1094495670428688586),(1211,28790456399),(1212,6979977264),(1213,66527366348848),(1214,8412670175645416308881),(1215,13577366647032892629039),(1216,11142297321521979711530),(1217,1094478076094898346),(1218,175926222979119),(1219,133603280773267),(1220,2883601),(1221,1139547610359202005),(1222,11142315338119512449038),(1223,8965991420966902775942),(1224,11806479192865622130736),(1225,753744),(1226,44131105699797614385815567),(1227,1089998115900416135),(1228,2434178864865653283477311055216692),(1229,139104596893867),(1230,9335151499467107565724),(1231,119860592590929),(1232,1121523864993988761),(1233,1139547611231568050),(1234,851266649557827642),(1235,869297544769192109),(1236,8412701700842472407194),(1237,139104060121269),(1238,963850593868234838),(1239,3514721),(1240,414374600789917743),(1241,37782289530702285125312529),(1242,3481935),(1243,13356005718149586182223),(1244,3449143),(1245,5132053817913626334644123978662043),(1246,221),(1247,3416379),(1248,76472970675220451356410024),(1249,1134987379708313724),(1250,864771402066083904),(1251,977386684672082064),(1252,74960485185570012660121622),(1253,2883663),(1254,3481903),(1255,1540278906819895321),(1256,486432744583692336),(1257,193520221216785),(1258,23623073871),(1259,105558351282222),(1260,1067450430144184464),(1261,14765744323),(1262,76473745663674068514472104),(1263,9298276039463032750258),(1264,118211594018951),(1265,73146875099735434166681735),(1266,968391031765778567),(1267,16980418780),(1268,3449175),(1269,136903694680169),(1270,10334953487),(1271,4362534959),(1272,4362567728),(1273,120410617364573),(1274,3547439),(1275,103367400792108542871592982),(1276,1040432131183337622),(1277,9335079443522806939842),(1278,47834125090838),(1279,1441187618913452079),(1280,3416445),(1281,14832746689),(1282,13208386729564038815782),(1283,1121496924475826326),(1284,4746598883509989897574609851596936),(1285,14315123807345938333762),(1286,133606032556210),(1287,16980418748),(1288,16309330098),(1289,1139516821147631770),(1290,11807033199947460124720),(1291,9298086840439994327101),(1292,981886983818403975),(1293,50581897445424),(1294,120409073827982),(1295,4362567727),(1296,864771402401169472),(1297,7084252354570109820987),(1298,7932924192900087103622),(1299,102814740168794),(1300,96217603424395),(1301,102816082477195),(1302,14430003350),(1303,113811198787734),(1304,1139547611231699122),(1305,103366642786331),(1306,2398346971951317434382),(1307,1139547611231748280),(1308,1139547611231748312),(1309,990912328639307915),(1310,8929260079443331440723),(1311,1134992872366907451),(1312,68723839205405),(1313,8486340029205837258813),(1314,103371201321342812893478934),(1315,74960522106096258035064984),(1316,9298212941231439749181),(1317,990912328303599755),(1318,106115086557238),(1319,8486322008206566809616),(1320,601709588411321238805166506118),(1321,16711983288),(1322,62266764079616408204984367),(1323,3481969),(1324,927827294809628700),(1325,183623744012302),(1326,35737886384145),(1327,74055635513298410416554126),(1328,1094478076094881946),(1329,69521167655632812249342086),(1330,873798944500670602),(1331,9298086840444423741521),(1332,8486484158686758821927),(1333,101167351849095),(1334,1135043460975263849),(1335,9298280542513307254996),(1336,1094477526070509718),(1337,102816753819802),(1338,73147133372170714242826386),(1339,4612167954170353557551),(1340,968376735967191175),(1341,1094477526070542490),(1342,1099011915244781735),(1343,3416435),(1344,7158165463547801387146),(1345,1121523862846480534),(1346,7158178969948368552070),(1347,1117021365884239977),(1348,43985767317574),(1349,9150639008432972570679),(1350,9335169500120178032760),(1351,101167351947411),(1352,100615649910926),(1353,13651153631026661179442),(1354,13087727702),(1355,138550679658550),(1356,13355924648408021327914),(1357,103372086783084849256726550),(1358,23624130639),(1360,3394556729670939041817),(1361,465521978879489530049099808910),(1362,13651113095330339184727),(1363,1040455772025438313),(1364,8412557571359201657000),(1365,66524816007216),(1367,120960977617083),(1368,9150404784419448447030),(1369,1121502422705234089),(1370,9335147005211651268781),(1371,1099011914909573335),(1372,15436898479),(1373,1058466323049701515),(1374,1693419988129865753),(1375,68916852234211894783967389),(1376,13208332681418425950255),(1377,7933036814230610911367),(1378,118207634554904),(1379,842273747041968275),(1380,1094477526137757831),(1381,1441218405574565936),(1382,1657391190238421009),(1383,68915671629080378624761991),(1385,869297544030929050),(1386,2028448958775171461897076169121826),(1387,105565264421038),(1388,68727597850680),(1389,30790016974870),(1391,626472622319213121990771024044),(1392,1035937327380496551),(1393,32438948806682),(1394,5132066197314093011453614564507799),(1395,846779546565165203),(1396,139100838338653),(1397,63779392733266),(1398,3481963),(1399,68726658187306),(1400,120410617364555),(1401,68723839295535),(1402,544992184123121689),(1403,11585073225236054728730),(1404,9150404801458388541468),(1405,3416427),(1406,120406858768467),(1407,6107562013),(1408,35738087718941),(1409,69823878640316744065187990),(1410,139102986403949),(1412,120409074057386),(1413,66524816007215),(1414,517946946456313882),(1415,599233709255209296722970951818),(1416,9003105611335123452051),(1418,846779546028318867),(1419,14698438810),(1420,1026919682631098536),(1421,927840490828922958),(1422,113809252540462),(1423,8633918497494601515146),(1424,1139544860908855483),(1425,1711436585058926652),(1426,139104060383445),(1427,8121016376),(1428,23623344157),(1429,7084387452663326171179),(1430,113810661916807),(1431,118211594215559),(1432,8486430115490425069607),(1433,1094495120404332698),(1434,1657393389530382384),(1435,1139544861982597307),(1436,936862535503896711),(1437,968389382498336903),(1438,120410617782426),(1439,120410952851598),(1440,8633913996085943459883),(1441,8043483057952845250653),(1442,79),(1443,8966144560948835467414),(1444,3367548648892260790728930442054176270729756678),(1445,8486186851289478258712),(1446,1116998273120706712),(1447,9039899997201130422428),(1448,65289927305004256930644102),(1449,175926223011887),(1450,1135026962529230929),(1451,1139539913039519898),(1452,133605831188693),(1453,1094498968963555482),(1454,1121530462063894697),(1455,136905573990569),(1456,106115020234926),(1457,16711983320),(1458,1094498968359362743),(1460,972895730905047175),(1461,136904768463029),(1462,68725584314442),(1463,13356005718149585920047),(1465,133605831123122),(1466,120409141239986),(1467,1630371791766306890),(1468,542274261241364605049249054859),(1469,202317388111945),(1470,193522435842065),(1471,102815746965565),(1472,138555110088899),(1473,3514448),(1474,124806113878154),(1475,413),(1476,8966176069101918019757),(1477,1024091),(1478,113809789468811),(1479,7969961822627082592394),(1480,828762947891437703),(1481,411078048925822023393198867443441444667426),(1482,599232499111764944048062873734),(1483,69521167655635012883234963),(1484,118761685926023),(1485,69521204589670402503540930),(1486,616568195199772287998140530830),(1487,109413756493959),(1488,1657384041802375215),(1489,123617277192009961460531234),(1490,8486331036855090659496),(1491,60486364449180741304786930597185814571),(1492,4362567736),(1493,1612355193965133894),(1494,297137347494716231541116469282),(1496,8389353552),(1497,1089933789302071357),(1498,1139547611231781084),(1500,2434178864865468816027776591470626),(1501,15053106169082238533698),(1502,1121530461929537689),(1503,986403780672577675),(1504,1139544861848600780),(1505,62266099870727869073277062),(1506,1040432681274515591),(1507,101167352135815),(1508,95667175825457),(1510,6863017558368784269427),(1511,124806851911818),(1512,411078048925814595148352666896638757109794),(1513,1540364127829712963),(1514,1053937981860438159),(1515,1058466873409659027),(1517,130872972157190267312922638),(1518,145657470096019569166547312004427082432546),(1519,113811198754843),(1520,133603012305043),(1521,1139540462862344379),(1522,1139531665762771132),(1523,381),(1524,2941275),(1526,8966135553199758000274),(1527,8388845585),(1528,12684107824),(1530,120960977551547),(1532,432),(1533,1657393389530579024),(1534,626472924144776597936163848386),(1535,626472924218563573681246240962),(1536,11878801464),(1538,1035943925054292115),(1539,1139547611231649980),(1540,128658297176111),(1541,133054732320849),(1543,1711436585663029340),(1544,481917599077490714),(1545,8929206035155875692742),(1546,1139544311555875029),(1547,972895730301067417),(1548,1139544311555596466),(1549,1441220604597755933),(1550,105562847576092),(1553,12765664862997775466522),(1554,231453036789782),(1555,14362878038),(1556,9150620954450769600583),(1557,1360182748199043086),(1558,1139516821147566234),(1559,8929070911222122463402),(1560,1139513521673158810),(1562,8929066404872709161106),(1563,1139544311555645621),(1564,7084369463005371957271),(1565,1139544861915447469),(1567,76169411027718040785748122),(1568,1053958323832209555),(1569,73148646126798443791212718),(1570,108211921663782136115421222),(1571,9335079424828693086347),(1572,1094477526137757862),(1574,8929061901822569136274),(1575,1360122824748220430),(1576,9187505488733838868674),(1577,1040450275608289415),(1578,1360122824748253222),(1579,9187505488733100589209),(1580,4125806661722910743014263376384913609589063714),(1581,9335174031210683621558),(1582,1441220604597854264),(1583,1441220604597854256),(1584,1089973376687325319),(1585,616564265785070719723181252782),(1586,1139539913106481325),(1587,1139547609687875765),(1588,8929070911221921120426),(1590,76473561128674390548431036),(1591,371),(1592,369),(1593,842273746773524627),(1594,1089998668676251814),(1595,2150183023526277184971203076702218),(1596,9150512907648506642489),(1597,1630433364417462314),(1598,626472924476854024459007885506),(1599,11585037196439035723823),(1600,130306826453197),(1601,1657384041869484049),(1602,120409141239978),(1603,68723839295536),(1604,1094478076094898330),(1605,1657393389530579023),(1606,1121529911972421813),(1607,1932092074401251350),(1608,1121530463204868153),(1609,100066094661648),(1610,311),(1611,15089887047994768236578),(1612,1139516821147631786),(1613,335),(1616,1121529913046393045),(1617,579420622632305915048553037976),(1618,1094478076094660755),(1619,1089990971155439762),(1620,626472924476817976968210743453),(1621,76473745605103084304244904),(1624,66196621656182437750923407),(1625,9150404794861318774800),(1626,1000292125770471208420668547106),(1627,14020088505352482938909),(1629,1139547610627350707),(1630,1441187618846318617),(1631,102816485294234),(1634,133605831155925),(1635,981904030141407378),(1638,1094478076094881962),(1639,842273196279382070),(1641,12684107823),(1643,103366643761299),(1645,1360178899908419598),(1646,1121523865061097589),(1648,1103514961828012178),(1649,1950085030084952078),(1650,108202661326189092844003375),(1651,9298023808193931870364),(1654,6899906535768877908119),(1655,981870490338172944),(1656,873796744135131270),(1658,14020088509751536091181),(1660,8486470663288824971398),(1663,1094498968963571890),(1664,1094498968963571893),(1665,9187577548526832779416),(1666,75264192524147749270519960),(1667,7158165463545855164550),(1668,73450582456316567458594962),(1669,7600923328665922953231),(1670,486439342593024047),(1671,1135026962529230864),(1674,73450287285873046319087750),(1675,2535548816574497813508442351271970),(1676,1103507265045233832),(1680,8634098644228005576842),(1683,108203104088588605979025455),(1684,1139540462795194525),(1685,1135035763588415581),(1687,69521167673662056447795350),(1688,9150639005135377129515),(1689,1139544861848379573),(1690,99517682008208),(1691,927820693310414895),(1692,76473745668169972097417368),(1693,76473745533047689356681368),(1696,1135020366264770638),(1697,4746623651983399795855580090941575),(1698,8043708236831480209423),(1700,1135035762783133774),(1701,128107668955304),(1702,626472924476808980763803721880),(1704,9298212957725321977899),(1705,1139544861915488429),(1706,9150553451042148909206),(1709,8523269561548874596490)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577436 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43c114c68d0f3d 0xee4623881303b6 0x14f407280030ba6 0x994154851b01e6) (w 0x21840a9410f84de 0x204c0dc82450ee6 0x89426782038406 0x4fc08781df0106)) (q (w 0xaa4152826504de 0x464069800f0006 0x1922079c0f30a36 0x153c1ca854b098e) (w 0x39415280f3071e 0x119c09540f381a6 0xaac465410f8bde 0x91650f88908257))) (q (q (w 0xaae1948cd30779 0xaac4aa870d1535 0x9bc07985cb00be 0x17e28d80e50186) (w 0x18e41528a53027d 0x9bc072887b0232 0x2aba079c51b00be 0xee4623895b0c56)) (q (w 0x9941368a530f02 0x34c00182a9054a 0x14ec08c86390a7a 0x17c13780e510f6) (w 0x80c5bc413f8a36 0x1f0c0798a53027e 0x46402f86350616 0x9b413780e501a6)))) (q (q (q (w 0x146c00182a504ca 0x3ce24b848880bf 0x191a09fc2331145 0xb4a101cca701e6) (w 0x24c2155c0030242 0xb52169ca5305c2 0x113421642d584ce 0xee61e28bac871f)) (q (w 0x146e0d88a731631 0x2aba29dc0c90951 0x2ce4159454b8a26 0x93602e824c8bdf) (w 0x1a82315cc250f1d 0x17341c18a371a96 0x18e602f82b28c6b 0xebc23f80df0975))) (q (q (w 0xcc0188a70875f 0x2b1c0fe893a8c93 0x146c2a48a0c8ee7 0x6c41378a7b03fa) (w 0xdec5b24781851a 0x24ec3e1c15f02c6 0x2e145b248479306 0x2c56380b10ee6)) (q (w 0xad43c08c888ee7 0x1c423c0c26f055e 0x1e04358877b0ad2 0x9bc0028773056a) (w 0x196c08e88ca8ee7 0xd0c36b88d90fde 0xc742a4835d156a 0x22444c1860b0466))))) (q (q (q (q (w 0xca43b785c90b4a 0xadc1d8877b0ad2 0x9bc15a82af0362 0x2fb21aec78101f2) (w 0x18fc25c865b823a 0x1e043b9834509f6 0xa3c2a780070c92 0xad415781b10bf6)) (q (w 0x9bc32d44fb84de 0x18fc35c82f88cb7 0x2e242e9865b16d2 0x66c00384fb1306) (w 0xad40d887810ee6 0xabc2fd828f0a9e 0x4640ae44fb84de 0x1dcc1d884fb0ba7))) (q (q (w 0x2d941bd82b50f02 0x174a32dc26f06ba 0x2d941bd865b032e 0x9bc15a878106ba) (w 0x39468a435d8ee6 0x30fc08c811d01c2 0xec40b983450686 0x6821a1c77304de)) (q (w 0x1b40d9845d14fa 0x932149c16f0526 0x93653d826f128e 0x173c2e682450651) (w 0x1f0a122c31d0762 0x3452126ca7b049a 0x9141268119023a 0xec407080e50526)))) (q (q (q (w 0xd741a1877304de 0x1640708846848b 0x3152122c35d048a 0x2252126c2b502f6) (w 0x226c449889f0b52 0x315c01d4293913a 0x141c495403b85c2 0xd7608e88b28687)) (q (w 0x31b222ec1730d01 0xab22d4c38d0c46 0xaac68342ad8c72 0x174e00587528557) (w 0x47404380e10285 0xe5c62886f08c73 0x64c16f82ac8cb7 0x1ae649d81428d03))) (q (q (w 0xeaa378c059108d 0x142b143ab8232 0x1d4e002883a8ac7 0x2e3a2d4c3950b51) (w 0x140a847738f82 0x1df651d877c82a3 0x1d4241dc00310a5 0x1f045cd47518016)) (q (w 0x74e0ab81d2908f 0x126a328c1190ca1 0x2c3e8449b8bfe 0xee1c2803a8bff) (w 0x120a0fac1f5174d 0x78410e44838c76 0x16a61c485a8843b 0x32aa3e8c62f0045)))))) (q (q (q (q (q (w 0x37c5cb484d85ae 0xee06b803a90a7 0x120a06cc0d90795 0x34438543cb8c32) (w 0x1c2e2be876e8907 0x17f243dc14b0f45 0xcf418a8b210c86 0xd141a085489157)) (q (w 0x2fe09680be8a93 0x269a096c5490ccd 0x255c0b442f785ee 0x33d2459cbd500aa) (w 0x17a454c492b865a 0x26f4331493189b2 0x155a2a6c54f0a9a 0x283c4e043498692))) (q (q (w 0x5ec1564557867a 0x260e41c877492b7 0x8424d3c25112bd 0x2e0c36749c19936) (w 0x1ed44d988f08d9f 0x286a4d9cc7f1232 0x1e8c43e823109e6 0x8c636789b31116)) (q (w 0x1b3e4af8a670f3d 0x14e453f810f1479 0x158630d8560821f 0x26ce3e382cf1111) (w 0x283623f82730c01 0x23da51dcaf311b1 0x236448388499092 0x28f62258992920f)))) (q (q (q (w 0x204a533c4f30c21 0x28c46038bb50412 0x1d6e3ad885694e7 0x224444d86e31141) (w 0x301c1048bb48dc7 0x29f61608c5c94f7 0x23443e78af511ad 0x2a6e27988d89533)) (q (w 0x2a7e42f88050f9d 0x28fc3f383351115 0x2a6e54d88ca947f 0x13aa556c39f0949) (w 0x156a033c4e700ce 0x1a42ed843d0732 0x10fc1618981030a 0x46c08b89c4958f))) (q (q (w 0x12661380488237 0x21a4568c0c90fad 0x2242556caad094e 0x2fc01d4add8892) (w 0x2c1e5e489f0817f 0xc0c02581f103a5 0xadc20e41f1860a 0x1c465648710883b)) (q (w 0x219a589c223062d 0x219e138847f075e 0x2d9e03782350fc5 0x22744358acb122d) (w 0x1e444da842e9597 0x2d7e30c8b5e885f 0x2dc63f783231121 0x15da5bcc1cd11a5))))) (q (q (q (q (w 0x2c9c44d45778c66 0x1f4c15f88949707 0x2e3e5af89dc970b 0x17825cbc44d1905) (w 0x28cc29c4b9b8466 0x2f12519c467064e 0x2d1446b4ba785c2 0x1b2e00286ca975b)) (q (w 0x257c52c84f50cfd 0x1c4161467f8f3e 0x32c12d40718396 0x6b40d485588197) (w 0x2d8c14689dc8353 0x6b660386a116be 0xe245b98cc516a1 0x14bc44141cb88ea))) (q (q (w 0x1d7c435425b910a 0x1d7e0e68980851b 0x2dc25d843b19f1 0x50c26586c90636) (w 0x2e341dd443b8bca 0x1794364843b138a 0x30d221dc1430996 0x1c6c4ea4a598016)) (q (w 0x2340a38b8701d6 0x253a5a8c1431122 0x29644e28b510e72 0x132c2f286c90876) (w 0x173c531443b8286 0x10ec517852b0636 0x50c26585e50d92 0x253e2e68b508877)))) (q (q (q (w 0x88c19482c31136 0x1b2421d81c300aa 0x1a426585e510b2 0x77428d443b8286) (w 0x87c4a787348a37 0x1540af8565060e 0x179421d86c9111e 0x1dda21dc1430996)) (q (w 0x1c5465384bb0732 0x227444a83df09e6 0xc741eb827a8997 0x132c5fa865109da) (w 0x22640b682d11146 0x2274072878100d2 0x288401589c500ae 0x1cfc3d2852b0652))) (q (q (w 0x8a13dc6b70142 0x2aa44fd8b0316ba 0x4dc2058ce70546 0x22645fa86510636) (w 0xac0728781111e 0x228a205c6b700ae 0xeec265819505a2 0x28845c6827b0816)) (q (w 0x226401580a1138a 0x1adc03480e50f02 0x225422686fc8143 0x1e94510889d00d2) (w 0xb740a9427b8e7e 0x228c4d283451552 0x2282168c2fb1132 0x132e15b82df15b2))))))) (q (q (q (q (q (q (w 0x1b4445082e102a5 0x271402b8bf509da 0x132c55f89c712ae 0x9ec642831d05a2) (w 0x31cc15a82b30e7e 0x227c35b88990142 0x2712050c0e50f02 0x271c2d5895700ae)) (q (w 0x77418b8abf0412 0xaca13dc8991552 0x3da168c0e50996 0xf5c4ac81530b5a) (w 0x9ec16e82d11146 0xacc15a8781113e 0x1cfc3d2852b0652 0x3de35b80e518e6))) (q (q (w 0x3dc36485c70775 0x1adc6398a210846 0x2c0a07bc0e50f02 0x15c1dd85ab0412) (w 0xa8c51089c50846 0x10ec18d831704da 0x1e0444f8899112a 0x1adc07b802b01ca)) (q (w 0xef410485aa84f7 0x1adc02a80570816 0x9ec07b80e50f02 0x9b428d831a80af) (w 0xac02b89c50aca 0x15e35b889901ee 0x2f432d85090271 0x3d44e38493169a)))) (q (q (q (w 0x271445989e114d6 0x99418581ff0e7e 0x1a1c58f8bd504da 0x28402a843b112a) (w 0x1adc3c0889f00ae 0x156447889901ca 0x2884240811707e1 0x1d0c5a340579122)) (q (w 0x175421740a19132 0x13ac1ed80a10b8e 0x1d44e2811b0902 0x224a05ec06900f2) (w 0x171c44d40f79382 0x2f43d2806901ee 0x1d8c050405780ae 0x15c23d89e10236))) (q (q (w 0x1a41eb832e80af 0x21c19485c71136 0x13cc28c40a180f2 0xb7c53940bd912a) (w 0x2f44518b831142 0x18413385f7056e 0x278405088590fda 0xc4478899137a)) (q (w 0x15c01585c70052 0x3dc0028a21010e 0x1a403c8a210f4a 0x15e2e3889b000a) (w 0x349a050ca7b0359 0xcdc53040bd8ae2 0x46e19b8ccc81ef 0x46c40988270f4d))))) (q (q (q (q (w 0x15e20d6c6191156 0xb845c841ff8c32 0xa8e225895e84f7 0x1ab408e8b9d07b1) (w 0x13b4075834317fa 0x14a43cf88a3087e 0x51c59687e91652 0x1c6c03e888f1132)) (q (w 0xcc01783b1170e 0x22845418437004a 0x64c2b7802f0ae2 0x1e444b5817b140a) (w 0xbe1d8889d113e 0x3184499811d01d5 0x1e7c1d880e1028e 0x17242e6889b005e))) (q (q (w 0x24ca017c3b1138a 0xad41298c1101f2 0x176429442d181c2 0x2ce434583db0b2a) (w 0x21cc44e81cd02f6 0x2bb45c3871b13ae 0xb4421185c90f22 0x172444e89d710e6)) (q (w 0xcde1d88423048a 0x26a444a80fd1839 0x2dcc1298c1101f2 0xcdc22d843112fa) (w 0x17344eb889d0ede 0x21cc44788990b92 0xbc1d88423048a 0x2cd2017c3b1138a)))) (q (q (q (w 0x5ec16840fd87ae 0xec40e683d70d16 0xec444e887305a3 0xec44e2842313ae) (w 0xd0e0708932866f 0xd0a19bc5c9066d 0xcdc4e283d9823a 0xc9a205c3b1005e)) (q (w 0x3e4084842f81d6 0x91444f88950686 0x271420583b10846 0xec4449802f066e) (w 0xcde2118244805f 0x10140fc86f307c5 0x99417c44058a8a 0xad415980370376))) (q (q (w 0x282201bc3b1006a 0x2dfc50f406b80d6 0x1fe2132c32900d6 0x17ba205c913066a) (w 0x2f22018c43d0062 0x1401787b10ba2 0x350a21dc2b70006 0xf3e001838b079e)) (q (w 0xf3c2c186810b09 0x237222dc5c914d6 0x15044758901154a 0x173422d44938a8e) (w 0x23a222dc3d90876 0x132e3d687f1108a 0x308c47b8a410fe5 0x146e2e883288a13)))))) (q (q (q (q (q (w 0x1992087c10f0f19 0x11b426581c718f6 0x17c41a181090c06 0x6a418e82810bda) (w 0x238c52e8a1f0a5e 0x1eb447088a911b6 0xc002802f002e 0x1e44576896b0652)) (q (w 0x17443c68a7f0926 0x108c12283d90b9a 0xc401485ee802f 0xff45cd843f0063) (w 0x199c332841b0b5a 0xc745a9446d8006 0x1d3c5fc893d08da 0x191448f446d970e))) (q (q (w 0x10fc2f0897b0ca6 0x142420583db0062 0xd0c08480f9143e 0x5c087860308da) (w 0x2f24194843b08b6 0x1c5c0018005005e 0x17445c3874f12aa 0x108c12283d90b9a)) (q (w 0x5c4c487b6802f 0x108c1228955135e 0x5c1298bc6802f 0x1ec200bc5c90876) (w 0x51c3ff43439792 0xbc57a88f509ea 0x1e7c00b8003000a 0x1b9c65a443b87b2)))) (q (q (q (w 0x287c3c2834d08a6 0x1f743df87cb09de 0x1e7c203843b0fa6 0xc002802f12be) (w 0x29fc2498b870e9e 0xd3221dc3d90f1a 0x10ec48887d7059e 0xca40018005005e)) (q (w 0xcde00b814b066e 0x66c1d980e1006d 0x174400b807d066e 0xff426f8be4806f) (w 0x188c4be843d04ca 0x17241b48775068a 0xc002802f0012 0xf645cf801700fa))) (q (q (w 0xab456780251592 0x5e01b8681174a 0xbc012c9ef0651 0x5c15b8003000a) (w 0xb4c01b40178b9a 0x2b8a00bc5d1002e 0x4d401d40379aa2 0xee00483970a26)) (q (w 0x138c106831d0461 0x93c20a8419082e 0x10c41e6897d072e 0xca400483b1087e) (w 0xc2e481ed14a6 0x8340a2835080fb 0xc0f683b1049e 0x104c208814b002e))))) (q (q (q (q (w 0x186c03e80310b92 0x18d452981790e12 0x66c3ba88390516 0x64c06b82af04a6) (w 0x14017801704f6 0x4d617085d10006 0xff405f803b09c9 0x1f40188135072e)) (q (w 0x18d40bc87090c36 0x1dd412988390516 0x64c2e482af14a6 0x35c170827b0336) (w 0xc002802f0012 0x28fa018c5d1002e 0x8cc1aa403b8216 0x1f63488305110a))) (q (q (w 0xec03e80371115 0x26f4272403781f2 0xa2c1e78635006e 0x192c323866d1072) (w 0x5c0018005005e 0x94c53585c90652 0xde2e685d1174a 0x20e4272803b143d)) (q (w 0xf4c1d4864507fa 0x148201dc003079a 0xea03ec4c70cda 0x18d43cf84ed0716) (w 0x1f41e986450516 0xbc5358ba5006e 0xca400b8003000a 0xc42e685c90ba2)))) (q (q (q (w 0xc415b80248063 0x17440018005005e 0x64c16f8060804b 0x960018009004a) (w 0x278a018c1bd1ab5 0xadc4f74037800a 0xacc4c182ae8077 0x1862e680e71676)) (q (w 0xec5294025804a 0xd14283866880fb 0x2b3c1b48c510b82 0x2e945b480e70d8a) (w 0x5c3408ac9055a 0x1f401285cd0012 0x1744194820f0076 0xe041a980ea804b))) (q (q (w 0x18fc1f38411000e 0x18456182d705be 0x257c3cf82d1087e 0x12fc2e8832910e6) (w 0x2444c8b6918a2 0x22740018005005e 0x18601283b10b92 0x10fc22b8ac30f49)) (q (w 0x13ec362895f07ce 0x17442e4876f00c2 0x2da462880e70b9a 0xbc00483b11132) (w 0x960018005004a 0x2cea030c9890f49 0x2c43c0407d81ce 0x9bc5b28bed016a)))))))) (q (q (q (q (q (q (q (w 0x264c2ec865c817f 0x13a45cc40d7990e 0x38c06e86f4826b 0x1ed411e889c837b) (w 0x12f423a8846841b 0x2bcc4e24231871a 0x158425a424f9386 0x184a132cc51072e)) (q (w 0x325c2f3827b8eda 0x16bc0768593013e 0x2fe4344879115da 0x9ea168c3250a02) (w 0xae462e427b992e 0x179c4cc85de85a7 0x3b42c9809f05a2 0x1a243c88aed14ae))) (q (q (w 0xc94280849117f2 0xcde2d7865d080e 0x101c19b83c517b9 0x26443c485df057a) (w 0x2fe449e879114ae 0x197419285010922 0x173446b43378b5e 0xd4637f858f1252)) (q (w 0x19ec21680190951 0x133405183e308de 0x24441a885f116ee 0x20c437583c30ae6) (w 0x1c3437f89051182 0x29fc3c88aed12aa 0xc9428084910f1a 0x22240e885af0cba)))) (q (q (q (w 0x10320e8c7050dee 0x7441bf84030a5e 0x19743c88aed0bb6 0x22242d7827b192e) (w 0x8ec418823702ca 0x110c23041d1920a 0x97457b81d10eaa 0xb4464b827b0652)) (q (w 0x230441883370466 0x12445fc8689120a 0x16bc32e83250a02 0x24f41698889122e) (w 0x164a0e8c88917f2 0x2472168c15702b6 0x34d422b87870d26 0x5240a787fd0f6e))) (q (q (w 0xb4e1d88277050e 0x62c0a48c2d1269 0x1edc11a82150386 0x2fe44d789f5029e) (w 0x2dc0a1806912aa 0x21441698115015e 0xcde0c2890e85a7 0x62c1a8c14f0f6d)) (q (w 0x24721a9c955135e 0x13d427f88f30426 0x84c0a487fc8427 0x1eda109c2d306a6) (w 0x2352169c14f0546 0xd5616983538b92 0x8d42e683371095 0x23541aa83b110da))))) (q (q (q (q (w 0xd44428821305a6 0xb3c4f788508427 0xb4e3ed8213113e 0x5ec48e88030ccd) (w 0x317c436831d056e 0x20141b083631096 0x84c5fc893d113e 0xaaa17dc2fb10a2)) (q (w 0x1a2c01281c315ce 0xab45d0817b11aa 0x8cc27688bf1766 0x1e4452b831d113e) (w 0xd4a155c21310a2 0xaac44382fb168a 0x287c40282b710da 0x1f6c428823313de))) (q (q (w 0xb4c48d8213113e 0x2142155c79f09da 0x84c44f87db0662 0x221c4ad8c5485a7) (w 0x1bac174832103e6 0x13c44e684531236 0xb2c16782c709de 0x1e7c3c8895f056e)) (q (w 0x22f441689ef143e 0x84c44f88511202 0x21b415587db11e6 0x111437542ab85a6) (w 0x11043cf895f09de 0x1ff2163c955135e 0x52c15542cb828a 0x227c19a82ca859f)))) (q (q (q (w 0x1eda155c2ab0426 0x227c42882cf06ca 0xaae15582cb8426 0xc741558b051239) (w 0x1d3c5cd84ed0596 0x1edc22b8b871326 0x2144109889f059e 0xaae20485ba8427)) (q (w 0x1a4a165c4710cd1 0xa0c5d442cf8892 0xb4e64b8ba30a02 0x257c10985d11815) (w 0xec42cd80548427 0xbee4e5889080ab 0xec4198cb870e36 0xd461eb898c866f))) (q (q (w 0x25ac50285d70d15 0xec442043538f22 0xd9629789b686ab 0xda627784f11415) (w 0x84a1bfc1c50425 0x2b7c34b43a999fe 0xf1609e8b128767 0xd42e1838b076d)) (q (w 0x1ac424d816717c6 0x30dc2ab833d0622 0x30a44fe40358286 0x164401a80c312a2) (w 0x8940ef814f04a2 0x18640d881bb078a 0x23c34b85570c06 0xcf42e5836b056e)))))) (q (q (q (q (q (w 0x173c3bd8c370ba2 0x190c21040358762 0x17d459043b7980e 0xedc1e343c58c86) (w 0x1dec01a81d715a6 0xd619e836b0762 0x254a1dbc3b1078d 0x229c301839f0ee2)) (q (w 0x174406481b3116e 0xedc17187cd0b9e 0xdec42e84211186 0x23c1b5803506fa) (w 0xd619e864f0762 0x155c08d86210d29 0xcf401a8243047e 0xcf42e58696806b))) (q (q (w 0x46c10d84688237 0xeca08dc2430aae 0xdac2cc8c2f03c2 0xd419e83b10236) (w 0x46c0eb845c8237 0x43a01ac3b1006a 0x84c0a185cd0866 0x24ec0a7803d0e8e)) (q (w 0x1d0412980050026 0x76c047816d1426 0x18fc31e8a0f0c06 0xdac0b9843505da) (w 0x127c621833d03f6 0x7744cd820117c6 0xf601a83b108ba 0x11741008a0317c5)))) (q (q (q (w 0x1c3429d411b8762 0x28cc4aa87d310c6 0x144420a84df0732 0x4c408d813d023a) (w 0x180c0478213007a 0x266c5f1849f09da 0x5cc100843505da 0xec422e81fb06d6)) (q (w 0x1864523403d867a 0xcf41d8899b03f6 0x301c4ec8a468237 0x5b419e83b117c6) (w 0xd43c38247137a 0x1020f0c03d029a 0x1bbc0b185670ad2 0x321408c813d0276))) (q (q (w 0x4c466b816d029e 0x10846a9876f15a6 0x78417a8c070c32 0x46c5698313078a) (w 0x5cc0b6803d029a 0x6b201ec33d0762 0x1a5c62d81c50b3e 0x283c1d886190eba)) (q (w 0x2ea020c03d067a 0xa52053c4a1014e 0x126432640bb85ca 0x26743d381b50372) (w 0x2dd405380bb0aae 0x29e19e8149062a 0x1684326822d11c9 0x2443d381b50372))))) (q (q (q (q (w 0x5241d8855718d2 0x2ee19e8697166e 0xa1c3c3814f13b1 0x2cdc05380bb02de) (w 0x2ee1f88746814f 0x7a405d86ef1a09 0xc4400280130016 0x2ee24f8ce10122)) (q (w 0xe1c2e482a702bd 0x4ec28886ef0b8e 0x2dd44a38115027a 0x53c05d83151056) (w 0x6d40dc81af036e 0x127c2ab8c690f4e 0xec40a480a70c4a 0x10401e8035067a))) (q (q (w 0xf42ce882a814f 0x319c6348be3006a 0xcf402083b1014e 0x2c2ce81e88177) (w 0x319c63480bb19c2 0x1040538b2117c6 0xf401a833d0762 0x182c2ce86968083)) (q (w 0xf419e828f1356 0x29c5b08786814f 0x21452840a7806a 0x105c21e8089027a) (w 0x11ac2e183870822 0xd419e8be30b92 0x10405389bd007a 0x614162829e814f)))) (q (q (q (w 0x53c1d88a4d08ae 0x12a44b2870f0d86 0xca4053839913fa 0xec40478041006a) (w 0x2b343eb40a7829e 0x1e8205dc7dd0f2e 0x3244378869159a 0xca40538c710176)) (q (w 0xec40478041006a 0x1060a789a7029e 0x47464285c71945 0x5242e6867e814f) (w 0xf401a833d014e 0x5340a780410762 0xf61b38142806b 0x3462020c9ed0541))) (q (q (w 0x180410940a78a9e 0x4c619e882a8237 0x46a0acc1590605 0x6b622f852d0bd2) (w 0x84a0d7c6211a65 0x119c4e741b79346 0x7164de8bb48373 0x84a0f0c5cb0651)) (q (w 0x17ec10941fb93be 0x90e2268b66847f 0x91e48b86fd11e9 0xa5655b84470f29) (w 0x18a153c07f0285 0x2dc58442e3810e 0x112c12342e587f6 0xb8c034822305ca))))))) (q (q (q (q (q (q (w 0x1bd42e5808b11ae 0x1fc3dc8083010e 0xb8e3658212848f 0x7c2176ca170f55) (w 0x6ae0d5825d0572 0x2cc20f8c9951031 0x1e7a17aca4f00de 0x84a19cc33915d2)) (q (w 0x179413c436788f6 0x99e133821284f3 0x84a135c26b0425 0x17f4109436b8bf2) (w 0xece2f2862886fb 0x14f21dbc98f0425 0x17dc10943c58bca 0x9de2f28276878f))) (q (q (w 0x84a1e6c5e50911 0x187c10943cf8c32 0xf6623a821287a7 0x121a1f1c4770425) (w 0x179424543f18bca 0x101e24082128807 0x84a209c47f0425 0x9bc10944198bea)) (q (w 0x10c630d821284df 0x84a139c2730425 0x261c109427184e2 0x10d659982128867) (w 0x84a21dc5e514dd 0x25b4109444196b6 0x11164a682128887 0x84a223cbb50425)))) (q (q (q (w 0x1794609445b94e2 0x11a660a821288c3 0x84a235cbe10425 0x3284109446d96b2) (w 0x11d62f2899688df 0x1d5a23bccc50425 0x3424109447b8bca 0x12062f28b9488ff)) (q (w 0x3132243cd010425 0x67c10944898bca 0x122e2f28a74833f 0x84a11cc5e50471) (w 0x179438444999376 0x127e65282128937 0x84a250ca310425 0x2adc10941d983b2))) (q (q (w 0x12d656482128953 0x84a25ec7590425 0x1d7410944c79892 0x13362f28a5e8997) (w 0x84a271cc190425 0x28dc10944e99702 0x13ee646821289e3 0x84a284cc7d0425)) (q (w 0x215410945219712 0x14f65a382128a77 0x84a2a7cc370425 0x17942d545619622) (w 0x159e60382128acb 0x84a2b9c6a10425 0x2fb410945799952 0x161662d82128b07))))) (q (q (q (q (w 0xe0a2c7c5e518d1 0x17945e943838bca 0x16666a682128b23 0x84a232c5e508c9) (w 0x98c10945a18c1e 0x16ae2f286c884c7 0x1b122ddc5e50c4d 0x17941dd45c18bca)) (q (w 0x170e2f286508777 0x84a2eac83b0425 0x25d410945d98d62 0x16602c82128bcf) (w 0x84a1a7c34f0425 0x248410945e9956a 0x17d649782128bdf 0x84a028c0510425))) (q (q (w 0x179463045f794a2 0x17ee2f28c748bf3 0x84a2fec5e5161d 0x108410943e587ca) (w 0x6ce0d982128843 0x84a300ca390425 0x314109460b95ca 0x8762f2821c818b)) (q (w 0x84a2ffc5e50bfd 0x17941494245848a 0x80e2f282028527 0x84a307c7c30425) (w 0x1bc410946138f02 0x186e2f28c348c33 0x84a30fc5e5194d 0x179407946219422)))) (q (q (q (w 0xebe1d7821281e7 0x1172312c6490425 0x1794033445d8bca 0x189e53d821280cf) (w 0x84a2bbc5e50aed 0x2e3c109462993ba 0xd261a482128c6b 0x84a31eca730425)) (q (w 0x219c109464796be 0x192e50682128c93 0x84a326c7110425 0x3dc10941ff83fe) (w 0x996132821281ef 0x124a087c5e5021d 0x179401b44938bca 0x2860508212806f))) (q (q (w 0x2420e5c1cb0425 0x4d410940918bca 0x8c61188212826b 0x84a05fc0bf0425) (w 0x6bc109405780ae 0x7160e28212835f 0x84a14ac2950425 0xb5410942e785ce)) (q (w 0xb564938c2a8427 0xc4a2f2ccb30f49 0x153420c8179068a 0x8843bd854f0932) (w 0x64453c822907b2 0x4740028b2f0c3e 0xc01987730e5e 0x5e634689928067)))))) (q (q (q (q (q (w 0x1c920c8c5d1134d 0xacc39b82870622 0xf6660082248443 0x1c6aa83cd0a9d) (w 0x8a40028a0f0d4a 0x126401c81c08933 0xf6410d81d7061e 0x88417989490dc6)) (q (w 0x173c3bd8a790252 0x1cbc08e85cb0ba2 0x6440a7814b0066 0x12da094c08701c6) (w 0x2e62110c63b0796 0x88407981c10c7e 0xeb400286970942 0x3cc00384bb0072))) (q (q (w 0x8a434b84a10492 0x1410d81d7061e 0x17442e785cb0ef6 0x1aac5b580068073) (w 0x894189807b0482 0x1cbc08e8a790072 0x53c49680330b9e 0x6440a58129010e)) (q (w 0x1d94322403981c6 0x90435580a7000e 0xe4188822500f6 0xcc2e7872f125a) (w 0x38c0c8814f0296 0x10da01cc129010e 0x89411382410f62 0x1a0415b82d70622)))) (q (q (q (w 0x4a401c82b30e6e 0x1cbc0198191029e 0x24c2019c08701c6 0xecc4ce403987be) (w 0xe1426487c080f7 0x5341db81cb079e 0x77c10e876f0d2e 0x283c50985cf03ae)) (q (w 0x172c0198c2d067a 0x127c5428316814f 0x7ec14a82288253 0x13a409485cf0ede) (w 0x172c1d8803301ee 0xb9207bc149014e 0xec4343848b0472 0x174411481918b96))) (q (q (w 0x3de07b8149014e 0x147a0c8c19102f1 0x5240c841cb8786 0x646053814f04a2) (w 0xd9c0b083ed0a95 0xcc1ae8b17086a 0x8c43b7864b02f2 0x9440c885cf0292)) (q (w 0x29c2e580f7029e 0x13dc25840a78ba2 0xe24559807a81ef 0x163c0eb815f1632) (w 0x1ee19e874d0762 0x5ac0bcc13b1459 0x3e407b89c300f6 0x4740848a270756))))) (q (q (q (q (w 0x174440c85cb0e32 0x29c08a80330232 0x3de0bc80a680f7 0x270c30184f70cad) (w 0x2a140b08c99047e 0x174440c807b01ee 0xeac51381630e32 0x29c07c81150232)) (q (w 0x136203dc0330b96 0x3e408d845f0c66 0x1c64513881907be 0x5840b185d10b96) (w 0x29e08a81190066 0x39456286a3199d 0x4742e8859b0776 0x46403d831d014e))) (q (q (w 0xc4c2e78033022a 0xcc08a8a8502c2 0x1a8c56240a78232 0x166c189831d0d76) (w 0x1cc466780a706f6 0x1ec01981150232 0x2b1415f8ada81ef 0x94c35d81798186)) (q (w 0x29c1bd8ccf01ee 0x45403d859b0e62 0xe207bc1190066 0x1e4456d871715da) (w 0x30c56282bf12aa 0x70c1888a2d0236 0x20642cd80f901ee 0x17442e58719144e)))) (q (q (q (w 0x333c053837b02c6 0xcc08a81190e62 0x173c369403980f6 0x186c0e1873b0a5e) (w 0x206414b803907be 0x186a053c0330ba2 0xcc053881f0d0e 0xfea053c2970072)) (q (w 0x5e451640f786ce 0x57a0bcc25302c2 0x5e418d811b06f6 0x1ec4e28039014e) (w 0x1c62053c03302c6 0x29e01980a70b96 0x127409982910181 0x2e625b80b901e2))) (q (q (w 0x2364424876b0f75 0x88c39c86ba8183 0x29c078c0dd0286 0x3c2053c0330072) (w 0x2e2078c0330072 0x374139849f0826 0x4ce39888088173 0x29e01980a701e2)) (q (w 0x2e1c4f8871b00c1 0x1acc3d04061844e 0x1e3c4dc82a110b2 0x51c030822502f6) (w 0x30c041807b0346 0xc7418d82531456 0x29c2f981df062e 0x2722019c0330072))))))))) (q (q (q (q (q (q (q (q (w 0x1abc30589491752 0x1ec2a6877b001a 0x8e406a80c3001e 0xc7418d8253197e) (w 0xd142f98a2b0106 0x29c0ef83170066 0x28f4448400d8072 0xe60838a288067)) (q (w 0x1cbc5168a2902b9 0x29e3e287b080c3 0x3c63c8852f0319 0x14e20bcc9890f5d) (w 0x1a2412c8c7f050a 0x1b043ff418d97f2 0x86e2b88a048323 0x8762f083b90bbd))) (q (q (w 0x215a110c16f1099 0x89644288831a4e 0x2162118c45315a9 0x1da424742419a4e) (w 0x226c120889c8523 0xa562248a888483 0x217a172cb4510f1 0x97460842f3968a)) (q (w 0xd763c18870861f 0x9fa1c4c5b710c5 0xadc3d843b3840e 0xf0e21f89928773) (w 0xd7a1e5c96b0f21 0x1d7c488435f8582 0xcc3d243d99112 0xfb61e585588067)))) (q (q (q (w 0x1b720c8c19111e9 0x1ec01a43ff87fe 0xa7400f829a80f7 0x26bc13f8178803f) (w 0x17ec44d41798e1a 0x15bc16a838f0aaa 0x25544bc89f50dfe 0x113441e83d717f2)) (q (w 0xa4034845b0f4a 0x1e4295802b005a 0x2a9c4bc427f9442 0x4741fd8b1f078e) (w 0xac01680030846 0x15c51087a5089a 0x1a442c832f1136 0x14ac41e807907ae))) (q (q (w 0xa7437e8894853b 0x11340348057113a 0x15e51080790f4a 0x15c4bc856f0bf5) (w 0x1a442c832f1136 0x20f41eb802b005a 0x1e43d2844d0a56 0xcda015c27f1442)) (q (w 0x171c44e402d8846 0x8542f0842b0b1a 0x25544fa874f0dfe 0x20f41eb8bf9170e) (w 0x271403a87a5089a 0x1a4510852b0056 0x15c197889a80af 0x1d41eb802d10b2))))) (q (q (q (q (w 0x288441e802b138a 0x14f2015c0690a56 0x11fc1d485d9015e 0xe6414a885e805b) (w 0xf6c1b384bb1676 0x202202bc0e30bce 0x139402d8057022e 0x15e4de83670bce)) (q (w 0x45e231849115d5 0x25ca010c4670041 0x26f4000427f8d1a 0xa7608c82388003) (w 0x8219bc32118b1 0x13bc2c884930d3a 0x1d84225845508a2 0x1e3c4af879f0e1a))) (q (q (w 0x6e45c2438f92aa 0xf1e30185388373 0x1822209cc8f12a9 0x1146515844b829a) (w 0x11564318b85053d 0x118e43888e70fbd 0x11fe51f8a231145 0x3c2245cbe71645)) (q (w 0xadc5d4448f8b5e 0x127607c86b68933 0x5dc31082751205 0x5c44f88436893f) (w 0xd32258c17502ee 0x39c01b44c98582 0x39e07385c0806f 0x8cc258831d141d)))) (q (q (q (w 0x5d40bb8171086e 0x8cc25844e98652 0x146446744b18652 0x279c27684e90ba2) (w 0xb4c5bd8bba89d3 0x22c4410853f0b5e 0x5dc0b884370476 0x172c47f42d382ea)) (q (w 0x2bcc62f832905a6 0x20dc440843701ae 0x5dc0ba817109d2 0x23ec5c386d50e9e) (w 0x173c0bb817502e2 0x13a441b83250962 0x5d40bb8171086e 0x13cc53b42d39102))) (q (q (w 0xa0c118895e8963 0x208429f8ba913e2 0x20dc27c84371162 0x279c0bb817502e2) (w 0x172c47f850109da 0x5c427689e7106e 0x10dc3ce817702ea 0xa0e0bb817502e2)) (q (w 0x17403280ab0271 0x51c5578bf5028a 0xe4c0ba8177190a 0x320a032c113072a) (w 0xc7403240ab88ae 0x23b427f87f70506 0x13b44f3883709e6 0x5dc0ba817105a6)))))) (q (q (q (q (q (w 0x2e2c41b41138f3e 0x5dc0ba81710a9a 0x1fdc19d80648507 0x23b43cf84ed09fe) (w 0x153441b81130506 0x1960bb817502e2 0xe8c2978b6f0a35 0x20dc3c88aed093e)) (q (w 0x5d4032854d1102 0x5c40bb81130762 0x1944e588ce80cb 0x233a032c955135e) (w 0x19447f8b450b92 0x20242ee858a80cb 0xa403480c30586 0x23ea089cb1d010a))) (q (q (w 0x1c640e681130b9a 0x59c18d82550b92 0x33c40af816902d6 0xdec0148085163a) (w 0x10f2014c4db0162 0x21ca03bc07712fa 0x19403b411393de 0x7a40b9827680ef)) (q (w 0x21ca0b4c61b163e 0x149a0b8c47f147e 0x18ac04741759a1e 0x1e3c12e879a82ef) (w 0x1c64369880d0a5e 0x1a12141c80904ab 0x2514242838d092e 0x26f431b42d38162)))) (q (q (q (w 0x173401182d30677 0x341a1c9c0e501c2 0xca41c9802f0076 0x384058837b0ba2) (w 0x51c687439381ca 0x30c20943958d1a 0x61422c43a388be 0x174440486d30652)) (q (w 0x30c3a185cd158a 0x10de07183930162 0x2c41bd82030c15 0x118c451420380ca) (w 0xadc4a48b6d0406 0x117c061829f08aa 0x61419587d688ab 0x80c438432b88aa))) (q (q (w 0x27bc5b682b71292 0x117c195885910c6 0x2e1c36a878f1372 0x17341c9876f0a36) (w 0x2cd43918b7c8407 0xfcc1fa82028657 0xbfa101c3db086e 0x244c45187df030a)) (q (w 0x201444e42ff90e2 0xfd63c4886b0fb2 0x25a221bc969011d 0x138404784558186) (w 0xe4c101860907fa 0xe441f3848488b3 0xf9c2e4845887cf 0x18aa101c0b10406))))) (q (q (q (q (w 0xe4c047845f0186 0x202458f825487cf 0x13842e6895d0ba2 0x117c1bd836707e6) (w 0x95607183930162 0x19a40508abd1519 0x2db43c789c3127e 0x8fc20784110c06)) (q (w 0x59c0b183fd1022 0xdec4ae8ac51012 0xf6c1c980b108be 0xff612a84af01c6) (w 0x2ea0c8c1911111 0x23da05dc191157a 0x1a3426988f10c22 0xc6c30180bb0142))) (q (q (w 0x255438b876f047e 0x2e1c3a7878f127e 0x61430284d28177 0x2ec12982a114d2) (w 0x1e3c4dc89550e2e 0x1f9427a818a8177 0x2ec0c8c7a110c6 0x17444aa8329135e)) (q (w 0x53c0a486ef0b9a 0x16c1f4805d072e 0x117c1bd80c307fa 0x12cc23083db0726) (w 0x80c1f38255095e 0x2f04114405b80ca 0xe4424b84950292 0xf9c101825500b6)))) (q (q (q (w 0x3541f3405b8b92 0xf0c21e405b80b6 0x2ee276805b0966 0x23c20982b11325) (w 0xe4c22f80c30176 0xa402d84e709da 0x10f2014c05b09ce 0x50402d80bb909e)) (q (w 0x38c0bb40298052 0x12cc209808e82ef 0x117c06180290732 0xe641d140298726) (w 0x80e1c984b3011e 0xadc2b98a671385 0x26e455e829f037a 0x2b14301878f127e))) (q (q (w 0x17242c1823f0e32 0x20240b186d3030a 0xdec061881f19e2 0xa44a283930162) (w 0x6f62e685d10652 0x5241eb83f505fd 0x264c3468147028a 0x21405d42558652)) (q (w 0x6f205dc05b0406 0x117c06180bb02ee 0x30c12a40bb8726 0x2f041c985cd0ba2) (w 0x12541c880f30b92 0x2c401480bb079a 0x2140b4828281e7 0x3cc21f843d0282))))))) (q (q (q (q (q (q (w 0xe4c22f85cd0b92 0x38c02d82030ba2 0x2c401480bb0806 0x16e22b832a8053) (w 0x1a2c5fc82f519c5 0x3ce03283968177 0x420a0c06513f5 0x194003401180ca)) (q (w 0x5de0328bfe800f 0x2ff20dec06518a1 0x19462b420380ca 0xa0e032850c84ab) (w 0x1f82158c0651025 0x1944b042f580ca 0xcae0328aa885ff 0x14221c9c065159d))) (q (q (w 0x19429e439780ca 0xf9e03285788747 0x14121fac0651631 0x1942f743fd80ca) (w 0x103e03284788807 0x312208c065188d 0x1944be40c580ca 0x1186032862888b3)) (q (w 0x18f2231c0650c69 0x1940ff447980ca 0x996032826483ff 0x2ee2016c0650059) (w 0x122c5d489f10922 0xe4c15640658a02 0xbd21c9c17305ae 0x40a17ac3f307d2)))) (q (q (q (w 0x73439d4103895a 0x21d41ba83710652 0x31740d58c5e87d3 0x172445c41ab864a) (w 0x81e10384a488ff 0xdcc1b88bdf09b1 0xf2e1e5855c890b 0x122e1ba836f030a)) (q (w 0x2292248c1f318ed 0x122c45a85cd052a 0xa52245c37106de 0x20fa14ac37106de) (w 0xa54452448b8916 0x1c5c0618484892b 0xdcc1b789550826 0x12542e8848a892f))) (q (q (w 0x125663785f08917 0x81e1b9836f040d 0xdc41b784490851 0x216c12288a906e6) (w 0x17441f444298916 0xa5445285c91172 0x140c10144298852 0x12962e488a4893f)) (q (w 0x14c21a44ad852a 0x192403e836d07e6 0xd9c14a88a5095a 0x10a6245885b0852) (w 0x122c42d82950489 0x125c1f4847e895b 0x22a421488ad095a 0x2144524497914a))))) (q (q (q (q (w 0x1c5c24e84d8810b 0xdb42cb80850e8a 0x129445c8649039a 0x21d41b9837506e2) (w 0x125c21488ad095a 0x2294245885b004a 0x1fac19186be810b 0x121401c80f90e2e)) (q (w 0xec444680e50be6 0x10a445684ad10ea 0x122c42d8497114a 0x1216042883f0073) (w 0xdb224ec5cb0c91 0x21441f849d090a 0x2294245885b004a 0x12b41f44085892e))) (q (q (w 0xe601c88a508fe 0xdb413883af12dd 0x216c072808b0112 0xe424b88a50916) (w 0x13645f48baa8073 0x1adc2e680f9116a 0xdcc1ba837106de 0x10a4456848b10b6)) (q (w 0x2144608497114a 0x125201cc2950072 0x94c01c837306ea 0xdd41b783ca8073) (w 0xec44f7888c810b 0x27e441f848b10b6 0xadc0bd8085116a 0x39401c82af056a)))) (q (q (q (w 0x122c42d82071152 0xe4c34083f48073 0x22e2898962810b 0x1a103ca9b14a9) (w 0x15dc44942958d02 0xdb603c8142856b 0xdc608e836f81c6 0xdce07180dd1385)) (q (w 0x1c6c2948b550f3d 0x1c2c2784375970e 0x51c5e143af8b32 0x36c082800b000a) (w 0x257c27a899e820b 0x31e44f743cb8f3e 0x21a4224897a87d3 0x2eb2214c23310de))) (q (q (w 0xd641f484291616 0xa561c9829486b3 0x1d9a169c2d30841 0x7821c9c0070656) (w 0x1724324442986b2 0x128427182f888ff 0x71e01c81c6890b 0x19f2245c0390cf5)) (q (w 0xe437344958072 0x127601c8670892f 0x19ca252c0390ce9 0xe427e44ad8072) (w 0x134e01c8b488967 0x185207fc03901fd 0xe411844d98072 0xb1e01c82c68463)))))) (q (q (q (q (q (w 0x56226dc0391a2d 0xe41b441598072 0xda60a382508073 0x114202cc5c300b1) (w 0x3409144518762 0x7661d881d88247 0xbda271c3b11065 0x98460842f78762)) (q (w 0x13a60c587a084c3 0x22744428a7d122d 0x1392277c91910d6 0x192c01644e586ce) (w 0x13de64d8906805b 0x9bc25a8619055d 0x1d3c2a985de896b 0x1eea27ecb870d16))) (q (q (w 0x11fc17145038316 0x12c18242e381b6 0x2bf429243038606 0x1b7438389af094e) (w 0x191c35543058daa 0x2cac44e447f8c02 0x14162d783c8894f 0x7b62e785c703d9)) (q (w 0x207c0a3838f0f51 0x208c2e688a6871f 0x4cc2a8838f1686 0x8b440f8467052e) (w 0x1c6454a837906f6 0x57c0f6860f03ba 0x173c2e381e8871f 0x173c0f4438f871e)))) (q (q (q (w 0x15b2233c5c702e6 0x7a40b6819d0b0e 0xe140b185c70b9e 0x6761c7815f06ee) (w 0x3e433484ed09ad 0x2c7c38b83df03fa 0x173c4aa881903d2 0x171c38c86a70b9a)) (q (w 0x207c0ce842104ee 0x57c1c3837b02c6 0x8b423381ed071e 0x7b40af837906f6) (w 0xe1606182a0833b 0x20640b483c9144d 0x5a64e187190b5e 0xc441fd83c9103d))) (q (q (w 0x1c642d781690236 0x17342e385cf1032 0x7b41c7819d1386 0x57c1bd81630386) (w 0xb0c0c2804082d3 0x2062020c78f1372 0x172c2e887190a0a 0x2c5c40f80410652)) (q (w 0x7b64de8668833b 0xc2c1c385cb0d4e 0x94c188819d118e 0x1b4c30788090236) (w 0x58c1bd81c302d2 0x104194419d82be 0x20241298311033a 0x58c0e1860f0236))))) (q (q (q (q (w 0x5a4369815f06f6 0x8cc0a7888e833b 0x3c20f8c5c903e2 0xb0c0f8871906a6) (w 0x1b4c19481850d16 0xb0e247871883e3 0x6740b481c303e1 0x1e4c40f41f182be)) (q (w 0x172440c822d152a 0xb0c369837906f6 0x7b2161c6d31386 0x2174161820103fa) (w 0x57c0b4819d03e2 0x4940a141ed8386 0x2a5440f89f70186 0x8540bd8069045a))) (q (q (w 0x172440c823318aa 0xec44e281ed03d2 0x1c344e681f110ba 0x70c19489550f22) (w 0x6740af837906f6 0x276a092c1690da6 0x26bc1ef88af153a 0x206429789550e76)) (q (w 0x4942e585d10e32 0x1b4c0af81c3033a 0x2a74334412582d2 0x2e1c247871b118e) (w 0x20640b486d30386 0xe1c35387190ba2 0x172c0f581fd02be 0x1084381419d824a)))) (q (q (q (w 0x46c129809f118e 0x17d408d81d906f6 0x172c0f5816d033a 0x57c1bd81630386) (w 0x8a0cec125101a 0x271404f88c70842 0x17d408d83b104a6 0x766406837b02c6)) (q (w 0x27140f6c2b71309 0x1020f8c3b1179a 0x202412e881b01f2 0x7645c386d503e2) (w 0x7940b9816d0342 0x494406819d0652 0x5a4369815f0386 0x57c4de89da8083))) (q (q (w 0x1ee416283a4824b 0xa3c143837c82d3 0x67658b895c82db 0x5920ecc18507dd) (w 0x5840fd41e58966 0x187c25d41f182c6 0x5c458641fb8972 0x7460e8891e850f)) (q (w 0x282161c0b50799 0x15c410542c58982 0x6760ce8b088417 0x1f3a0b5c16b03e1) (w 0xc2e15b89a1168a 0x12da188c5bd088d 0x234a1a9c47d01ba 0x26243da437d968a)))))))) (q (q (q (q (q (q (q (w 0xe1e5c3871b029e 0x6e00d801d105d 0x12e025804d0e75 0x502026c1d70651) (w 0x75e05086010af6 0x339415082530359 0x1e4c43441ad830a 0x2e4a1c7c85f10c6)) (q (w 0x1b8401c43c98642 0x1c3418083c10042 0x864aa879f12be 0x3244f483b30255) (w 0x40201cc38f0f1e 0x2d14468410189da 0xc06229895e8257 0x26fc5c386d50355))) (q (q (w 0xe3e57981ab8f1a 0x19da1d9c32500c9 0x23d448889170892 0x2a2c43543c191ae) (w 0xe5a1e6c73b0f62 0xe5e26282550b7a 0x1cb200fc617003d 0x135a1efc535092a)) (q (w 0x2362212c993084a 0x21e446b885f14fa 0x1d6c1a644679122 0x15142ef434d9112) (w 0x122c354447d8a86 0x125655588888917 0xc8418f823b003d 0x14b411f401f86be)))) (q (q (q (w 0x24ac2da86030b26 0x55462a435f8392 0x135e16081d0898b 0x2aac1608b0b003d) (w 0x23e4412886904ba 0x1e3c4dc8b870daa 0xa8e15187ba803f 0x7260e485b50b25)) (q (w 0x1de42f181f90555 0x15c416482cd06b6 0xb2650f89ef0557 0x255438b84f50849) (w 0x1f40b083a8884b 0x98e131833b06ce 0x14162a385450cb1 0x21e211dc23b06c5))) (q (q (w 0x26f416243638892 0x8ee15e823a858b 0x142618881bd0141 0xb7c0c784af0565) (w 0x143605084790842 0x100a28cc4bf18c5 0x100e1c5838d097e 0x1082232c2df08c9)) (q (w 0xf9c5b844bf9572 0x27bc50f82b7063a 0x23f40d589188a3f 0x14ae04f89128357) (w 0x156415f856f0615 0x5540ad882504fa 0x5563c787331372 0x117c5e08c810cc5))))) (q (q (q (q (w 0x14b62f685f10c06 0x56c4148aef1069 0x10c45de453582ae 0x14fe1cc85fa8a7b) (w 0x21ac5a08aef10e1 0x56c1ef454b851a 0x97c12b81c682b7 0x1cc252868e84af)) (q (w 0x293c5be891280e7 0x115c39443df830a 0x134418444a58f46 0x2fe43448259031a) (w 0x12b407f8260831b 0x16cc1f0818d02ca 0x219414680f10b2e 0x5fc3c68afb100e))) (q (q (w 0x16a078c869030e 0x2d1454d417f846a 0x6b4209418d8a4a 0x1c4065815b019a) (w 0x16240c2839f19ca 0x1e3c3998bf90d86 0x26bc34689d480e3 0x13fc65b415b92aa)) (q (w 0x9864c487a284b3 0x190469385d70ebd 0x27d429785d10652 0x2bec3c7873317f2) (w 0x25944af43098f1a 0xe1c2e6830907c3 0x17244aa89af04c2 0x16bc12c4261829e)))) (q (q (q (w 0x1e8c5f787e684b3 0x9643dd43099116 0x53c4d3441388ae 0x12b2130c261095b) (w 0x15c40b444d18b92 0x257c4b284570f72 0x269a0b4c14d029e 0x5a42a6c14f0b9a)) (q (w 0x128413a842082d3 0x9d42a6876e84eb 0x5a426883b1035e 0x104c4af416984c2) (w 0x1e620d7cb870efe 0x25544d781af1312 0x5a40a781490612 0x1cea0b4c4d1070e))) (q (q (w 0x1d842f8845f15e2 0x2ab43e741af8f1e 0x9742964261939e 0x63e0c783288613) (w 0xca20d2c20f0349 0x21c1944197832e 0x236107808c810f 0xca20f4c20f03d1)) (q (w 0x20c19441df83be 0x1fe03f83288107 0xca2111c2230651 0x83c125421f843e) (w 0x68610781a08497 0x3102209c77b0651 0x83c60244d1841e 0x120610784808a5b)))))) (q (q (q (q (q (w 0xca22a6c20f12dd 0x83c24642398472 0x48e0918328891b 0xca22a7c6af0651) (w 0x1b3419445538e6e 0x156654083288aab 0xca20ccc1990651 0x83c2b0456d962a)) (q (w 0xe0e10783828ac3 0x2f522bccaa30651 0x83c2d04587841e 0x158e10785628b23) (w 0xca20a8c20f02a1 0x83c32f44cf899e 0x166651583288b27 0x2c7a1a5c34b0651))) (q (q (w 0x83c2fb45a1841e 0x16d61078ae08b67 0xca22e1c20f10a5 0x83c3ea41a38346) (w 0x173e10787508b97 0x47a2e8c20f1055 0x83c56b411f841e 0x177631c83288bb3)) (q (w 0x174a241c4830651 0x83c58345d3841e 0x179e107864c8bc7 0x1aa1a1c20f0685) (w 0x1cbc194406b841e 0x91e12383288bdf 0x4c2153c2a70651 0x83c16a4131841e)))) (q (q (q (w 0x17ce542832885ab 0xca2030c0610651 0x3419441298252 0x11462288328801b) (w 0xca214ec29d0651 0x83c082407b80f6 0x83e1078518820b 0xca2232c4650651)) (q (w 0x12fc194450d8a1a 0xde01b8328897f 0xcb41af8253012d 0x53c2dc87a08653) (w 0xcc40b4c3b102d2 0xcb414b8428865b 0xb041d2435f8b92 0x10a62e4832c874b))) (q (q (w 0x118a28ccb4511b1 0x14221a7c34f05ce 0x143c1884509937a 0x134a1a7c34f04aa) (w 0xa840658157019a 0x3ca065c1851302 0x33623d81bd1316 0xcbc4c080470921)) (q (w 0x316223dc80b1106 0x97419080cb104a 0x8ec4f7828108f6 0x2e1c36a8233143e) (w 0x1d845fc86c313ea 0xf9c4ce40cb8f1e 0x287c4f7831d056e 0x7fc2b34491879e))))) (q (q (q (q (w 0x287c4f7831d056e 0x151c2a085ec83ff 0x1d240aa869889a7 0x7e4204892308f6) (w 0x15bc4bc85df0a8a 0x2e1c3a7864f0616 0xa041198bf913ea 0x23e430e88cc82ab)) (q (w 0x55404780cb0a86 0xaec50f823b13de 0x1b54327862f052e 0xcb43c78733170e) (w 0x226c038889082ab 0x132a038c16910e6 0x287c0ff831d0b7a 0x17d4284808f00e2))) (q (q (w 0x162414b85c902aa 0x122a038c35f03c2 0x55c0f981d5013a 0xa6c14f80470032) (w 0x614197898104fa 0xc7c0be8c588033 0x209412e832104fa 0x8cc4ff80191106)) (q (w 0x11e0c283ec8033 0x287c11d82b908f5 0x21fc43981130466 0x27d45c386d502d2) (w 0x15bc66e409d97f2 0xe6422f855b0a72 0xa8406184b9096e 0x1e3c3998bf90d86)))) (q (q (q (w 0x6140aac08f0982 0xadc48980cb0fbe 0xa5c4f78af30576 0x134c5c386d50c5e) (w 0x5f612e878f0ec2 0x172428c8af30851 0x16240f0809d00e2 0x2b745d8889480e3)) (q (w 0x604174409d9146 0x1a8c65e827d0642 0x2e1c36a82c7057e 0x1d842698bf90d86) (w 0x1f7a0c0c25d0f1e 0x22520eacc87100a 0x171c03841f98042 0x7fe08583fc80e3))) (q (q (w 0xcda14dc2330bbd 0x27bc50f823b0572 0xc2e0bd853e858f 0x792197c38d093d) (w 0x146c17241e596f6 0x1e3c3b08308866f 0x31c4684309937a 0xdf45c383090a5e)) (q (w 0xc2619b851b00e2 0x16dc3f7836912bd 0x2e1c38d89cb1196 0xa1a184c51b0612) (w 0xa1e0b480f90216 0x27542f883db0201 0x224444e86c716ee 0x1d845c3871b1146))))))) (q (q (q (q (w 0x4063c68afb0f1e 0x2e1c38d89f313a9 0x1d8429785f108be 0x7921afc25d0f1e) (w 0x7242d780d70c1a 0x14bc2f6835f11b2 0x134c3c68afb0e9e 0x8ec3c7876104ba)) (q (w 0x14d40958b870daa 0xa1c28d81010356 0x1c4184816904ba 0x6043034101866e) (w 0x244c46c88f702b6 0xbac1ca80d682b7 0x2e1c3a7853502b6 0x40428d809d0356))) (q (q (w 0xcdc038830902d2 0x56e15f87d68203 0x224444a83651139 0xa420c0c89b1146) (w 0x6c0e3869b04be 0xae46278c5503e6 0x6142b8857516a6 0x89444288730226)) (q (w 0x202c43f888304b6 0x2e1c36a829702d2 0x1d843998bf913ea 0x6e08080710f1e) (w 0x9043af85d70c81 0xa5c44d889d0d8e 0x61415b81548357 0x243400c87d90196)))) (q (q (q (w 0x1b0c5c386d5052e 0x6ac3b0825d09a6 0x1e3457d81010036 0x2fe44fa878f0e66) (w 0x245c317816900e2 0x2e1c36a8b0b0576 0x2bec080801b0356 0x27d43c787330f1a)) (q (w 0x660b4807117f2 0x6143af835b04f9 0x29a2065c25d012e 0x60c2d680ff1a52) (w 0x8ec62a821d02ca 0x7c521823313de 0xc7418f83210196 0x7341878097098a))) (q (w 0x97426981ab0032 0x1b5414b81690036 0x1b0c4fa8b870e9e 0x1e3c3b0873317f2) (w 0x404038878d15f6 0x198c9e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139096341618744),(3,98967590600839),(6,14429937710),(8,98967590600851),(10,107212048482320),(11,963884132261617799),(12,1139537162045120567),(16,4243210559096877670478),(17,136354878382214),(18,136903090692231),(20,14161666199),(21,864793942591397952),(22,8338914727844826472562),(23,7896138809285666750528),(24,70428452365701987288891530),(25,927847086019018816),(26,139102583791803),(27,7932937721840172687406),(28,69521278336098901424791577),(29,12415672367),(30,8486470663288825004182),(32,94018043199622),(35,468430992672481327),(36,14362820694),(37,58830448975883),(38,102815948431406),(40,9187537010630480781426),(41,986406528176316550),(42,968376736503873600),(43,986406528108871734),(44,8080520683831348519046),(45,563008783400697873),(47,1121499123834839191),(48,7932852137505340932142),(49,1116995522328051832),(50,309521281802273096545872609314),(51,8080637785666051260531),(53,579418808837617502599097942063),(54,103916131229862),(56,15772106807),(57,23575307942155871548686342),(59,64080706301457851414093963),(61,139101174456366),(62,968389382498607239),(63,9731956782),(65,9597706286),(66,9187320822454533054599),(67,9597673518),(69,623992510040907897224212086940),(70,7600707155339020124207),(71,14362787926),(72,950359589014364275),(75,481918149437308975),(77,6973639411135840378894),(78,1135026966690791488),(79,562985691509047338),(80,1139547609688113266),(83,1116992773347090480),(85,202317387800593),(86,13825679441),(92,968376734557823090),(93,69520835506133846121111594),(94,108203325485547936780050479),(95,8338910223695779127410),(96,827020117203327869744820748302),(98,76473745488014991617630322),(99,3375183),(101,6288294727676311582168549293482031),(102,5132066193384715113280602279264371),(107,68725651284027),(108,1121522765482352793),(115,8043748803868984664179),(117,981890282352779328),(118,11585118260682304167978),(120,318542514434560524548827519485558183510055),(121,116561924391106),(123,70730241089747271422132338),(125,824243403734728790),(126,111228259602857261540180015),(127,14942272559708702466054),(128,1035930176594567214),(129,1035947225468428422),(130,927842139089559599),(134,193520154042397),(135,70730646931578211273465906),(136,1139531116342124698),(137,864793386929291311),(139,517967839459205205),(141,124258908258418),(143,8634062628076712517679),(145,64986588923837544903270446),(146,986382336437338246),(147,193522435842127),(148,58639839069339031471800366),(149,15436726374),(150,9335151504415446753448),(151,15705333967),(152,76473192036149335736811567),(153,968354193495605302),(154,76171477238713925323776114),(159,1135012667535532079),(160,1139532216458084546),(168,8486344547652093501487),(172,52174227224088951577941800193437548550),(173,8486186877129209618487),(174,873790146729820294),(175,873792345753075846),(176,873796743799586950),(177,124804368777350),(178,14905419600110310195234),(179,873791246241448070),(180,1581242),(181,76171477094560799264915570),(182,115461137539186),(184,1135012671697158205),(186,12987642854854053462032),(187,76473745632143924931395778),(188,15828288279134117486614),(190,41875732756724796627521046226407972911),(191,563008783400689681),(192,7342856269032351456755148588474432),(197,23623073809),(198,193530959708366),(199,100616656707630),(200,12987489712676319395894),(203,100616522227758),(204,9187577528183787012142),(206,66196621566119241565003914),(207,9335174021861613166706),(208,1035920284480225327),(209,41874576557865098696557605906505842734),(210,1035927981061619759),(211,14362984534),(212,1612345298024603689),(213,492788356380197395841787598442498087116847),(214,7261870192064704909931283600498710),(215,66194370739048437453832234),(217,16376160370),(219,1139547609016713330),(220,6937123884340047380452213776637977),(222,1121515618656944322),(223,128103306305670),(226,139104932954226),(229,100949254013981303954333769),(232,76171477274726773383766071),(233,262473513392659557448776220682),(234,9297843596031062106160),(235,76473745609625927599800434),(236,8486150822492593578023),(239,102815813951534),(240,1925166),(243,15906685155),(244,1053936882281431087),(245,1053944578930204810),(246,175934276116527),(248,623996740358795194363834056818),(250,7383589410300383460056998363914283),(252,539799889810977861153013219392),(253,8043748798918967836787),(255,120410080870557),(257,76473745623137275432468674),(258,183623744045070),(259,623987673857924005401729810479),(261,111228776327861908565450799),(262,1053947875585507377),(263,75264192600716640523984943),(264,12322888959833657188366),(265,824258247879999602),(269,13208413755560050876454),(270,7464223872398003729398358012690466),(271,94019452526638),(272,1139547610358931637),(273,11476787246),(276,16913219740),(278,120410617757883),(280,30226244908197420007301154),(284,6899902023371278147630),(285,175926222970921),(287,134155586650226),(288,7261682063566002567025611843829807),(289,3800421135786149535761),(290,102816619053134),(291,1116995521522630702),(292,1139547610627408053),(293,864788446778294319),(294,91280651690958681792700458),(295,76169410843047363365789743),(296,13825605713),(298,1121515617918664857),(299,2332742053813524032056022133964806),(300,1711436585058656285),(301,8634112156672665083962),(304,846820507706706246277786124343),(305,68312389450518565513257074),(306,616563962963247941515067539570),(307,100617462112370),(309,102816485367922),(311,102816619585650),(312,100617327632498),(313,102816350888050),(314,76473745587089785239273586),(315,819754100241612915),(316,837768498751094899),(317,20771621605574722358410737808524582946),(319,1135026966690496656),(321,1139532215182966941),(324,70726772624412777812230184),(326,8634112154473641828406),(329,7505070978810781986962331767668786),(330,1121499123834781831),(333,1657384043480096815),(334,842273195205484590),(337,138548129792079),(339,84672462856238),(341,61147003124510512802469183315899785250),(342,1121499123901980838),(344,98968060395688),(346,579421832738861276574572347418),(349,1441187618577834009),(353,981901281160552563),(354,1139547609352052850),(355,276896101591522423837693441040250241727357550841946146),(356,7464233779847474707332663978876962),(357,9335043406478376927403),(359,8389255197),(360,199018853261347),(361,626472923997193637048391753842),(362,11142698190817015939086),(364,4237642543515028428393852107909265964690407458),(365,7158178974346951868550),(369,1035946124077326450),(370,13825949754),(371,1121515066619011186),(372,15089887040847405711394),(373,1657393389530259473),(374,940910600817528784348730998849),(375,1121530463137374361),(377,13825916982),(378,75263639108311990523805835),(379,9150454358104304099480),(381,193527872487488),(383,121510599155912),(384,73),(385,1414163272303001611),(386,1445775887244648470),(387,968376736504135827),(389,1044962114861064231),(391,4243233054552609906714),(392,9335174026811630264434),(403,517964540790104090),(404,940943842255763620476385353773),(405,842273747646120104),(406,13825949760),(407,76473745623136726280667330),(408,13825998912),(412,1139514067938369561),(413,14698537099),(415,1892398),(417,79169199734831),(420,1139531664957284466),(421,7084252370518934732846),(422,9150449853955188465722),(423,76473745627626578254176370),(424,91280983579205981331382286),(425,120411020517523),(426,76473708774692820130160792),(428,9150621001736144822319),(430,138550679355421),(433,113262180573242),(435,120410953375858),(437,134155586912370),(438,84672462856327),(439,118207835938951),(440,986406528444670087),(441,1135025313731919996),(442,16913219728),(447,9335174026812032729202),(448,138553096405056),(449,569508639911113083534466506799),(450,1396198901304148006),(451,15705055338),(452,119858981683229),(455,37783175091530655351660599),(457,76471457997162163891142791),(459,626472924181629552036997701746),(461,56826586155609843818239467277732888582),(465,986406526230118514),(466,66527433334839),(467,57180779315248),(468,1017933926738837618),(469,102814740168732),(471,626472924144713527747822157938),(472,1581239),(473,309521281802273096545872601122),(475,7158178972145177116786),(476,12415672368),(477,569518312461471699435135221875),(478,129205234262155),(480,74962034928281279789989975),(481,1712220),(482,15705333875),(483,134697892593714),(484,27586980878749665626088987342541916282733447168034),(485,14631419933),(486,5030616995679154220846051546759210),(487,139104933027954),(488,2398346971951317467174),(489,139104664330354),(490,139102919409821),(491,105562780344367),(492,6125901788082387373775800200724527),(495,7140032171785137712140367245467687),(496,15436218470),(497,120410819158130),(498,76473745587107379573063794),(499,76473745442975696809074802),(500,74961001739456566415335471),(501,120410684416142),(503,1035907085977919535),(504,963886882650996851),(506,98967590625448),(508,995415378242396298),(509,8634062630277010899082),(511,21542699088),(512,12175256457150223441930),(513,9187519000632232583282),(514,2211005499581924213504224828604426),(515,120410684416114),(517,9298194926832661831741),(518,297137347494716228791800496162),(519,9335038901779036651667),(520,1139513522344231051),(521,1859630),(524,134704335839346),(526,118209782366265),(528,1139547610090717298),(530,409870998746382351),(533,1504246261309063182),(534,1504246261309030414),(535,539799891323669417044549828634),(536,136905641074802),(537,103366643572850),(538,986406529451376754),(539,986405978353385494),(541,9298280537014675341427),(544,1017933926604423282),(545,9298276030116244635762),(546,8670811988389457387634),(547,1139547610761887858),(549,963876435344416907),(552,963876435679862830),(554,120406859243607),(556,954878033860771985),(557,842273746773524594),(558,9334894774494520754291),(560,9335173996571838972018),(561,9335174016363585175666),(562,9187316318854703898670),(563,792357796619792005222221922382),(564,1139534964968824946),(565,101167351881842),(566,124259646742642),(567,1121520566459342962),(568,130305953980587),(570,1040433780785995891),(571,124259378307186),(572,76473745587108476802629746),(574,24696889392),(575,76473745605120678637518962),(576,569508639874070957905364803631),(577,84672664100910),(578,626465971271593633750669525106),(579,1017933926738862194),(580,6863013045421294633075),(582,76473192009122788559372335),(583,563013182521401386),(584,626472923554408715683728203823),(585,1666451723256750181),(586,9150422765828649181232),(587,1824012830304206920),(588,12415672380),(589,76171514150199426809127027),(590,1751918947952836614),(592,1139547610090455154),(594,117660227600442),(595,8633941019883402027051),(596,1099002568590942322),(597,1540278906820018198),(598,1687745),(600,4612167953620597743663),(601,1824026575273435208),(602,846779546632380530),(606,1099002566443196530),(607,9335174024062179360814),(610,1360122824748253219),(611,842274297670320242),(612,8120705079),(613,1139547610761625714),(614,74053569468954403721560179),(615,58639839069354975732744238),(616,1053958323831988271),(617,203417369485362),(618,12765664863547799822362),(619,76171477274726769692713015),(620,558512881898676324),(621,309515236398254127075517857826),(623,8154397743114857177230),(625,9150458859502760444038),(626,990912328974418034),(628,1585367134056972342),(631,792357796619918106011788296298),(632,1139547610493157490),(635,9298212975323011579918),(637,1121511768487010418),(638,3984960645111929495594),(640,68727262240828),(641,1585405616964206684),(642,208915598712892),(644,9335174026811294630002),(646,5132066192175863080629072191963182),(650,626456299680560257235109888134),(651,12987642848257789526103),(652,16913121404),(653,1695790),(654,12765628834750780792858),(655,42041886196779209918409621467652644911),(656,8670816494190054449266),(657,1117012562409136157),(658,2883676),(659,23623073872),(660,2883664),(661,76170812597398444479758378),(662,1035943925054070831),(664,194620672491619),(665,194621209362531),(666,16913350691),(667,3375121),(669,1049459124130234482),(670,1121513417552896114),(676,1139535512979595432),(677,623992510446619157856239665199),(678,8486326530504804843567),(679,833259400894464046),(681,968374537145081902),(682,80273945772048),(683,9334921798841533825192),(684,7158165463545855164462),(688,9003065053097269018671),(689,8486470650642897723439),(690,1062978718233084019),(691,1139547609687883890),(694,846779545893888046),(697,1139547609419415666),(699,579421832443650278667359617050),(700,465521978879489530048764035118),(703,102814606057614),(705,8338910223695174844530),(706,9335174026812368273522),(707,1053936882281472047),(709,100615448510550),(711,6936818044912748806259),(712,8486520188037359353903),(713,5132029044302060202455005937057839),(716,102814404665390),(717,864793943195304000),(720,8633918497493259206703),(724,1139547609620979900),(725,981902925864427635),(729,579414578187585191953046585391),(730,1035937326977835055),(732,17),(733,7785363769252576936051),(736,8043748803866770071667),(737,8486470661088258187311),(738,138554371711148),(741,8486430116044812189743),(743,76473192009125537338515503),(744,8633923006042299793455),(745,76473192153242926383783983),(746,968376736503914610),(748,105565264420911),(750,986391135013363758),(753,79169199767599),(754,9150449851753615007760),(755,69520134538887691735285807),(756,9335110950026084720754),(759,118207835856942),(761,7158178967747667476526),(762,107214867447922),(764,837770147146031219),(765,1044962120431878259),(766,579422134970316159343226077299),(767,8670811987839701573747),(768,1139547610493419634),(772,963870386017198219),(776,68727262240860),(777,842273745968218226),(780,6936818045460558168178),(781,6899902032168378056819),(786,896319142465953906),(787,1139547609687761010),(790,1135043461982617780),(801,121510397894811),(803,1139547609419292786),(823,8486466157489234174016),(828,14315123789751604543522),(831,119860593131664),(833,995415378779332754),(836,3547451),(837,26391433527334),(838,138553096110173),(847,3187043),(849,35738154885145),(858,58033752472213224987942950),(859,118209782169742),(860,846779544618819726),(862,5839044630),(865,3547447),(867,8634112159971199967296),(871,138552290803856),(876,7932942225992777425031),(879,468418346074177583),(882,3318091),(884,1121530461929758904),(886,702641815480746012),(890,1116972981198831736),(892,3383631),(893,1139531114798727325),(895,3514703),(902,3514711),(905,777502512753720606170252984367),(907,3514715),(908,1053922586415644778),(920,968374534997622918),(921,3449191),(925,58830449360938),(926,3383659),(927,968374534997680271),(937,8486488680436113793171),(938,68726658236496),(943,91277847448039477437923375),(944,3449203),(951,15705358563),(954,1121530463070388391),(958,1053963273782313099),(964,68726658039856),(965,1139547610761617589),(966,416),(967,420),(968,424),(975,92),(984,4362534960),(1000,126456119214201),(1009,255041945181199821217651351566),(1026,35737819283481),(1028,819735405792378934),(1030,837749804301860922),(1034,1441187618846343197),(1036,927821796849270862),(1038,486432194827878447),(1039,981864992377716826),(1047,517972787932479526),(1057,1121521114201645228),(1060,9298212975317508284491),(1063,209),(1072,139100771664029),(1085,102264849514512),(1117,7896026203352466571403),(1122,129207382007947),(1135,139100771729565),(1157,968376736503939206),(1162,9298145413631751454874),(1170,102816686727315),(1177,113809789468807),(1179,11142189240628413808657),(1180,113261912137782),(1181,103366643605651),(1182,3547457),(1184,118211392782471),(1185,119311374590104),(1187,129205167079563),(1188,1116998272919207993),(1189,3383599),(1194,428),(1199,80),(1203,102265117949968),(1204,120406858719254),(1208,100954604024655382099607599),(1211,28790456399),(1212,6979977264),(1213,66527366348848),(1215,13577366647032892629039),(1218,175926222979119),(1220,2883601),(1221,1139547610359202005),(1222,11142315338119512449038),(1225,753744),(1229,139104596893867),(1230,9335151499467107565724),(1232,1121523864993988761),(1235,1687696),(1238,963850593868234838),(1239,3514721),(1240,414374600789917743),(1241,9150422813657874776121),(1242,3481935),(1244,3449143),(1246,221),(1249,1134987379708313724),(1250,864771402066083904),(1253,2883663),(1254,3481903),(1256,486432744583692336),(1257,193520221216785),(1258,23623073871),(1266,968391031765778567),(1268,3449175),(1269,136903694680169),(1271,4362534959),(1272,4362567728),(1274,3547439),(1275,103367400792108542871592982),(1278,47834125090838),(1280,3416445),(1283,1121496924475826326),(1289,1139516821147631770),(1290,11807033199947460124720),(1291,9298086840439994327101),(1292,981886983818403975),(1293,50581897445424),(1294,120409073827982),(1295,4362567727),(1296,864771402401169472),(1298,7932924192900087103622),(1299,102814740168794),(1306,2398346971951317434382),(1309,9298086797558168379439),(1314,103371201321342812893478934),(1316,9298212941231439749181),(1317,990912328303599755),(1319,8486322008206566809616),(1323,3481969),(1325,183623744012302),(1330,873798944500670602),(1332,8486484158686758821927),(1334,1135043460975263849),(1347,1117021365884239977),(1351,101167351947411),(1352,100615649910926),(1353,13651153631026661179442),(1354,13087727702),(1355,138550679658550),(1356,74961887246206006582583343),(1358,23624130639),(1359,7600878297068635430960),(1360,3394556729670939041817),(1365,66524816007216),(1367,120960977617083),(1368,9150404784419448447030),(1373,1058466323049701515),(1376,13208332681418425950255),(1378,118207634554904),(1379,7261850416460390495037289012781098),(1381,96723216208178772049739824),(1382,1657391190238421009),(1384,8486186877130685997079),(1390,113262583226432),(1393,32438948806682),(1398,3481963),(1399,68726658187306),(1401,68723839295535),(1404,9150404801458388541468),(1405,3416427),(1407,6107562013),(1408,35738087718941),(1412,120409074057386),(1413,66524816007215),(1421,927840490828922958),(1424,1139544860908855483),(1425,1711436585058926652),(1426,139104060383445),(1427,8121016376),(1428,23623344157),(1432,8486430115490425069607),(1434,1657393389530382384),(1436,936862535503896711),(1438,120410617782426),(1439,120410952851598),(1440,8633913996085943459883),(1441,8043483057952845250653),(1442,79),(1445,8486186851289478258712),(1446,1116998273120706712),(1447,9039899997201130422428),(1449,175926223011887),(1451,1139539913039519898),(1464,7600923335263932358715),(1466,120409141239986),(1467,1630371791766306890),(1468,8634004010904221769771),(1469,202317388111945),(1470,193522435842065),(1475,413),(1477,1024091),(1478,113809789468811),(1481,411078048925822023393198867443441444667426),(1483,1657384041802375185),(1491,1121523313090437255),(1492,4362567736),(1494,16644685944),(1496,8389353552),(1503,986403780672577675),(1504,1139544861848600780),(1510,6863017558368784269427),(1511,124806851911818),(1512,411078048925814595148352666896638757109794),(1515,1058466873409659027),(1517,130872972157190267312922638),(1528,12684107824),(1530,120960977551547),(1532,432),(1533,1657393389530579024),(1540,128658297176111),(1543,1711436585663029340),(1544,481917599077490714),(1547,972895730301067417),(1549,1441220604597755933),(1550,105562847576092),(1558,1139516821147566234),(1560,1139513521673158810),(1564,7084369463005371957271),(1565,1139544861915447469),(1567,76169411027718040785748122),(1570,108211921663782136115421222),(1575,1360122824748220430),(1577,1040450275608289415),(1578,1360122824748253222),(1582,1441220604597854264),(1586,1139539913106481325),(1587,1139547609687875765),(1596,9150512907648506642489),(1602,120409141239978),(1603,68723839295536),(1605,1657393389530579023),(1608,1121530463204868153),(1609,100066094661648),(1610,311),(1611,15089887047994768236578),(1612,1139516821147631786),(1624,66196621656182437750923407),(1629,1139547610627350707),(1630,1441187618846318617),(1631,102816485294234),(1635,981904030141407378),(1639,842273196279382070),(1641,12684107823),(1645,1360178899908419598),(1654,6899906535768877908119),(1655,981870490338172944),(1656,873796744135131270),(1660,8486470663288824971398),(1665,9187577548526832779416),(1669,7600923328665922953231),(1670,486439342593024047),(1680,8634098644228005576842),(1683,108203104088588605979025455),(1685,1135035763588415581),(1687,69521167673662056447795350),(1688,9150639005135377129515),(1689,1139544861848379573),(1691,927820693310414895),(1692,76473745668169972097417368),(1693,76473745533047689356681368),(1696,1135020366264770638),(1698,8043708236831480209423),(1700,1135035762783133774),(1704,9298212957725321977899),(1706,9150553451042148909206),(1709,8523269561548874596490)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577436 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27d40b481ab10e5 0x2bec3c7873317f2 0x6e08080710f1a 0x10fc034843d10f1) (w 0x313c1cc83db084e 0x6145608b7712fe 0x220c12d88851116 0x2fe44fa8b870e9e)) (q (w 0x1e3457d878f0e66 0x6400d810100e2 0x5a40be84ee803f 0x1c45c386d5052e) (w 0x7c00c801b0202 0x734065852a82ab 0x6400f815504ba 0x27d436181010036))) (q (q (w 0x6e19f801997f2 0xb9200fc1570989 0xccc10e40cb8b9a 0x32c00c41018b5e) (w 0x642e682fa8197 0x5560b48b870e36 0x2be20bec2331595 0x8cc4c28a15028a)) (q (w 0x287c1918b870daa 0x1b5416341ab852e 0x1d8412e84d3170e 0x2fe44fa801f0f1e) (w 0x28c1e38664838f 0x60c02285ad093a 0x31544c68679043a 0x1b54119823b130a)))) (q (q (q (w 0x1d842698b870e9e 0x2fe44fa801f0f1e 0xc7c18e830f039a 0x25e12e80970642) (w 0x28e2d483f10221 0x6ac3178097038d 0x640aa864f0aa2 0x3f200cc0cb0036)) (q (w 0x246204bc7a508ae 0x1d8412e84d3071e 0x5140ea40fd8f1e 0x27c09f86890e26) (w 0x3f40b4825d039a 0x2fe4065801902aa 0x21ca00cc01b00e2 0x9d200dc169069a))) (q (q (w 0xa5c04fc4a11976 0x104c065c01900e2 0x44614b801b01fb 0x1943cf830109b5) (w 0x21fc405801b0c5e 0x1b5411d816910e6 0x222c0b48873170e 0x44400c8071110a)) (q (w 0x8cc24a401b852e 0x1960b488730036 0x159c29e85071339 0xc743e383e7018a) (w 0x27bc50f8805056e 0x5a4439823310ee 0x2a7422340c5879e 0x207436e85ad135e))))) (q (q (q (q (w 0x16b4686411196a6 0xc742b384cb09da 0x31403241118222 0x1e7a032c01b0032) (w 0x287c22982bd09b6 0x316119878913de 0x21fc40580651116 0x5a44398071110a)) (q (w 0x1634215401b8036 0x24dc5cb806f089a 0x4fe2b883a480cb 0x225c44d84d91141) (w 0x6ae327816902ab 0x71e54383a5122d 0x2aac11e813f0f65 0x1fe43fa84d8827f))) (q (q (w 0xb0440a813f028e 0x146c5d68b870daa 0x6400d864f0356 0x5563278154827f) (w 0x2c2c0e3823307b1 0x2fe44fa801902aa 0x4fe0b4813f00e2 0x17341984155867e)) (q (w 0x71e0b4813f0357 0xf3402580ff0809 0x60c14c85331822 0x315410e81650e5a) (w 0xae419082e9018e 0x5f411d89051a62 0x8cc58589ef143e 0x1d3c4fa81c7003e)))) (q (q (q (w 0x5545c38bf90daa 0x6c00c8071052e 0x12e09f855102d2 0x4bc06540fd81fa) (w 0xcc4065c0710096 0x44428f412f82d2 0x5a4065812f0223 0x6414b85f50036)) (q (w 0xe92025c0fd0096 0x135c0e88c5d14da 0x6c0388b870daa 0x15c464584668197) (w 0x226c45188a10a36 0x1b543a784ef0196 0x1c40258297170e 0x2b1a07ec33f02d2))) (q (q (w 0x1d54105859507b6 0x228c45085710b5e 0x27d43a780cb1136 0x2bec3c7873317f2) (w 0x1b5427781cd0f1a 0x1c40258169170e 0x32e07e801b052e 0x228c450832905b1)) (q (w 0x4bc26b89ee825f 0x13bc29a80cb0aa2 0x1b543a7877f15f6 0xa5c07e8b870f1a) (w 0x1c4025801b0032 0x146c17d40cb82d2 0x3f60b48b870e36 0x8ac0b284b30f3d)))))) (q (q (q (q (q (w 0x13f45bd80ed045e 0x2fe4577874f0d12 0x225c407889b170e 0x73402588a30b5e) (w 0x1c444e801b01fa 0xefc0ff40ed82d2 0x1e7c27984b3112a 0x165439587e907b6)) (q (w 0x1dfc57d853304b2 0x225c5c3878d15de 0x3b42a881cd0b5e 0x1c444e801b0032) (w 0x3f40b4804b1146 0x6241ce855a81db 0x56414485d7121a 0x9ec1d984f903a6))) (q (q (w 0x1a2429a80d7046e 0x321c3c7873317f2 0xae43bf83250a0a 0x2e1c36a8c5d057a) (w 0x12c28d851881fb 0x243414c8c44825f 0xecc18185d70e5a 0x14d407e827b192e)) (q (w 0x1e3c3998bf90d12 0x1dfc1928505190e 0x2e1c36a8c5d0572 0x32c31780ed025e) (w 0x1c400c801b0096 0x1d7c48940cb867e 0x27d41198af31232 0x3b4025801b17f2)))) (q (q (q (w 0x257a07ec0710196 0x165c02280ff0802 0x60c14c853315c6 0x19e462a86e50d3e) (w 0x24246a8898d02ca 0xc7c19082bd1232 0x2bcc4fa8afb018e 0x1e3429a8a1f13de)) (q (w 0x6c00c8b8717f2 0x3f42a880710096 0x6606580ed0466 0x1eea00dcaf31231) (w 0x1e92022c91900ca 0x2e2c43e404b8296 0x16c44a40719116 0xcba02dc89d0f4a))) (q (q (w 0x51c50c40cb8722 0x8c3d280e106da 0x5a444d88a1159a 0x3f657982c881db) (w 0x1adc2a680b30901 0x14dc64940ff81ca 0x287c5c383230fca 0x5a400c885910ae)) (q (w 0x3f4486412f8a36 0x2e1c3a788fd110a 0x3f65fc89f5003e 0x129a09fc023025d) (w 0x5ec2fc415582d2 0x227444d88a10436 0x1e3c39985c902d2 0x213c59c4159825e))))) (q (q (q (q (w 0x39c03e85f909c2 0x129203ec0e11266 0x5a408989b30296 0x3044129824c8307) (w 0x60c0e3c1cd0313 0x27d42e480fd00fa 0x24cc07c851b17f2 0x4fc0ac812f01c2)) (q (w 0x34c40c4891680fb 0x3e40ac807d1112 0x27d409f80e11266 0x4bc2e4851b17f2) (w 0x3e41298c1080fb 0x39435b81598a9a 0x5660ac81428307 0xe6c2d883dd0b29))) (q (q (w 0xe84021833b112a 0x30c06d86bd138a 0x21cc0c1804902b2 0x226c44e8897101e) (w 0x255438685c902aa 0x146c0b4878d15f6 0x2041a84155825e 0x98c076418980d2)) (q (w 0x5540018005005e 0x2fe43a789f50312 0x21cc447889d170e 0x17243b7851b02d2) (w 0x245a017c07d025e 0x21ec4d9407d81fa 0x71c5c389ef0a6e 0x38403e8bf913ea)))) (q (q (q (w 0x4fc070893301f2 0x4bc2e4851b005e 0x25e420481f4805f 0x14c42f686310536) (w 0xba417e872d0e96 0x1d3c4fa876117a2 0xc7c19082cd0daa 0x27bc5c38bf90f1e)) (q (w 0xf2203ec233143e 0x287c4f789f5063e 0xba076c23317f2 0x1ba4248402f8b9a) (w 0x27bc1e78421056e 0xbc28d887700e2 0x11dc4c540718ede 0x40c17a807681fb))) (q (q (w 0x108407e802908fe 0xa040804103804a 0x331c34180a08203 0x9c420381b6825f) (w 0x58c0b0823e827f 0x6cc012833b027e 0x3f41f2413f879e 0x29403940fd827e)) (q (w 0x742f585ed1312 0x313c2ae8603039e 0x2f340bd877518aa 0x25544d784230442) (w 0x1d843998bf913ea 0x7628d802f0f1e 0x222c0b882eb12cd 0x1724442825b003a))))))) (q (q (q (q (q (q (w 0xadc5c389f10e9e 0x21cc44181130466 0x640b4880b10ae 0xf54431401d8a36) (w 0x1cec3f280f107b6 0x21ac1198b010d16 0x2164146854b1682 0x1ce28d801902d2)) (q (w 0x36c4e2833b1489 0x6240c181590186 0x1c340128169113a 0x146c5fc89f512aa) (w 0x36c26640a5805e 0x313c0e680690e32 0x2f340bd877518aa 0x9419d89ef056e))) (q (q (w 0x2fe44fa80730442 0x122078c02f0a36 0xbf4034810f01fe 0x1dd462a8c4f0c06) (w 0x287c15b8bcd02f6 0x1cc110802513de 0xbc28d8bf913ea 0x172403980a501e2)) (q (w 0x61c1cd40f1803a 0x3154076844f11ee 0x2fe44fa870d15e6 0x124c4aa89af0a52) (w 0x36c12780430676 0x60c0ac80490186 0x7c00d8189039a 0x1e3c05289f50ec2)))) (q (q (q (w 0x146c00c816917f2 0x742e48073004a 0x21c200dc0f1005e 0x216442b8af3013e) (w 0xbc28d801902d2 0x762e4876f0036 0x40c260810702a5 0x394099847f171a)) (q (w 0xf3c07e85910366 0x9428d801902d2 0x307404b4043805e 0x21cc44e88a304b2) (w 0x2032039c51b02d2 0x1cc01280710676 0xbc5c3874f0efe 0x7400d876f0086))) (q (q (w 0x51c1ba40718b92 0x94038824f0676 0x1dfc0398a1f02e2 0x146c0178b870e9e) (w 0x17243b7801d0086 0xadc23581690036 0x1d3c3bf807313de 0x74021851b170e)) (q (w 0x6e00d85c90ede 0x2a4200ec03b1ab5 0x2f6c15b8069151e 0x173400d402f93de) (w 0x36c0178bf88037 0xc2c216402f8466 0x15ec1074043842e 0x1ce00d832c80e3))))) (q (q (q (q (w 0x27e00d801905e5 0x140cb80e10911 0x29604f833f0046 0x3c64388bb110c5) (w 0x236406b81471a81 0x6c224836304a2 0x1d4c029806081af 0x1fc4d3406181ca)) (q (w 0x1841dd80b50d6e 0xdc00d8cf90b76 0xde19f809f01ca 0x125c3d881a902c9) (w 0x1e7c65e81170462 0x2c6c0f7814b0f9e 0x114c22780d70442 0x2344297895f04a2))) (q (q (w 0x21e44698817119a 0x27c19f846500e6 0x1e3c3998b870daa 0x6c0f080370092) (w 0xaaa01bcb45014a 0x2eb40958a930436 0x1ccc50f8d2f08be 0x1074129878f0ec2)) (q (w 0x8cc5c3874f08fa 0x5ec5fc89f5003e 0x3944f782b70566 0x14c2b581fa80c3) (w 0x1adc547806108ea 0xadc5ed82b300d2 0x39400d89ef17f2 0xdc0398233013e)))) (q (q (q (w 0x7ec085817080a7 0x3940b485b50442 0x41c5b8406182de 0x1846ad82e5018e) (w 0xabc35b80b304f2 0x2f6c15b80690566 0x1cc11989ef143e 0xdc0b48b8717f2)) (q (w 0x128c54a80e50036 0x21e2029c053013e 0x2a62030c01b16f2 0xdc052c95f015a) (w 0x2b65a280730036 0x233407681cd00f9 0x6443c88d7102e 0x2b42a88b450036))) (q (q (w 0x5e203ec073006e 0x30c08381470146 0x2f34157819302ba 0x88408282790706) (w 0x21e44538a3b16e2 0xadc00d816912aa 0xdc50f831d13de 0x1845c940a38092)) (q (w 0x28c19085510b8e 0x11f400f8b4510f2 0x287c3a789f50502 0x1f45c38bf913de) (w 0x6402980730466 0x7e04f801b006e 0x2d3417c81eb0a9d 0x154c2ac82670246)))))) (q (q (q (q (q (w 0xc04385ef03c2 0x2a540b482e30046 0x257a01bc33f0946 0x1dbc286405381ae) (w 0x26f402981e10442 0x7c04f803700e6 0x42c3ff4037867e 0x2ea444483c10646)) (q (w 0x63203ec01b0002 0x1f438d81710216 0xadc0f08b871752 0x38404385590286) (w 0x8c00180050012 0x124039801b02d2 0x12619f809f006e 0x11e428584dd0695))) (q (q (w 0xf3c0cc82e105be 0xebc681847880fb 0x4bc03e80d3054a 0x12fc3b7823f016e) (w 0x1f60f083cf0442 0x12403e805300e5 0x5a400f8037013e 0x2d140524037867e)) (q (w 0x12600d803700e6 0x21e445381111475 0x2d1400f801b02d2 0x7e01b804900e6) (w 0x21e400c806101d9 0x171c00d88cd102e 0x7c0398b450aa2 0x8443eb4019806e)))) (q (q (q (w 0x1f5a00dc7cf0f2e 0x7e3e787d313ee 0xde275852d00cd 0xfea024c12f0841) (w 0x32fc18d82390122 0x195405540538032 0x8343da89f10316 0x22745c3874f0e36)) (q (w 0x1ce134801880c3 0x6203ec26b0031 0x77400c409f8682 0x2960f180188147) (w 0x62055c3b70031 0x47400c40ad8242 0x2d608c80188167 0x62063c30d0031))) (q (q (w 0x45400c40d78212 0x3f6189801881db 0x6207fc3170031 0xc5400c41038632) (w 0x4261a38018820f 0x62085c31b0031 0x13400c411184de 0x44e0ef8018809b)) (q (w 0x6208ac33d0031 0x9b400c411784e6 0x4760ed80188233 0x62090c3450031) (w 0x111400c4123944e 0x4be22d80188257 0x62099c4d10031 0x319c00c413f98ca))))) (q (q (q (q (w 0x566667801882ab 0x620aec19f0031 0x30b400c4163977e 0x5a6246801882cb) (w 0x620b8cc850031 0x15fc00c41798b36 0x61e3c580188307 0x620c4c6fb0031)) (q (w 0x2aec00c41998656 0x6a64858018833f 0x620d9c93b0031 0x131c00c41b7897a) (w 0x72627d8018838f 0x620e6c5210031 0x326400c41cf8ada 0x74e2b0801883a3))) (q (q (w 0x620eac5790031 0x54400c41db8ac6 0x776267801882a3 0x620efc5930031) (w 0x166400c41e39496 0x7ae492801883cb 0x62031c0630031 0xeac00c41ef8a2a)) (q (w 0x7d61aa801883e7 0x620ffcc3f0031 0x16cc00c420b8b42 0x83e1838018841b) (w 0x6210dc58f0031 0x2c8400c421d928e 0x8ae5578018844b 0x62118cbf50031)))) (q (q (q (w 0x173c00c42378db2 0x8ee20880188473 0x62127c8610031 0x47c00c42598ba2) (w 0x96e2ff8018823f 0x6212ec3bd0031 0x91400c422d845a 0x97e2a48018848b)) (q (w 0x62131c2f70031 0xab400c42678bba 0x17e02f801884d3 0x62135c6b90031) (w 0x186400c426d8c26 0x9c630d801884df 0x62139c8df0031 0x155c00c427596ea))) (q (q (w 0x9ee2e9801884f3 0x6213ec6250031 0x4b400c428188ba 0xa1e2f38018825b) (w 0x62144ca130031 0x5c00c40bf817e 0xd601a8018802f 0x62148c5d50031)) (q (w 0x32fc00c405580aa 0x91e1238018852f 0x62152c5e90031 0x16400c42ab9612) (w 0x4c6098801880b3 0x62156c5f30031 0x2e400c41298252 0x3600680188173)))))))) (q (q (q (q (q (q (q (w 0x62159c4510031 0xac00c429d853a 0x1ee03d80188057 0x6215cc2db0031) (w 0xa5400c4085810a 0xaf66768018852b 0x62160c3710031 0x30c400c42c7943a)) (q (w 0xb361c980188593 0x6216cc4b50031 0x67400c42db8866 0xf5428582ca8033) (w 0xb3c469419d8212 0x7c2165c9190ff6 0xd9c0168487026a 0x18b4236877c805b))) (q (q (w 0x121c2548367005a 0x4d609082cc805b 0x63e16f818f04d1 0xa344388ab10bd5) (w 0xa3615188d883e3 0x21c2151c7d10de9 0x3c2170c869091e 0x2d143f740f19272)) (q (w 0x262c16142e38796 0x34ac4ea42c3896e 0xb5c13442e591a6 0x63c026821f07ea) (w 0x13404282ac843f 0x4409081ce85af 0xfac26482468023 0xfec2fe82f30662)))) (q (q (q (w 0xa74059807b0a36 0x9820e7c00d03c2 0xa9c0f88517028a 0x2c44f487610e36) (w 0x17f43c78b8708be 0x23c0e7851b07f6 0x340f0829d0166 0x7c627a8326839f)) (q (w 0xf0417984c90661 0x340f0808f00f6 0x146c5c3871b031a 0x31e400041cf839e) (w 0x2eb2000c8d71122 0x1ec17983310992 0x794043816a848f 0x101c4b480c3058e))) (q (q (w 0x146c22082470886 0x7843b7800d011e 0x20b5c1cf0166 0x1ec28d895f0892) (w 0x1ee27a851c8003 0x6320e7c0cf0559 0x5ac0008b870e36 0x99c01140018a36)) (q (w 0x21c0a1416b8002 0x1fc2123c02301c2 0x238c46d88c900f6 0x232c0f887ee80f7) (w 0x9864af844903e3 0x7844aa871700f6 0xa8c0708197025e 0x3e406b80b501da))))) (q (q (q (q (w 0x5ac28d800d048e 0x88c1f540018002 0x14c14e82ad07f6 0x14e28d81e10166) (w 0x1ee0478455058d 0xaaa0b5c0b3001a 0xfec0558407055a 0x2cc029816b0106)) (q (w 0x622029c51b03c2 0x21c03d416b833a 0x14e059800d00a6 0x14c28d81450cfd) (w 0x6a03dc14300fe 0x50c03d806900fe 0x146c01c89550dfe 0x6e006808f00a6))) (q (q (w 0x33c400f81cf0215 0x1c3414e801b0186 0x14c28d803912aa 0xb9200dc00d011e) (w 0x8fc06086030a02 0x2ac034807f0942 0x4a418e81e50286 0x20c0a281a280f7)) (q (w 0xab42c180ab0566 0x46a03fc00d019e 0x1fc07481170162 0x6c094807b05a6) (w 0x2e1c4aa871b0dfe 0x7843b7800d0002 0x7a00dc0530a36 0x1240c6401f8072)))) (q (q (q (w 0x120c0a180c3003e 0x1c6c3868005010e 0x1dbc5c389550036 0x23c000851b03c2) (w 0x135200dc053001a 0x35c07c81231686 0x19fa03dc0ed016a 0x4343e9407f8296)) (q (w 0x1c6c06b807f0f7a 0x34400f407f970e 0x1fc0f8401f8186 0x23c01c80d701f2) (w 0x2fc410d407f801a 0x13b46778155047a 0x1fa041c2511326 0x1fe029801b0a36))) (q (q (w 0x1dbc03f80490451 0x14c006800103c2 0x6e00d80ed01ae 0x44c10f8a65058d) (w 0x17c0f282b880a7 0x14e13380530556 0x3fc08581350571 0x8ec110801105ae)) (q (w 0x46000801b031e 0x155416b82bd0285 0xadc11e81eb04d2 0x21203fcba913e2) (w 0xc7407f81dd009a 0x2bb41d8818100fe 0x1dbc05f851b0f22 0x402981e1001a)))))) (q (q (q (q (q (w 0x1562008c0110036 0x1ec4d6404d83d6 0xc7411381d5010e 0x25545d487b10e2e) (w 0x340f0851b056a 0x3b405a80f90762 0x104c05f407f856e 0x3b402682d700fe)) (q (w 0x14c0068011016a 0x21aa000c0010036 0x70c07f400d85c2 0x8443d24011863a) (w 0x1f3a00dc89b1122 0x2026ca170d46 0xa5c1584001867e 0xa82029c10b0502))) (q (q (w 0x29a203fc8591872 0x2f444e408587be 0x21e44d88a110b2 0x15d415083a104ad) (w 0x9040c2848f105e 0x226c44b88a3113a 0x4c41458d328157 0x61434540bd82e6)) (q (w 0x1e444e682148183 0x3a60d684aa819f 0x203a086c069019d 0x10a089c157098a) (w 0x1b542b7894b0df2 0x10e11989850dbe 0x46e1fb80a50ac9 0x46c07f82090b89)))) (q (q (q (w 0x4a646280ad014a 0x4d616f819504d1 0x4fc2df83f90ac9 0x3fa0aac2950146) (w 0x2314056811b0cc2 0x28c16440ad814a 0x83c2b584ba8147 0x40206fc0df0266)) (q (w 0x2e1c4f78a1f0e9e 0x66c1da85fa8237 0x46e08d88d282af 0xadc4fa8cdb04d1) (w 0x8cc4e580430e4e 0x27e04f82488087 0xfec275805d0215 0x150c2a2829a8303))) (q (q (w 0x6840b7849a8313 0x44f782b704d2 0xcec15c820a831b 0x6cc126418f8002) (w 0xc7407e81c302be 0x3f615c8001143e 0xd4c0cbc15f04e1 0x2cc04782c1037a)) (q (w 0x77c02e8230833b 0x47c160814104e2 0x27520d0c0010166 0xb8a0d1c89101d6) (w 0x41e280710342 0x77a0d0c08f0b8e 0x2cc13d85fd0582 0xed40fd41ad8002))))) (q (q (q (q (w 0x356a0dec0df0e62 0x1a415b80fb151e 0x112427a80431362 0x232444988db0fe2) (w 0x8ec2c581ad037a 0x6842e38001026a 0x2d5c056819c81f7 0x287c198419d8166)) (q (w 0xf405b8107063a 0x67417140b781ba 0x51c07d80011812 0x18fc0908c3a833b) (w 0xb1c11b82c3052a 0x39439f86b70352 0x67460481a703b6 0x3ee000814701f6))) (q (q (w 0x5040ef81e301e5 0xb8c000811f0196 0x171c00083c500e2 0x9dc0b440cb811e) (w 0x32c0a0c003000a 0x32e2e3809f0002 0x6760918aff03e5 0x6741da80e303f5)) (q (w 0x19a20cec0b301da 0x2a409c8203083e 0x9cc084828304ee 0x23c038819d0196) (w 0xf1407d82510002 0x54a038c5c7013e 0x411c81df174e 0x2a609a823b0b8e)))) (q (q (q (w 0x224c3d6806f0085 0x314a021c2511192 0x37c39881570062 0x1c409a823b0086) (w 0xc607d80010b8e 0xb8a021c0b704e1 0x93c02180718166 0xf5c04780bb0386)) (q (w 0x2942d5815e8087 0x1adc0a9824f02d6 0x460485cb01b2 0x29406b8152814b) (w 0xc402181a701b2 0x22ea018c00101f6 0x77c021c14b00ea 0x70c10d40a58002))) (q (q (w 0x8cc50f80cf063a 0x33c40a180690346 0x294005811f02d2 0x51c4aa89af0002) (w 0x51c03880010282 0x178c68540718946 0x41c0e1831d019e 0x32e1eb827704e2)) (q (w 0x40468cf10285 0x2c0b4800501b3 0x982065c0010196 0x32c07c80b301ae) (w 0x17c1b640df80e2 0x411c816903be 0x15dc0f68d5a81f7 0x6b407d80f901da))))))) (q (q (q (q (q (q (w 0x4d411d85c70002 0x70c086814281f7 0x2a40b4824f00be 0x4d411d85c70002) (w 0x15dc1dc8d5a8153 0x2a407c80b301da 0x4d411d80fb07ae 0x27c5fc893d01be)) (q (w 0x2a601880010b8e 0x19bc61c8add13f9 0x25dc59840df8946 0xf4427680fb8dba) (w 0xc7411581c306c2 0x33c40d980b10556 0x41a058c0010466 0x2cc209cc2ab0136))) (q (q (w 0x70451a82b71362 0x86c029831d0b02 0x8b427685a70466 0x8cc09c80910456) (w 0x24c04a813900e6 0x8cc058814300d2 0x65c0a5840f01be 0x2a40188001034a)) (q (w 0xf42029cb5704b6 0x13b41198b5301f6 0x41c1f8831d0456 0x61c0bb8277071a) (w 0x19c06f81c308e2 0x14c002814b04e2 0xc4251800116ae 0x7c1b640538152)))) (q (q (q (w 0x7e4aa870d032e 0x3fc13581c30219 0x2d4c048c31d00e7 0x24f400f81a30466) (w 0x14c4aa8bf9135e 0x2a4018800104b6 0x27c038401f828e 0x10943de40538062)) (q (w 0x33c5988a690072 0x8cc5fc89f518aa 0x70c69d821a8073 0x27bc18e82b70072) (w 0x24f40a580df16a6 0x7c07c80b317f2 0x128c000814700a6 0x54a00fc0a90062))) (q (q (w 0x2340cb82730306 0x2ea01cc00101b2 0x14029c2710386 0xe6000825b0072) (w 0x2a401c809f0195 0xe6000801f07ae 0x264c0e1808301d5 0xe405980d70176)) (q (w 0x400f83d704a2 0x169c085401f8152 0x405680370572 0x1d402f8142806f) (w 0x3f40d14039843a 0x25545fc89af13ea 0x1c60008c09006e 0xe403880e106d9))))) (q (q (q (q (w 0x7c60480310946 0xe60a380010152 0x255438b815500f5 0x1c203dc0b50166) (w 0x178c0d1407183de 0x1c412e831d0212 0x302401b8955135e 0x28c14a40378002)) (q (w 0x302403d8039006e 0xc425180a9003e 0xe6452d401f8002 0x2d4c25d8069142e) (w 0x47c09981430346 0x1bfc000819701ba 0x2fe449e8955135e 0x270c60d86ec8063))) (q (q (w 0x6fc1258098806f 0x11cc20a843b0afa 0x58c2738915095e 0x264c224804c8073) (w 0xe404e868d01e2 0x9c402e811d009e 0x1d40a1814b0016 0x51c00f80010062)) (q (w 0xc604785c706de 0xe644882cf1145 0x27bc27b81011491 0x274034823316a6) (w 0x2bc08f81470286 0x1d3c49e820b032e 0x2fe44fa8113170e 0x154400f862f0002)))) (q (q (q (w 0xc425180430b8e 0x9dc0b981e8809b 0x14038c20b04e2 0x171c021804d00f7) (w 0xc600080310946 0x1d3c2f08b451a91 0x7c12883d7170e 0xc62e380310002)) (q (w 0x1361198091143d 0x52c05b808f01be 0x287c5a28a168107 0xdbc047814701be) (w 0x96c04181970296 0x20e018801f0002 0x20c046cc090001 0x49c40c40838062))) (q (q (w 0x362048c81f1386 0x70c138810b0016 0x20c1eb80310176 0xf5c02940938002) (w 0xc40418093000a 0x275450b40318002 0x2744aa89af143e 0x2cc029c0d70d1a)) (q (w 0x7c00080310107 0x3941198bda8063 0x2fe435b833100d2 0x400e89c48127) (w 0x5ec62a809c803b 0x70c02e806d00ce 0x17c085810703fe 0x19e0a380750286)))))) (q (q (q (q (q (w 0x228c04b812900c1 0x1b65c3874f013a 0x3fc083811d0331 0xf5c0368361063a) (w 0x2fe44fa893d00ce 0x7c09a801d0126 0x1fa200ec0010062 0xabc15b89850072)) (q (w 0xe608c80db020a 0xf5c0348bdb0055 0x74070836d0286 0x45fc893d0072) (w 0x271200ec031003e 0x634036409581fa 0x27d4049809500ce 0x745fc893d0072))) (q (q (w 0xe6000801f0062 0xf5c5ed801b1125 0x3840a1836d00d2 0x2fe404986ff0072) (w 0xc4000801d12aa 0x6e000801f0106 0x2f5c44a401d8b9a 0x62c5be806109da)) (q (w 0x25544d787a5012e 0x2b0200fcb870e9e 0xe6444d88590d8e 0xe440a98077143e) (w 0x2e3400080cd01aa 0x1e3c399801b0676 0x3ac0c54031803a 0xc405285e30f4a)))) (q (q (q (w 0x26bc1398107063a 0xcec02e895504ee 0x17240ef8271013e 0xe02018c01b0002) (w 0x1ef201cc9c50676 0x261415f87df1836 0xf5c042868a80c3 0x3540068061028e)) (q (w 0x2e3412d833b0386 0x26bc000819704e2 0x19e5fc893d12aa 0x1b602081610205) (w 0x7400d80670071 0xf5c02d40398062 0x271412d833b0086 0x10c01b405b9146))) (q (q (w 0x27ac0234037828e 0x2924346852f09d2 0x182407781450816 0x1b45c6825b0676) (w 0x178c1a1831d056e 0x2fe44d7893d006e 0xc401c805b12aa 0xc600e801b0002)) (q (w 0x27d416a8989149d 0x2044aa8bf9135e 0xde06e814300d2 0x13ac0398cd30525) (w 0x1d84040843907ae 0x94c678878f0286 0x42e481690266 0x30e4055400b8016))))) (q (q (q (q (w 0x216400f814b0b92 0x1ccc5fc86c31146 0x23c005804d0f1e 0x7400d8001006e) (w 0x25a40dc400b8062 0x1c3461c87c9053e 0x21645fc86c312aa 0x82c04f8276803f)) (q (w 0x61400f40318b92 0x3200fc89b10b2 0x3040ad400d8b92 0x1840a383d70686) (w 0x9c40e1801f001a 0x23c0188bf9127a 0x14499894101a2 0x400e800b0006))) (q (q (w 0x2d0c3cf400b8036 0x2cc07680d7016a 0x7607185c0801b 0x137a00fc42f1129) (w 0x1164334806b004e 0x96410d86230402 0x27bc18e82b71a72 0x2d4000814b143e)) (q (w 0x9dc059801d0112 0x9e07685c9013e 0x13b4087829909d1 0x70c33486030d16) (w 0x96410d82011336 0xf5c2f18343063a 0x25544d7801f004e 0x172404f85cd04ee)))) (q (q (q (w 0x23c07680d701f2 0x2cc000800d003a 0x1fca013c01b0016 0xc9c50f88f7066a) (w 0x23c013868d003e 0x35c07c801b003a 0x4005800d0166 0x1cc42e681da8017)) (q (w 0x9400080e5171a 0xc7450f8a44804f 0x1c34061805f020e 0x63c0ef8955171a) (w 0x9400085c90472 0x9e00d800b004e 0x40a018c5c9031d 0x5ec1548c550386))) (q (q (w 0xadc0368269171a 0x287c4f7802f063a 0x2fe44fa80250002 0x9c01280310702) (w 0x26b2013c00b0036 0x48c5a18731064e 0x2d405980d701da 0x2c012802701f2)) (q (w 0x2d141f4400b8036 0x400583310037 0x9e6588b3e804b 0x1ccc2e485cd010d) (w 0x9400580010f1e 0x3544a489ee805f 0x8cc0394037971a 0xc7401b803980da))))))))) (q (q (q (q (q (q (q (w 0x940058001143e 0x1340cb4037805e 0x274a023c0010676 0x2be42f28b0b0a46) (w 0xf5c0a287b10322 0x23c5c680430c12 0xc7401c8955135e 0xbc01b8047143e)) (q (w 0xbe012800b0002 0x255438689691489 0x344047894913de 0xbc49989410186) (w 0x960058001004a 0x25544d7801b0345 0x56458581788037 0x74047402f80c6))) (q (q (w 0x115c2f2401f803e 0x27bc053814b006f 0xbc00f895f0466 0x3e405980d70036) (w 0x6e0058001004a 0xcc45a2803103f1 0x225c01188930aa2 0x7e00d800b00aa)) (q (w 0x27d418e805901f9 0x7c0008bf9143e 0x8446440258036 0x8c2a88b451196) (w 0x24c5c3874f0312 0x7c00d800b0002 0x1734011401f804a 0x7e00d801f0016)))) (q (q (q (w 0x85418e81c302e1 0x8649e89f516a6 0x1a42f18011019d 0x50c015836d07ae) (w 0x400f800501c2 0x35c17140058036 0x5a00fc0050166 0x3b4271801f01ce)) (q (w 0x6c00280b50166 0x33c410540058016 0x3a2005c0010676 0x53c3674017873e) (w 0xa2200dc0350292 0x7e1d880bd04ee 0x1724012c4ad0009 0x1cc29783ee8057))) (q (q (w 0x419d8125035e 0xa2412981650386 0x642017c115029e 0x1cc034821903b2) (w 0x53c017801f04d6 0x52408a81650386 0x27d44aa89af004a 0xec4000838717f2)) (q (w 0x9c0b0401f800a 0x419d800b0416 0x2b1c1f740279282 0x70c042868b1326) (w 0x9c4346819100ba 0x25544d78149032e 0x1e3c3998bf913ea 0x940a783b10002))))) (q (q (q (q (w 0x173400f8027000a 0xbe01289410056 0xfbc4c985db1a4d 0x26bc0c88085042e) (w 0x1ccc5fc89f512aa 0x50c034868d0f1e 0x53c017814901ba 0xe1c2e6801f004e)) (q (w 0xec400089410056 0x3200fc025000a 0x9400f80b3003a 0xec42258b8c801b) (w 0xac0388000803b 0x94006801d0762 0x10e4116401f800a 0x400581330286))) (q (q (w 0x2e00f80250056 0x340a7803506e9 0x7403d800b000a 0x141d880010056) (w 0x1fca005c00d004a 0xc9c38d88f71652 0x2cc06b868d170e 0xd4047800b01f2)) (q (w 0x1600283b1001a 0x1e92005c04511b1 0x2164448889b0486 0x1ec403285e4801b) (w 0x1bfc1eb817d07d2 0x2fe44fa893d12aa 0x40a00fcb870e9e 0x1f40e4859f0c86)))) (q (q (q (w 0x28412f82f10cca 0xdfc1e785730c8e 0xafc00b87d6804b 0x1ccc4f489b90002) (w 0xae4f78000802f 0x340c017c12d08f1 0xe12018c3cf075e 0xea41d1803984a6)) (q (w 0x2f3c14340438166 0xa940ae85c71086 0x14088821d0002 0xaac532826c808b) (w 0x11e00281110166 0x62026c4ed0461 0xe8c0cf80e3024a 0x6605983670172))) (q (q (w 0xdcc40484f31541 0x374071881f158a 0x154669825c80ab 0x42c034809a80ab) (w 0x1440008143020e 0x41988233007a 0x15402980050b8e 0x6428483310002)) (q (w 0xcc41198a9f000a 0x144155403d8002 0x93c28880b309d6 0x16944a18b25088e) (w 0xdfc01285a303ce 0x2cc21b40258b0a 0x1c9c4e540518186 0x1a400082330042)))))) (q (q (q (q (q (w 0x1461988051058e 0x217c06483050575 0x405980510f9e 0x14601e808f0662) (w 0x1c7c49e80171309 0x4078852917f2 0x2b4200bc3310892 0x1a422480f10fc6)) (q (w 0x8cc00b80c30286 0x81c02983310002 0x23c01280510b8e 0x5e0008005007a) (w 0x419885c706b1 0x1e41064017802e 0x6d404c813d00ea 0x15f412884f10376))) (q (q (w 0x118420f841713a2 0x199c3138bc1063a 0x27c0e289bd0b5a 0x40028233079e) (w 0x10c464889b0804b 0x2cf407984ed05fe 0x10d420184e50a76 0x1400080b306ce)) (q (w 0x51c0328174807b 0x252c37c8a57135e 0x1b6c36e8d2b0d1a 0x11244c289b10daa) (w 0x14e15f80f080a3 0x1f7c3ec84b10fa5 0x401e805100a6 0xf61988017004a)))) (q (q (q (w 0x9440a38d4105d9 0x1b6c5008a57166a 0x236446982bb0dae 0x9401e87cf10be) (w 0x41988233002e 0x22c09b8170804b 0x139407b8b3d00ba 0xf60598367086a)) (q (w 0x5c00080251811 0x27c01d8030804b 0x9400283310002 0x46c46c4025802e) (w 0xc61198b45102e 0x9401885511811 0x5c00083310c5e 0x25240158330802f))) (q (q (w 0x12640e34017802e 0x1411d8195004b 0x176401f80988063 0xd5c1c5841502de) (w 0x6dc3b780310a26 0xf8c09b8153169e 0x13c18e81810462 0x4ac0fe805d0b0e)) (q (w 0x11c15582750006 0x44419880010166 0x3152001c005002e 0x1b54166894b0386) (w 0x4bc4c2817b0326 0x39420e85c3144a 0xa94088821d0002 0x19aa018c5c7000a))))) (q (q (q (q (w 0xa3c0b6859f0d06 0x64c17c82cd04be 0x8c09782af02a2 0x171c01880bf179e) (w 0x410e82a5008a 0x1400b81110662 0x6c424240238006 0x4bc15780ed1a42)) (q (w 0x414880e50416 0xc600280170222 0x71c16c819504bd 0x2fc3b789ef056e) (w 0xcc400080230062 0x8e0018005002e 0x35c15b868d1361 0x394018c26d055e))) (q (q (w 0x1412281110002 0x44401880008077 0xc0118005048a 0x92018c331002e) (w 0xc7410e876f0ad2 0xc4070826f179e 0xcc4011803b017e 0xc00280170222)) (q (w 0xa00bc5c90007 0x27944ce40238b9a 0x35c0bc80c70092 0xa45108143058e) (w 0xf3c250842103a6 0x1dbc00284230002 0x23c129807e804b 0x2cc19d80430416)))) (q (q (q (w 0x108c12288590002 0xe02018c0050006 0x32540184025804a 0x216444d8025030a) (w 0x1dbc0008423048a 0x140018023002e 0xcec49981de804b 0x1242018c0010166)) (q (w 0xa4018804908de 0x41e7842103a6 0xa82018c0050ede 0x21aa01dc2bf1696) (w 0x1b0c01d88710c22 0x180c2768bf913de 0x30c014836b0456 0x834105893304a6))) (q (q (w 0x108c12280b30676 0xc4002876f0002 0xc0118017004a 0x178c008868a8077) (w 0x35c0a3808507ae 0x14211824500c2 0xec5c3871b0daa 0x5c00180250062)) (q (w 0x218a008c0230002 0x108c1228011152e 0x94018803b000a 0x4600b80030046) (w 0x108c1228949164d 0x4445080050006 0xaa00bc0231136 0x108c12280111292))))))) (q (q (q (q (q (q (w 0xe00b80050006 0x4600289bd0acd 0x5e3eb83391221 0xc00082630261) (w 0xd9c59e82648047 0x12ea012c0050806 0x59c1d6813b0832 0x9e4079816503a2)) (q (w 0x4fc2de859d07a6 0x19a412e82250692 0xc08a89bd05b6 0x53c13f402b800a) (w 0x52400c802b0b92 0xa015c003000a 0xac2e480318036 0x4608a80108057))) (q (q (w 0x25c2012c0b30049 0x1eba01dc8d91092 0x34dc11a840d0396 0xb4414281f7045e) (w 0x2c8c6078b3517f6 0x53c128803b0b5e 0x1be439e8a571402 0x149438d87210e3a)) (q (w 0x15443178001070e 0x524012868d0b9a 0x173400d40118022 0x46001802b0022) (w 0x4541e784a91339 0x9c01e401b88de 0x3022012c0050166 0x9e01580010022)))) (q (q (q (w 0x9401dc1490451 0x140a4846f0036 0xac008876f0006 0xa840c283e08037) (w 0x82c49982530186 0x2cc19d814f041a 0xac008878f1372 0x1400180270002)) (q (w 0x21401c8932804b 0x740a7820d0416 0xec401a80050002 0x1f4c5be8796803b) (w 0x21415080c90fbe 0x3b42c18253029e 0x26e40138025003a 0x23c5c3878f0e36))) (q (q (w 0x443b7801b006a 0xc01583b1000a 0x12b400140118002 0x6141c2401b8b9a) (w 0x5c12984191aaa 0x45401181f508d2 0x1dbc000878f1372 0xc01580110036)) (q (w 0xb401d4017800a 0x1400d876f002e 0xc01580110762 0xfcc499820c8023) (w 0x8c405980310052 0x1e7c276868d0456 0x40158011006a 0x4600180050292))))) (q (q (q (q (w 0x5243f280570711 0x4400183b1000a 0x5c01a835c802f 0xec40a480110fca) (w 0x16fc26540038006 0xb9c323846304be 0xe5c008c003000a 0x5e001800506fe)) (q (w 0x6e27f83ff1835 0x46002801106fd 0xd3a00ec5710d69 0xba011c003000a) (w 0xf3c12a82ef0a0e 0xc002809f03ae 0x45c1628048804b 0x9e00180050942))) (q (q (w 0x81429383db0099 0x8cc01087010e4e 0x24ca010c45700de 0x1c6c281402981a2) (w 0xae50f8b87066a 0x157c20d82550c01 0x189c09080490996 0xbbc0e98461058a)) (q (w 0x401283cf013e 0x25a012c0050006 0x228c5c3874f0296 0xb60008003113a) (w 0x27344da87890015 0x2e1c3c882cb0e9e 0x514005c2510466 0xbe00080030296)))) (q (q (q (w 0xa619d80290419 0x4059802d005e 0x171c0128003000a 0x22540bf804a805b) (w 0xc000889d1146 0xbc0058000805f 0x9400181450296 0x2e2e6802d0b8e)) (q (w 0xc000814b003d 0x960a58002803f 0x171c0d585cd003d 0x2cc014400b8016) (w 0x7e00180050002 0x52c1eb8a1b0019 0xc444ce84ed063a 0x142412a84c3011e))) (q (q (w 0x172401180170022 0xf3c00580030002 0x7c013400d800a 0x4006876f1812) (w 0x61400e400d8016 0x216444d88a11122 0x5e0a280028023 0x9400583590021)) (q (w 0x1e9422b897a8023 0x761eb889b1142 0x741a1803712bd 0x2c000800d004a) (w 0x762e48330801b 0x24f44c282b71341 0x149c1d387270ade 0x6434680030002)))))) (q (q (q (q (w 0xf5c0028003028a 0x74000800d004a 0x1fbc01087988033 0x400d8003028a) (w 0x35143f188ca8037 0x2ec400d80f111de 0xf5c00c808f051a 0x94128801d0002)) (q (w 0x442e4800b001a 0x232008c5c90002 0x2002005c0110016 0x29240c8802b018a) (w 0x2e1c38d85e30d1a 0x43c88a570312 0x1e444e68113002e 0x94008800d005e))) (q (q (w 0x7c00540018002 0xca000c0110002 0x734346831d1752 0x305c05f876f054a) (w 0x9f40a5819b01ea 0xadc16e84e3000e 0x2d405980d701da 0xabc50382130846)) (q (w 0x34c122812f04da 0xc00280010222 0x40a680028003 0x2001c0090003) (w 0xddc000400586f6 0x260078000800f 0x2005c0130001 0x2c020400d86f2)))) (q (q (w 0x2d0a007c0090006 0x11244c98091049e 0x8b44aa89af114e 0x2c0018009001e) (w 0x3e000800d000a 0x51c21e8b430785 0xc004822d0102 0x34003800f0016)) (w 0x16e400a4005800a 0x18001000a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h44 h48 h55 h56 h59 h61 h79 h80 h95 h112 h119 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577436 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3960,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1109 82),(R u34 Z1906 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u79 Z335 79),Z4058,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u18 Z1299 18),Z2109,Z3331⟩,⟨⟨Z638,Z4147,Z638,Z638⟩,Z1464,Z2348,Z3688⟩,⟨Z926,(R u34 Z1723 34),Z2693,Z3874⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4002,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u119 Z1168 119),Z1955,Z2998⟩,⟨⟨(R u1 Z423 1),Z4077,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1367 u31 31) u59 59),(R u98 Z2161 98),Z3496⟩,⟨Z664,Z1502,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3761⟩,⟨Z966,Z1766,Z2736,Z3901⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4021,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1211,(R u48 Z2013 48),Z3117⟩,⟨⟨(R Z511 u66 66),Z4099,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1401,Z2259,Z3578⟩,⟨(R u79 Z761 79),Z1533,(R u34 (R u18 Z2551 18) 34),Z3805⟩,⟨Z1021,(R u34 Z1800 34),Z2799,Z3921⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4039,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1254,Z2065,Z3223⟩,⟨⟨(R u79 Z555 79),Z4118,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1430,Z2320,Z3620⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2623,Z3837⟩,⟨Z1064,Z1872,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3984,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1120 82),(R u34 Z1917 34),Z2969⟩,⟨⟨(R u79 Z344 79),Z4063,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u82 Z1319 82),Z2115,Z3339⟩,⟨⟨(R u79 Z647 79),Z4151,(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R Z1473 u31 31) u61 61),Z2364,Z3719⟩,⟨Z937,(R u98 Z1732 98),Z2700,Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4007,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1184,(R Z1979 u55 55),Z3015⟩,⟨⟨(R u65 Z440 65),Z4081,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1381,(R (R Z2195 u44 44) u59 59),Z3524⟩,⟨(R Z694 u16 16),Z1507,(R (R u48 (R (R Z2460 u16 16) u44 44) 48) u64 64),Z3765⟩,⟨(R u18 Z972 18),Z1779,Z2745,Z3905⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4026,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1225,(R u56 (R u48 Z2019 48) 56),(R Z3121 u123 123)⟩,⟨⟨Z522,Z4103,Z522,Z522⟩,Z1407,(R Z2275 u112 112),Z3591⟩,⟨(R u80 (R u79 Z806 79) 80),Z1539,(R u98 (R u82 Z2577 82) 98),Z3813⟩,⟨Z1032,(R u98 Z1827 98),(R u127 (R u119 Z2846 119) 127),Z3925⟩⟩,⟨⟨⟨Z300,Z4044,Z300,Z300⟩,Z1267,Z2077,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z562,Z4123,Z562,Z562⟩,Z1437,(R Z2327 u125 125),Z3639⟩,⟨(R u82 Z902 82),(R u80 Z1649 80),(R u119 Z2633 119),Z3847⟩,⟨Z1072,Z1882,Z2932,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3988,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1141,(R u98 Z1937 98),Z2978⟩,⟨⟨(R Z377 u16 16),Z4067,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u82 Z1331 82),(R u34 Z2134 34),Z3385⟩,⟨⟨Z653,Z4156,Z653,Z653⟩,Z1490,(R Z2377 u112 112),Z3733⟩,⟨Z949,(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4013,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1190,(R u119 Z1987 119),Z3086⟩,⟨⟨(R u65 Z447 65),Z4088,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1391 u123 123),Z2205,Z3540⟩,⟨(R u80 Z701 80),Z1513,Z2511,Z3786⟩,⟨(R u82 Z998 82),Z1790,(R u56 Z2756 56),Z3910⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4031,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1233 u120 120),(R u48 Z2026 48),Z3194⟩,⟨⟨(R u79 Z543 79),Z4108,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1415,Z2294,Z3596⟩,⟨(R u80 Z814 80),Z1549,Z2594,Z3827⟩,⟨Z1043,(R u98 Z1838 98),(R u127 (R u119 Z2852 119) 127),Z3929⟩⟩,⟨⟨⟨Z316,Z4049,Z316,Z316⟩,Z1277,Z2089,Z3317⟩,⟨⟨(R u80 Z604 80),Z4128,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1441,(R u48 Z2331 48),Z3661⟩,⟨(R u82 Z909 82),(R u34 (R u1 Z1666 1) 34),(R u56 Z2652 56),Z3858⟩,⟨(R u18 Z1077 18),Z1892,(R (R Z2938 u59 59) u61 61),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3994,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z1944 98),Z2992⟩,⟨⟨Z402,Z4072,Z402,Z402⟩,Z1343,(R u98 Z2154 98),Z3488⟩,⟨⟨(R u79 Z658 79),Z4161,(R u79 Z658 79),(R u79 Z658 79)⟩,(R Z1498 u125 125),(R u63 (R u48 Z2390 48) 63),Z3756⟩,⟨Z961,Z1746,(R u119 Z2727 119),Z3896⟩⟩,⟨⟨⟨Z173,Z4017,Z173,Z173⟩,(R u56 Z1198 56),(R u119 Z2000 119),(R (R (R Z3096 u44 44) u59 59) u64 64)⟩,⟨⟨Z455,Z4093,Z455,Z455⟩,Z1395,(R (R Z2221 u111 111) u123 123),Z3572⟩,⟨Z722,Z1528,Z2537,Z3792⟩,⟨(R u82 Z1009 82),Z1794,(R u56 Z2768 56),Z3916⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4035,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1242,Z2041,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z548,Z4113,Z548,Z548⟩,Z1425,(R Z2302 u61 61),Z3616⟩,⟨(R u18 (R u1 Z838 1) 18),Z1606,(R (R Z2616 u55 55) u59 59),Z3831⟩,⟨Z1052,Z1850,(R u56 Z2875 56),Z3935⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4053,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1286,Z2097,Z3323⟩,⟨⟨Z618,Z4141,Z618,Z618⟩,Z1446,(R u48 Z2341 48),Z3680⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R u65 Z1692 65) 98),Z2671,Z3862⟩,⟨(R u18 Z1094 18),Z1900,(R (R Z2959 u123 123) u125 125),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3981,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1113 82),(R u34 Z1910 34),Z2965⟩,⟨⟨(R u79 Z340 79),Z4059,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u18 Z1303 18),Z2111,Z3333⟩,⟨⟨(R Z640 u15 15),Z4148,(R Z640 u15 15),(R Z640 u15 15)⟩,(R (R Z1469 u31 31) u61 61),Z2361,Z3697⟩,⟨Z934,(R u34 (R Z1729 u2 2) 34),(R Z2694 u120 120),Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4004,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u119 Z1171 119),Z1958,Z3003⟩,⟨⟨(R u1 Z424 1),Z4078,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1369,Z2170,Z3498⟩,⟨Z669,Z1503,(R u48 (R (R Z2457 u16 16) u44 44) 48),Z3762⟩,⟨Z967,Z1768,(R u119 Z2738 119),Z3902⟩⟩,⟨⟨⟨Z194,Z4022,Z194,Z194⟩,Z1213,(R u56 Z2014 56),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z512,Z4100,Z512,Z512⟩,Z1402,Z2265,Z3579⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1534,(R u34 (R u18 Z2557 18) 34),Z3806⟩,⟨Z1023,(R u34 Z1802 34),(R Z2802 u120 120),Z3922⟩⟩,⟨⟨⟨Z275,Z4040,Z275,Z275⟩,Z1259,Z2067,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u79 Z556 79),Z4119,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1432,(R (R Z2323 u111 111) u125 125),Z3632⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u119 Z2626 119),Z3839⟩,⟨Z1069,Z1874,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3985,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1121 82),(R u34 Z1918 34),Z2971⟩,⟨⟨(R u79 Z346 79),Z4064,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u82 Z1323 82),Z2116,Z3341⟩,⟨⟨(R u79 Z648 79),Z4152,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1478,Z2365,Z3721⟩,⟨Z940,(R u98 Z1735 98),Z2707,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u56 Z1186 56),(R Z1982 u55 55),Z3016⟩,⟨⟨(R u65 Z441 65),Z4082,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1388 u95 95),(R Z2196 u59 59),Z3536⟩,⟨(R Z695 u16 16),Z1508,(R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64),Z3773⟩,⟨(R u18 Z981 18),Z1780,(R Z2751 u125 125),Z3906⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4027,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1230 u120 120),(R u48 Z2020 48),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z528,Z4104,Z528,Z528⟩,Z1411,Z2276,Z3593⟩,⟨(R u80 (R u79 Z808 79) 80),Z1541,(R u98 (R u82 Z2583 82) 98),Z3817⟩,⟨Z1037,(R u98 Z1828 98),(R u127 (R u119 Z2847 119) 127),Z3926⟩⟩,⟨⟨⟨Z303,Z4045,Z303,Z303⟩,Z1268,Z2080,(R Z3228 u125 125)⟩,⟨⟨Z565,Z4125,Z565,Z565⟩,Z1438,(R (R Z2328 u111 111) u125 125),Z3641⟩,⟨(R u82 Z903 82),(R (R Z1654 u95 95) u128 128),(R u119 Z2639 119),Z3848⟩,⟨Z1074,Z1886,(R (R Z2933 u59 59) u61 61),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3991,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z1938 98),Z2989⟩,⟨⟨(R u80 Z384 80),Z4068,(R u80 Z384 80),(R u80 Z384 80)⟩,(R u82 Z1332 82),(R u98 Z2145 98),Z3399⟩,⟨⟨Z654,Z4157,Z654,Z654⟩,(R (R Z1495 u95 95) u125 125),(R Z2381 u112 112),Z3735⟩,⟨Z951,(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61),Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4014,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u56 Z1191 56),Z1988,(R (R (R Z3092 u44 44) u59 59) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4090,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1392 u95 95) u123 123),Z2211,Z3542⟩,⟨(R u80 Z709 80),Z1515,Z2512,Z3787⟩,⟨(R u82 Z1000 82),Z1791,(R u56 Z2757 56),Z3912⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4032,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1235,(R u56 (R u48 Z2028 48) 56),Z3195⟩,⟨⟨(R u79 Z544 79),Z4109,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1421,(R Z2297 u61 61),Z3613⟩,⟨(R (R u80 Z829 80) u112 112),Z1550,Z2598,Z3828⟩,⟨Z1046,(R u98 Z1839 98),(R (R u119 Z2855 119) u120 120),Z3930⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4050,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1280,Z2091,Z3318⟩,⟨⟨(R u80 Z609 80),Z4130,(R u80 Z609 80),(R u80 Z609 80)⟩,Z1443,(R u48 Z2332 48),Z3665⟩,⟨(R u82 Z910 82),(R u34 (R u1 Z1668 1) 34),(R u56 Z2653 56),Z3859⟩,⟨(R u18 Z1081 18),Z1893,Z2947,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3995,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u119 Z1159 119),(R u98 Z1948 98),Z2994⟩,⟨⟨(R u1 Z414 1),Z4073,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1363 u31 31) u59 59),(R u98 Z2157 98),Z3491⟩,⟨⟨(R u79 Z659 79),Z4165,(R u79 Z659 79),(R u79 Z659 79)⟩,(R (R Z1499 u95 95) u125 125),(R u63 Z2394 63),Z3758⟩,⟨Z963,Z1754,(R u119 Z2729 119),Z3898⟩⟩,⟨⟨⟨Z176,Z4018,Z176,Z176⟩,(R u56 Z1200 56),(R u119 Z2003 119),Z3111⟩,⟨⟨(R Z507 u66 66),Z4094,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1397,(R (R Z2222 u111 111) u123 123),Z3574⟩,⟨(R u80 (R u79 Z751 79) 80),Z1529,Z2538,Z3800⟩,⟨(R u82 Z1010 82),Z1795,Z2778,Z3917⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4036,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1247,Z2044,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u79 Z550 79),Z4114,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1427,Z2307,Z3617⟩,⟨(R u18 (R u1 Z840 1) 18),Z1617,(R (R Z2619 u55 55) u59 59),Z3832⟩,⟨Z1057,Z1852,(R u56 Z2878 56),Z3937⟩⟩,⟨⟨⟨Z332,Z4054,Z332,Z332⟩,Z1287,Z2102,Z3325⟩,⟨⟨Z624,Z4142,Z624,Z624⟩,Z1447,(R u48 Z2342 48),Z3683⟩,⟨Z917,(R u98 (R u65 Z1694 65) 98),Z2681,Z3866⟩,⟨(R u82 Z1103 82),Z1901,(R (R Z2960 u123 123) u125 125),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3982,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1114 82),(R u34 Z1911 34),Z2966⟩,⟨⟨(R u79 Z341 79),Z4060,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u18 Z1306 18),Z2112,Z3335⟩,⟨⟨(R u79 Z645 79),Z4149,(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R Z1470 u31 31) u61 61),Z2362,Z3706⟩,⟨Z935,(R u98 Z1730 98),(R Z2696 u120 120),Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4005,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1176 u95 95),Z1962,Z3004⟩,⟨⟨(R u1 Z426 1),Z4079,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1370,(R (R Z2191 u44 44) u59 59),Z3517⟩,⟨Z671,Z1504,(R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64),Z3763⟩,⟨Z969,Z1769,(R u119 Z2739 119),Z3903⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4023,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1214,(R u48 Z2016 48),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z515,Z4101,Z515,Z515⟩,Z1404,Z2269,Z3585⟩,⟨(R u80 (R u79 Z804 79) 80),Z1535,(R u34 (R u18 Z2560 18) 34),Z3808⟩,⟨Z1025,(R u34 Z1811 34),(R Z2805 u120 120),Z3923⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4042,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1262,Z2068,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u79 Z557 79),Z4121,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1433,(R (R Z2325 u111 111) u125 125),Z3633⟩,⟨(R u18 (R Z900 u2 2) 18),(R u80 Z1644 80),(R u119 Z2627 119),Z3840⟩,⟨Z1070,Z1877,Z2912,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3986,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1126,(R u34 Z1922 34),Z2972⟩,⟨⟨Z349,Z4065,Z349,Z349⟩,(R u82 Z1325 82),(R u34 Z2122 34),Z3375⟩,⟨⟨Z651,Z4153,Z651,Z651⟩,Z1479,Z2374,Z3722⟩,⟨Z941,(R u98 Z1736 98),Z2710,Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4011,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1187,(R Z1983 u55 55),Z3017⟩,⟨⟨(R u65 Z443 65),Z4083,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1389 u95 95) u123 123),Z2198,Z3538⟩,⟨(R u80 Z698 80),Z1509,Z2488,Z3774⟩,⟨(R u18 Z985 18),Z1781,Z2753,Z3907⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4028,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1231 u120 120),(R u56 Z2021 56),(R Z3123 u128 128)⟩,⟨⟨Z532,Z4106,Z532,Z532⟩,Z1412,Z2281,Z3594⟩,⟨(R u80 (R u79 Z809 79) 80),Z1542,(R u98 (R u82 Z2586 82) 98),Z3823⟩,⟨Z1038,(R u98 Z1836 98),(R u127 (R u119 Z2849 119) 127),Z3927⟩⟩,⟨⟨⟨Z306,Z4047,Z306,Z306⟩,Z1273,Z2083,(R Z3229 u128 128)⟩,⟨⟨(R u80 Z597 80),Z4126,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1439,Z2329,Z3642⟩,⟨(R u82 Z906 82),Z1659,(R Z2644 u123 123),Z3849⟩,⟨Z1075,Z1887,(R (R Z2934 u59 59) u61 61),Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3992,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z1942 98),Z2990⟩,⟨⟨(R u80 Z387 80),Z4069,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1337,(R u98 Z2148 98),Z3446⟩,⟨⟨(R u79 Z656 79),Z4159,(R u79 Z656 79),(R u79 Z656 79)⟩,(R (R Z1496 u95 95) u125 125),(R u63 (R u48 Z2385 48) 63),Z3738⟩,⟨Z952,(R u98 Z1742 98),(R (R Z2724 u55 55) u61 61),Z3886⟩⟩,⟨⟨⟨Z139,Z4015,Z139,Z139⟩,(R u56 Z1192 56),(R u119 Z1996 119),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4091,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2217 u111 111) u123 123),Z3543⟩,⟨(R u80 Z710 80),Z1516,Z2513,Z3789⟩,⟨(R u82 Z1007 82),Z1792,Z2762,Z3913⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4033,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1236,(R u48 Z2029 48),Z3197⟩,⟨⟨(R u79 Z545 79),Z4111,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1423,(R Z2299 u61 61),Z3614⟩,⟨(R u18 (R u1 Z833 1) 18),Z1551,Z2604,Z3829⟩,⟨Z1048,(R u98 Z1840 98),(R u56 Z2871 56),Z3933⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4051,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1282,Z2093,Z3319⟩,⟨⟨(R u80 Z610 80),Z4131,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1444,(R u48 Z2333 48),Z3668⟩,⟨(R u82 Z912 82),(R u34 (R u1 Z1669 1) 34),(R u56 Z2654 56),Z3860⟩,⟨(R u18 Z1083 18),Z1894,Z2948,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3996,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u119 Z1162 119),(R u98 Z1949 98),Z2995⟩,⟨⟨(R u1 Z420 1),Z4074,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1364 u31 31) u59 59),(R u98 Z2158 98),Z3493⟩,⟨⟨(R u79 Z660 79),Z4166,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1500,(R u63 Z2396 63),Z3759⟩,⟨Z964,Z1756,(R u119 Z2730 119),Z3899⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4019,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u56 Z1202 56),(R Z2006 u111 111),Z3112⟩,⟨⟨(R Z509 u66 66),Z4097,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1399,Z2252,Z3575⟩,⟨(R u80 (R u79 Z752 79) 80),Z1530,Z2539,Z3801⟩,⟨(R u82 Z1011 82),Z1796,Z2787,Z3918⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4037,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1248,(R (R Z2063 u112 112) u120 120),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u79 Z551 79),Z4116,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1428,Z2309,Z3618⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1628 u31 31) u64 64),(R (R Z2620 u55 55) u59 59),Z3833⟩,⟨Z1058,Z1860,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3938⟩⟩,⟨⟨⟨Z333,Z4055,Z333,Z333⟩,(R u18 Z1290 18),Z2103,Z3327⟩,⟨⟨Z628,Z4143,Z628,Z628⟩,Z1452,(R u48 Z2343 48),Z3684⟩,⟨Z922,(R u98 (R u65 Z1695 65) 98),Z2682,Z3868⟩,⟨(R u82 Z1107 82),Z1903,(R (R Z2961 u123 123) u125 125),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3983,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1115 82),(R u34 Z1916 34),Z2968⟩,⟨⟨(R u79 Z343 79),Z4062,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u82 Z1316 82),Z2114,Z3337⟩,⟨⟨(R u79 Z646 79),Z4150,(R u79 Z646 79),(R u79 Z646 79)⟩,(R (R Z1471 u31 31) u61 61),Z2363,Z3716⟩,⟨Z936,(R u98 Z1731 98),(R Z2699 u120 120),Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4006,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,Z1971,Z3013⟩,⟨⟨(R u65 Z437 65),Z4080,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1375,(R (R Z2193 u44 44) u59 59),Z3521⟩,⟨Z691,Z1506,(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3764⟩,⟨Z970,Z1777,(R u119 Z2742 119),Z3904⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4024,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1222,(R u56 Z2017 56),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z520,Z4102,Z520,Z520⟩,Z1406,(R Z2271 u112 112),Z3589⟩,⟨(R u80 (R u79 Z805 79) 80),Z1536,(R u34 (R u18 Z2561 18) 34),Z3809⟩,⟨Z1027,(R u98 Z1826 98),(R u127 (R u119 Z2843 119) 127),Z3924⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4043,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1265,Z2076,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z558,Z4122,Z558,Z558⟩,Z1436,(R (R Z2326 u111 111) u125 125),Z3637⟩,⟨(R u82 Z901 82),(R u80 Z1646 80),(R u119 Z2632 119),Z3841⟩,⟨Z1071,Z1880,Z2921,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3987,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1129,(R u98 Z1936 98),Z2977⟩,⟨⟨Z353,Z4066,Z353,Z353⟩,(R u82 Z1329 82),(R u34 Z2125 34),Z3384⟩,⟨⟨Z652,Z4155,Z652,Z652⟩,Z1481,Z2375,Z3724⟩,⟨Z948,(R u98 Z1737 98),Z2719,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4012,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u56 Z1189 56),(R Z1984 u55 55),Z3071⟩,⟨⟨(R u65 Z446 65),Z4084,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1390 u95 95) u123 123),Z2200,Z3539⟩,⟨(R u80 Z700 80),Z1510,Z2499,Z3784⟩,⟨(R u82 Z997 82),Z1789,(R u56 Z2755 56),Z3908⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4029,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1232 u120 120),(R u56 (R u48 Z2025 48) 56),Z3177⟩,⟨⟨(R u79 Z539 79),Z4107,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1413,Z2285,Z3595⟩,⟨(R u80 (R u79 Z811 79) 80),Z1546,(R u98 (R u82 Z2587 82) 98),Z3826⟩,⟨Z1039,(R u98 Z1837 98),(R u127 (R u119 Z2850 119) 127),Z3928⟩⟩,⟨⟨⟨Z310,Z4048,Z310,Z310⟩,Z1274,Z2086,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u80 Z598 80),Z4127,(R u80 Z598 80),(R u80 Z598 80)⟩,Z1440,(R u48 Z2330 48),Z3644⟩,⟨(R u82 Z907 82),(R u34 (R u1 Z1663 1) 34),Z2647,Z3854⟩,⟨Z1076,Z1888,(R (R Z2935 u59 59) u61 61),Z3949⟩⟩⟩,⟨⟨⟨⟨Z88,Z3993,Z88,Z88⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z1943 98),Z2991⟩,⟨⟨(R u80 Z397 80),Z4071,(R u80 Z397 80),(R u80 Z397 80)⟩,Z1341,(R u98 Z2151 98),Z3458⟩,⟨⟨(R u79 Z657 79),Z4160,(R u79 Z657 79),(R u79 Z657 79)⟩,(R (R Z1497 u95 95) u125 125),(R u63 (R u48 Z2388 48) 63),Z3739⟩,⟨Z960,(R u98 (R Z1745 u66 66) 98),(R (R Z2726 u55 55) u61 61),Z3895⟩⟩,⟨⟨⟨Z172,Z4016,Z172,Z172⟩,(R u56 Z1197 56),Z1997,(R (R (R Z3094 u44 44) u59 59) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4092,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1394,(R (R Z2219 u111 111) u123 123),Z3553⟩,⟨(R u80 Z713 80),Z1527,Z2525,Z3791⟩,⟨(R u82 Z1008 82),Z1793,(R u56 Z2767 56),Z3915⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4034,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1239,(R u56 (R u48 Z2031 48) 56),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z546,Z4112,Z546,Z546⟩,Z1424,(R Z2300 u61 61),Z3615⟩,⟨(R u18 (R u1 Z836 1) 18),Z1552,(R (R Z2615 u55 55) u59 59),Z3830⟩,⟨Z1051,(R u98 Z1841 98),(R u56 Z2872 56),Z3934⟩⟩,⟨⟨⟨Z330,Z4052,Z330,Z330⟩,Z1285,Z2096,Z3321⟩,⟨⟨Z615,Z4132,Z615,Z615⟩,Z1445,Z2339,Z3670⟩,⟨(R u82 Z914 82),(R u98 (R u65 Z1689 65) 98),(R u56 Z2665 56),Z3861⟩,⟨(R u18 Z1087 18),Z1898,Z2958,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3998,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1167,(R u98 Z1950 98),Z2997⟩,⟨⟨(R u1 Z421 1),Z4076,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1366 u31 31) u59 59),(R u98 Z2160 98),Z3495⟩,⟨⟨Z663,Z4167,Z663,Z663⟩,Z1501,(R u63 Z2399 63),Z3760⟩,⟨Z965,Z1763,Z2733,Z3900⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4020,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1210,Z2011,Z3113⟩,⟨⟨(R Z510 u66 66),Z4098,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1400,Z2257,Z3577⟩,⟨(R u80 (R u79 Z755 79) 80),Z1532,Z2541,Z3803⟩,⟨(R u82 Z1012 82),Z1799,Z2788,Z3920⟩⟩,⟨⟨⟨Z244,Z4038,Z244,Z244⟩,Z1251,Z2064,Z3222⟩,⟨⟨Z554,Z4117,Z554,Z554⟩,Z1429,Z2311,Z3619⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u119 Z2621 119),Z3835⟩,⟨Z1063,Z1866,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3939⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4057,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u18 Z1297 18),Z2106,Z3328⟩,⟨⟨Z637,Z4144,Z637,Z637⟩,Z1455,(R u48 Z2345 48),Z3686⟩,⟨Z924,(R u34 Z1719 34),Z2683,Z3873⟩,⟨(R u82 Z1108 82),Z1905,(R Z2962 u123 123),Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
