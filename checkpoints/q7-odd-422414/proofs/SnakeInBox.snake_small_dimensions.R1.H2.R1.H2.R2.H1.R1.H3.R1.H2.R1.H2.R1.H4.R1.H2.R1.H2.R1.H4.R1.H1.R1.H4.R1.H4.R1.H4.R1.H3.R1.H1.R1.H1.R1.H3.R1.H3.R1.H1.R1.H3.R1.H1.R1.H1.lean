import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2568373 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 100066161770526) (lf 90119) (lf 90119)) (lf 88859811084653856798556166) (lf 58829174317131) (lf 15906480301)) (node (node (lf 918820095555379338) (lf 12885770304) (lf 918820095555379338) (lf 918820095555379338)) (lf 1360113478899417126) (lf 132506252353681) (lf 136905641107641)) (node (lf 954862087519248530) (lf 4094074901) (lf 119311441764505) (lf 3162419)) (node (lf 51129237069845) (lf 11946770586) (lf 15101305041) (lf 3441009))) (node (node (node (lf 2617368583) (lf 12885426211) (lf 2617368583) (lf 2617368583)) (lf 8486322024707295297670) (lf 13758980237) (lf 132507192107241)) (node (node (lf 96216999387271) (lf 13825294414) (lf 96216999387271) (lf 96216999387271)) (lf 1450033) (lf 1089988771796639890) (lf 3162371)) (node (lf 87421443301511) (lf 101717107957911) (lf 9150562459341049888920) (lf 3547567)) (node (lf 10671546511) (lf 11953940565911115726914) (lf 1612345848116068390) (lf 3187075))) (node (node (node (lf 13745036271623) (lf 16241680498) (lf 13745036271623) (lf 13745036271623)) (lf 11879653513) (lf 8191291231262545068174) (lf 64329148424243)) (node (node (lf 7600842271574514024582) (lf 136354475212896) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 97318524493969) (lf 16443482325) (lf 3326217)) (node (lf 7896026202252887867526) (lf 66524279136297) (lf 53332555702301) (lf 3539279)) (node (lf 15100747921) (lf 127008023060679) (lf 66527500755017) (lf 131951059927056))) (node (node (node (lf 1812062219) (lf 12214362166) (lf 1812062219) (lf 1812062219)) (lf 7315234859) (lf 101553901283135817486237712) (lf 136905641320661)) (node (lf 5570256915) (lf 11289920812058490978322) (lf 999917878962176150) (lf 3490079)) (node (lf 1269787) (lf 106115288703129) (lf 1827031) (lf 3514795)) (node (lf 1466531) (lf 7047094345) (lf 1117020816129196200) (lf 136349643374616)))) (node (node (node (node (lf 1204359) (lf 117658348077086) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 113813212455051) (lf 16175194287)) (node (node (lf 43432789811215) (lf 13825065027) (lf 43432789811215) (lf 43432789811215)) (lf 97318524510375) (lf 8855446076609906933904) (lf 136905573990584)) (node (lf 47830836387863) (lf 12148170901) (lf 136903762043081) (lf 3359031)) (node (lf 10537361557) (lf 1581121) (lf 106994141370980030466244642) (lf 3539313))) (node (node (node (lf 4765048839) (lf 13825761358) (lf 4765048839) (lf 4765048839)) (lf 2751782921) (lf 15906480269) (lf 132507057856721)) (node (node (lf 96217938911371) (lf 123159664394326) (lf 96217938911371) (lf 96217938911371)) (lf 35737416622097) (lf 5704933397) (lf 3260675)) (node (lf 118207768879239) (lf 101167352135846) (lf 14832787659) (lf 3260741)) (node (lf 10671562897) (lf 14228750536) (lf 131407277777063) (lf 83572547584016))) (node (node (node (lf 84122371432583) (lf 105564793733166) (lf 84122371432583) (lf 84122371432583)) (lf 15637749897) (lf 8781650092016033906830) (lf 134706483716275)) (node (node (lf 44533509398537) (lf 16643981413) (lf 44533509398537) (lf 44533509398537)) (lf 132503030849681) (lf 48934106488855) (lf 3522833)) (node (lf 48929945346057) (lf 35737953443865) (lf 1843421) (lf 3342675)) (node (lf 1008893188419813520) (lf 118211393151111) (lf 108807751456828358694338600) (lf 10939990040))) (node (node (node (lf 5033385995) (lf 12214640694) (lf 5033385995) (lf 5033385995)) (lf 7315365933) (lf 123709085573321) (lf 16712114389)) (node (lf 10403111059) (lf 16308936883) (lf 53332287348821) (lf 3260709)) (node (lf 10671595675) (lf 136902151184553) (lf 14967038111) (lf 3359079)) (node (lf 1384611) (lf 7047028745) (lf 7315742763) (lf 100066027552796)))) (node (node (node (node (lf 1335443) (lf 10604068894) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 1679437) (lf 1080995317645164718)) (node (node (lf 43433863536651) (lf 868419) (lf 43433863536651) (lf 43433863536651)) (lf 96218744414351) (lf 14430150867) (lf 16443613405)) (node (lf 47832446984211) (lf 1098979476296319124) (lf 123709622493337) (lf 3522871)) (node (lf 1302559) (lf 175926222979120) (lf 860261) (lf 3342709))) (node (node (node (lf 10134610055) (lf 15033720928) (lf 10134610055) (lf 10134610055)) (lf 3825541129) (lf 1504246261309063238) (lf 1085498367919587504)) (node (node (lf 113810124955783) (lf 131955757547606) (lf 113810124955783) (lf 113810124955783)) (lf 62126769446957) (lf 6241820693) (lf 3350935)) (node (lf 118209782145171) (lf 1515577) (lf 14161633435) (lf 3211591)) (node (lf 15100797073) (lf 56630687948871) (lf 1071984270166999206) (lf 100065222246416))) (node (node (node (lf 110511187370119) (lf 123156980039726) (lf 110511187370119) (lf 110511187370119)) (lf 58827026554891) (lf 53331750412361) (lf 134156727894194)) (node (node (lf 1204243) (lf 136354877866086) (lf 1204243) (lf 1204243)) (lf 106114751733905) (lf 1540278906820018198) (lf 3490073)) (node (lf 12416393367) (lf 101717107974297) (lf 15101305045) (lf 3490135)) (node (lf 1008911880117485712) (lf 963883583378350214) (lf 136904835915977) (lf 10201096216))) (node (node (node (lf 13624254603) (lf 133053121708086) (lf 13624254603) (lf 13624254603)) (lf 15906218155) (lf 123709085573265) (lf 2039929)) (node (lf 14161240211) (lf 8929043885775664726162) (lf 53332287348761) (lf 3211559)) (node (lf 10671579283) (lf 9150449853405433594024) (lf 1585320401323098192) (lf 3539303)) (node (lf 1482921) (lf 13490512009) (lf 7181262891) (lf 123155772080156)))) (node (node (node (node (lf 1543577607) (lf 11677319203) (lf 1543577607) (lf 1543577607)) (lf 6715398561535624495238) (lf 7315628109) (lf 1657386792527921200)) (node (node (lf 87420906365067) (lf 117661569302606) (lf 87420906365067) (lf 87420906365067)) (lf 1071953480082866342) (lf 16309215443) (lf 1933532)) (node (lf 47832446984199) (lf 1396146674501828630) (lf 136904298930329) (lf 3440961)) (node (lf 157232243326990) (lf 614467) (lf 57731273482311) (lf 3449251))) (node (node (node (lf 13355901063) (lf 1335402) (lf 13355901063) (lf 13355901063)) (lf 12416524455) (lf 131405666967755) (lf 1990771)) (node (node (lf 7600770206283894702214) (lf 126458870415456) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 106114751783085) (lf 16443416787) (lf 3547567)) (node (lf 118209782145159) (lf 35737953558569) (lf 120960373571738) (lf 3359055)) (node (lf 15100780697) (lf 98531217821732469624815622) (lf 1071983720075411622) (lf 117657408552976))) (node (node (node (lf 110512261243017) (lf 131953073193006) (lf 110512261243017) (lf 110512261243017)) (lf 783720904639398026) (lf 62127843434513) (lf 66528306159701)) (node (node (lf 1812127763) (lf 133057014022256) (lf 1812127763) (lf 1812127763)) (lf 8855234388183685070992) (lf 118211661586583) (lf 3359007)) (node (lf 12416393353) (lf 136902151184567) (lf 1843423) (lf 3375457)) (node (lf 417827) (lf 1646665) (lf 136905372803241) (lf 126454038577176))) (node (node (node (lf 11476885643) (lf 117660629778496) (lf 11476885643) (lf 11476885643)) (lf 1062946280693907596) (lf 132505178579089) (lf 1693419988130136120)) (node (lf 46731190542357) (lf 3557187605) (lf 66526963769417) (lf 3440943)) (node (lf 1269907) (lf 1458346) (lf 1585320401323098192) (lf 3391851)) (node (lf 30239724216359) (lf 14564270217) (lf 13429720636300764741676) (lf 136349911810076))))) (node (node (node (node (node (lf 155655) (lf 105563719991326) (lf 155655) (lf 155655)) (lf 88859811120682653817520134) (lf 58829174300683) (lf 131957301805228)) (node (node (lf 918828892453707914) (lf 131954281152576) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360113478899417102) (lf 8855446076609906966728) (lf 136904835801273)) (node (lf 1237015) (lf 7852236853) (lf 123709622509769) (lf 3277107)) (node (lf 33537051025421) (lf 35738221977629) (lf 1013431976714764496) (lf 3457393))) (node (node (node (lf 4764852231) (lf 12886237248) (lf 4764852231) (lf 4764852231)) (lf 1384489) (lf 14832771277) (lf 132507192107217)) (node (node (lf 113809185431687) (lf 131955220676686) (lf 113809185431687) (lf 113809185431687)) (lf 35737416622125) (lf 1744981) (lf 3187075)) (node (lf 100615985504407) (lf 101717107859607) (lf 9150593986187708924056) (lf 3178821)) (node (lf 14966579351) (lf 1679561) (lf 1612345298024710182) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 16643981347) (lf 40133852274697) (lf 40133852274697)) (lf 15637815465) (lf 8781587041621250719886) (lf 7718330451)) (node (node (lf 1187857) (lf 868453) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 14832803989) (lf 3293453)) (node (lf 7896026205551489900678) (lf 66524279136281) (lf 1567303803253391388) (lf 3211601)) (node (lf 15101075609) (lf 118210990497927) (lf 66528037642313) (lf 133050571571216))) (node (node (node (lf 2885804043) (lf 113261912113206) (lf 2885804043) (lf 2885804043)) (lf 4094042157) (lf 123709085573325) (lf 136905641320629)) (node (lf 5570453523) (lf 12282405043) (lf 999917878962077846) (lf 3522847)) (node (lf 17044376608787) (lf 136902151184565) (lf 1827023) (lf 3539297)) (node (lf 1859747) (lf 5436416009) (lf 1117024664621220008) (lf 86871887822876)))) (node (node (node (node (lf 1335431) (lf 123155906297886) (lf 1335431) (lf 1335431)) (lf 100616656707719) (lf 13758980235) (lf 16040911055)) (node (node (lf 43433863553039) (lf 14362001475) (lf 43433863553039) (lf 43433863553039)) (lf 97318524510351) (lf 1728595) (lf 136904768684216)) (node (lf 47832447000599) (lf 16443154611) (lf 119311441666201) (lf 3424567)) (node (lf 14832345243) (lf 35738222010417) (lf 15436898466) (lf 3195253))) (node (node (node (lf 10134560903) (lf 14362001443) (lf 10134560903) (lf 10134560903)) (lf 3825606697) (lf 1695823) (lf 132507057856689)) (node (node (lf 113810124955787) (lf 14362124374) (lf 113810124955787) (lf 113810124955787)) (lf 62126769446959) (lf 6241853525) (lf 3285391)) (node (lf 118209782161559) (lf 101167352135830) (lf 14832787611) (lf 3293509)) (node (lf 12953313433) (lf 1630279) (lf 131407143526599) (lf 86871082516496))) (node (node (node (lf 92918464454791) (lf 11677491246) (lf 92918464454791) (lf 92918464454791)) (lf 8560118009301034123400) (lf 1712209) (lf 134706483585203)) (node (node (lf 10035389090457605750796) (lf 15435907174) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 106114751766673) (lf 1540279456911474758) (lf 3178773)) (node (lf 10330573028832560988180) (lf 66524816023593) (lf 1810645) (lf 3359063)) (node (lf 1008911880251736216) (lf 127007486173319) (lf 136905372803303) (lf 95667712540696))) (node (node (node (lf 5033517067) (lf 126456051843126) (lf 5033517067) (lf 5033517067)) (lf 7315234829) (lf 132505178595529) (lf 16712114357)) (node (lf 12013723795) (lf 12282388627) (lf 66526426882133) (lf 3309861)) (node (lf 10537361547) (lf 136902151184537) (lf 14966972575) (lf 3424615)) (node (lf 1417379) (lf 14027399367) (lf 59930564976683) (lf 105563585773596)))) (node (node (node (node (lf 89070240874630) (lf 131951999451166) (lf 89070240874630) (lf 89070240874630)) (lf 127005875364007) (lf 6241755211) (lf 1974385)) (node (node (lf 25840603750407) (lf 16107044931) (lf 25840603750407) (lf 25840603750407)) (lf 131403384971431) (lf 133605092925651) (lf 16376496348)) (node (lf 30238650327047) (lf 1499191) (lf 136903762026649) (lf 3277117)) (node (lf 1288046537603203086) (lf 12953526449) (lf 893029) (lf 3252619))) (node (node (node (lf 11208351879) (lf 1335397) (lf 11208351879) (lf 11208351879)) (lf 7046897705) (lf 1504246261309063182) (lf 1085498367919390896)) (node (node (lf 113811198697607) (lf 133055269191766) (lf 113811198697607) (lf 113811198697607)) (lf 35737416572945) (lf 7852433429) (lf 3449251)) (node (lf 100615985488007) (lf 35737953558581) (lf 122060556353738) (lf 3293511)) (node (lf 15101075615) (lf 47834057990151) (lf 8781695141208057757862) (lf 105562780467216))) (node (node (node (lf 92919001391241) (lf 11677769774) (lf 92919001391241) (lf 92919001391241)) (lf 11745468587) (lf 62127843434569) (lf 134156727763122)) (node (node (lf 1812111379) (lf 16107044970) (lf 1812111379) (lf 1812111379)) (lf 132504104607913) (lf 119311441748119) (lf 3522841)) (node (lf 14563877015) (lf 136901614297269) (lf 15101305037) (lf 3539287)) (node (lf 1335331) (lf 1035941177416278150) (lf 136904835915945) (lf 113259898847256))) (node (node (node (lf 10403045515) (lf 136351656640566) (lf 10403045515) (lf 10403045515)) (lf 11879686285) (lf 132505178595473) (lf 66527500640313)) (node (lf 14161436819) (lf 1482805) (lf 66526426882121) (lf 3309863)) (node (lf 10671579275) (lf 9150418326558640242840) (lf 193520556802136) (lf 3211625)) (node (lf 1482925) (lf 14564335817) (lf 13355929156955920744490) (lf 10469851164)))) (node (node (node (node (lf 2617319431) (lf 11678277678) (lf 2617319431) (lf 2617319431)) (lf 8486322024707362447522) (lf 14027432139) (lf 13577312604388730732592)) (node (node (lf 96216999387275) (lf 123159127523406) (lf 96216999387275) (lf 96216999387275)) (lf 1071953480082866318) (lf 14430134419) (lf 16376496348)) (node (lf 87421443301523) (lf 1396146674501730326) (lf 136903761928345) (lf 3473729)) (node (lf 10671579287) (lf 680003) (lf 57731273252903) (lf 3473785))) (node (node (node (lf 13356032135) (lf 16107044899) (lf 13356032135) (lf 13356032135)) (lf 11342766217) (lf 113813078204559) (lf 7852679267)) (node (node (lf 7600842263877932630150) (lf 15033253984) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 97318524526737) (lf 14832836821) (lf 3383707)) (node (lf 6715326495144419672198) (lf 35737953558553) (lf 122059885199514) (lf 3440975)) (node (lf 12953297041) (lf 118211393167559) (lf 1908841) (lf 123154966773776))) (node (node (node (lf 900803498022609030) (lf 133052584837166) (lf 900803498022609030) (lf 900803498022609030)) (lf 1417261) (lf 62128917192781) (lf 66528306159669)) (node (node (lf 3422740499) (lf 136355548954736) (lf 3422740499) (lf 3422740499)) (lf 8855301943827497287824) (lf 122609976533143) (lf 3408159)) (node (lf 14563877001) (lf 101717107875993) (lf 15101321431) (lf 3440993)) (node (lf 811043) (lf 5436416071) (lf 132506789159081) (lf 10201415704))) (node (node (node (lf 13624369291) (lf 123158187999296) (lf 13624369291) (lf 13624369291)) (lf 1433647) (lf 132506252353737) (lf 1693419987324829752)) (node (lf 10182981059645553156114) (lf 7852171315) (lf 66526963769369) (lf 3457327)) (node (lf 1269899) (lf 1458330) (lf 15101321437) (lf 3342701)) (node (lf 56628003282983) (lf 15638012041) (lf 16175177933) (lf 10603487262))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10603749406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100617059377319) (lf 12175328511995280900106) (lf 16175194343)) (node (node (lf 1171471) (lf 133053792796736) (lf 1171471) (lf 1171471)) (lf 1360113478899384334) (lf 8265082710607389065360) (lf 136905574121688)) (node (lf 17044108140563) (lf 7852171285) (lf 136904298930391) (lf 3309875)) (node (lf 51131384569883) (lf 35738221912093) (lf 1859683) (lf 3482023))) (node (node (node (lf 2617434119) (lf 1335363) (lf 2617434119) (lf 2617434119)) (lf 3288670247) (lf 15906513101) (lf 132507192107185)) (node (node (lf 113810124972175) (lf 133054732320846) (lf 113810124972175) (lf 113810124972175)) (lf 62125695688749) (lf 6241820755) (lf 3195139)) (node (lf 118208171548823) (lf 100617327796375) (lf 14967087315) (lf 3195205)) (node (lf 14966579343) (lf 1745097) (lf 131407277777123) (lf 3416479))) (node (node (node (lf 9740205152083120300038) (lf 16644333688) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12416524425) (lf 8781650092566125297806) (lf 7718199347)) (node (node (lf 44531361898505) (lf 16107044965) (lf 44531361898505) (lf 44531361898505)) (lf 106114751783057) (lf 16443416725) (lf 3457297)) (node (lf 7896026205551422750854) (lf 35737953542169) (lf 15101305045) (lf 3162451)) (node (lf 15101075601) (lf 127007083520135) (lf 66528037642281) (lf 136349106503696))) (node (node (node (lf 5033287691) (lf 117659958689846) (lf 5033287691) (lf 5033287691)) (lf 7315267629) (lf 132505178595533) (lf 16443662549)) (node (lf 10403094675) (lf 133602945179827) (lf 999917328870719638) (lf 3178789)) (node (lf 17044376608779) (lf 136901614280857) (lf 1826975) (lf 3162467)) (node (lf 434217) (lf 7047159881) (lf 7315742819) (lf 10940022812)))) (node (node (node (node (lf 1204363) (lf 10604027934) (lf 1204363) (lf 1204363)) (lf 127005875314855) (lf 13893197963) (lf 16040911023)) (node (node (lf 25840603750411) (lf 15033172035) (lf 25840603750411) (lf 25840603750411)) (lf 131403519221931) (lf 63227757748243) (lf 1121530463204868280)) (node (lf 30238650327059) (lf 16443187381) (lf 136903762043033) (lf 3473719)) (node (lf 121506572230805) (lf 175926223011896) (lf 16242204834) (lf 3277173))) (node (node (node (lf 11208302727) (lf 14362632278) (lf 11208302727) (lf 11208302727)) (lf 3288670217) (lf 44535523139655) (lf 132507057660081)) (node (node (lf 113811198697611) (lf 126458199326806) (lf 113811198697611) (lf 113811198697611)) (lf 62125695688721) (lf 7852466261) (lf 3293443)) (node (lf 100615985488019) (lf 101167352037526) (lf 14832722075) (lf 3342661)) (node (lf 15100797081) (lf 47834058006599) (lf 131407143526567) (lf 10939924496))) (node (node (node (lf 110510650499207) (lf 113261375242286) (lf 110510650499207) (lf 110510650499207)) (lf 1400875) (lf 53331750412365) (lf 133605898215603)) (node (node (lf 10035389090457605750792) (lf 131956831289446) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132504104607917) (lf 1540279456911474710) (lf 3375385)) (node (lf 10330573028832560988168) (lf 66524816023577) (lf 1810637) (lf 3424599)) (node (lf 1008911880251736208) (lf 127008023044231) (lf 132506789404873) (lf 100065759117336))) (node (node (node (lf 9597722763) (lf 12214681654) (lf 9597722763) (lf 9597722763)) (lf 11879686315) (lf 114912858284177) (lf 16443416757)) (node (lf 14161207443) (lf 16308953267) (lf 53332287348809) (lf 3326245)) (node (lf 1286299) (lf 136901614182553) (lf 1843297) (lf 3457383)) (node (lf 1482915) (lf 14564270279) (lf 7181459531) (lf 113260167282716)))) (node (node (node (node (lf 1105927) (lf 133051511095326) (lf 1105927) (lf 1105927)) (lf 127005338427527) (lf 5167996941) (lf 62129454063665)) (node (node (lf 43432789794823) (lf 16241279043) (lf 43432789794823) (lf 43432789794823)) (lf 131403384971407) (lf 16309199059) (lf 1999084)) (node (lf 47830836371463) (lf 31339772698647) (lf 136904298930377) (lf 3350935)) (node (lf 157232243359766) (lf 12953518256) (lf 958565) (lf 3375481))) (node (node (node (lf 13355835527) (lf 15436374118) (lf 13355835527) (lf 13355835527)) (lf 7046766601) (lf 1504246261309030414) (lf 1085498367650955440)) (node (node (lf 113811198828687) (lf 136353804124246) (lf 113811198828687) (lf 113811198828687)) (lf 62126769446953) (lf 14564368595) (lf 3482023)) (node (lf 118208171532423) (lf 31339772813337) (lf 122060556353690) (lf 3342663)) (node (lf 10537345169) (lf 98530627489893313900199942) (lf 1044962122311188646) (lf 9664225296))) (node (node (node (lf 110511187435657) (lf 126455514972206) (lf 110511187435657) (lf 110511187435657)) (lf 11611234443) (lf 62128917192783) (lf 133605831098546)) (node (node (lf 3422724115) (lf 16241279082) (lf 3422724115) (lf 3422724115)) (lf 132503030800529) (lf 122610110881943) (lf 3244315)) (node (lf 119307280507017) (lf 106115288719529) (lf 14832803997) (lf 3244381)) (node (lf 319523) (lf 1035945575462789254) (lf 128108608430249) (lf 117657945423896))) (node (node (node (lf 11476787339) (lf 12885450816) (lf 11476787339) (lf 11476787339)) (lf 15906250925) (lf 132506252353741) (lf 1693419988130267224)) (node (lf 15944596496403) (lf 3825639475) (lf 66526426882073) (lf 3326247)) (node (lf 10671579275) (lf 9150449853405299277976) (lf 193520556802128) (lf 3309929)) (node (lf 98967590600866) (lf 15638077641) (lf 1941613) (lf 131951865233436)))) (node (node (node (node (lf 4764803079) (lf 12214255651) (lf 4764803079) (lf 4764803079)) (lf 8486285992611741450374) (lf 14832738507) (lf 1657386792527724592)) (node (node (lf 113809185431691) (lf 13825253454) (lf 113809185431691) (lf 113809185431691)) (lf 1071953480082833550) (lf 133605092909203) (lf 1958111)) (node (lf 100615582834835) (lf 1396146124410372118) (lf 9150593986187843240136) (lf 3506497)) (node (lf 10671579279) (lf 811075) (lf 1612345848116297798) (lf 3506553))) (node (node (node (lf 7305658333200028598407) (lf 16107462768) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637749927) (lf 131405532717199) (lf 7852679251)) (node (node (lf 7600842271574581174410) (lf 131956428636256) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 132503030849709) (lf 16443449557) (lf 3178761)) (node (lf 7895918115861830975622) (lf 66524816023607) (lf 1810525) (lf 3457359)) (node (lf 15101075613) (lf 127007486189767) (lf 66528037642343) (lf 126453501706256))) (node (node (node (lf 1138699) (lf 136351119769646) (lf 1138699) (lf 1138699)) (lf 4094009387) (lf 62128917192777) (lf 13724904574675183108148)) (node (node (lf 5570224147) (lf 136355683172466) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 999917878962176198) (lf 3440927)) (node (lf 14564139161) (lf 136901614297257) (lf 15101321423) (lf 3473761)) (node (lf 1368227) (lf 7047028807) (lf 136904835670185) (lf 131951596797976))) (node (node (node (lf 13624500363) (lf 12885729344) (lf 13624500363) (lf 13624500363)) (lf 26941189316623) (lf 123709085524113) (lf 136905641238745)) (node (lf 954848893111279762) (lf 4094107701) (lf 123709622509781) (lf 3506479)) (node (lf 1286173) (lf 1392794) (lf 15101321433) (lf 3285391)) (node (lf 56628540203047) (lf 8560262142083443769480) (lf 16175177901) (lf 10940039198))))) (node (node (node (node (node (lf 1138823) (lf 113260301500446) (lf 1138823) (lf 1138823)) (lf 96218610196615) (lf 13893214411) (lf 16175194319)) (node (node (lf 25840603766799) (lf 136352327729216) (lf 25840603766799) (lf 25840603766799)) (lf 1360112928808026126) (lf 8855446076609906966672) (lf 136905574121656)) (node (lf 30238650343447) (lf 12416622771) (lf 123709622509721) (lf 3326259)) (node (lf 51131384569877) (lf 1423171020843745308) (lf 106994141352965631956762658) (lf 3506545))) (node (node (node (lf 4764917767) (lf 13825064995) (lf 4764917767) (lf 4764917767)) (lf 3825541159) (lf 15906611405) (lf 132507191877809)) (node (node (lf 113811198713999) (lf 136353267253326) (lf 113811198713999) (lf 113811198713999)) (lf 35737416622121) (lf 7852433491) (lf 3227907)) (node (lf 100615582834823) (lf 828762948696850582) (lf 14967087259) (lf 3227973)) (node (lf 999886538786652302) (lf 1745101) (lf 128108608643271) (lf 3383707))) (node (node (node (lf 9740205152083657170950) (lf 100067235512366) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15637881001) (lf 8781650092566125265038) (lf 134706483716307)) (node (node (lf 44533509398543) (lf 16241279077) (lf 44533509398543) (lf 44533509398543)) (lf 132504104607919) (lf 1761367) (lf 3490065)) (node (lf 1253401) (lf 66524816023605) (lf 15101305037) (lf 3277139)) (node (lf 864778000343957648) (lf 127008023109831) (lf 108807456308923179341512744) (lf 86871619387416))) (node (node (node (lf 2885902347) (lf 123157516910646) (lf 2885902347) (lf 2885902347)) (lf 4094009357) (lf 114912858316945) (lf 16443662517)) (node (lf 12013707411) (lf 12148170899) (lf 1777753) (lf 3195173)) (node (lf 1270030489893355530) (lf 106115288604825) (lf 14967038159) (lf 3309923)) (node (lf 10773348927599370633250) (lf 5973286921) (lf 7315742795) (lf 95667980976156)))) (node (node (node (node (lf 1335435) (lf 126454441230366) (lf 1335435) (lf 1335435)) (lf 127004935774343) (lf 113263389532298) (lf 16040714415)) (node (node (lf 43432789794827) (lf 15435874371) (lf 43432789794827) (lf 43432789794827)) (lf 131403519221927) (lf 12470512450370236071954) (lf 942187)) (node (lf 47830836371475) (lf 16443154581) (lf 136904298930389) (lf 3506487)) (node (lf 990878240020267148) (lf 175926223011888) (lf 827491) (lf 3309941))) (node (node (node (lf 13355786375) (lf 15033172003) (lf 13355786375) (lf 13355786375)) (lf 7046832169) (lf 44535523106831) (lf 1085498367919587536)) (node (node (lf 96217938911367) (lf 14362165334) (lf 96217938911367) (lf 96217938911367)) (lf 35737416605713) (lf 7852499029) (lf 3326211)) (node (lf 118208171532435) (lf 100617260679318) (lf 14967005339) (lf 3162439)) (node (lf 12953313425) (lf 56630687899719) (lf 1071984270166999238) (lf 95667175669776))) (node (node (node (lf 92919001325703) (lf 117659421818926) (lf 92919001325703) (lf 92919001325703)) (lf 58827026571307) (lf 62127843434573) (lf 134156727894226)) (node (node (lf 7674638247921714299016) (lf 133056342933606) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833297) (lf 1540279456911376406) (lf 3424537)) (node (lf 10268893321) (lf 106115288719541) (lf 1810589) (lf 3473751)) (node (lf 1008911880251703440) (lf 1035945575865450695) (lf 132506789404841) (lf 105563317338136))) (node (node (node (lf 11476770955) (lf 131953610063926) (lf 11476770955) (lf 11476770955)) (lf 11611234445) (lf 132506252353743) (lf 1117027414004367540)) (node (lf 12013756563) (lf 16308920467) (lf 66526963769431) (lf 3162407)) (node (lf 10671579283) (lf 7084382990303170461848) (lf 1585320401323098192) (lf 3506535)) (node (lf 1417385) (lf 15638012103) (lf 7181459499) (lf 117658213859356)))) (node (node (node (node (lf 1006706695) (lf 136350046027806) (lf 1006706695) (lf 1006706695)) (lf 127005875298439) (lf 6241787981) (lf 1657386792527921232)) (node (node (lf 43433863667727) (lf 16643981379) (lf 43433863667727) (lf 43433863667727)) (lf 792729753094504590) (lf 14295916691) (lf 1999068)) (node (lf 47832447049751) (lf 1396146674501828646) (lf 123709622395033) (lf 3375425)) (node (lf 157232243359758) (lf 581699) (lf 1892455) (lf 3424633))) (node (node (node (lf 11208417415) (lf 868387) (lf 11208417415) (lf 11208417415)) (lf 11879653543) (lf 1504245711217672206) (lf 1085497268139327664)) (node (node (lf 6420178585566483398790) (lf 15033213024) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 62126769446929) (lf 14832804051) (lf 3514795)) (node (lf 118209782210711) (lf 66524279136309) (lf 122060556288154) (lf 3342667)) (node (lf 12953297049) (lf 98531217785703672605851654) (lf 1071984270166769830) (lf 113259361976336))) (node (node (node (lf 110512261177481) (lf 11677810734) (lf 110512261177481) (lf 110512261177481)) (lf 11745452171) (lf 53331750412305) (lf 2007157)) (node (node (lf 5570207763) (lf 16643981418) (lf 5570207763) (lf 5570207763)) (lf 132504104607889) (lf 119311441649815) (lf 3326235)) (node (lf 14563877013) (lf 106115288719513) (lf 14832738461) (lf 3318163)) (node (lf 352291) (lf 1035945575865442438) (lf 136905372803273) (lf 123155503644696))) (node (node (node (lf 13624270987) (lf 113262583201856) (lf 13624270987) (lf 13624270987)) (lf 15906218125) (lf 123709085556881) (lf 1693419988130267192)) (node (lf 29139004497941) (lf 4094074931) (lf 66526963769429) (lf 3359023)) (node (lf 1302683) (lf 12013887643) (lf 193520556769360) (lf 3342697)) (node (lf 1368103) (lf 15638143177) (lf 62129722712109) (lf 133051376877596)))) (node (node (node (node (lf 1543626759) (lf 12215148598) (lf 1543626759) (lf 1543626759)) (lf 8486322021408760414342) (lf 15906480331) (lf 1657386792259289136)) (node (node (lf 87420906365063) (lf 126457662455886) (lf 87420906365063) (lf 87420906365063)) (lf 1071952929991475342) (lf 16309182611) (lf 1949918)) (node (lf 118207768879251) (lf 101717107957927) (lf 8265118743802991411352) (lf 3522881)) (node (lf 14966579355) (lf 696397) (lf 1612345848116297766) (lf 3539321))) (node (node (node (lf 1122313) (lf 16241279011) (lf 1122313) (lf 1122313)) (lf 12416589993) (lf 8781650092566125297862) (lf 7852679219)) (node (node (lf 7600842271574581174406) (lf 133055940280416) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 106114751783081) (lf 14564368533) (lf 3211529)) (node (lf 7896026205551489900690) (lf 31339772715033) (lf 53332555767837) (lf 3490127)) (node (lf 12953264273) (lf 113812943986823) (lf 62129454243913) (lf 9664544784))) (node (node (node (lf 1812045835) (lf 105565330604086) (lf 1812045835) (lf 1812045835)) (lf 3020251149) (lf 62128917192721) (lf 16712114419)) (node (lf 3422773267) (lf 63225610002451) (lf 8191327264458147414166) (lf 3473695)) (node (lf 7969822186296669536392) (lf 136901614297241) (lf 15101321375) (lf 3490145)) (node (lf 1400995) (lf 4899528713) (lf 1080992019110232232) (lf 133051108442136))) (node (node (node (lf 9887797121271134789642) (lf 126456722931776) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11142049619144025096206) (lf 132505178546321) (lf 136905641238713)) (node (lf 954862087250813074) (lf 7852204085) (lf 136903762043093) (lf 3522863)) (node (lf 33537051025429) (lf 11946770586) (lf 15101305049) (lf 3375473)) (node (lf 56628003266567) (lf 1663051) (lf 132507057627309) (lf 95668115193886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x214246fc49909b9 0x17e2470c7bb055a 0xadc42445f98b26 0xaac3d948e3855a) (w 0x10c2472c8e30f5e 0xfcc1d448e788aa 0x11241f5844491d3 0x23b6472861e91d7)) (q (w 0x1da2477c0870505 0x1e9c36c47698f4e 0x1be2479c71711e3 0x16f446048f58f32) (w 0x1e9c38b48f79172 0x22f427d87dc91f3 0x3a41bd48fb91b6 0x23fe35c871e91fb))) (q (q (w 0x1adc38e49018722 0x1e5a481c6e10722 0x241e38c89058f32 0x242e1c889098cee) (w 0x1e063cb87990f01 0xfcc291490d8c3e 0x19e435c879e921f 0x142c1d449118dc6)) (q (w 0x24563d386f69227 0x66448bc8f10f29 0x1e5c3cc875a9233 0x19e448ec5771237) (w 0x24862de8674923f 0x664491c8f10eb1 0x1e52493c577124b 0x1e5c33c49298f4e)))) (q (q (q (w 0x241449047978d66 0x24b63d387589257 0x1e52497c9230aed 0x24842ce89318ed2) (w 0x117c3de49338b7a 0x117c3d54935919a 0x1d5c37549379026 0x24e61d081e70e56)) (q (w 0x24ee33c89070721 0x6523b6c6b50ed9 0x23e437b493d925e 0x24a6494870891f3) (w 0x178a49fc9170329 0x12642994941847a 0x251620d88e89287 0x1e9c3bf4947888e))) (q (q (w 0x119c23683a89293 0x252e48d867888cf 0x1b1a371c6b90dc5 0x7f414046c78ec2) (w 0x584126837c929b 0x1b6437b81970506 0x243449046d98d76 0x1bde2de82b708be)) (q (w 0xcb2486c2ed0655 0x1dfa4a7c1270422 0xbb41bc4951922a 0x2556155839092a7) (w 0x255e37d87850dbd 0x138a4acc45f0aed 0xb6c13c495b8252 0x1d4056809d00da))))) (q (q (q (q (w 0xb6e4a3844880db 0x1b6007806d03e9 0x23b24a3c0730a6d 0x19cc30f48ed8b7a) (w 0x1d643bf83910aee 0xbbc009495d8e2e 0x1e84380495f83c2 0x258609b81a68e03)) (q (w 0x138a4b1c33d062d 0x65a4b2c3eb07e6 0x41c0cc496792ae 0x25ae138869492d3) (w 0xa124b6c54910f5 0x1b7c4b7c6b50df6 0x84c2d849718332 0x25d632f865292e7))) (q (q (w 0xe3c4bbc8f30331 0x25ee1b081f492f3 0x1d7a4bec82d0025 0x260638e897f8ec2) (w 0x1e1439e49838aea 0x1cfe3b0873e930b 0x1acc38549878dfa 0x262649185748d67)) (q (w 0x4a411c8230025 0x15441d448319062 0xd9c4bd498b8aa6 0x1534203853692f7) (w 0x14062808912931b 0x1c6a37dc6b50df5 0xcc418d491392de 0x21dc307884892df)))) (q (q (q (w 0x264623183a8931f 0xc6a4c9c7a70e11 0x241c33c49959252 0x266647f838e932f) (w 0xc6c4cdc9930e2d 0x267e35b870e933b 0x1d324d0c6e10636 0x268e36e874d8f32)) (q (w 0x1e9c3a549a5899e 0x1b724d3c7950e97 0x1ae43c449a98d66 0x1c7e38f89ab8c3e) (w 0x26b6370899f0639 0x1bfa40fc81f0025 0x1d3439d46b98d72 0x219419e88b4935f))) (q (q (w 0x15341d449b190f2 0x219427788729367 0x1d2c3ac49b590ce 0x1ade35b86e0936f) (w 0x219c43d833d1181 0x64e4d281928dc3 0x1ba417086ab0e05 0x20b641681f48d57)) (q (w 0xde24dcc7230741 0x25ee4bd81df03c2 0x1ac60f386b10dd9 0x10d2376c073053d) (w 0x197c34449bb8e72 0x26fe0bd837c937b 0x27061ca826d06f1 0x270e1bd807906f1)))))) (q (q (q (q (q (w 0x69a4e2c9150eb1 0x95c41849c782ee 0x2ac41149c990a2 0x7740f0832e9397) (w 0x5cc05481a6939b 0x272e4e58876939f 0x1c5c35dc6bb1375 0x1aee35d87589377)) (q (w 0x274605a856b034d 0xe524e9c60f0d3d 0x197c32849d5858e 0x276616e837a93af) (w 0x1a7a4edc913071d 0x1e9c39c49dd8aba 0x262a4efc7590f4f 0x160a4f0c81308f6))) (q (q (w 0x175c4c583a908ea 0x278e344868b0cd2 0x1a124f2c60d0d3d 0x261436f49e78cbe) (w 0x27ae2fd863293d3 0x27b610485cf0b6d 0x1c2a4f7c76d0e9d 0x183c4ee470b91ea)) (q (w 0x10fc03b80b691eb 0x26940cc49f1888e 0x27d63cc873a93e7 0x16da4fbc40d0a65) (w 0x6624fcc2130c1a 0x1bb41be49fb9206 0x4a376c69d04ae 0x2734009481b9036)))) (q (q (q (w 0x130c0c68100939b 0x20a4009418d81ca 0x27f618481009053 0x8724ffc2570535) (w 0xfd42f0421d83ba 0xde2500c6330c62 0xbac1954a0385c6 0xfdc31a4a05823a)) (q (w 0x1ad43c14a0787e6 0x213c277885c9413 0x28361e584469417 0x283e0f781f306e5) (w 0x1862508c2a90721 0x5b40e4495192a2 0x7bc0f983709427 0x285e11c821a942b))) (q (q (w 0xea250cc50109bd 0xb741bc4a1b8922 0x246c2bc4a1d849a 0x287e22584468af3) (w 0x1a82510c30706f5 0x143728a238f42 0x93c1288a2583ce 0x289e2dd867684a3)) (q (w 0x1f52514c4fb0cf1 0xcf44404a2b8356 0x1a840024a2d91ae 0xfac1ea46a18d46) (w 0x28be01c84468d47 0x19ea518c6fb0501 0x1112519c31b1252 0x1f82351c4490d46))))) (q (q (q (q (w 0x86a51ac33b067a 0xcf4424421b83ba 0x5dc29a4a37908e 0x28ee03e853a9473) (w 0x19e251ec46b0751 0xd0c5144a3f8686 0x15e627d85791453 0x1212520c1fd0b45)) (q (w 0x290e318863307ea 0xe44522c99b12c5 0x292619e8390948f 0x292e22f82ad0c3d) (w 0x1ce2526c5bd0cf5 0x1ad438d47399292 0x252632b86928d6b 0xe4435ac6b50f05))) (q (q (w 0x294632b8696949f 0x26ca529c33d1005 0x295629989b38a96 0x19ba4a8c9510505) (w 0x266c18c4a57897a 0x1a5a52dc38d14b3 0x17d44a44a5d8616 0x297e295837c9293)) (q (w 0x26ca530c1790a69 0x8dc14d4a638776 0x1de63d2877894cb 0xc4c4d883431455) (w 0x28ae25c84a08f4b 0x111a533c3550729 0x11b40e84a6988d6 0x18b6316860294d7)))) (q (q (q (w 0x18ba536c5f50d31 0x5dc1c04a6f8b9a 0x29ce260869894e3 0x19e23a2c7a10e89) (w 0x42c3eb4a758cae 0x29e60e187c694ef 0x206a53dc46f0b05 0x220a53ec0b1016a)) (q (w 0xaa43e04a7f8c6a 0x9ec1558a8190b2 0x2a064728a809507 0x69a542c343110d) (w 0x14ea543c0b1006e 0x1e643b54a898932 0x182c1e384489517 0x2a3e2a383a8951b))) (q (q (w 0x16f44cac9950ced 0xec2724a918686 0x12ec1d44a93806e 0xcc01d8440952b) (w 0x2a661dd843e952f 0x272e43b80b11395 0x178254dc41d0a69 0x2a7631786330486)) (q (w 0x2a7e25e83f90751 0x13f627e85030751 0xea2550c3c909c9 0x160c271841b07d6) (w 0x2a9638582809547 0xdd2553c5150751 0x13d433c4aa983de 0x2ab616e83809557))))))) (q (q (q (q (q (q (w 0x177a557c30706dd 0x2ac63428689048e 0x2642559c6570ced 0x26ac37f499188d2) (w 0xcac11c821c8dff 0x4a55ac32f1357 0x288c39147c98f92 0x104391c3a1000a)) (q (w 0x53407c80f50086 0x194c45240418296 0x288e306858a81eb 0xea20f4c1e90025) (w 0x16143284ab788f6 0x2aee176832e9573 0xcc455ec5bb0d0d 0x2b061768380957f))) (q (q (w 0xc72561c1fd1159 0x17743424aa5954a 0x15e02b83a8958b 0x1e1a563c3ed07a1) (w 0x12642704ac98ec2 0x256e280895a9597 0x14d4566c4c10c9d 0x13c42b94acf892a)) (q (w 0x2b4e2a4869695a3 0x2b5634282470d11 0x2b5e27283ed09c1 0x2b6618c899b0721) (w 0x211c424885d146e 0x2b7604387b095b7 0x1aac0f34adf908e 0x2b8617d863f0d57)))) (q (q (q (w 0x2b8e0ca89a30999 0x15ca135c26b1271 0x14f40ca8ae59246 0x1584544853302c2) (w 0x2a6c29d4ae78932 0x2ba608481949537 0x16da575c2ed0ca9 0x103a576c3f507d6)) (q (w 0x14d42998aef80f6 0xc644d4819895e3 0xc2c325866e95e7 0x265e4cb838c95eb) (w 0x15ba57bc17706f5 0x172c31a4af993be 0x133c4db857695f7 0x145c28883a8936f))) (q (q (w 0xa842dd86348a23 0x2bf61a683910cf6 0x2ada553c50f154d 0xc2c1bc4ab788ea) (w 0x115c497819695ff 0x247433d4b018112 0x269248ec5bd09f6 0x2c0e574810909e2)) (q (w 0x2c162b383c709c9 0x29963078a65053d 0x2c1e03d80730889 0x185a3afcac90ebd) (w 0x10c22dfc5bf08ba 0x2c262bb8ac993be 0x267e18c899f0ea1 0x10cc585c9e90331))))) (q (q (q (q (w 0x2c3e16e8318961b 0x654588c9a90631 0x13344d181989627 0x2c5e22a8616962b) (w 0x269608b89a50329 0x16c258cc55910a1 0x15da58dc20d0b9e 0x8dc10e4b1d88a2)) (q (w 0x82c1ad832c963f 0x15cc3af86169643 0x1cb639683a09647 0x15ca592c1610329) (w 0x24b43844b278a7a 0x18a434247098ae6 0x2ca608b8198925b 0x1d42595c10b136d))) (q (q (w 0x6b40a047518ec2 0x2cbe22a8b08965b 0x1c843884b318762 0x137401c84e08e23) (w 0x111401a843e9667 0x12e02580ce966b 0x2b6a59bc98b0d2d 0xc7256dc8491502)) (q (w 0x139c3454b398e22 0x2ccc1e984dc9677 0x2cfe22a8574967b 0x2d0621f8b3507a9) (w 0x1872491c923032d 0x14142c14b4388aa 0xcac01b821c968b 0x117c2ba4b478652)))) (q (q (q (w 0x1e143ae85749693 0x15da5a5c6170f06 0x185c3c187850eba 0x2d3608b81948f07) (w 0x2d3e21384250b05 0x197439587570f1d 0x16f42ce4b518742 0x2d5611f832c96a7)) (q (w 0x2d5e3ad874d0999 0x1a2a5acc3550651 0x2d6e2e985b10472 0xf42393c7270741) (w 0x2d762d785b10076 0x25062d789410b71 0x1f2a5afc5cb0d09 0x211c51b83430386))) (q (q (w 0x2d8e32f869296c3 0x2d8a5b2c9891649 0x8f42ef4b679366 0x2dae08487ca96d3) (w 0x19d2395c72b0741 0x47c3e54b6d9236 0x2dbe27384fb09c2 0x10cc5b8c9df0ae9)) (q (w 0x2dd622b808916e7 0x1cf43c286df032d 0x2dde04484350e7b 0x14ea5bcc6bb0aed) (w 0x14f42ba4b7b82f6 0x2be657c88e696fb 0xc625bfc109136d 0x152c3494b81822e)))))) (q (q (q (q (q (w 0x21545a988589707 0x239c4fa876a970b 0x18c23b5c859170a 0x2be24fac2a10b76) (w 0xec44734af988aa 0x29ee2ae8a7a970b 0x18ba5c3c3c709b9 0x269c2654b898b96)) (q (w 0x2e3604481969717 0xca25c7c33b0721 0x27f25c8c32b006e 0x78c2c549fd81ce) (w 0x8660ee82188b17 0x1632110c1dd0441 0x784178458d83c6 0x9660ef825885e3))) (q (q (w 0x263210fc1dd043d 0x1584544498d8ac6 0x2a061c48a809513 0x285a53ec0ab14f9) (w 0x78c5114a1783ba 0x2d162ad8b449447 0x19722e3c5910b8d 0xe5c1dc465d8b2a)) (q (w 0x10161cc84048773 0xb822e4c5910b91 0xe6c24742e183b2 0x80e0ea8202891f) (w 0xeda100c1d50401 0xe5c1da43b7872e 0x161e0ed8586876b 0x27da0edc1db0b11)))) (q (q (q (w 0x159c55045898ac6 0x2a1e2b58a8693ef 0x22d2550c1271641 0x165457047a58f4a) (w 0x9460eb825095c3 0x12590c4f11655 0x1abc00246ad8d5a 0x1a9635280048d5f)) (q (w 0x12353c6a70009 0x1b940f340058d52 0x1b9637381e68d53 0x79a373c6e903cd) (w 0x1c941d041e78dd6 0xe8639483a08dd3 0x1b12367c7990d9d 0x1d8436846c58f0a))) (q (q (w 0x1b2639086c88da3 0x1d92369c7210da5 0x1e8439746eb8f42 0x1bbe3d086ee8e43) (w 0x1a92392c7a30f15 0x1e8c37246a58f46 0x1ba63d186e88dcb 0x1c9a353c7930d4d)) (q (w 0x1df400247278f26 0x1b9e3be86e6800b 0x1b0a1d0c77d0741 0x1d5c39946c38eae) (w 0x1ab63ab86ac8e53 0x1b02395c7570e55 0x1c5436b46c18e2a 0x1bd638a86f48daf))))) (q (q (q (q (w 0x1aba383c7150e0d 0x77400946af8e2a 0x7b60f6801283bb 0x4a0f1c1e30025) (w 0x77c00941d383a6 0x7860f0801283bf 0x4a0f5c1eb0025 0x20cc0094715904a)) (q (w 0x1cce3fe80128e5f 0x4a3abc8350025 0x20f400947619082 0x1df63f280128ecb) (w 0x4a3c2c8450025 0x1eb4009478b9072 0x2e00581f48027 0x7d2007c00f03e9))) (q (q (w 0xe742c340118022 0x76e1ce81da83eb 0x76a0fac58f03e9 0x12e457a41db8b1e) (w 0x163e212862c8b0f 0x1caa316c1d915c1 0x24823c9c4f309d6 0xe2c33b47999716)) (q (w 0x1254332864e8717 0x8723d0c58b0752 0xcc19747a3805a 0x3c00581e08f5b) (w 0x1ff621386328fcb 0x209623a84630c21 0xdea419c07904b1 0x1ad430e483581e2)))) (q (q (q (w 0x1ab438246b5871e 0x20f620f86989073 0x21162a388418a66 0x1332412c8250d3d) (w 0x6b43ff8117133e 0x160c5b084e70a42 0xb741768847104a 0x122c3d08547074e)) (q (w 0x2b8642e8499109e 0x45c33c89a70999 0x1ffc195884716c2 0x14840ae81ad02a6) (w 0x195c412858309ce 0xe9c2c58ae10ca2 0x1264427848b0a8e 0x1e8642e87a1108a))) (q (q (w 0x1e84412c65f15a5 0x2b862038b408f43 0xc623c9c79303cd 0x17ec54e4af58e22) (w 0x2b3625b8acc953b 0x2cae32884b90ca9 0x1e825a0c73d086d 0x181434f47a18ab2)) (q (w 0x15142158af09717 0x182c34f4b938752 0x2e4c5cbc84d172b 0x2e4e1d484950f42) (w 0x66408a810f0d5d 0x2e4e2ac8b929733 0x9625cdca090c39 0x241c33d4b9d80ea)))))))) (q (q (q (q (q (q (q (w 0xa842dd89078722 0x206a5cfc6330c5e 0x2e8600780110016 0x116439ec73d0865) (w 0xb7455c4ba38112 0xca410b881a9573 0x1a625d2c2ed02f6 0x2e4c2128b930a8e)) (q (w 0x2e8c5c58858974f 0x5841ff8407109a 0x148424c8a9b0a66 0x6cc0e187af0ffe) (w 0x160c1d387a1038a 0x1a625d4c5590a8e 0x179c30e4bab8bf6 0x22422c8433175b))) (q (q (w 0x1c6c50487170f4e 0x2cd40bd80b6975f 0x182c203898d088a 0xe444868a36816f) (w 0x2a0405b884d175e 0x1ffc3d78bab10b2 0x6b40ae81530382 0xe9c3d088570a42)) (q (w 0x15642a3858310ba 0x2e4c5d38ba91092 0x4c409c881a816f 0x2436302862e8f43) (w 0x156405b84991081 0xdea05bcb930a8e 0x106c2994ba785da 0x151c2ac8b450932)))) (q (q (q (w 0x2ec60848ae29753 0x5845d881770ffd 0x122c27385190f96 0x109429985370b06) (w 0x2ea44278b63083e 0x2e4c2ac8547016e 0x185c39c8430816f 0x2ea625c86969727)) (q (w 0x13325d9c10309c5 0xcc0ee4bb58216 0x13d40848b14976f 0x2ee65288678962b) (w 0x2ef63a58bbb8f2a 0x2efe37287730b8d 0x14da5e0c4f50f2d 0x2240c94bc382ee))) (q (q (w 0x1a3c42b41938762 0x2ccc074881a978b 0x14cc29a807b09c2 0x1b7431e8796978f) (w 0x2c523cbcae91762 0x6cc3e587ff0112 0x1c5c57e4bc98386 0x2f2e36e88f1120a)) (q (w 0x14d25e6c6690d2d 0x58429b4bcf82c2 0x2f1442d4bd187fe 0x1a4a5e9c0b7178b) (w 0x1c7c1c84bd58cd2 0x2f5e0b089d88e3f 0xee25ecc03509c9 0x15da5edc6e90e62))))) (q (q (q (q (w 0xee25eec71d12fe 0x8cc2e34bdf8046 0x15542ab83a897c3 0x187c11586768aab) (w 0x17342d74be38b8a 0x18c25f2c3c10c0a 0x57a5f3c63307ea 0x2f7c2184be9861e)) (q (w 0xa841c84bdf8866 0x2fb616b863497d7 0xecc267801f086d 0x19ec17f865c97df) (w 0x1994249864e97e3 0x2fc65f8867497e7 0x10c25fac6670ca1 0x1aba209c4170826))) (q (q (w 0x10d42188065003e 0x133c06e848e803f 0x107c20740dd8996 0x19d45f0867897ef) (w 0x2fe6374877317c3 0x150e39387550a85 0x1c9e1e6812909c9 0x10d421880650809)) (q (w 0x1d5622a857680cb 0x2f1e2b08499178d 0x15ca5fdc6b10eed 0x57a5fec38d1302) (w 0x2d343ff4bff93fa 0x300e1ff84329803 0x14da602c6f30401 0xfbc2d84c0782ea)))) (q (q (q (w 0x85c55d4c098b72 0x20f45784c0b908e 0x303e2158c0d8a66 0x652608c83d081d) (w 0x1e7c609c1030dc6 0xcc410b86791576 0x5840bc8ba51036 0x194c32b8c110a72)) (q (w 0x30562b287ff05da 0x11342528a5117f1 0x2b8c49e857308a2 0x1b7447889050eb2) (w 0x304429c8161164a 0x214c60a8847022e 0x1ffc2cb842b1096 0x282c5e28c0f0aca))) (q (q (w 0x2fe6309885d109e 0x14e460bc07d06f9 0x2fe65fc8c1982f6 0x24f260dc42b1821) (w 0x45c60d853902c2 0x1ffc2158c15108e 0x282c5e28c0f0aca 0x216422a885d109e)) (q (w 0x302a5fccc1917f2 0x1ffc5718103022e 0x304429b816102ee 0x302e24f848b1036) (w 0x6a430282dd15b5 0xe0408181410356 0x14da56dc1a70d3e 0x213c605817b182e)))))) (q (q (q (q (q (w 0x2f145fc842b1416 0x1a5c325837a9817 0x302c60ac52f181f 0x15ba5fccbc517f2) (w 0xca422a83311296 0x194c2d688590cae 0x1a7c1768aeb1716 0x1ffc5728b4c9297)) (q (w 0xc72572c16102ee 0x2f8c19b820105c2 0x123c2538be10cf2 0x1d243bb87030de6) (w 0x10bc35780050d5a 0x13345f784cf02c6 0x282448281950332 0x1b8c38887a70e96))) (q (q (w 0x1d8c3ac875d0eb6 0x2b6c3ff81170ae6 0x1c006805d00ee 0x14ec1ff840f00fa) (w 0x212c4a5884715ca 0x213c42e842b1032 0x2f142cb86391416 0x26cc1ec854d0a7a)) (q (w 0x165fc854f0fce 0x3012217c07d081d 0x58c1a080950d5a 0xc640cc831d02ca) (w 0xbb44238117169a 0x1b8c388837b05ba 0x149c3ff85730ec6 0x206442580050aca)))) (q (q (q (w 0x165c505884f10ba 0x153c3f3853d178a 0x2d5c2b9400597f2 0x28dc54083908de7) (w 0x1ffc0d581a91092 0x133408581170f96 0x1d8c3ac88ff0e96 0x211c42c84550ade)) (q (w 0x14942958ba71716 0x2fe429e80050916 0x2f14505884f10ba 0x1c0e2c58aea800b) (w 0x1ffc38189a5108d 0xec429a816102ee 0x282c5e2800510aa 0x143814adb909e))) (q (q (w 0x1f412c4b57978a 0x1a641be827117c7 0x1d4c3718b250a72 0x2d5c4238117099e) (w 0x282c56d85650ffe 0x213c00288550762 0x2d5e0b6837a95b7 0x14ec5f7cc17081d)) (q (w 0x1c0c423854d15ca 0x1456d853d0856 0x2b964278a0b178a 0x1d2c4238117099d) (w 0x15cc1bd875905da 0x2b942b285270ffe 0x2f145058adb0a7a 0x213c00288550762))))) (q (q (q (q (w 0x14dc60b8c1095b7 0x23c3914ae58856 0x65c209853f08a2 0x2c9408785730aee) (w 0x206c3f387ff002a 0x5840bd816d02ee 0x2064425885315ca 0x26143a986e3093e)) (q (w 0x132c3a6875b0e9e 0x305442a83b10916 0x145058adb178a 0x1d343ad8b27109e) (w 0xec456d848b0996 0x282c427800510aa 0x104e1e684e2800b 0xea2391c3c309c5))) (q (q (w 0x30323f3c95b0786 0x15842158bc50932 0xe7c5f84adb800a 0x1ac43bd87910bf2) (w 0x19ec132822b05fe 0x2824482861f1242 0x15bc591875d0eb6 0x26240ca422b8b7a)) (q (w 0xbfe2b0869e84cb 0x2c3a1cfcb7111cd 0xd0c18c45f98e22 0x1dee16e82ed108e) (w 0x1954348890d0b15 0x1d8c388877b0ca6 0xfdc08187cb0ae6 0x1374272850b07e6)))) (q (q (q (w 0x305c544490d8a7a 0x162c32a895f02f6 0x2b9624c83c30782 0x2b9426e84e71219) (w 0x12642b0885d1366 0x21544a58846921b 0x194c32b89210af2 0x1d6c38889050ef6)) (q (w 0x40c2b787cb0ec6 0x137427284e70a16 0x1daa2b7c4550a7a 0x8ac59185e70bca) (w 0x16f422a881910a6 0x215a115c85910aa 0xffc3b58b930bca 0x2dbc40d817b1512))) (q (q (w 0xf0442a85bd0456 0x26cc2b783ab0786 0x1264486885908aa 0x2b6c29e8bc50c72) (w 0x16002885d0ac2 0x8ae33382e90ca1 0xdf22b7c7170721 0x3c4250457982d6)) (q (w 0xec4265476b8a6e 0x20d607988348ef7 0x156434f490d8942 0x160c23d8bd29297) (w 0x2b96207853695b7 0x2bc4250800d01e2 0x145c5b584cc961f 0xbb41944b2589ce))))))) (q (q (q (q (q (q (w 0x2c660028b1896d7 0xe025b7c64b15a5 0x2dc629b842f885e 0x5845b84b9382ee) (w 0x2e4c3ff8bb116e3 0x1f2c578848b16de 0x139c2818517109e 0xe8c2158b1915b6)) (q (w 0x144288bc5016e 0x2bc45b78b9295b7 0x2c6605b83a30ab2 0xbb41bd8ba50c21) (w 0xe441988b610d3e 0x239458c87ff175e 0x122c24f8bc91092 0x11f43d7885715e2))) (q (q (w 0x217421585590b06 0x21445e280b70746 0x2c6656d8859000a 0x2f1458c8bc7109d) (w 0x19e44a4861c9633 0x1c6438d89051412 0x239422c834d0722 0x6c40d987af1092)) (q (w 0x2ec45b78b709293 0x139c1d18af10916 0x1f2c281884f0afa 0x25243ff80b70a2e) (w 0x2c6427385170f96 0x21742158adb10b2 0x144288bc5016e 0x252635887908afb)))) (q (q (q (w 0x15f256dc08f1449 0x1600288510a92 0x8622bec3590729 0x17ec3494b198076) (w 0x16c458c85ae96c3 0x2dbe25a89449633 0x1236246810f09a1 0xea25b8c5d70751)) (q (w 0x16ba27fc50909fe 0x4e42094b938ba2 0x16bc1f68b5c974b 0x146c28983a8975f) (w 0x122c5e78b4c9793 0x12ec21188e8979f 0x1dae3b5853291d3 0x2fe633583530d0d))) (q (q (w 0x33a602c66b0d2d 0x3bc1784c0b8106 0x30461bc8c0d86fa 0x23c04a86af0e6d) (w 0xec4246843500ca 0x1236175832e80cb 0x174c60cc35d0d15 0x2f4e1d28bd29837)) (q (w 0xdb43e5810b108d 0x112c31a4c1d86ba 0x308624f8654983f 0x14ca611c1070329) (w 0x2d8a612c427083e 0x17d45914c278a9a 0x26cc42c8b6308aa 0x139c2dd83f70b96))))) (q (q (q (q (w 0x30a620785389647 0x12642b08c2509fd 0x30b621183a89857 0x309e27f8c2b184d) (w 0x25ac615c17706f9 0x307408b8ba10ffe 0xc1c17688470632 0x30be198865f05ba)) (q (w 0x2d8c60286011741 0x1a7a618c9b30752 0x1ffc55d85650b5a 0x1f2c0858109108e) (w 0x40c60e8c310a36 0x194c24584b5099a 0x1c443a58c2f0ca2 0x197c27387630eb2))) (q (q (w 0x1a1c2b98c27109e 0x197c27388511646 0x1a5a591c005178a 0x197c5918c1d8a7a) (w 0x2162591c005178a 0x17b45b185fb11ce 0xfdc2ce89b30752 0x1db461786870b76)) (q (w 0x1d4c3a78711130a 0x194424584b50996 0x21542c583b10c9e 0x215c613884f1646) (w 0x145e284e70cbe 0x11541cf4b2390a2 0x2d2e2fa8b4a873f 0x1a52617c5f50d29)))) (q (q (q (w 0x16ec42884551696 0x2f14591865f0d0a 0x17f434a4b4b800a 0xea42fd8b629863) (w 0x193c619c4951366 0x21642e585d70b16 0x2c8c32f86851696 0x197c60e8005178a)) (q (w 0x2d1a591c005178a 0x1c09d4b4b85da 0x30de2a48582986b 0x145432f868507ea) (w 0x145e28b23016e 0x142ac8b22800b 0x2c8e12185de800b 0x30e630583c70b5d))) (q (q (w 0x2ac261dc4070ed5 0xea261ec3a50cd2 0x27440d4c3f8972 0x145cb4c418146) (w 0x25be08b896e972f 0xea25dac4f11769 0xe9c61d4bcd979a 0x26cc5ea83a89887)) (q (w 0x65c0b28b9897ab 0xe4017815e9733 0x1d7c30e4c4587aa 0x132c01383b6988f) (w 0x161c34d4027899a 0x246e48d85729893 0x312e15882b50d61 0x6ac3ff4c4d8722)))))) (q (q (q (q (q (w 0x31460198218989f 0x162c629c4990c9d 0x197c002884d172a 0x271a62acbc510ba) (w 0x45c3ff8a7d94fa 0x133408182ed108e 0x193c328848b01e6 0x1d643a58b970b16)) (q (w 0x315e32f8005109a 0x1a5a62cc41d1529 0x315c2b94c5b8a9e 0x214442e8c55109e) (w 0x2b9c3ff4c55978a 0x21343d08137081a 0x193a3d0c103000a 0x241449086570b16))) (q (q (w 0x15cc42a88590eb6 0x313c3e54ae78932 0x211c51b810b022e 0x194424582ed099a) (w 0x248433d86570c9e 0x1d643ad874b120a 0x162c2b98a378b7a 0x2e5c42a8ae7109e)) (q (w 0x21645e2885118aa 0x127409884e095cf 0x1986330864e972f 0x313e24f81790a75) (w 0x174462ac9b30d2d 0x197c57384e70d0a 0x1a5a62bc85d178a 0xc1c5d0896b14be)))) (q (q (q (w 0x315c2c5864f0ca2 0x217432f868915aa 0x297e57384e7178a 0x282c46f8a63178d) (w 0x2b9c2738a5f0ce2 0x2f144288005109a 0x28f62328a3c94bf 0x1d8a531c46b1531)) (q (w 0x8fc31a4a999202 0x181c34f4ae78d0e 0x297c002884d1743 0x315e332869694bf) (w 0x297a62ec72b0f1d 0x297e002884d0ac6 0x287a62fc4ef0aed 0x3a45824a1f8756))) (q (q (w 0xfdc4a04c6181e2 0x2db42bb4c638b5e 0x174c1b6868a96db 0x182c1de8b9298cb) (w 0x319e2b1869e9727 0x180a634c005109a 0xe9c3014c6b83de 0x31be225893c98db)) (q (w 0x4d401887ff088e 0x2c1463081031036 0x31c60b0860b078e 0x211c0ca89171451) (w 0x4d408187a10ffe 0x3bc1dd881b09ca 0x193c32a85230cae 0x1f2c638858b17e6))))) (q (q (q (q (w 0x217420381610a02 0x309c29985890a6a 0x21445e3849909ce 0x158c5e28a5f0a7a) (w 0x319a3d0c005109a 0x1442687cb8c16 0x31c63af861e978f 0x1a5a639c45f12b2)) (q (w 0x31de5058c758cbe 0x5840bb8c01108d 0xdea600c53515d6 0x31041d584410a62) (w 0x122c24f864b0f32 0x112c3d786e31802 0x24842bb89590f3e 0x195c32f885d146e))) (q (q (w 0x162c30388590d2e 0x2f1c42a8c7718d2 0x2f142b187a1109e 0x14f44288005109a) (w 0x151c61d479994be 0x1ebe085831a8f43 0x28de24c83bb09b9 0x13343ff810314f9)) (q (w 0x3004245849f164a 0x1e7c3ca86e30e96 0x216434b86571242 0x182c30388550b16) (w 0x140c42e884f18d2 0x139c5e280b70a2a 0x15744c885490b06 0x14426879917a6)))) (q (q (q (w 0x2de3358688800b 0x2bca3ccc8e90d09 0x19f43494855820e 0x128252fc5fb0c5e) (w 0x118c5534a7d81e6 0x2f161b4868a964b 0x1a5253dc54914f5 0x311c4ac4bc784ea)) (q (w 0x31c42bb4bd388be 0xdc07681dc9803 0xa7410a858a9877 0x311e09a81a69883) (w 0xdf2634c3c909c5 0x10ec29d4c7784ae 0x21ca21dc49b09ca 0x1e40ef4c79869a))) (q (q (w 0x31f6298844898f7 0xf2427184b505b5 0x10342224c7f93ee 0x320e47c82829903) (w 0x79a4f5c47913d5 0x14ea642c2a3054e 0x3c40f4c8782ee 0x5b41be4c898022)) (q (w 0x32260058c889917 0x193a646c511038d 0xa72647c4bd096a 0x87c14f4c918142) (w 0x12ec5474c9394ca 0x14dc0788532951f 0x27ce08489f2992b 0x10ca4a4c9490cb9))))))))) (q (q (q (q (q (q (q (q (w 0x31745f849df93be 0x3176177837a97e3 0x241e15585bd120d 0x24c633d89310b41) (w 0x325e051809d103d 0x207c610c95f1841 0xba433186509933 0xdf407783789937)) (q (w 0x327e1de83a8993b 0x328617d878f0cb9 0xbc2651c9b30a69 0x17d430e4ca58616) (w 0x16ec0fb8a32994f 0x2802654c5af0b72 0xa0a655c1ef057a 0x32be1268cad8d72))) (q (q (w 0x69a37fc6ff0509 0x32ce0978cb182e2 0x7824cec99d0721 0x12dc6164cb581d6) (w 0xfac616c53b0a6e 0x111c5b784e2996f 0xf4e1f683d296df 0x195265cc4990ca9)) (q (w 0x32ee24c864f0616 0xcb265ec25d1449 0x77414f4cbf8426 0xcec4ce4cc183be) (w 0x16e411e8218933b 0x12d42714cc38b5e 0x2832662c3c913ee 0xfdc2db4a0d8c16)))) (q (q (q (w 0x33264948318998f 0x1112665c3c70b71 0xc7265bc449196e 0xf041d44ccd8d66) (w 0x33461e38cc2999f 0x7fe0ff81fb1449 0xa0418e824d1559 0x334e1858694955b)) (q (w 0xaac5c74cd585e2 0x2a345b78b04971f 0x23e41404a8d878e 0x2dbe166839491f3) (w 0x138a66bc3c70b6d 0xc5a66cc3f707de 0xf4a66dc7171326 0xf4e27284e1006a))) (q (q (w 0x337601980350b71 0x26cc66fc83d0a6d 0x16342da8cd90752 0x1d8a670c0350066) (w 0x3b40d34caf995e 0x12dc29b4ce382e2 0x1034672cb7b0942 0x1c006814099cf)) (q (w 0x33ae32b892099d3 0x32d2676c2750c05 0x33be19683290266 0x22e2678c58b0ca1) (w 0xefc5344cf383fa 0x12546514a698c0e 0x2ea46514cf58752 0x331a5d4c3a50a96))))) (q (q (q (q (w 0x1a62663c60b077a 0xfbc1ea4cf78c02 0x33ee1f683d499f3 0x181c67ec5d70c5d) (w 0x1ee45d887a899ff 0x11645bb4d018f56 0x254615589509a07 0x341604580970f55)) (q (w 0x341440380870f6d 0x341e1d884349a0b 0x1e0a684c4590c3d 0x33cc433478388aa) (w 0x277e4ef857699e7 0x45c4b84d0b88aa 0x343e1d889f29a1b 0x2bca688c1170999))) (q (q (w 0x11542194d13822e 0x115415588769a2b 0x200a68bc6170c32 0x167268cc877012e) (w 0x1da4321c4cb0c86 0x221268dc3b10e96 0x1d8268ec7c3058a 0x1a6268fc00f0016)) (q (w 0x348e2fa8d218a7a 0x349615f82b90015 0x349e15f82b90fc9 0x2c0ef81dd0531) (w 0x183c5784d29801e 0x1cc5db4d2b8d3a 0x32745dbc29b0532 0x34a60088d289a5b)))) (q (q (q (w 0x94c697cd2d06f9 0x2c00787329a63 0x13043374d338022 0x208a69ac6990d2a) (w 0x34de005800f0022 0x34e61088127065d 0x32c269dc0af1045 0x2a469d4cb18236)) (q (w 0x246e48d86789a77 0x34f60b781731045 0xf4269fc0f30a75 0xec443c4d419812) (w 0x8e414c4d4390fe 0xeac2dc4d45847e 0x2a6c05a840e9a8f 0x29cc33740b58a76))) (q (q (w 0x35264b5827114e7 0x96421386090c05 0x352e4b586970d2a 0x9c4301860904b1) (w 0x352c1d384c10d32 0x161c29586969a9b 0x17f43048caa9a9f 0x3546129837c9957)) (q (w 0xa5a6a9c30706f1 0x228a6aac23f0472 0x19426abc45708be 0x33642f04d599446) (w 0x356e55b86348bc3 0x10ca6aec45f1239 0x2a6c2074d5f8f4e 0x2bc0d34d618a76)))))) (q (q (q (q (q (w 0x35962b481351ac7 0x77c24d80b51965 0x95c2b481771aca 0x32ce108832e816b) (w 0x35961b183690015 0x69a6b3c2f106f5 0xdf205dccb50176 0x28846b34d6984aa)) (q (w 0x35ae13886989acf 0x1a526b6c6050b15 0xec44314d6f8cbe 0x1a5421386029ae3) (w 0x3c43294d738d2e 0x13ec5e94d7598ba 0x1384599813a9aef 0x337410a829c9af3))) (q (q (w 0x35f61038c909af7 0x81c6bfc0a1052d 0x11f41d44d818582 0xdc14e447788ee) (w 0x361634e8d838062 0x361e1968329196a 0x2da26c4c9b30d31 0x2da6343868907ee)) (q (w 0x6e1f3801b008d 0x121e24383a30911 0xdea244c4ef123d 0x362e1858aff00f2) (w 0x363604e80a30e65 0xaac6c7c5bd0c31 0xb3c16a8d329b23 0x3656536861c9b27)))) (q (q (q (w 0x365e2bb875d1412 0x10d41f3801d008d 0xf9e22b80cd0aee 0x18c2537c60514dd) (w 0x2bc26ccc5cb0c0a 0x19ac34a4d9b8ab2 0x354c4198a209b3b 0x18d430486871b3f)) (q (w 0x368e2eb89b29b43 0x3686602866b1b42 0x1e626d2c68f1029 0x2a642b946298c52) (w 0x139c19883631006 0x14f433586850d0e 0x262c28a86849533 0xa843158a991016))) (q (q (w 0x30146ce86291b42 0x8fc31b4a998cd6 0x1454562868b0d22 0x1764309898b13c2) (w 0x2b1632f8da493c3 0x369e56a8da19022 0x20240fe87110f5d 0x13fc3ff880f0ec6)) (q (w 0x17ec30486050ae6 0x1f1c40086370c6a 0xcc41b6835d047e 0x2784405853d0bb2) (w 0x1a1a3d7c8e909ce 0x369c40887af158a 0x1a3c40847af8bb2 0x2b161b4839493c3))))) (q (q (q (q (w 0x20526d3cab70b05 0x368434b49e193c2 0x1a746ad47af8f5e 0x1ebc6994da19b4e) (w 0x19ac34247af9532 0x36a623f83a89533 0x14d26d5c2a11201 0xfdc2f14dad82da)) (q (w 0x16c2341c683048e 0x261c1424daf8ba6 0x36ce1d185e29b63 0x1106220869d0885) (w 0x139c277868b102d 0x36d630386348887 0x33c0dd806f0105 0x21426dbc3a307e2))) (q (q (w 0x13d43e64a0b9416 0xfd42f14db990e6 0x36f61ac868a9b77 0x36fe27784f50fad) (w 0x36fc3f084f11181 0x22a427d87d49b7f 0x370e27d87c69b83 0x37066df8dc11169)) (q (w 0x37163e984f11131 0x2cf26e3c3fb019d 0x1f6a6e4c4dd07de 0x22fa6e5c8bb09e2) (w 0xe526e6c7df09e2 0x1d414c4dcf8572 0xb346994dd1853a 0x12046824dd385a6)))) (q (q (q (w 0x8f414e446f88de 0x443c544818486 0xda41b18d65001e 0x375637181989acb) (w 0x375e273868b1b81 0xdec1be82571969 0x365629e8d949bb3 0x376e437845510c5)) (q (w 0x218a6eec0710105 0x140c5474ddf812e 0x163e13a858e8a07 0x2e2246fc56111bd) (w 0x15a44b04a8f8c0a 0x6e114801a8ad3 0x2e1a052c0a51b19 0x19945c149618ace))) (q (q (w 0x27b630289ec9707 0x1f92531c56714c5 0x18fc65047e58022 0x2e1e2b28ce28c7f) (w 0x33125c4c46b19fd 0x182c6654ca18ace 0x32ce09c8cb2998b 0x2dfa51bc567146d)) (q (w 0x183c6494ccb89e2 0x2a362b38a8c9927 0x2b82668c60b19a1 0x288c6204ae18746) (w 0x338e2a58c569883 0x32da21dc5630875 0x7540ff4cb78ac6 0x33860188ce083ff))))))) (q (q (q (q (q (q (w 0x2f605e8007017d 0x2fe09f80090285 0x35d209fc60714c5 0x182c546414385de) (w 0x2a362b18ae094c7 0x2a8a570c56718fd 0x15846704aa38ab6 0x3386138860298ff)) (q (w 0xec422b808b0869 0x35d6507839499ff 0xe525ecc03117b1 0x37866948d8d869e) (w 0xa726f1c3b10b41 0xc41964de583ee 0x1a8e03e86a29bcf 0x178a6f4c00f03b9))) (q (q (w 0x1eaa6f5c5b11812 0x115422c880b038a 0x37be2b2869e9bdb 0x226a5fdcbfb0b91) (w 0x28ba6f8c7bb08b2 0x23726f9c60f0166 0x33026fac8cf0b7a 0x34940078df78022)) (q (w 0x1e126fcc2b9057e 0x37ee005800f0022 0x247a6a0cd410b71 0x12e42704dfd8cae) (w 0x38062ac85369bff 0xde2214c4290105 0x20cc1bd4e03863e 0x38160f98a031067)))) (q (q (q (w 0x299a703c5490d31 0x4ac1954e0985a6 0x38362fe86989c17 0x29ce2fe8a731861) (w 0x16d2707c27106f1 0x8dc5b54e118b76 0x20413c4b4b9696 0x380e70182969c27)) (q (w 0x2c007801103c5 0x385e17187e49c2b 0x3c70cc01103b9 0x1f0c22c88a49c37) (w 0x280c14483949c3b 0x1b9e37387129c3f 0xda4389c2bf0729 0x388e6dc88649c43))) (q (q (w 0xdea712c5bd0ced 0x14ea69fc1791a7e 0x12645994e278ac6 0x5940b186ae9c53) (w 0x38b60b685369c57 0x38be30482c90535 0x38c616582d11c2d 0xcaa719c0e90701)) (q (w 0x38d61768b6b006e 0xdc1058e170655 0x38e618686509c6f 0x138427283ed1529) (w 0x38ee3058af0952b 0x35cc69a8c6d0cdd 0x288c1e685b698db 0x117c48f4e3d8b16))))) (q (q (q (q (w 0x39061868c6c9c7f 0x57a721cc250c05 0xec42684e45824e 0x379e0198de69c8f) (w 0x39261fa83f30d15 0x1414725c5190279 0x393e108829e9c9b 0x394663682751a69)) (q (w 0x385a729c2ad0f55 0x3956195832d041a 0x4f272bc20d1a81 0x36f4196815309aa) (w 0x15f470b8243046e 0x3412c4e5986f6 0x39761d888069cb7 0xd0c27a810b1465))) (q (q (w 0x277630589dc9467 0x397e138860d04b1 0x39862b0856307a1 0x398e03c807d1511) (w 0x2c00780110f91 0x35ee34e8d7a9ccb 0x44007800b0f15 0xd6c102832c9ccf)) (q (w 0x39ae1298c9c9cd3 0x39b6008800b03bd 0x44007800b1051 0x227c0fe88629cdf) (w 0x39ce16983949ce3 0x39d634a862b0d0d 0x39de3478573117d 0x399a73ace750729)))) (q (q (q (w 0x39e60088d1f0d1e 0x39d432f8e7b8cd6 0x39ce1ca82cd1ce6 0x1a5273ac65f0d0d) (w 0x160431b4e7d8cfe 0x39cc73e86990726 0x1a441c98da09cfb 0x17ec55386850cd2)) (q (w 0x2cda73ece731cfa 0x39cc73e867f0bae 0x1f944eb8e78966f 0x39f62fe8e799c2a) (w 0x39fe739836306d2 0x275c68f868f1ac9 0xd8c1b48e1503c2 0xda41b1800b1ce6))) (q (q (w 0xd8c1b4800f1ce6 0xd8c1b480111ce6 0x11fc4d94d659ce6 0x18dc59b836b0392) (w 0x39fc73986950cfe 0x2cde2a78d65059a 0x359c740c0f31ac1 0x30ac0bb825506f6)) (q (w 0x18c434e8607166e 0x39cc1ac86950cfe 0x39fc6b28d6f059a 0x359604588a4966f) (w 0x3a0e08b81070fa9 0x1a62742c54f0391 0x20c259bce7f166e 0x39fe00780110016)))))) (q (q (q (q (q (w 0x3a0c3e6810910c9 0x3a1e4e282829d07 0x25c268fc0111a3d 0x261c2194e8983fa) (w 0x7f446849878506 0x11cc6da4e8b90e6 0x2a6c54a85349d1b 0x237a747c5610932)) (q (w 0x237a748c3ef07ee 0x3722749c3eb07e6 0x169c07581e1081a 0x2b3471488df0ca6) (w 0x3a441d48c590982 0x14d454d8e8f1512 0x24922d3c4990ac2 0x10da492cb3f012e))) (q (q (w 0x3a561d88acd812e 0x32f274bc1170635 0x18e142828100c6 0x364274cc1171359) (w 0x22ea74dc2ab149e 0x167a74ec8bf0d1e 0x195c55c463b8c76 0x2a2c33b89630b3e)) (q (w 0x241a55cc9050d66 0x9341404e9f869a 0x1d043718b289d43 0xe3a74ac0971d2a) (w 0xcec1c64ea38556 0x3a9e71b832c9d4b 0x77a754c3590651 0x2f12755c11f0252)))) (q (q (q (w 0x23f40ee4bc58ba6 0xca419580371b16 0x25c26c5c30b061a 0x25c0cc4ead812e) (w 0xaa404389fa9d5f 0x202c08b88a89d63 0x1e42759c5650ac2 0x239444147078e0e)) (q (w 0xc7c14c48e59506 0x9544a94a8386f2 0xd941b68e6e9d6b 0x3ae617686529d6f) (w 0x3aee19d8a59171d 0x96275ec0eb09c1 0x7cc5544ebf9446 0x3b06103829c9553))) (q (q (w 0x2022761c087032d 0x49c7534ec5810e 0x3b260d787b89d8f 0x7043ea4ecb855a) (w 0x3b3e62587909d9b 0x20b2527ca4f0c31 0x2c72768c2bb0582 0x49c1964b1d89f2)) (q (w 0xa0c01082029da7 0x941004ed58502 0x3b6634788b29daf 0x3b6e2d884811bd5) (w 0x255276ec59b1159 0x40c55d4edf9362 0x1aa43778ed49dc3 0x3b8e24f8a609dab))))) (q (q (q (q (w 0xdea772c0a31419 0x2844be4ee782f2 0x15d40b089229dd3 0x27fe04d89fe9247) (w 0x65a6a0ccdd1a81 0x2cd2775c809012e 0x7f42e34eed947a 0x25fc18b8677163a)) (q (w 0x1c6438e8993120a 0x2746404eef8e2e 0x3bc60dc88a89903 0x36ba779c5190d11) (w 0xaf44164daf8412 0xadc6844ef58586 0x3bde0d887b89a13 0x20b277cc1c31151))) (q (q (w 0x21414e4efb86ce 0x118e2318a8c9dfb 0x1e8277fc1f70531 0x1a823d0c559074e) (w 0x348c2ba4f018226 0x28244bf8d238c3a 0x1cb2781c71b0e3a 0x2f9c4d94f0589ee)) (q (w 0x23c438b8ea49e0f 0x26442c14ea59846 0x3c2e2fd8aa69e13 0x1a2a786c6ef0d51) (w 0x17ec2ec8f0f9792 0x156429a4f1186da 0x3c562a68bc89e27 0x226278bc6090d3d)))) (q (q (q (w 0x1a443424f1993a6 0x3c7618686969e37 0x389278fc4551239 0x2f9c6c44f218cae) (w 0x3c962b288089e47 0x2e32793c5631131 0xb5c7464f298dc6 0xd040fc83169d1b)) (q (w 0x21c0e287b89e57 0x3c060868f009e5b 0x69a797c2a10505 0x2bb45374f318aca) (w 0x1e3432e4aed8c0a 0x24c04686ac9e67 0x3cde74188089e6b 0x3cb60d98f2d1011))) (q (q (w 0xa0a79cc58d0b69 0x17fc5b84f3b92ae 0x36a22ffc6330c6a 0x17fe2ff8b7188f2) (w 0x36a616a82cf1059 0xca46e88d831969 0x1a5265fc213197e 0x37446c34f3d861a)) (q (w 0x3cfe08e897c9b0f 0x26f473a83f71645 0xb961728bf49647 0x57a7a0c47f14dd) (w 0x12b432e4f438206 0x18d2256c6770cf6 0x35ca7a2c5cd08fe 0x199c4164f478cd6)))))))) (q (q (q (q (q (q (q (w 0x174428d868a9e93 0x14442c14f4b86be 0x3d3e51586929e9b 0xe2e2de838b1b1d) (w 0xa0a77bc4591ded 0x1fa27a8c2a90116 0x15940e64f53867a 0x20e641c82e09eab)) (q (w 0x29227abc563114d 0x7dc13f4a498552 0x40c1be832d049a 0x1b8c0cb819902c2) (w 0x8446c3427f8d72 0x15e612b85789eb3 0x3a5a7adc3ab0b6d 0x7741974f5d9352))) (q (q (w 0x385c008800b001e 0x3d8604d881e9ebf 0x2d342b981850719 0x264c35b897f0e2e) (w 0x2f5c18c4f638e1e 0x1a9c36a816697af 0x2ca404b8f568d4f 0x3d5e0bd83808dab)) (q (w 0x255e0cc8957050d 0x9c41be4f65849a 0x2c7422886ba9ecf 0x1a3c46b46bb875a) (w 0x3dae059829c9ed3 0x65a7b6c08712e1 0x1b5c3a448f391e6 0x59e070848f02ce)))) (q (q (q (w 0x1b5e1cb839b09a1 0x7dc13e829d0009 0x20e213ec2a1010a 0xe4206fc1d901be) (w 0x20e619c81d98566 0x3dbe08b8b111699 0x33a1c3c6e7070d 0x45c49246e780aa)) (q (w 0x17fc450886d11a6 0x3dc6129826d000a 0x57a7b9c3b11481 0xccc3544f7580a6) (w 0x23c04a86a69eef 0x3dee2b287e29ef3 0x39127bec5651001 0x2cc14f4e458092))) (q (q (w 0x3e0601a8ac69eff 0x1f027c1c4ef0f89 0x355e6ab87b708aa 0x3e161ca826d06f9) (w 0x15cc22f84ef11b5 0x174c73f4f878aea 0x3e2e2e985b69f13 0x296a7c6c27d1651)) (q (w 0x147a7c7c33b0216 0x1a2434384bb07ee 0x94c15d829a9f23 0x371e7248dc69f27) (w 0x21ba6efcddf1001 0x3a5645188cd1d2a 0x1f1a7cac0971a25 0x1f327cbc7cd1a26))))) (q (q (q (q (w 0x1f3a63cca3518f2 0x1f1a542ca35150a 0x3e662638e830216 0xa727cdc1091d5d) (w 0xa727cec2c1040a 0x39b25aac20516aa 0xd943444e6d801e 0x9c472d4f9f8cd6)) (q (w 0x3e8663a869905e2 0xbc44fe80eb02bd 0xdb456a89bd0cd2 0x3e7c3f28f9f00a6) (w 0x3e96715872c9f47 0x3e9e029836d02bd 0xd1c7d4c38503cd 0xaac4aa838f0696))) (q (q (w 0xb3c16a87e49f57 0x3ebe550800a9f5b 0xe427d8c2fb01bd 0x1a7447f86e31f1a) (w 0x3ece6c586949f1b 0x1a6432b853d1235 0x3e841bd4fb58d2a 0x322c2a7816d180a)) (q (w 0x26cc63a4fa1839a 0x26f47dcc51b1f6f 0x1a5c293837c9f77 0x268c5944fbd84e2) (w 0x3e8a7e0cd111f7f 0x6d432f8fbd1f72 0x7cc1388c0c9f73 0x3412c8c9c981b)))) (q (q (q (w 0x30346b9866b05e2 0x3f1607985389f87 0x17ec2fe8bc91f45 0x3f1e0da8fb91f86) (w 0x21c43888f8d1d2d 0xcc42ba868f0ec6 0x154067815f0896 0x9b41378f711792)) (q (w 0x14f42a684c11366 0x1a7434c869506fa 0x228434788a49ee3 0x3a546cb84551f93) (w 0x330c110824b0542 0x24002869d0b1a 0x19f41ff89450c5e 0x1f944d986930a72))) (q (q (w 0x144c0ad815d158e 0x3dc47d184e70a36 0x39c07580f30182 0xbc4004800d02f2) (w 0x6d47e38d9d1ade 0x158c34e84c71f42 0x194c297837a8183 0x20cc1bc415b8cbe)) (q (w 0x20ce34788d88a27 0x383c2894e9591a6 0xdea7d1c0c11ee3 0x3f2e34c8fc78a4e) (w 0x1a742ec82d50c61 0x3047d18fca9f9b 0x3ef42e98d368183 0x3e8e32f82e91cea)))))) (q (q (q (q (q (w 0x22147e7c68f1101 0x7f443f8fa31fa3 0xb74689831d0662 0x2ca436e86b3022e) (w 0x56c7e84fa390be 0x3f427d1cd191f46 0x140608fa31ade 0x3ef47c440c18ac6)) (q (w 0x3a7432f82e91cea 0x3e246b78e9c9f13 0xc7419881fd1172 0x1acc75982dd1a26) (w 0x25c4338b290dba 0x56c74e4f899136 0x158c00280c11f12 0x30343d78fc28183))) (q (q (w 0x11546cb415b9f72 0x35bc4f04d978556 0x150449c415b82b6 0xce41c284ed09d2) (w 0xe3c2bb8b3f0666 0x1e1c47f897f12aa 0xaac22a861d0f12 0x17d470787af1026)) (q (w 0x3f2c40688050ff6 0x20044038f7b02b6 0x6d4060880b1006 0x30600285631f42) (w 0x14f41268e870ae9 0x3020adc69906fa 0x9b479140c18aca 0x24e634e8f6706fa)))) (q (q (q (w 0x3832743cf111f99 0x3e7a49cc9390a4e 0x1ec2788cc051e2a 0x292278ac7c5067a) (w 0x2f8c29c4f7b9302 0xdec34c85871ece 0x322c2a7816d0d2e 0x191432b80f49f13)) (q (w 0x1e7c68886790916 0xc647c682dd0ea6 0xcf42778f630636 0x218c45387ed022e) (w 0x1b5440b40f5900e 0x2e6c36f464590e6 0x191415584550dab 0xcf44884b9b91b6))) (q (q (w 0x365c409886f169a 0x5842938a5109de 0x3c0c4aa4d978aca 0x204a7b1c2ab08aa) (w 0x3e3619e8f631f2a 0x11544ae89150505 0x200443780970556 0xdec12682dd1f1a)) (q (w 0x2e6c6cbcd9706fa 0x92a5cdc5f50aca 0x3a2c02982d50b9e 0xc746fd833103ee) (w 0x21cc16e82e90632 0x1acc34788dd0a26 0x235c32281170dba 0x15940028873102e))))) (q (q (q (q (w 0x176c31a4f8d8bfa 0x247c332844b0752 0x34cc32b8d9305e2 0xddc7b7869715fe) (w 0x1a740b0852702f2 0x364e16e84ef0aca 0x3e5634b85870a71 0x11fc3b18dab019d)) (q (w 0x14f44d9857300aa 0x1f403780751f2a 0xcf46c9837d04b2 0x307a6c9c51309de) (w 0x19d416a85770b76 0x195c00589050eb2 0x207c57f86dd11e2 0x5e41bb81970d2e))) (q (q (w 0x1a740b0852702f6 0x3cba60fc5651002 0x11fc3b180cf0d72 0x14f44d9857300aa) (w 0x1f403780751f2a 0x307c1be824d04b2 0x144c6c98801012e 0x3e342778565000a)) (q (w 0x3d45cd85fd0bf6 0x2e6e7c48565000a 0x236c08b8d211249 0x3d46cb8873102e) (w 0x3d047454c1f8aca 0x1a6416e89b3063a 0x1b7435988731f96 0x21cc40b8645022e)))) (q (q (q (w 0xcf47da46458aca 0x27d433a4d2189de 0x93435c89050506 0x15cc1be87630eb6) (w 0x1a5429e85270cae 0x200404b869d0d32 0x3d432284ef1a42 0x15940028b9b183e)) (q (w 0x7942e340f59f12 0x2f8431e865d17e2 0xe84374878d0ee6 0x12941d88455089a) (w 0x344426785770ae6 0x23c4482874d0eb2 0x2ca435d84ef0dba 0x3464443885f022e))) (q (q (w 0x21f443a880310ee 0x3d62b2800501ea 0x2bcc16e8f711f95 0x219c3708097022e) (w 0x73407a880b1136 0x158c06085651f12 0x1f45fb40c1800a 0x1a64515853901eb)) (q (w 0x153c0b6869718ea 0x3eec7e441e59916 0x385c289464586be 0x282468b8e948d77) (w 0x1e3604b81970dbe 0x27843c685bb1e1d 0x9c4300816112a6 0x1e362fa835f1ece))))))) (q (q (q (q (q (q (w 0x1d924fac2ab1685 0x1b7c50489f51f5e 0x149c0bd8197180a 0x25c1af8a0502c2) (w 0x27d413f87889737 0x14e25f0c0970556 0x180c6b9854d1456 0x2a845f0876500fa)) (q (w 0xdec17682e30fca 0xd7c5028b9b06fa 0x3eec4f04b9b8bea 0x131c1af878d1736) (w 0xb8c74387e48f1b 0x19143c685fd0a26 0x95465a4645800a 0x17740af8e17024e))) (q (q (w 0x2f241d4868b00aa 0x1a3c3c5478d86be 0x4043c64b9b8ec2 0x149c2a684c106fa) (w 0x130634c86951f96 0x131c1af8a0503ca 0xbb474a478d9b3a 0x307e0ee832897ef)) (q (w 0x1e3268bc00b001e 0x1a3c44246458c8a 0x3486138888112a6 0x364e4e182ed1fa1) (w 0x208a6cbc35f1d8d 0x34846cb8d939b26 0x19143c6835f140a 0x1a2c6f38dc68c8b)))) (q (q (q (w 0x5ec5e48bcd1062 0x9dc30082750a4e 0x1e361af8a051ece 0x20c44e182ed1d39) (w 0x34861af8a051b2e 0x34840f9878d0981 0x734322835f140a 0x3041af8a0503ca)) (q (w 0x1eca260c563098e 0x1302322c8770116 0x3d9c69a44c18aca 0x1e361bd87e505da) (w 0x7840248de7019d 0x254c33783a50906 0x383c13b860104ea 0x28140f982711c1a))) (q (q (w 0x7a2241c6990d2e 0xcb417187e51c6e 0x2bac5cd4d218656 0x120c690812703c6) (w 0x2814293852f02f6 0x26cc23f80ce8907 0x3e5416a806f00ea 0x14c636825900fa)) (q (w 0xb8c69a878d1ece 0x120c1be837b05da 0x120e7b488dc80a7 0x3486467868f1195) (w 0x3e240e6856300a5 0x14e06085650982 0x229c4518e9b113d 0x12244434d9790ee))))) (q (q (q (q (w 0x122674a84551ec6 0x230445e8e9b1171 0x37ac6cb848910f6 0x383c4a9831f0b1a) (w 0x383432b85f504e2 0x3d7c29386970d32 0xd44198869d0f1a 0x1304029815106b6)) (q (w 0x14e2b180050182 0x732060c1ef0f19 0x1d7c59f448982da 0x131408044c193ea) (w 0x13144fe475f81ca 0x18cc21184849b2f 0x1584454448597ce 0x2cfc4c089549b8f))) (q (q (w 0x38de2b28fa09303 0x3a6e2b28f890399 0x1b6438b4e379c6e 0x3a1c49c882c8db3) (w 0x1ae403149399e22 0x1d8c0868113062a 0x18e22a8575124a 0x1a640cb85f50da9)) (q (w 0xe3c031853d030a 0x3d8c78183330672 0x18e1558455012e 0x20243f789391162) (w 0x20ac43c889910ca 0x6d42b0888b1156 0x383218acdc70352 0x1a742fe82cf1e0e)))) (q (q (q (w 0x1b6636c83909b8f 0x17cc256859903e9 0xbc43bc89050c72 0x2d0464e86db0dba) (w 0x5942018259032e 0x1bac780879100ba 0x43412886a90d62 0x144c16e8af30226)) (q (w 0x3c120fac005012e 0x15cc7158599889a 0x25fc0cb8b1d0aea 0x17ce38b871d11e2) (w 0x44c0fa8383071a 0x22bc28982dd15e6 0x222c41588650bea 0x25c36c82a31156))) (q (q (w 0x1b6e4168223000a 0x1ba2375c69d1e45 0x3bbc4cb877309f2 0x1a5c1c18657071a) (w 0x150429f81f505ba 0x1b6c45785130a7a 0x20b411186eb0bea 0x18c4588dc71b52)) (q (w 0x22ac445882b10ca 0x1404b86d90546 0x1b6e12c837c83eb 0x1a5c780852700ba) (w 0x144c16e830b15e6 0x7d415382f30d52 0x22c46e386d90546 0x20ac455888b00c6)))))) (q (q (q (q (q (w 0x18e002809710ca 0x7d62a0853f0e59 0x16662ba85990ae5 0x26c440480630fdd) (w 0x22a443c8899116a 0x1de61c1838c80c7 0x1c2e143870b12c5 0x6a418a856100c5)) (q (w 0x158c0028e37036a 0x7947aa406380a6 0x158c2b0835f140a 0x149c0ad41e580c6) (w 0x2f8415585f50d32 0x25c49c88b108aa 0x22a443c88991012 0xd7c02980050ac6))) (q (q (w 0x15840f281a900c6 0x166218ace9b03cb 0x9fc3588763163a 0xe1436c83310696) (w 0xa1249cc0970706 0x1c5c2f98915004a 0x25c49c838f12f2 0x144c1768ed88be7)) (q (w 0x1a3c4574939915e 0xbb46d4c8b317c3 0x22c46e389389c6f 0x222c2f989398556) (w 0x6d43f7882b1156 0x17ce00281a91012 0x1ac43ac8b1d03e9 0x1b640cb834b11e2)))) (q (q (q (w 0x25c1c18385030a 0x9435781f4830b 0xa1458e80d902ca 0x23c448a897f032e) (w 0xe3c4bc87170e3a 0x17cc49c8097030a 0x6d40d487ef1012 0x21e444c88b5062a)) (q (w 0x222c455882b1152 0x14c00280630ac6 0x341a029c56103ca 0x2ff2031c1fd1b62) (w 0x19d20c2c4ef067a 0x201a0f2c5950b22 0x172c34543158aca 0x1a8411886a88be7))) (q (q (w 0xde47078e6c8463 0x1b6460687e48db3 0x266e4cd8e969273 0x1aa25fec2e90a25) (w 0x266c1c84c0d870a 0x371e70b8b469b63 0x20a2707ce1706f5 0x1f92414c17b02f2)) (q (w 0x19a43444e878616 0x3b1e2ec868a9d37 0x345a76cc55719ed 0x78460f4d178fca) (w 0x3a1e7438696983f 0xa1a777c3db0771 0x1acc37d8317143a 0x2c9a782c6dd0dbe))))) (q (q (q (q (w 0xe645a04b2792fe 0x1a744f54f07872e 0x270c5c881de93d7 0xbdc06f4f0f86f2) (w 0x91c11c85b09e23 0x158c18a4f2f8d3a 0x350634e8d40862b 0x22b27a0c5f10865)) (q (w 0x334c69a4f5589de 0x3d8e10b81ea99a7 0x3da62c5821703c5 0x378a763c36d1d8d) (w 0x13bc33d4de383fa 0x115c0314f71867a 0x1fe27c6c7ab1a0a 0xcf44534f539ea6))) (q (q (w 0x153c34c4f9590c6 0x2c00887649f43 0x8ec3d14fa3801e 0x1e8e5f383a88477) (w 0x115c31982cf0f65 0x14e27d7c69d0896 0xc727dac3ff0a7a 0x351a7dcc37905ba)) (q (w 0x17f47d74d4783ee 0x39b27d7c4551106 0x341c4074fbb84da 0x3bc0ad4fcd900e) (w 0x144c3358fc305e2 0x30420adc0051ae6 0x355c0ad81f304da 0xe5415081bf1a0a)))) (q (q (q (w 0x140298b370aca 0x20247c6880e82b7 0x32bc1be4f8d9efa 0x32be29e85270ae6) (w 0x3f0e63682d30fc9 0x1a5c13a85130616 0x120c2778caf0d32 0xa840df8d051b52)) (q (w 0x56c2b08565072a 0x56e74e800500a6 0xd9c1b089391a69 0x56e029815b06d6) (w 0x24e64698b3711ad 0x32be12182370b61 0x18a7e9c1f31ae5 0x232c3df88af0116))) (q (q (w 0x3f5e3f285129fab 0x2ff47ecc2d3059a 0x12147064fdb859a 0x3f6c1ca897b0bfa) (w 0x3f5445044858d3a 0x3d041414fd590da 0x1d6435c87a71fb7 0x7f47aa4fdd8ec6)) (q (w 0x57c0818ead1d16 0x3f742bb84e7136a 0x3d567ea8d051f1a 0xc547388d0d1131) (w 0x9042b08f5510c6 0x144c6b982d91b2e 0x140d58d05036e 0xe5459182a11aae)))))))))) (q (q (q (q (q (w 0x14c0ad81bf090a 0x9d429386989a1b 0x34347eacf851eab 0x32ba686c053072a) (w 0x144c6b982d90c92 0xe546868fd50d3a 0x14c0ad81bf090a 0x193c2978f66995f)) (q (w 0x1b647e54d0d8d2a 0x10d42778edc8db3 0x3a2c7388677123e 0x1ae43d38905050e) (w 0x1d8c3ac875b049a 0x14f4293857506fa 0x3f344044edd8ac2 0x1d6437187a7032e))) (q (q (w 0x394c4094fcd8ec6 0x344c5618f049ca7 0x394c7c64ac3832e 0x15dc4da8ac3100e) (w 0x1a647b381611f9a 0x195c36c82dd1dba 0x34142c585611a1a 0x3ef434a4ac39aae)) (q (w 0x15d44e282869a1b 0x1a6413c853d049a 0xa140cb8e52938b 0x236a76ec6b90dc6) (w 0x1e243cf86170cee 0x17d47b381611dba 0xe8c0038081138a 0x16ec2f181f70432)))) (q (q (q (w 0x195c3248b191bd6 0x25ec56186d91a1a 0xdac1b383610726 0x12146ab8caf0662) (w 0x6dc0df81ab1a0a 0x14c0ad80050d3a 0x8660df84848103 0x1b7c37d89851fb5)) (q (w 0x37c44708eb30332 0x226c0ad8219117a 0x20440588671176 0x14c0df81ab1a0a) (w 0x4468b4081800a 0x4ac5ff8e0a8023 0x8667ee857682b7 0x12160f881f305b1))) (q (q (w 0xcb22f1cb7d0d31 0xb8c28949c5846e 0x2b0e1ca82cd1fb2 0x14c0408b1986ae) (w 0x5ec6b48e5897ff 0x3c3c0d58127196a 0x3942657c357140a 0x28147878caf05da)) (q (w 0x204a657c357072a 0x65c29e8807167e 0x1adc4bf81610d32 0x385c37e8f8504ea) (w 0xcb40fb8237050a 0x12146828caf0656 0xe5415081bf0356 0x14c0408357000a))))) (q (q (q (q (w 0xab43db4bff97fe 0x2c640294d179146 0x35a61ca80529633 0xcb411b8fd51cfd) (w 0x35a40df8485195e 0x2041ab8bff1632 0x4740ee405380a6 0x20619583291722)) (q (w 0x20a440d8ead0e65 0xdec4e1810303ee 0x20a619583291722 0x7cc58cc6671ae5) (w 0x32be0a9832c97ff 0x1a5a029c56300a5 0x382e3358d699f22 0x72272cce0d1d0d))) (q (q (w 0x24ba73fc39505ae 0x20a2743cf9b08aa 0xa84718832b11fa 0x9ec02981c9072a) (w 0xec446648298ada 0x1f842de87d89dbb 0x37ac7e48e870f06 0x39642c685f51d2a)) (q (w 0x149c18f82ed0d32 0x370434e878d0db2 0xd542b6827b00a6 0x1e36414834f06b2) (w 0xd543c68e370db1 0x229a3c6c829069e 0x1e32414c7d309f6 0xbb44f0478d8ac2)))) (q (q (w 0x38de1aa834f0db2 0x282430e85f51f65 0x1f1c27d85770eba 0x382a72cc56d00a6) (w 0x34cc72c88170ac2 0xa846f682cb05a2 0x39fc1ca88130392 0x38dc403856d00a6)) (q (w 0x3e223c6c27b0f1a 0xb345214ded84f6 0x1a7476c81bb0bfa 0x1e341ac8dec9487) (w 0x382e0c586989bdb 0xe5400882751f0a 0x9d46ab85e29c6f 0x521c56d1486))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1425454),(5,98967590600839),(7,98967590600843),(8,828762948831117480),(9,657604719695413264),(13,1188999232510689289),(15,8296332496021207130562548075782162),(19,846849518089030855946956030024),(32,3122240455364105195389349438561857214248787978),(37,62870636635062723996123271),(41,123160269013145),(43,954875282531164297),(49,255041945181199821217651351566),(50,3813882065300745560857892824355396323750723615),(54,594282553118156631684418756747),(64,828762948696744074),(82,932325396946477086),(90,118209245438111),(91,136903694680245),(93,4503205017412707021638867528794246),(94,927837191354318991),(95,963870386419859607),(96,1116993324982837402),(110,103375628089503363965288518),(111,34456821063449881121734662),(122,130305953980587),(159,1085485721589465289),(161,16376553619),(173,534855084556336815274632355976),(179,4206235996806088712202),(194,36573585126071831024336951),(198,121508115734677),(201,255042247670909128711262617617),(233,80273610948643),(236,1441187618644893713),(237,194621209395299),(238,91819019944070),(239,94018043199622),(240,98416089710726),(241,124804368777350),(242,206716307021912),(243,14905419600110310195234),(244,92918531571846),(245,95117554827398),(246,99515601338502),(250,123314123386407213708361757),(255,2089335797133173826439968242941962),(256,10847144907794660253702),(257,10847144912192706764806),(268,264948488105184321962900840462),(269,1035927981531660455),(270,1035923583082487942),(271,1035927981128999046),(272,1035927981531652230),(277,16309305525),(280,16616688727486171559200521059907477510),(285,126455515504777),(296,2170465435547780508135207559380998),(300,95669055742090),(306,3579082725447916797974),(309,18112759891526742782501742838389424141),(318,130845172359183),(319,130873009199287856519176206),(365,71939277598836844201033870),(368,1378164161628233746),(370,133605830877365),(376,1089971177462849682),(383,1949911),(394,14965915678),(451,30225396227354094496661532),(453,7627097171416228316220263823319101),(463,4169401060405050687558),(464,14794739153262386675778),(474,12027664488512367419398),(475,12027736546106405347334),(476,12027736550504451858438),(489,69521425950599287017750671),(499,479173073410974450647488144720672986374158),(514,1486246156249423882),(521,8523395679932774531207),(532,1067447680156934282),(535,927853687048913050),(541,7933032281490435760271),(544,936862535504150670),(545,70124486651089690659840030),(561,8781686130709462900941),(563,116562259992721),(567,8892344068353730928655),(571,123709286916241),(576,1071984816164249742),(577,16644980856),(578,1080963428250927248),(579,1080987069898670224),(580,1008911880251728016),(582,100616455241875),(583,1522279351851835410),(598,113652751966364216383176756),(608,34156139337732942140547119),(638,123709622509772),(639,136903762043084),(640,119311441690777),(641,123709890961623),(648,123709622419609),(649,11946803372),(673,30226576963107594317611036),(682,14832697501),(692,968374535870169230),(695,226503757856816),(700,11745337483),(702,136902151168176),(707,136355885244595),(708,120960373612683),(709,1884387),(710,1982691),(711,15906513073),(716,8276094664651234269741028645339202),(723,133606300901530),(735,13577312604388663763017),(739,13282160193960348811304),(740,13282196222757367775272),(752,74961998034795331998515350),(753,193529884975184),(761,1121528813870317752),(764,1950157048700657686),(767,75264524673627465488638097),(788,9187577559523492864209),(790,526949196901974034),(797,13208395741161340067878),(799,222109201236019),(801,886468435529128895567408848966),(802,7600923328665922953231),(814,1675403390463148084),(816,1121529913046376658),(833,131957033476281),(848,14351864145614343323654),(849,4827783005190447963240506927964294),(850,14499438098204019736582),(851,19948530528354027813552134),(852,14315123789751604543522),(853,282280554021248159845097685010),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(857,3449143),(858,4169450593402942357552),(859,3514655),(860,3547439),(861,100616992293032),(864,3350793),(865,3318029),(866,3481873),(867,3514641),(868,3547409),(871,3449113),(872,3514649),(873,3547417),(874,1292595222710714416),(875,188022327369750),(876,122607627550888),(877,95669055602826),(880,9150593972441799458873),(881,3547423),(882,14499591230488700059682),(883,62871559003796005113151628),(884,14499591248083033849922),(885,132506990665904),(886,122607291908235),(887,3186983),(889,3579082729849721864214),(890,3350823),(891,299616552525258935523852427281),(893,3481903),(895,34155991687194967395319822),(896,3186995),(897,133606099534007),(899,3055923),(900,170980568432728),(901,299601136580997818180438376462),(904,3547447),(905,106115221545129),(906,80273610948675),(911,4169432579004432842800),(912,3187015),(913,8191327264457543041159),(914,3219829),(915,8523395679382683197575),(916,3318087),(917,14942313105852063088706),(918,15052993570294320398402),(919,80273610948709),(921,711649014735487006),(924,3023183),(926,2951834876848101343246),(927,3514703),(930,3187027),(933,3383639),(934,3449175),(936,3514711),(938,1585329197751664719),(939,1035908187906162790),(943,1103480875222524053),(944,1089951383434608754),(946,1080944184179867760),(948,3383655),(949,8929224051753341321418),(950,3481959),(956,1441187618644992029),(957,12618036865563303231567),(958,702641815480746012),(960,3088753),(961,4169450606599229603919),(962,1116972981198831736),(965,80273610948714),(966,552183524322257214063090868271),(969,20106601897586841678289148997976522786),(971,299616249371394748043229347865),(972,1121530463204909265),(976,1089994819244777677),(977,8892402629995918885040),(978,9150548918297141125175),(979,3383631),(982,824256598411174023),(983,1121528809910419486),(996,684627416971264024),(997,1892559),(1010,98968060395688),(1011,8191322759208849580167),(1022,8892402621749313249456),(1037,783706608773414958),(1039,819735405792378934),(1041,864771402066083904),(1042,16712098017),(1044,9150512885652569923662),(1046,963869287847886934),(1048,1008886590141939808),(1049,133057014005867),(1050,1728659),(1052,1441187618577784849),(1054,14765629643),(1056,122060556353741),(1058,123709958013133),(1066,2066283061724846432270),(1135,133605160050886),(1136,8264925050529462878257),(1137,864786793550454801),(1138,8855301942176215605295),(1139,12322934001327489499206),(1140,14832836817),(1141,8781650092016033931406),(1142,911181903773496907051444265040),(1143,11142049619144025038865),(1144,3383583),(1145,176473696845838),(1146,15101190319),(1147,9150621011627119288416),(1148,1445681871819456550),(1149,9150666047626010296409),(1150,11946614931),(1151,3547457),(1152,238048629948464),(1153,157784281120816),(1154,3449209),(1155,36574175471422335386845231),(1156,1445722008624889912),(1157,4464634540573453647920),(1158,133055269994707),(1159,9150593986187708997784),(1160,1292599621294161976),(1161,1445681871819423758),(1162,3383599),(1163,3088671),(1164,207260022390798),(1165,4464634536726975152184),(1166,36574175471427284195803161),(1167,4464634536726706651192),(1168,13872496542763753201752),(1169,5718927562596719779854),(1170,34155733486838173420216342),(1171,3579064711049407283214),(1172,3088695),(1173,15532703509397612847192),(1174,9187577559523492823249),(1175,157786428866640),(1176,36573843430029008950460454),(1177,36574286196931022469922886),(1178,8855473062466563088465),(1179,8855148803293056737310),(1180,106110926061674),(1181,4464634531777360625712),(1182,3579064711049407315990),(1183,207260022423574),(1184,74962256325246109491986630),(1185,1094496770007425226),(1186,119311240405195),(1187,999920077112467595),(1188,289712427268365146958739079202),(1189,1949921),(1190,11142297321521979711530),(1191,828762948495417479),(1192,34156139369243293977493518),(1193,16308953258),(1194,1441214007528063023),(1195,1734183115005848895502),(1196,1585329197751664657),(1197,8191322754810400415879),(1198,124523824041332732282282032),(1199,133602676392070),(1200,1040450275608510671),(1201,11437526296992653131814),(1202,999917328803635350),(1203,166578092195854),(1204,1288059732078305294),(1205,16375980203),(1206,121508920557632),(1207,11437814539463432650783),(1208,1771099121151404851214),(1209,8781695141208057634991),(1210,136905506832562),(1211,176473696813070),(1212,2398346971950243561486),(1213,106115288629401),(1214,963850593868234838),(1215,3514721),(1216,34155733486838174628380719),(1217,176478126571600),(1218,3481935),(1219,24181431311148993462222862),(1220,157786428899408),(1221,15101305032),(1222,13893214362),(1223,1076465869292830766),(1224,123709286916303),(1225,3383607),(1226,36574286156372784414244886),(1227,4464634531777360658488),(1228,238048629981232),(1229,11843201539279130247199),(1230,2398324453952576495638),(1231,1544765462205054998),(1232,1292563883072208918),(1233,2810143),(1234,3247018808627060531226),(1235,3088727),(1236,2547999),(1237,69519986937908557633470598),(1238,1292563332980850710),(1239,2810191),(1240,9150548936445525671993),(1241,1810632),(1242,9150593984536427307062),(1243,3579064714900986707990),(1244,14315123807345938333762),(1245,1445699466153213966),(1246,136905506881720),(1247,1392779),(1248,106115221569709),(1249,1458315),(1250,828762948629766294),(1251,122056462221454),(1252,8264911540831501680686),(1253,7084265876919165763648),(1254,824241204979908742),(1255,999895335215218827),(1256,932341340804694166),(1257,14899863727),(1258,132504104665263),(1259,136905506963634),(1260,1261619),(1261,2398346971951317434382),(1262,15503990991),(1263,3579064711052628934670),(1264,16241639454),(1265,9187564039927511056568),(1266,15503966383),(1267,136905507012824),(1268,2744607),(1269,1085490119501545617),(1270,1085494517078286505),(1271,2941271),(1272,4827763193918320733557128191672454),(1273,3247018808625449869326),(1274,111225344855148633803726895),(1275,968389382498336903),(1276,1044962120432017583),(1277,2398328957551734079502),(1278,116560246309013),(1279,1071953480082661515),(1280,74962293218737005958398120),(1281,12282405034),(1282,101167351931027),(1283,1085498366644265136),(1284,3481969),(1285,9150593984535890436142),(1286,8523395675534191083655),(1287,1116994424628682904),(1288,1441187618644942865),(1289,1008893188352704656),(1290,1116998273120780461),(1291,1035929631336022183),(1292,67103316034431699526033558),(1293,118211661627592),(1294,417835),(1295,8781650092012006416455),(1296,12416622746),(1297,16040878255),(1298,2028404384168011861222355525255174),(1299,1693481561117065272),(1300,13872496542762679066649),(1301,1103514963975757970),(1302,1116998267818156087),(1303,71939277558301695017074823),(1304,1914056233065988134),(1305,4464580488031405129753),(1306,1116976274834137143),(1307,1094493471136932041),(1308,122060556353695),(1309,999914577474044043),(1310,132505379938511),(1311,13872496542762075086873),(1312,13208332681418425950255),(1313,7139960364009710219430144184025185),(1314,11843354666614263267366),(1315,36572404372303933834919974),(1316,11806461178466844139537),(1317,13577312602189237444625),(1318,13872496541113814548536),(1319,4169450606597081858096),(1320,1802357),(1321,7084261359569871495198),(1322,122059885199560),(1323,1117027414004408500),(1324,1445686270402904086),(1325,2398346976349900914710),(1326,14765433011),(1327,75264524673631866286899405),(1328,122060556353683),(1329,1040449725315334286),(1330,932341341543014542),(1331,106115154444457),(1332,8892330556458223648903),(1333,67707557569797681046585496),(1334,1802349),(1335,1085497268072218825),(1336,11946770591),(1337,1117025764669554861),(1338,1693488158186602552),(1339,8264825944947636494359),(1340,1013416029633888280),(1341,132506252411087),(1342,1089988771796639923),(1343,71939646493174924548374592),(1344,1080959577744744497),(1345,8781483445633936646314),(1346,1116998270905163831),(1347,932336942758183047),(1348,133605092835482),(1349,3449191),(1350,8781686124661746294989),(1351,1121528814205984976),(1352,299616552525258912430752473110),(1353,999917328870465671),(1354,8191349782456284315798),(1355,8191291231262544814215),(1356,136904768684213),(1357,122059885224090),(1358,74962293218733705947357384),(1359,134704738697353),(1360,100616656593031),(1361,68010194893611054520688790),(1362,16624574910307145563291670),(1363,136904298930380),(1364,1116998273120706712),(1365,13872496542762007986201),(1366,767614103938161574013628104726),(1367,7084382990303103352984),(1368,9187577558973267247304),(1369,1693488158186733624),(1370,8486326530506415587462),(1371,132506252378321),(1372,8539496118570289373311757392994342),(1373,133602945056918),(1374,136905573728361),(1375,136905573081145),(1376,133602945089690),(1377,1085473625417900206),(1378,136902151110825),(1379,977398780709625990),(1380,1589814654229102662),(1381,1094496769738989718),(1382,12322780866295170981919),(1383,1094498969164882074),(1384,1585320401323089945),(1385,1999073),(1386,136905573990569),(1387,999917328870744214),(1388,2398328961401300058134),(1389,136126074233601554334350604022784301588486),(1390,6715263390866586460175),(1391,6715398548333900587023),(1392,8781618566815152193671),(1393,3247018815222519644182),(1394,8191345273908451557514),(1395,75264635367617004037603497),(1396,1288077324264357913),(1397,133605831098551),(1398,1085497268072161446),(1399,113263389532315),(1400,999920077649854668),(1401,2066283061724846407694),(1402,1950089428668399638),(1403,1458335),(1404,34155733486843123370377286),(1405,9187564047074940551344),(1406,7626978365444732941555844298317849),(1407,16443154602),(1408,3579064710499651502097),(1409,3579060201952221806617),(1410,1040449725517127830),(1411,8781650092566124912779),(1412,3579064711052628934726),(1413,184170278207502),(1414,2951834876848101310478),(1415,73148203431963372105089228),(1416,1292563883072307222),(1417,2066283061724846440470),(1418,4464503924087350042638),(1419,13577312604388730871887),(1420,133606770385068),(1421,8892402627248079167657),(1422,1585333595798102089),(1423,1035925232752582790),(1424,3579060207452397428761),(1425,9187573055373639614641),(1426,1121520016837714127),(1427,235860076011608),(1428,1288077325875011598),(1429,133605831123122),(1430,68009973379528992255787142),(1431,4169401058206027432006),(1432,34155954870290006558761034),(1433,999917878962176135),(1434,8781650092566125297799),(1435,16712081601),(1436,1950088878576943126),(1437,136904768421977),(1438,69521425955105635693084872),(1439,1585329197751697487),(1440,2914918868503522131982),(1441,13577312604388260962352),(1442,1121520017039089872),(1443,8486331036855090659496),(1444,1585329197751697425),(1445,8966153548904489427118),(1446,1288077325875011610),(1447,1067476821644869837),(1448,289712427268365160154757873716),(1449,13208413754460270772294),(1450,8781474434036165427342),(1451,1458333),(1452,869295345343209638),(1453,9187550532427432263849),(1454,71939646596776410226475208),(1455,1121530463808970968),(1456,134156593627341),(1457,136905507045596),(1458,5718927562596719779862),(1459,136905507045576),(1460,9187577558973266985127),(1461,133603012305062),(1462,4464634540575601393744),(1463,132504104665261),(1464,132505379938449),(1465,3579082725451138416654),(1466,3579082724901046706193),(1467,2951834874649078087697),(1468,3579064711052628901902),(1469,122059885199499),(1470,193528878342224),(1471,29319698144468883111927833),(1472,11437373169657520209951),(1473,16309387477),(1474,100949475365906288218857546),(1475,116009148244110),(1476,1121528814205788361),(1477,16175128798),(1478,1288072926217846801),(1479,11806425149669825175577),(1480,101167352135815),(1481,1121523315976560841),(1482,15503966415),(1483,8966117537701804040339),(1484,1012721393541574235948121825294),(1485,133050705985670),(1486,95669055742095),(1487,596759038729620380977033912376),(1488,16175055055),(1489,4169319985712931749905),(1490,8523395679932774801543),(1491,16308953242),(1492,14899912858),(1493,16175038669),(1494,13577312603837364265008),(1495,71939646596776410427867342),(1496,3247018815222519644185),(1497,999917878962077719),(1498,12618009843415447429145),(1499,8781442908838840983698),(1500,1693474414291255352),(1501,1855604000876593208),(1502,1544855626588028984),(1503,2271889873848535090615370251567138),(1504,15532703509395867631641),(1505,122060556288159),(1506,1121523315305357481),(1507,16376012973),(1508,136903761952921),(1509,710650429112027053534472577049),(1510,136903963279560),(1511,86446387447654465380212767),(1512,122060555247643),(1513,4169450602750334599185),(1514,136905037021384),(1515,1396146674501640214),(1516,999917328870269063),(1517,2069053393575331976329668780900358),(1518,176478126538832),(1519,827042477460455760500823244872),(1520,14362239062),(1521,111612108570795),(1522,1085494518957662409),(1523,1085498367919333552),(1524,74054676273597726984421512),(1525,175933739245624),(1526,8892402627796627103889),(1527,113263389532314),(1528,62476170255734852596722090179832643650),(1529,133605831139541),(1530,133605830860978),(1531,131953677721712),(1532,136904768413877),(1533,2434149150677748454006948261855266),(1534,133602810904748),(1535,16309420213),(1536,4169432588351825379376),(1537,1504313881341321230),(1538,16711909557),(1539,999920077112598667),(1540,1071983720075436198),(1541,4219246330294658328979492876402824),(1542,960671696029296936800586317853),(1543,133605428453530),(1544,133053122248874),(1545,238054401105946),(1546,133605629853907),(1547,13624361099),(1548,1121523865061089449),(1549,1121523315305275561),(1550,1998941),(1551,828762946549137542),(1552,1094498964131102854),(1553,1288059732078313497),(1554,130307027779789),(1555,136905506889943),(1556,8117513261617339646090),(1557,1392799),(1558,999914029798981786),(1559,1998957),(1560,16376537261),(1561,1121529914052993224),(1562,6715326495144419672203),(1563,123709958062288),(1564,1044962122311327951),(1565,116009685147786),(1566,1121528264047395029),(1567,134704336044232),(1568,1022413884181561479),(1569,8929224051753341280461),(1570,569517707961641409315949715604),(1571,8191322730068435910791),(1572,1117022464725639347),(1573,123616834470152191827386402),(1574,1012731670370424791560442249250),(1575,133605562597523),(1576,819750800968704143),(1577,134156727894231),(1578,1999048),(1579,16309256405),(1580,121510599155912),(1581,1999005),(1582,16308715667),(1583,1585333595798167632),(1584,1040449725315375251),(1585,74962256325246109492125894),(1586,1121523315305160857),(1587,1949903),(1588,8191327264457945694343),(1589,131957301805225),(1590,1117025764602445996),(1591,7711175920355039723542),(1592,1589832797848731696),(1593,4169432588351825117201),(1594,16712098012),(1595,11745312907),(1596,1116992773347090489),(1597,94018647244934),(1598,71939277571812497053409422),(1599,73148535450837597335707783),(1600,8781650092566124830859),(1601,1445681871819456526),(1602,122105197422654854925770786),(1603,122059885199519),(1604,819754099772031030),(1605,1392797),(1606,68010084159090768726950032),(1607,133605831155925),(1608,8781442908838572466311),(1609,69520872399639044158505094),(1610,122060556288147),(1611,7637771781922016583734),(1612,8966135533403448066102),(1613,136905506963637),(1614,1392787),(1615,1040448076048335047),(1616,968391031765778567),(1617,122059885183130),(1618,1103514961828012178),(1619,1657454962584191024),(1620,4827785482278861670450123736801302),(1621,1117025214175502509),(1622,1950085030084952078),(1623,977382286491435161),(1624,999886538719518862),(1625,968374537145409671),(1626,98416425255046),(1627,1071970524324905102),(1628,133605831139506),(1629,133605831139509),(1630,16616688737389691836617105506075492358),(1631,8781690611767021273263),(1632,8781438389294415822982),(1633,71939609680754869359984774),(1634,1040455773166624934),(1635,1040450824827379878),(1636,1697887849535651862),(1637,3579060207452397232153),(1638,1896045683048497174),(1639,1040449725651321031),(1640,69823804979453883109982342),(1641,136355684122803),(1642,1090000864411017362),(1643,8781695141207319634086),(1644,1049460773398061206),(1645,1445686270402904102),(1646,1071983720074961031),(1647,122060556312730),(1648,131957301805227),(1649,1990869),(1650,73148203404935173378293899),(1651,73148203404937922157363339),(1652,963870386017198219),(1653,13873054991866326212696),(1654,131957301805233),(1655,828762947891486858),(1656,134156727926962),(1657,8486511180284925698087),(1658,1094496768933560474),(1659,14765629613),(1660,1049465171377447046),(1661,1035947225669755014),(1662,9187564047075276095689),(1663,100949106403997718168330257),(1664,529886094992476300647285866512),(1665,4169319983513908494353),(1666,927828394320977935),(1667,12322888959833724805134),(1668,13577312602188029632529),(1669,4169401058206027431950),(1670,16376389805),(1671,31133086873890274500878350),(1672,12617969311018801094687),(1673,3209985700644520189966),(1674,12322934001327489499150),(1675,8855364976073895190575),(1676,7600923336362504347663),(1677,124825834094778407486939215),(1678,8929021365024385925136),(1679,1089970077414260850),(1680,16242229350),(1681,13578388967447981588528),(1682,869293696008708231),(1683,7121253958802984001682),(1684,8781460923787441963176),(1685,1076481271315136687),(1686,1071953480082866331),(1687,130853696299178),(1688,130853696299181),(1689,810742502202261534),(1690,136355684122804),(1691,864790096045736000),(1692,824256600088977543),(1693,7084337941660231131200),(1694,864778550032515136),(1695,14899822739),(1696,69823805015486530030190735),(1697,8486466149785069477952),(1698,1071958427885191337),(1699,1071983720074371111),(1700,1117025760575856811),(1701,134156459008138),(1702,131405935108234),(1703,136353603281051),(1704,11745468570),(1705,12416622762),(1706,833262149740863630),(1707,1080977169931051089),(1708,1099011915781652655),(1709,8892402627797768110256),(1710,36574175471427282584936465),(1711,1860030631871332366),(1712,999914579822854282),(1713,8191142586083341156487),(1714,8929151935873978343439),(1715,1089972826864304274),(1716,9187577550176100221080),(1717,14765367467),(1718,16175194339),(1719,16712098028),(1720,7600878270131204579382),(1721,16376529068),(1722,9150454355355390812312),(1723,36574175493945280184918033),(1724,549710667370013839713662861458),(1725,8523413698176957669511),(1726,8781442908838773792903),(1727,6494042137350181625991),(1728,788223404620783751),(1729,1071953480082710663),(1730,1004399485672153223),(1731,71939314343690258917744806),(1732,1933512),(1733,16443170997),(1734,106115154485424),(1735,13577348635934797389872),(1736,111225640025577860217970735),(1737,864791743568068672),(1738,1657386791521091632),(1739,134702188167317),(1740,1121528814205984944),(1741,1013430876531966156),(1742,16712040629),(1743,101716973699244),(1744,72846340934462485942665392),(1745,136905372803293),(1746,133051511037982),(1747,8892344075504718643412),(1748,16242098262),(1749,238056146214968),(1750,122060556353693),(1751,9187550532427431927977),(1752,26296534905579585715617823),(1753,1117024664621260968),(1754,1085495067505451184),(1755,4219238909606520932819894937985166),(1756,9150404799260976144438),(1757,1117024664621293736),(1758,1121523865061171383),(1759,1117015863091470423),(1760,1117015867252736089),(1761,5829855740962542395422),(1762,7896134288640320413774),(1763,8486331036854822207656),(1764,70428415494743934782554318),(1765,1008889886528970839),(1766,8929233021562488823895),(1767,106115221545133),(1768,1071953480082833547),(1769,8892199937224012447774),(1770,238046347968526),(1771,8560298174177856389209),(1772,96217603432582),(1773,8855364996965891448886),(1774,918845935957803149),(1775,7600878300365559554063),(1776,71938207534538388359446696),(1777,108202698242195238399959087),(1778,1071953480082636839),(1779,101167351849095),(1780,6641602578041531416710),(1781,74962256325246109491724454),(1782,552183524322266235006375174191),(1783,1949855),(1784,8265069165717538734161),(1785,8191291231260732743815),(1786,9150675058121249792105),(1787,589313866818858806467603021958),(1788,8781519472781755277454),(1789,1116991675178483832),(1790,9039449585004812304440),(1791,9039904513996642492566),(1792,123709823729818),(1793,6826119562773111586958),(1794,100617462104238),(1795,1933537),(1796,132504104657065),(1797,15838978203),(1798,16175038637),(1799,100616858042522),(1800,1040455772025438313),(1801,584369360253532965990552436874),(1802,124806650757288),(1803,100617327837352),(1804,6641602578041531351174),(1805,810742502202335366),(1806,8929151952371149840465),(1807,7121271975400785174695),(1808,136902151102633),(1809,9150548930945954291766),(1810,13872496542763753201720),(1811,115462614106266),(1812,1094496769738989703),(1813,123615100178952994481725446),(1814,122060556288157),(1815,1085463728873414798),(1816,869295345410384017),(1817,97867944616083),(1818,133603012305031),(1819,7121271975400718008477),(1820,1094498966681591986),(1821,8818584120807644610764),(1822,8560311685525890449543),(1823,36574286196927723263688721),(1824,9150688575525657977004),(1825,1080994217596698796),(1826,65288783485251954930753671),(1827,12618036865013211848726),(1828,136903225057464),(1829,616562149648323484972597002374),(1830,75263934283211826116313222),(1831,8781474434036232470663),(1832,1117025764602446001),(1833,8855148803289835233310),(1834,1040432681274671254),(1835,589329282504815960585776996486),(1837,95669055742099),(1838,7600770183740147687454),(1839,1076490618572988554),(1840,122608969900166),(1841,133605092581515),(1842,810742502202212376),(1843,98967590600810),(1844,824254950418882710),(1845,11745468563),(1846,98967590625448),(1847,927840490828922958),(1848,8486430115490425069607),(1849,136905372475576),(1850,136905507012792),(1851,12987597822153831710808),(1852,136901278662824),(1853,1121531013631410344),(1854,1121528814272676008),(1855,72846045642422323411910808),(1856,8191282208666905895050),(1857,963870386016215063),(1858,1008927823170306192),(1859,279803768576640410459014684697),(1860,31131869213123432016953358),(1861,9150620988537844391975),(1862,1085495067438227601),(1863,133605092442262),(1864,133606300901577),(1865,133605092892873),(1866,16242311280),(1867,11437373169657520111647),(1868,10588822941716789379103),(1869,136903694917816),(1870,16242180192),(1871,36574175471422335386771481),(1872,1360181098931675174),(1873,1441214007528095791),(1874,2398346975798534291481),(1875,828762948294066311),(1876,1121502422369714342),(1877,968367938397724810),(1878,2914801762269296582678),(1879,1288072927291629590),(1880,2398328957001978265617),(1881,1008928918520389655),(1882,133602945114251),(1883,9187406391946964574286),(1884,134156727763127),(1885,34154552728568326877552662),(1886,8191327264458147258515),(1887,1076485117055426698),(1888,8781442908838773768327),(1889,1288055334031802385),(1890,7895918079570966880271),(1891,1121528812863299737),(1892,963876433800380432),(1893,64684652508729581664346159),(1894,1013427573634023448),(1895,112736502093620529255030818),(1896,7896017208799139078230),(1897,828762947891437703),(1898,411078048925814595148352666896638757109794),(1899,10847144907794660253719),(1901,614090803816416128956676489358),(1902,8855473044873370263623),(1903,6490985156112635803103696052035631),(1904,133602945056791),(1905,133605562744979),(1906,8523395675534191108231),(1907,1458323),(1908,64683988367413728976650326),(1909,86446092020525559106101274),(1910,72846562281876172924600455),(1911,12027736550505055838214),(1912,963856642188509270),(1913,1121530462734844057),(1914,8892294512816187367510),(1915,68009973275920907696218191),(1916,963876433397809238),(1917,64684652625860011387723862),(1918,1071953480082833423),(1919,1071953480082866215),(1920,117570471175457090184601610),(1921,1445717609303113776),(1923,355821206282387470),(1924,8302034753247350784207),(1925,1121528814273044697),(1926,10884029392041627942946),(1927,101167352135826),(1928,34456821103982277768069126),(1929,123709823795354),(1930,9150404794861318774800),(1931,16175055023),(1932,999916776765177934),(1933,1121526614914212056),(1934,14765465781),(1935,36574175471427284128694297),(1936,13873054991866326212664),(1937,132507124990128),(1938,122609908498462),(1939,122609908498510),(1940,1950102071441309713),(1941,11437526291494759424041),(1942,8301998709598199341071),(1943,1040455773703315625),(1944,87421510402190),(1945,1801504180029521972),(1946,122406174417886809864421391),(1947,7896026205551489368087),(1948,1089998668676251814),(1949,1292559484488859662),(1950,15839207605),(1951,64684283546847403920375894),(1952,12322906970383876186126),(1953,7969822186296535220247),(1954,8892402627246401388689),(1955,136905305268396),(1956,9039999088486419595350),(1957,1121523314298642585),(1958,8302034753246813847705),(1959,8929287102148124500114),(1960,11142189240628413808657),(1961,9150404801458388541468),(1962,122607426183323),(1963,11946770571),(1964,71939314343690258917744775),(1965,1071984270166507591),(1966,10588822942266880737311),(1967,824257699399401622),(1968,55012581810496695578968118),(1969,8523220015904585826442),(1970,6308998163283954548750),(1972,1022417731935420554),(1973,8781582520977380917383),(1974,1771099121151404851217),(1975,3209985700644520189978),(1976,113643491624268673533354039),(1977,108202661326189092844003375),(1978,65288783422201560281809041),(1979,960671696029278924051612762146),(1980,195614474737631948811117150223),(1981,13023946287331674546193),(1982,122607760752670),(1983,8781582520427289559175),(1984,977398780709625999),(1985,9150233632238566301712),(1986,106115221528730),(1987,106394622792065170369339409),(1988,16644423837),(1989,9187550532425552830630),(1991,3210026235790281293849),(1992,75264635291046463315312792),(1993,1071952930192629902),(1994,9150512902143969075257),(1995,450657932477955240280648253454),(1996,6715326495140123959319),(1997,10551929466763308425241),(1998,8781474434036165386382),(1999,136903694655641),(2000,1933469),(2001,1080962878159519856),(2002,16617053857906804222867422093791944710),(2003,75263602025642968384438417),(2004,1000285777286429105597358293021),(2005,8194885798074592952549515871928349),(2006,1085466478256726161),(2007,67404698772415948243198016),(2008,35365286378642323902906374),(2009,15839191221),(2010,115459056443467),(2011,16712097992),(2012,1396209346664513558),(2013,98967926169768),(2014,134156325216429),(2015,1544782504635129870),(2016,3247018815224130297870),(2017,74962329909532380397707436),(2018,990902980709662867),(2019,14967087282),(2020,16242032718),(2021,15839518898),(2023,12885844032),(2024,16241918016),(2025,16376529077),(2027,98967724851368),(2030,106691651544554202632413198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568373,get4 s2568373 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568373 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x290c13d8ac305b1 0x290e1ca81bb0ec6 0x1a2c34c8ca711f5 0x15dc2ba84e70a7a) (w 0x290c16982431aae 0x341413f87630f12 0x37b41ca81bb0542 0x1e342b6827b00a6)) (q (w 0x23ee2de8c7284ff 0x16dc40b880f09f6 0x1a7426a84db0d16 0x29b45e944db865a) (w 0x90c26d8dd70a9e 0x374c4098e37046e 0xa842b680530f8e 0x136e0dd87ab072a))) (q (q (w 0x105403f86c303cd 0x10cc035825f0452 0xa1414180cd0196 0x1d6435c86c90f4e) (w 0x205c27d85770ec6 0x136c1798485166e 0xa8468287ab08ae 0x5f46f683950376)) (q (w 0x9ec02987c70f1a 0x201c40687fb0ada 0x158443c406b84fe 0x1b8c114cf9b00ff) (w 0x3f4213fc76304bf 0x9fc2ba853d18ea 0x1f3c69b83751f5e 0x10562b6827b00a6)))) (q (q (q (w 0x1a74225845514fd 0x136c13f857689b7 0x8fc123888709f6 0x9ec02987cf06ba) (w 0xc3462d46c38ada 0x200c43b86c3082a 0x3f4220ac56300d6 0x13ec34b88870cbe)) (q (w 0x9fc2ba85770a7a 0x200c3e788771f5e 0x9ec029856300d6 0x362c34b427f8ada) (w 0x221a361c5730a7a 0x1b0c27384fb016e 0x21dc11488f10eb2 0x158c03588030f9e))) (q (q (w 0x10542b6827b00a6 0xea425185428453 0xb5426d89eb0bb6 0x115c22888830f66) (w 0x15dc2b9844d08aa 0x105643e887510ee 0x1d8c20a84f100fd 0x9fc1148d3704be)) (q (w 0x200c3e7887702fa 0x9ec029856300d6 0xd4c05b407f8ada 0x1ac03f81ca816f) (w 0x15b413d80530ac6 0x1fe736837880d7 0x68c4e242299c2e 0x1aa0d1c355072a))))) (q (q (q (q (w 0x16f443f406b8aca 0x1ee4761880884bf 0x1056081892484ff 0x113616582cd1aad) (w 0x11466828d57124d 0x2362251c7e513ad 0x136e27888a51d0e 0xcac09e80e9174d)) (q (w 0x31d2361c2ed1c6a 0x7223c6c65f1f22 0xb2c4e2c2751f42 0x7cc53949eb872a) (w 0x29ce0188aba9487 0x343a53fc60b0b15 0x14f46b54ac3812e 0x1d6457585731d7e))) (q (q (w 0x2ba45d888f10916 0x254c1bd816100f2 0x316e27882ed0d3e 0x39b40b6834f1cfd) (w 0x290c70b837906f6 0x3a1c4694ca7966e 0x13c426d868f1f92 0xe240358c5b194e)) (q (w 0xb6226dc56d028e 0x15f44f58b471c62 0x27ac6e34d0f86b2 0x33c21e85329a6f) (w 0x5342b9803f0a7a 0x23c422586cf0eb2 0x353c574893d0dba 0x322c1bc81c902c2)))) (q (q (q (w 0x9dc3008ce106fa 0xd3c69a8c6d1ca2 0x1a7c6878d370662 0x51c653810909e2) (w 0x9ec26d8b950ada 0xfe1c4806b18b6 0x136e59b8a430d75 0x36b41bd8ba914f9)) (q (w 0x72453ec16d0a9e 0x316c1ca82d1194f 0x15b4263803f06aa 0xfe0a3838900d6) (w 0xf1c3268c6309c5 0xe9c2914c5b960a 0x343e2d6858a98c7 0x34de098813903c5))) (q (q (w 0x35ae45284570f85 0x249e04b8455124d 0x38126c5c8b11132 0x38c42be4dd385c6) (w 0x37b671883949baf 0x37b419489c11bd1 0x1a0e34185b49bd3 0x9544e683cd0826)) (q (w 0xdec1be82eb063e 0x375e6eb8ea88827 0x18426f6c6110d3d 0x115c6af4e0584f6) (w 0x300c29b4d5f8eb2 0x38de1e384e29807 0xb3431b89651b11 0x2c55a4e598bfa)))))) (q (q (q (q (q (w 0xb9472c8e7f8fca 0x181459b85e11ada 0x14ac34c42e58d3e 0x1e412c85fd0bc3) (w 0xbb4575837906f6 0x1ac13d869f1ada 0x2c70c4e598712 0x382426d4e19801e)) (q (w 0x396613d8e5909b7 0xe24035827b1bd9 0x2f1e5e38d729d0f 0x138427283ed0a45) (w 0x3b6632f8b689d87 0x3c161e3860b05b5 0x18047b3c4b915e1 0x3e3634b86990cde))) (q (q (w 0x19ba7d7c5bd113d 0x3b0a6ffca571bfe 0x226410b81dd106a 0x65c08180971576) (w 0x15cc3b186e3032a 0x353434c8d6f0a7a 0x1ac34f856d1cbe 0xdec03c81610712)) (q (w 0x1e126a6c95305da 0x13ec6e08b97174a 0x397c6a68d6f09ce 0x51c2b6827b0c22) (w 0x1e41c4806b0d3e 0x2e5e4a982ed06f6 0x2bac6a6c2710bc1 0x2e5c305858b04b2)))) (q (q (q (w 0xbb44a9837b00f2 0xe24035827b0d3e 0x39525cbce59007e 0x362c0818fcd93d6) (w 0xb446f44d8b8ada 0x40c09c813108a2 0x362c7e6827b1ba6 0x11462b683590afa)) (q (w 0x37fc6c5ca950d2d 0xc846a78da91f9b 0x1804138837906fa 0x39446368d35072a) (w 0x1ac6e984511fab 0xdf2228c27b0712 0x271470b4e0b9c16 0x16a47548dd7138b))) (q (q (w 0x2f162be8bc51b7a 0xdf41908d4f09c1 0x37041ca827106f2 0x2f147288c6d1a6a) (w 0x1a7c6e9845109ce 0xe24035856d04f6 0x8dc70b44519d0e 0x2f161ca832b065a)) (q (w 0x11426ebc3551cfd 0x2e5c72c803f028e 0x2d1c6f489c488a3 0x36b24e2c57d06b2) (w 0x36f428484d30aaa 0x271416882430392 0x2e542b681390262 0x2f124e2c57d1ba6))))) (q (q (q (q (w 0xd646d489c513d6 0x1ac6e98fd50ada 0x39645cb827b0712 0xfe228803f028e) (w 0xde419580e918f5 0xbb4228ce3506f6 0x27ae01f89c593c2 0x11542bb8d1b0eb1)) (q (w 0x254c6fe8d4a972f 0x115434f88171d6a 0x2e2c4098b95100e 0xdea63dc8111b4a) (w 0xbb44a98aeb1a9a 0x31ec2c58da51a37 0x205c69984fb1022 0xcc41a7835906aa))) (q (q (w 0xe24035803f13d6 0xe426b8ac6807f 0x2b1e0df87be93d7 0x292a63dc27505b1) (w 0xec10e4a4b8b7a 0x26f476c8cae9a67 0x17447db4caf86ae 0xd5c73a8caf1a9b)) (q (w 0x31ce1568c72995f 0x32be1ab8e73195d 0x16c26d2ca4b102d 0xa0a106c20d0486) (w 0x2704736496792ce 0x254c5a585ad17ea 0xe5434f82ed16d6 0x31ec1368e0a9bd3)))) (q (q (q (w 0xe546f484db05b2 0x1a3c3ed44db8392 0x2dac01f8dfd8fbe 0x15b413d84db046e) (w 0x136e1ca838900d6 0x1a641be853d1245 0x31ec6ab8d0504da 0x9ec5c58b9505b2)) (q (w 0x248e1ca838900d6 0x1d926e3cb6f1b8d 0x49c132801308be 0x39246c44e0b8206) (w 0x382c196821d152e 0x1a7c296861102f6 0xbac1be853d02c2 0x270413686991a6a))) (q (q (w 0x371c24282d918f6 0x1ac13d8de91246 0x87626d83950712 0x2f140a98dbd1ca1) (w 0x2dac12181ef03e2 0x87416984db046e 0x374c732421d872a 0x8740df82cb05a2)) (q (w 0x87601f827b072a 0x2aea26dc68f0fbd 0x16b429e87d3082a 0x162c3ee8699172a) (w 0x254c68d8d6d04e2 0x39943ed84db0d3e 0x8741a7835706aa 0x87601f838900d6))))))) (q (q (q (q (q (q (w 0xfc3e383571389 0x54c5e2403f843a 0x307a10ec3571b7a 0x372c4574415881a) (w 0x1f1404588a689b7 0x27166b287c29247 0x10a254bc0ab034d 0xc3c3af427784ee)) (q (w 0x10a62b08e28861f 0x3aca3afc27b11c9 0x181458d48e58ab2 0x35961898f989637) (w 0x3d124b9c60d12e5 0x183c7bf4de98c0a 0x2d5634e8b549c17 0x290a714c69d1eb1))) (q (q (w 0x3ac47e4e59966e 0x32fe3068cbe9ccb 0x3026c3c69d1b0d 0x159c78240c183e6) (w 0x15462a886969ce7 0x2fea6dbc3eb1b6d 0x14b41be4bfb8b22 0x2fc60f28bf09cff)) (q (w 0x387a2a8c6650aa1 0xb3c2ff4e1f869e 0x316e2b38c5a8bff 0x341a743c4570865) (w 0x4b40ef4eb388ae 0xe9c5724eb58266 0x12de6b084a1096e 0x104c4e680b10c21)))) (q (q (q (w 0xdec5ce807505d6 0x15a409b837d0d3e 0x9b41718fc28827 0xde2572c37d06f6) (w 0x34d413a82591f86 0x9ec57281731ba6 0x33ba572c395007e 0x90c3438a2b1476)) (q (w 0x3e1473682eb046e 0x5dc1ca837d06f6 0xe545728b37090a 0x6bc1c4806b04f6) (w 0x9c47364a3b807e 0xd6469a8c2b15cb 0xfc51d8355069e 0x1fe3f2807e9477))) (q (q (w 0x23ea677c4851ca1 0x12146c64ed9855a 0x3d161768af69e0b 0x28ea20ac4150a6d) (w 0x96251dc03f1e8a 0x14ac54a4f5984da 0xe5421384131eff 0x33bc69a858d0d2e)) (q (w 0x3d1478281371bfe 0x1ac01f8a3b035e 0x2f12209c27b0712 0xb945214cef9bae) (w 0x374c5c58cef03de 0x28ec01f81370826 0x1ae13d838900d6 0x4dc5e281771f09))))) (q (q (q (q (w 0xfc51d806b06b2 0x1ac0d98e9c80d7 0x187c39c8d0685cb 0xb967a282e48827) (w 0x1ea251dce5d101d 0x2782677c7c509ea 0x34146564dd785ca 0x2aac72989dd0f3e)) (q (w 0x346c1988d6d0b16 0x352c12c86571382 0x254c1bd824d00f2 0x1ac405827b05da) (w 0x1f1c0e288171012 0x1a7c035880b0386 0x3a72172c2e51bae 0x3f0c5334cad80d6))) (q (q (w 0xdf41bd8ae504e2 0x10e434f4a679a6a 0x2d3c2c1853315e2 0x5e45698a571456) (w 0x374c5338d350a92 0x3976656827b1baf 0x1f5c33c891715d1 0x270419883571b82)) (q (w 0x352c0b082590cae 0xbb44a9837b00f2 0xb9413d88a91182 0xb960358e5d0d3e) (w 0x1e412c82711c0d 0x3c16176895306f6 0xb9672e82e504f6 0xd646568caf0f19)))) (q (q (q (w 0x1c09e478d85ca 0x3e1412c82eb178a 0x1a62656c37d06f6 0x32be2a487a119da) (w 0x1a7c1ca827b0c22 0xb941ac878d166e 0x2c3c515884099db 0x259c1268c9d0a92)) (q (w 0x584682866913c2 0x32b44ee82a1178e 0x7141ac827b072a 0x2cdc3c681b30386) (w 0x1b0a656c2e519da 0x261468346c386b2 0x70c3618cac99db 0xb963c681b305ca))) (q (q (w 0x222a361c4591a0d 0x13d43ed478d8dae 0x1e044904cad915e 0xbac0f047819b1e) (w 0x7ac05081c89cbb 0x380c1be817b02da 0x7ae1298e6b1856 0x3d1645684f50fb1)) (q (w 0x3e6646682ad0f79 0x1ea25d9c3ab1765 0x38027dbc4fb08be 0xb940024fc382c2) (w 0xc846a78fcc9fab 0xe543008ae506f2 0x31b469a8e5103de 0x3f547e6cdd314ce)))))) (q (q (q (q (q (w 0x162c68d82589fb3 0xbb44a9837b00f2 0x371a7eccfd91fb7 0x38245218229069e) (w 0x280a6e3cfd91fb6 0x380a7ecce51051a 0x34d45338ae5033a 0x3f6e1ca8d8d06aa)) (q (w 0xdec70f819b064d 0xae415f8e511c2e 0x329a7edcfdb0726 0x13bc47d4ca7858a) (w 0x1d943ab87850026 0x329c093897d1392 0xb141508fdb04f6 0xc9c0748a0304ae))) (q (q (w 0x39441bd83931c3e 0x371c15f82b91c2e 0x15244208b0e9393 0x3a451589c9195e) (w 0xdec70f866d064e 0xafc7288bc71c2e 0xe4e6e383930572 0x183c0f585491f19)) (q (w 0xd5c1aa82290d3e 0x371c1c983951b1a 0xc846a783d283d7 0x299c57283791c06) (w 0xe546c683551a6a 0x7ac34f860f1fb2 0x32ac6f041eb9b8e 0xd5e70482c70c12)))) (q (q (q (w 0xa4c1298b590451 0xbb44a9858b17ea 0x371c1ab81eb0d3e 0x202c47d87aa83d7) (w 0x13bc45e4229902e 0x2c22149c8db1162 0x1ac439683ab0802 0x170c32d86590b6a)) (q (w 0x247c18f85bb0b8a 0xcc41bc84550f06 0x282c428884d10b6 0x2064425885910ae) (w 0x96c138885d10a6 0x31b417285f5072a 0x16347e68d351ca2 0xb960f58b951ba6))) (q (q (w 0x16ac69b864709c9 0x9646a58fd51a36 0xbb44a9837b00f2 0xb960f5869f05ca) (w 0xb947828fcd1bad 0xd5e2a4853285cb 0x2e2c0f589e505c9 0x95c60f41eb83d6)) (q (w 0x4f40748dd885cb 0xca414483788727 0x17161298e6c87a7 0x1f221e9ce1707a5) (w 0x1d5c41187651d3e 0x19b62068c068cb3 0x24144aa825f0cf5 0x15dc3b1875b11fe))))) (q (q (q (q (w 0xbb44d58aba84bf 0xbac0988ab49033 0x215e09589cc90a7 0x3f4247dc2571ead) (w 0x11024d5cd3d174e 0x14dc26c89b308da 0x272604e840d1c4e 0x22141768e630701)) (q (w 0x208c09e817b1f9e 0x280c17588fc9407 0x20647e848fd9356 0x3b9a47ec8fd1357) (w 0x4746c94a0385d6 0xd6c7ba49ab9356 0xdf412a8e0e9417 0x7ac4d588fc94cf))) (q (q (w 0x31cc1a687a891fb 0x97a4d5c5bd120e 0x26ac3ec8935069a 0x2e5c67387d2926b) (w 0xd343ea800d0fbe 0x227a5acc5bd120e 0x11545cbcce5081a 0x2d643ec834d04be)) (q (w 0x340f58137174e 0x69c04c893484bf 0x23f400281eb04be 0x203c1a68eb084bf) (w 0x24d64d587d90f7a 0x25744d5c8f10331 0x2d661558455012e 0x1f1c5ac89c90fa5)))) (q (q (q (w 0x301e0818907069a 0x203c5ac89c9113d 0x40c09e8935180e 0x17d434d4935801a) (w 0x241c1a68dfc980f 0x97c49a88191a42 0xdea12fc8fd000a 0x7ac12f865905d6)) (q (w 0x5e432c425f800a 0x140f5825f02f6 0x257404389aa84bf 0x13ec1558fb70f52) (w 0x2d644e488288cb3 0x370409b87c70cb2 0x5ec08184fb0ada 0x24d603a837c8cb3))) (q (q (w 0x26341d449ab834e 0x1e9c4ae49c98776 0x20a422a8097086a 0x26ac3e384911392) (w 0xeac27084fb0556 0x139c2b68dc109c6 0x214c3e4865902f6 0x15b412f84fb1b82)) (q (w 0x4a12fc8fd000a 0xdec17587571db2 0x48c0d381a9126a 0x2cc47e44013800a) (w 0x33941ff840d1b52 0x97c0958ba7001a 0x203c5ac8b968cb3 0x40c0958ba70cb2)))))))) (q (q (q (q (q (q (q (w 0x23f412f8013000a 0x2c9c37e4013801a 0x93403e82810a6e 0xcc419681f706fa) (w 0x4c00282ab120e 0x4c40c8d2111fa 0xdec17581de8027 0x4e009865986fa)) (q (w 0x12bc395482982f6 0x1d644908fab0ae6 0x116c22e89050e2e 0x65449e86dd11e2) (w 0x40c40c8b9a90a7 0x1c54399877d10a6 0x5b43ab872f03a6 0x584414817902ee))) (q (q (w 0x4e00288fd0026 0x33945ac840d1131 0x4ac0918ba71012 0x37b2091c00d0206) (w 0x56a0e9c1a70156 0x26cc0adc35b00b2 0x14dc248854f14ce 0x3403e8ce516f6)) (q (w 0x1d5e50581cc8e5f 0x138424889fd14ce 0x1cbc1c08c8b1b52 0x7ac091881903a6) (w 0x97c47e80050ada 0x48e00984ef09ce 0x1962095c12b1e7d 0x5e44e641238246)))) (q (q (q (w 0x13bc091817b0256 0x3a52009c25f0026 0xe3a091c013174e 0x5e43b2412b91f2) (w 0x48c12fc17b03a7 0x14f437940138026 0x48e29d85370916 0x12b2379c8ff12a9)) (q (w 0xe341c883031d9e 0x31dc009472f8cee 0x1df630784488027 0x4a249c4930ca5) (w 0x4c4246401382f6 0x1f2642b87c8891b 0x78440cc1df0701 0x7b40a383749053))) (q (q (w 0x1f263e48c1f03d2 0x2b8a429c0130cb1 0x2bac24581dd1dc2 0x1ccc5cd885783c6) (w 0x5844be84ef02ee 0x4c42981790f92 0x153c29a401383d6 0x4c5d3848290a7)) (q (w 0x5bc0b9878491f3 0x5e40bd878491fb 0x762009c8f90026 0x2a741d441d98696) (w 0x11961d3846511f3 0x182416182050531 0x1f40068ce4926b 0x2cc66158659153b))))) (q (q (q (q (w 0xdf25accc770cb1 0x28f254ec659153a 0xfc40af4b978922 0x350c43b4c1f87da) (w 0x1f0c34787be994f 0x305e60b86589957 0x14043ab4caf8a76 0x305c29b47578396)) (q (w 0x3abc0818756982f 0x1b8c03a856913c2 0x15b42b9876306fa 0x37f22b4ca670a7a) (w 0x15a427384fb02b6 0x4fc0f88fc90202 0x20d44d98ce514ce 0x1400981eb0cb2))) (q (q (w 0x14a42a6854b0a9e 0x4c78b8caf182e 0x176c02b83fc8027 0x4e5d3801280af) (w 0x25f209fca3d087d 0x5ec5cd415b8f92 0xf5221fc01302f2 0x3c432a4569983e)) (q (w 0x13bc42b40f181de 0x5dc0bd815b0e66 0x10fc009816103d6 0x4c21f858b01e2) (w 0x181c2398c808027 0x10fe234858282b7 0x1712234c407154d 0x196614e829f047e)))) (q (q (q (w 0xe020bac175152d 0x1994249475784ae 0x1f2651586968927 0x215e006817b19c9) (w 0x2cf254bc40b0a65 0x107c3b54c178922 0x5ec29b476b874e 0x2c1c29b4c1f8816)) (q (w 0xaac4894c81881a 0x126c5304caf92aa 0x2a5e54b8af099cb 0x13f2673c2ab0c31) (w 0x103442b4d1b880e 0x34f615b871e9a6f 0x26426c6cd651e6d 0xb347364d938aa2))) (q (q (w 0xe9c24a8af09b8f 0x378667481a69baf 0x380e0ee81e91bd5 0x102704c5290b05) (w 0x333c46f40418d9e 0x2b545578650999f 0x34244374aaf8d12 0x1d92684c8630f62)) (q (w 0x324a0b7c16f02e6 0xfac26e4c9384ae 0x389e542885e9c1f 0x346443f8e8910bd) (w 0xc42714ecf9006 0x357c2ba4ed9806a 0x2e326afc4570116 0x1ff2770c4571312)))))) (q (q (q (q (q (w 0x176460c44238846 0x3c1608389248ffb 0x256a79bc60d0b5d 0x2cfc4694f3f8786) (w 0x3dd6164829c9eaf 0x37a27c6c9a10329 0x11544094fb78592 0xd1c3544fcd900e)) (q (w 0x1c8e09c87229f9f 0xe427eac2cd0c6d 0x17f47ea4fd998f2 0x3f6e0c180ca9fab) (w 0x1ec27efc1fd13b5 0x1f927f0c7bd03fa 0x35e27f1c2e904a6 0x3f8c1bd4ebd9d7a))) (q (q (w 0x8546484fe386fa 0x3f964af837a9923 0x3e2e30682091f15 0x18341e682150b71) (w 0x36be3068dae9fcf 0x1f747f4c1071d5d 0x77a7f5c86f1026 0xa846974fed84ae)) (q (w 0x2ae619e8ab89fdf 0x3a827f8cd050505 0x7f44374ea18542 0x41c4ce4ff3919a) (w 0x26864d08eae9feb 0x3fde04482b713f5 0x1c622f2c5e51b1d 0x22c37f4ff98d9e)))) (q (q (q (w 0x220c3d9875f08b2 0x3ff608389a09ff7 0xe427ffc0530395 0x7f47fe4fef9fde) (w 0x204446587db1ffb 0x35cc5e38d749197 0x21bc68187b0a003 0x34c44bd4d039002)) (q (w 0x371a801c9d5058e 0x38542514dc785a6 0x2e9c03c89528947 0x32cc09881dea00b) (w 0x354c1954131865e 0xcb27afcf5f1c2e 0x1a747af82051a8a 0x393e0188e4e9ebf))) (q (q (w 0x2f32803c23f1a3d 0x2ca440a50098bf6 0x36847858636a017 0x1d442674f0b956e) (w 0x3a0c6c68800a01b 0x403e04b89f29b1b 0x201a808c9a309a1 0x404e44c88631a26)) (q (w 0x22b44078d1310d5 0x405e6828d12a02b 0x87a80cc9850865 0x214683421f8066) (w 0xda41b18d28a037 0x219474488aca03b 0x3b143dc4e899012 0xe541b18c109d8b))))) (q (q (q (q (w 0x2245858d06a03f 0x236445288cf1c3a 0x2c2e40a87c31166 0x2b1480f83630b89) (w 0x2240cc45c5872a 0x18741348bfaa03f 0x7dc4b850218c3e 0x4096371901ea047)) (q (w 0x25e25d9cbb30869 0x1012813c089056e 0x113c2e486190bd6 0xecc21a843708a6) (w 0x1ddc37782030002 0x97435886a90e6e 0x282437d89850506 0x27ec36f822705fa))) (q (q (w 0x4247cd8ead12f2 0x1ac2000c2ab012e 0x16342dc42038692 0x113e04e8446880b) (w 0x1d82229c3fb0d15 0x182c2228a0d081a 0x106430e45c98ac6 0x116c3ac877f0aea)) (q (w 0x159c09c8c688ddf 0x1a242eb8c3e8e6f 0x25c21a47778d16 0x31a622f80cc987f) (w 0xe42814c17b14cd 0x9b48034f039e06 0x3cee79d8198a00f 0x446c502b810e)))) (q (q (q (w 0xd241348ed48003 0x1ae41c8838f05fa 0x3fe40a5426991fe 0x64118434992aa) (w 0x65c06c805f04ce 0x21c0cc80cb019a 0x89c65e423185fa 0xa0c06c8067004a)) (q (w 0x1ae40cc8197050a 0x2bea113c2fd0dc6 0x19c35742678c0a 0xa1414180d9004a) (w 0x23c448a8eaf032e 0x19a45af4025812e 0x2a3c13a826695f7 0x26ae0b989aa84cf))) (q (q (w 0x2fea65ec5671c6d 0x89c1c742338466 0x652113c8ff0722 0x34e082814b01a6) (w 0x1d82082c5bb1ee1 0x2f7208dc1210236 0x3cc1bd4bdd88aa 0x36b40b684a11c6f)) (q (w 0x24145288aaa9dab 0x13f27b8c34d0dba 0x24145dc4ff9907a 0x55c07f4bb98dba) (w 0x1bc0c784bf0612 0x5ac006837d06f6 0xc260d487de82af 0x12bc182845b16a1))))))) (q (q (q (q (q (q (w 0x19e42bb85730b86 0x1c74482897f0cf6 0xd344aa83490e32 0x11542c188be860b) (w 0x301c30e43498896 0x1e2425a84b90692 0x20fc1558097044e 0x2de222dc8c7112a)) (q (w 0x1c1c17044bf88aa 0x12ec34b45c38cba 0x181c17f4707897a 0x2de627d857296a3) (w 0x2372477c2ad11dd 0x139c6e684ef1f3e 0x15844594f9f917e 0x40b649e856d1f3e))) (q (q (w 0x2c2a817ce1706f1 0x24d472b8d870582 0x40c72782051a8a 0x163434e8f5f205e) (w 0x24d62b285610ac6 0x24d46978f5506f9 0x149c78e49358d3a 0x395e194837b200e)) (q (w 0xb0410681031615 0x395c70b8b550586 0x163434e828b0512 0x15842b1893504a6) (w 0xec45bf420d8aca 0x233c3ef8dcd1ad6 0xa746bd8aa10142 0x385c175820503be)))) (q (q (q (w 0x229412982570d3a 0x27ca144c8bf102a 0x4741d887df1b9a 0xc46a08761119e) (w 0x1a7414e832f010a 0x15844598563114a 0x4762ac8565102a 0x4741088ee70ec1)) (q (w 0x1564459820d0512 0x95c2b185610aca 0x1aea08ec9350b1a 0x17f4467858d1636) (w 0x249c4f988d90762 0x25c3ef8dcd0212 0x22cc40a88bf00a6 0x15842b28559114a))) (q (q (w 0x83608e885b0ac6 0x2ad2144c2270f11 0xc3432c46bb8f5a 0x38d45758eb91446) (w 0x24d604d8f928f5b 0x12da585c2eb1c65 0x35825aac2eb06ee 0x7725bfc17901da)) (q (w 0xcb4195821105d6 0x38ce4d38aaa9af7 0x2d3a72bc74b099d 0x1ce42194eb98a42) (w 0x3b9e1ae832a8e73 0x16047aac52d0881 0xc746a384d09ebf 0x40c634e86b30e9a))))) (q (q (q (q (w 0x14c3458e490a3d 0x176431882c3047e 0x176457350338d3a 0x2f247634ae78d3a) (w 0x40d63d788169d8f 0x37da5c3cb870941 0x1a8a007c00f0016 0x1a8e12c8b9d000e)) (q (w 0x36d26fbcd531821 0x1a3281bc5d9047e 0x36340ca436586ca 0x96403e8856a073) (w 0x1f3c085885ea077 0x31e663c8e26a07b 0x2eaa713c549161d 0x584571503f8aa6))) (q (q (w 0x107c61285370916 0x3cde79b8004a083 0x10cc08190250e81 0x2a8e04483ff1546) (w 0x2d7c6e4cdc90d09 0x410e33f83fca04b 0x3582822c5fb15e1 0x5dc29d8c2b00fa)) (q (w 0x299c39181e0a08f 0x24346b3837b0ffa 0x359e4f3868b106a 0x1cf2824cab7151d) (w 0x14cc65183ff02c2 0x24b6334892ca097 0x11d423d8ab717aa 0x18da23dc5490b06)))) (q (q (q (w 0x5845a04bd59e36 0x3c6e2998ca307fe 0x279c302858d16b5 0x2bec8244b5b8bb2) (w 0x1c744bf85e2a093 0x226c15e884d1422 0x41246cc844b0f6e 0x39bc2fe82670bfe)) (q (w 0x2d6c3028afb10ee 0x17cc1988b5f0cd6 0x17ec5c983a88bc7 0x28f41338a8f1c2a) (w 0x2bec5ad866b0bc6 0x40dc73d426796be 0x18bc34586850bfa 0x39f22f1c60713ce))) (q (q (w 0x39e22f9c5e30bb2 0x1a7a2ffc5e30bb2 0x9b41be86990a4e 0x181c2f986330bfe) (w 0x17cc3358c548be7 0x28f22f1c5e30bae 0x178c2358d89125a 0x1a146d186928bc7)) (q (w 0x1ff405b8e6f0bfa 0x182415e8d308be7 0x19fe33f8b468bff 0x178c2f9865f1f91) (w 0x2abc6188eb68be7 0x178c2f989bd0cbe 0x99c2f1858b1f92 0x3f246a689e684cf)))))) (q (q (q (q (q (w 0x2d741f585ae8be7 0x24b67ca8876909b 0x2a3e27a81090999 0x16c2557c2b70c39) (w 0x1a746f58d410902 0x1a746fc829c8b63 0x302418f868a95f7 0x1c4a18fc69d0ba2)) (q (w 0xf4c1ca471386aa 0x18ca1e9cdcf0e26 0x65a239c4730c0e 0x181431a49039206) (w 0x18542bb4b5b8b9e 0x1c5c3ac867b0722 0x185636e88f1120a 0xcc452785f51add))) (q (q (w 0x293e34286890b76 0x2d7612c8b9d1bc1 0x197c2a98aa7149d 0x2cea5afc8b118ea) (w 0x25fc1c885770662 0x1e1e3c4878711fe 0x2cee12982b91a5d 0x147a5cec03507a1)) (q (w 0x2144bb4d4d80a6 0x25de1298f931fde 0x249c6d1c7cb1131 0x7cc3098d729bc3) (w 0x197c6b946638cc6 0x39e60f786131bd7 0x20246c68b111845 0x5dc73dc7d510ca)))) (q (q (q (w 0xcc41b5816105ba 0x25ac1ca837d06f2 0x20b4309865f178e 0x3e4273ec6631cf2) (w 0x3ade32f89bd1792 0x293c81bcbc906dd 0x35bc5af84271d6e 0x21e4155865f18ea)) (q (w 0x39e4309884f1cfa 0x9d46b74a4f8cc6 0x39ac1298bb716bf 0x20b4527860d1fc6) (w 0x77a331c6631cf2 0x16dc1bd803502f2 0xe5479782470c92 0xafc57d86ed0532))) (q (q (w 0x2ffc6b9882d0412 0x293e30689e51676 0x37825dbc1c300a5 0x36342ac88a91b82) (w 0x3786404884f176e 0xa0c12c82a11ae9 0xdec37d824d00f2 0x66416e86df06f2)) (q (w 0x1f546c6834310aa 0x202442788b510ca 0x17c44c28d149cd7 0x25c0cc902b0dbe) (w 0x17a44774e79855a 0x1b7c50486fb0c3a 0x3cac1f34e7d855a 0x1acc363873f12fe))))) (q (q (q (q (w 0x1af414186f90dfa 0xdec780824d05ba 0x65c0b0816506fa 0x355c1568e791cfa) (w 0x6fc45487ef0f72 0x39ac0a381c3036e 0x1a7c3058899012e 0x222c41588091bc2)) (q (w 0x22bc45a861310ca 0x195c71f43e7909e 0x22a46e090010f72 0x6cc0d581af0f4a) (w 0x22d44328a4f07ce 0x1ee21f3c6130cc6 0x5e415b897d1922 0x192422a837b1e06))) (q (q (w 0x8242ac85b11152 0x184c30689e504ae 0x25c6414a4f9132 0x10ca641c2ab12aa) (w 0x1cd408984371dde 0x320c0128eaf0be2 0x1e9c47882ab012e 0x264c5eb8194804b)) (q (w 0x293c4164c8391e2 0xa84527cbff1ae6 0x320c38b8fd91fde 0x10ac7fb87b912ee) (w 0x26c443c861310ca 0x368c306866307ce 0x27ec04b8da297ff 0x36345ff884f0556)))) (q (q (q (w 0x198c1f389b110f2 0x9438b4bff9012 0x94c527402592aa 0x2574527cfef0542) (w 0x183445a86130e2e 0x27942ac88a908aa 0x293c1c8495d9132 0x7a527c60d0c26)) (q (w 0x4342a081f517b6 0x6d464187ef0226 0x1e9c445882b1156 0x1ee415b8f0297b7) (w 0x2c742bb84ab17b6 0x293c38e897f167e 0x1564454845512ba 0x2264012800513ca))) (q (q (w 0x22d445788791012 0x1f2c415888b0b2e 0xf9c4d8886517fe 0x18346f740258cc6) (w 0x22c2f38e8692bb 0x6a445487b913ea 0x3bdc4544a4f835a 0xa0c2f88d150866)) (q (w 0x40c4ec8eba963b 0x1f5458e8085034e 0x5dc2b28899149e 0x24543d38a090f96) (w 0xaac4aa87170e36 0x26c4012895d109e 0x219445783e710f2 0x14bc32a40258cc6))))))))) (q (q (q (q (q (q (q (q (w 0x22a21f3c2e906f6 0x16f438f845f0ab2 0x198e43c88b51362 0xafc11f87b91646) (w 0x22b430982a11da2 0x20246c6891892bb 0x16f404281a50cee 0x35cc45a8afb0cae)) (q (w 0x2b1419883670472 0x6960f78613072a 0x5843dc8c5d1dd1 0x1b8c1c88197056e) (w 0x95c33b879f11fe 0x184c6b98d2f0cae 0x22d44d885bd010a 0x25740d288790d3a))) (q (q (w 0x9445683e703de 0x24660f78dea834b 0x198e43c82b70cc5 0x3b0412b8c211981) (w 0x159440481a50536 0x1a741f3895d1232 0x2ae20d2c613004a 0x1ee438c8ed11dfe)) (q (w 0x26c433185bd1fde 0x944568865116a 0x20b459d887904a6 0x198e34e83e7034a) (w 0x87e14d821f0531 0x20b4129866316be 0x1a7401283e7034a 0x3fd20d2c0250b16)))) (q (q (q (w 0x25c79342998556 0x22c76446639012 0x213c331856b1132 0x21e414c8f248cc7) (w 0x156402986630faa 0x198e427886503fa 0x1f544ce8103138d 0x3b7a48cc2ab010a)) (q (w 0x15d43b189bd11fe 0x25f469b866d0a7a 0x5dc0d3812102a6 0x1ee422f808b1132) (w 0xe2448c8cb10352 0x214427886503fa 0x1c44556466d8cc6 0x1e2469149198d72))) (q (q (w 0x117c48c895d8ec6 0x40c0d787b9055a 0x19b443c8177034e 0x214427886503fa) (w 0x2f244de466d8cc6 0x168c2df83b493b3 0x22bc2f785e9076b 0xc6c08686a50e62)) (q (w 0x264c3b48a090502 0x255438b871b122a 0x2340fe888b1056 0x16fe15580970126) (w 0x1da450481db0769 0x1c5c38d824f04c2 0x1cc41c28ea30256 0x3cd4352876703ce))))) (q (q (q (q (w 0xaac049808d012e 0x9862c589d683b7 0x1b74359831d05ba 0x76c0b1810d032a) (w 0xce41998be11166 0x6d43f785bf1362 0x22ac43c82990faa 0x7f42cb888b1056)) (q (w 0x19b44048ec510ca 0x98445941db909e 0x1acc18e82dd05be 0x4340b18c230dba) (w 0x1c341288a3084c3 0x22ac170831d115e 0x79c1528be11116 0x22d41308f350e0a))) (q (q (w 0x22ac1a18335067e 0x7f42cb888b1056 0x1f540dd87ef0126 0x3a841be4261837e) (w 0x58438686fb072a 0x36341308f8d0636 0x202476281db037e 0x213c43281fd0cda)) (q (w 0x986796884e83b7 0x40c0d6899d0fa9 0x2147628177034e 0x3b32152c8790556) (w 0xa940d888090532 0x76c454826110f2 0x213c43281fd0cc6 0x65c0b28f0083b7)))) (q (q (q (w 0x222c41588091d12 0x1aa40d4826190ca 0x1adc0da87ef070a 0xce419986fd0faa) (w 0x32bc14289db0676 0x20ac45588790556 0x213c43281fd0b2e 0x3a24150839485bf)) (q (w 0xb7c0d781bf1b1a 0xcd60ed884f0b2e 0x8d4023c3e9008d 0x1b1c22f8c690dfe) (w 0xcfe15682850dfa 0xe140f38333195d 0x22ac43c89db1072 0xa1448a87171056))) (q (q (w 0x1ab419f8ef9055a 0x20ac13081650d7a 0x1adc13f80d91116 0x36340fe82850dfa) (w 0x76c74481070226 0x213c19a87b9055a 0x98640488650b2e 0x276c118845f1de1)) (q (w 0x1fbc0db8879195e 0x20247448d8d04c2 0x165c445882b1156 0xa1437e86b70d8e) (w 0x7f419a87b9055a 0x8c60ed884f10ca 0x1f545c781b310f1 0xed64278261835a)))))) (q (q (q (q (q (w 0x12ac19f86c10e59 0x15d400c83e90292 0x1bbc63489590dfe 0x22ac1da88a908be) (w 0x1bf44bf86c71116 0xab414289150e2e 0x6642781fd0f72 0x8d41f484ab04d5)) (q (w 0x1bfc30e85750196 0x117c3778c6912b2 0x1dfc37e897f0d8e 0x5261568285122a) (w 0xbd40a482611151 0x8c400c831b063a 0x1be448a86b30e2e 0xcd43dc82ad050a))) (q (q (w 0x20ac45581fd03b6 0x6642788651116 0x76e45680251b51 0x17d46bb40198032) (w 0x1f52118c8b51a6a 0x21944d8833b13b2 0x101c64f426190f2 0x9ae2338445088e)) (q (w 0x14f42a48b3f1151 0x363419d89fa866b 0xcfe40488650faa 0x31a21dac0f305e1) (w 0x160a331c9590036 0x19b6225855902ba 0x11e30f80470199 0x22a402385490cd9)))) (q (q (q (w 0x7e478086bd0cc6 0x32bc0338113020e 0x9fc75888ef067e 0x222c41588091d8a) (w 0x245447882ab10ca 0x1c6c3628a090e2e 0xcc44aa871d12fe 0x11e3dc884f0032)) (q (w 0x22b40fe82a50509 0x21942af8da9004a 0x1c5c48a82ab0712 0x213c00c833112aa) (w 0x117c7814047808e 0xaac3dc80471152 0x11e42780190662 0xc5c12682dd14e1))) (q (q (w 0x21940ed81fd0502 0x1c5c4c989150556 0x213c00c833112aa 0xc6c0e08d8c80cf) (w 0x1c5c4c9886503fa 0x213c00c833112aa 0x9fe0ed8067008e 0xe2443285bf05bd)) (q (w 0x76c42780190662 0x19c404827f1152 0x9346fb4047808e 0x647448f3b004a) (w 0x1ee415681911d8a 0x35246fb4067909e 0x1bfc22f8ef883b7 0x1ee476285bd055a))))) (q (q (q (q (w 0x9fe1b581bf116a 0x14f46e085731151 0x338434c8d6f038a 0x5844bf837d131a) (w 0xc6c7c688990e1e 0x9fc6c680671342 0x219401288ad03fa 0x64198884f0c26)) (q (w 0x36a40c8804710f2 0x11c0d5887880cf 0x1ee213fc0671012 0x6cc0d788a91aba) (w 0xcc401288ad054b 0x3cf216fc8b50faa 0x22a41188d770bea 0x22d40d787b90366))) (q (q (w 0x9fc3ea801905be 0x21e403388091d96 0x36a2118c84f008e 0x9c4615427f9ade) (w 0xda41b1882d04fe 0x21e403388090462 0x3bea00cc019008e 0xbdc355404786c2)) (q (w 0x19dc3cf88ff071a 0x19e15a82b10c5a 0x1da450485e50b3d 0x19c1c887170e36) (w 0x36c4eb88b50b7a 0x22cc41588ab05ba 0x16f45598d7281b7 0x1e5430988b5142a)))) (q (q (q (w 0x183c44c42318662 0x8c463a869f066a 0x22b4387899312fe 0x8c600c81a5004a) (w 0x8c418b80db0635 0x219419888af0b16 0x22cc01288ad10f2 0x22bc2c580da8463)) (q (w 0x36e18b831b115a 0x17d432b838b1169 0xcd434c869718ea 0xe3434f860f1132) (w 0x25fc38b879504ff 0x1c3438789931412 0x36e45688b301b6 0x139c28c87551151))) (q (q (w 0x22a42fa878285bf 0x139c28c85bb16c6 0x9844de8e750a9a 0x1f5434f860f1132) (w 0x8c406d89b10676 0x219445981a5004a 0x2a3206dc8790032 0xa6c7c98e6d0412)) (q (w 0x301476880a7053a 0x183c29e87b90896 0x22642b989590aee 0x14645e482df1152) (w 0x310a118c01909ce 0x2f8406d429b8ac6 0x1a5c334899081b7 0x36545a442df8b06))))))) (q (q (q (q (q (q (w 0x25fc5a4433f88be 0x38840bb8fe28717 0x1f543d282a48abf 0xa962af88b50356) (w 0x157e15c8f49178d 0x226418b89a91719 0x2cec1bc860f05ba 0xe54198897b04a6)) (q (w 0x157e7f181610abe 0x157c15f83670729 0xa9440480c30392 0x157e0be856d0c26) (w 0xda445a8dc11499 0x5844c98fe30f2a 0xcc46c68f8d0636 0x6bc1ca8809037e))) (q (q (w 0x944568865058a 0x36c5f080191166 0xcc448e43698ada 0xafc7108395116a) (w 0x16fc0b68fe28b7f 0x157c3f781b70faa 0x21941b487b908be 0x644598025115a)) (q (w 0x2a421b4c0db17c2 0x184c80088b50cae 0x36343ea8025115a 0xda445481b30386) (w 0x21945f088b301b6 0x22a45f088b3104a 0x353c29940db86d2 0xcc473d833506d6)))) (q (q (q (w 0x6941748d25072a 0x22645d183ff1b52 0x25f40508e0b0f72 0x6416e837701de) (w 0x1d6403980db03ee 0x584042819711e2 0x3c8445643699012 0x22d46d480251ae6)) (q (w 0xa541ca8331203a 0xda41bc82530516 0x2140cb86dd120a 0x20240b080190c26) (w 0x19dc6c6893e86d3 0xafc1ca8331008e 0x195c33385bd1cda 0x184c4eb8d73116a))) (q (q (w 0x942c588ad1012 0x157e00c837904a6 0x3bc1748d27052d 0x7dc00c855f06ee) (w 0x36a41b4816101b6 0xa94456436982ee 0x36a400c8865004a 0x1e545598d4a854b)) (q (w 0xc640428993053a 0x16f43ea8d8d10aa 0xe5445a8331008e 0x3f8c45682bf1c42) (w 0x36c0fb8865004a 0x95c129837b05ba 0x202400c836906fa 0x38847364047854a))))) (q (q (q (q (w 0x94c6b9830b18da 0x11e0238da881b7 0x308a152c1f31e8d 0x6c44048d8d17ae) (w 0xda60e087d510ca 0xcec4de82310fa9 0x21e443283311362 0x94456827f008e)) (q (w 0x1dfc3ca8da9034a 0x21e400c87170eb2 0x23c41b44231808e 0xadc3dc82311326) (w 0x22a402388790722 0xcd434c85f5162e 0x36a40d289d31132 0x19dc3cd8a090032))) (q (q (w 0x226419a86970cae 0x22b42de81a513a6 0x8c600c8da9004a 0x195c78c83350d2d) (w 0x8c438c89050cee 0x9445685bd034a 0x1cba0d2c0191b52 0x1d8c3ad88ff120a)) (q (w 0x20ac45585bd034a 0x94456868f10f2 0x3f8a0d2c0471b52 0x31d42958d7303de) (w 0x69445a865f0c9e 0x36a4012858b0c26 0x153463a40198032 0x6419889b104c2)))) (q (q (q (w 0x202200cc0471b52 0x644574025815e 0x11e57f86948033 0x2efa0d2cf3d1a69) (w 0xfac5ce4231845e 0x8245ad829d0b66 0x242a130c6090b9e 0x18cc31782a10b76)) (q (w 0x17e02f86a684ff 0x96403c856516b9 0x3b147468898866b 0xcd44048e6b012e) (w 0x91c1b38b37109e 0x6445882d3072a 0x25f44b48024866b 0x195c3b181430dc6))) (q (q (w 0x22a46e0891f0aee 0x9604287d5116a 0x946ad858118ad 0xa746e886350896) (w 0xd9c1988b370c12 0xb4c1ca8239048e 0x5846158e7a804b 0xcd41bc82dd06fa)) (q (w 0xe541988367004a 0x36a4432882d05a6 0x3e92012c0191162 0x357c77081130802) (w 0x13e445788991342 0x246c0fe860709ee 0x22a45c588ad1402 0x14f43dc87ef1012)))))) (q (q (q (q (q (w 0x6dc0d581c3176e 0x195c4278331037e 0xb345b78a0f0d32 0x7bc2fe8c310bfe) (w 0x2194445882b1156 0x644588b37116a 0xda62958652866b 0x199c2afc37b0d2e)) (q (w 0x942d9c2e90b03 0x3f8a012cda9066a 0xcd60f882e906d2 0x2bc569854f0399) (w 0x95c4be8ec10142 0xcd44168ef51a5e 0xda630486970286 0x7322dfcc0f0a71))) (q (q (w 0x103c2df816d02ee 0x368431a8a3d16e2 0x1a441d48a070bb6 0x34bc12b86650bf6) (w 0x3c8c30486671dea 0xda4333882d1dea 0x22c430480251b52 0x23a457343698032)) (q (w 0x44c71545bf95aa 0x2242f2c1970332 0x19b636081f48cc7 0x1ee445489831491) (w 0x14f42258b71156e 0x370213fc69904fe 0x19e434f855900a6 0x22d432b8719120a)))) (q (q (q (w 0x2dc431a46bd8cbe 0x29241c887b90542 0xea42ed86bd0d83 0x22d44d8827f0bf6) (w 0x219432b865f0cca 0x21e46d480191162 0x1af61b4884f004a 0x3704363c0530d3d)) (q (w 0x25fc56988a90ae6 0xea42ed86c10e3a 0x1a5434b84270a7a 0x1a5c2a58671109e) (w 0x22d42df869e8d83 0x1bbc19e86c08ddf 0x219400c88b10d2e 0x39d2360c02510f2))) (q (q (w 0x1bbe19889b10bb2 0xda441686bd0d81 0x1af61b48da917fa 0x36a400c86ef1161) (w 0x6a45ae46c1804a 0xddc14380971012 0x3baa377c84f049a 0x1bbc1be8c2b02c2)) (q (w 0x1adc38b8a110f72 0x1c3438789930df6 0x219428982dd062e 0x20b4360884f10f2) (w 0x22b444c822b03fa 0x1a7430286071ada 0x21941b4884f0d7a 0x946d480191162))))) (q (q (q (q (w 0xdec295865486d3 0x16ec5b886368d7b 0x284433b82a10f72 0x264c38b87950722) (w 0x7f435e82dd062e 0x9fc3028d6d115a 0x199442788b51362 0x17fc6b786990cae)) (q (w 0x21941b485fd1862 0x21e46d480191162 0x2edc34f4019804a 0xba40f98512804b) (w 0xba6684885e84ff 0x20021b4c085032d 0x13b439646c18332 0x293443544e989d2))) (q (q (w 0x156c34f46ef90e6 0x1c5c3ca8afc8dff 0x129c31e80dc8e0b 0xbc2397c7490996) (w 0x15da3a4c49b0932 0xc04512476789e2 0x52c116801704c6 0x6640a6839101a6)) (q (w 0xabc1598fce802f 0x3162157c38f071a 0xace222844707da 0x22442c860f1145) (w 0x71440987c1010e 0x1cc14b43018366 0x1e6e0938325196a 0x32743d2c17b0ec9)))) (q (q (q (w 0x74a3dcc21116b2 0x8445ac87b904ae 0x74c55d8e9483a7 0xd441ad8fa283a7) (w 0x5e00b838c86a3 0x4cc3b2816f0ead 0xe023abc1d3025a 0x95c6aa87b980e6)) (q (w 0x22c47198a8e8fdf 0x194465c848b0cae 0x288c34788d90caa 0x204c46988db0662) (w 0x20960e983210eae 0x35146c181310725 0x1f7411f8757104a 0x74c19183210fde))) (q (q (w 0xe4a3abc3511f46 0x74c018848d025a 0x7b412b87b8825b 0xc841918031025a) (w 0x95c6a9412d83a6 0x1eb42458bb083db 0x28841c988d902c2 0x22c440984f50d1e)) (q (w 0x7b46a981311d6a 0x236c3ab812d11a6 0x1f740e983210646 0xd747d1412d86a2) (w 0xde2096c12d06a6 0x74c190812d04a6 0x1e920f6c329025b 0x2c2c1c081ed0422)))))))) (q (q (q (q (q (q (w 0x1c0a0f6cbf703a6 0x95c5b582131876 0x234c0e9812d1066 0x2694438412d83da) (w 0x402c43841d3902a 0x237419e895483db 0x202a1a8c871110a 0xe5437043939702)) (q (w 0xaac140448d8662 0x1ea41a187c48503 0x19e432084cc8e07 0x308c36e89050e9a) (w 0x190627a81071ede 0xf4a022c22d0089 0x94c541422d869e 0xf4e34e8dcf0572))) (q (q (w 0x65a3abc8f3071d 0x1e96043845f0daa 0x20c06780550395 0x1eb62a4854f1366) (w 0x2c3239cc7390c39 0x1ee640a85830896 0x1ee428a8b1511b9 0xea445987df0212)) (q (w 0x122c24b849b0386 0xffc40a80890a6a 0x304224bc549192a 0x33844b281f30272) (w 0x1d823dcc6990c06 0x160c3dc87ef82f6 0x124427e8da70752 0x2a8c29b47b98a92)))) (q (q (q (w 0x71422587c30f72 0x152445284fd0b06 0x1a623dcc491102a 0x20ae2a48825969e) (w 0x2e8c36e84030081 0x21c40838c230686 0x6f40b087f703d6 0x1f7c46a8e0111b2)) (q (w 0x141c7fc88dd207e 0x1f0c41584e70a0a 0x225441f8411038a 0x152440a88a5118e) (w 0x14cc64a87b88083 0x2bba0dec0410a92 0x1ee20dec1bd0082 0x1f0c0de8535092e))) (q (q (w 0x15244528041038a 0x2400680ba8083 0x6cc45f806b05e2 0x216c0bb837b035e) (w 0x5e441a8d608177 0x15f417841bd801a 0x125e1be837b1eb2 0x304430d82171c21)) (q (w 0x9342f583ab1412 0x2e344b38b770dbe 0x1d8424b81611746 0xab404b858d11aa) (w 0x40c72a461b90b6 0x954178902b06b2 0x5ec1be837b049a 0x1f0c70e82ad0c36))))) (q (q (q (q (w 0x3c1230dc8a510b6 0x9c43ef86990a7a 0x30441788513037e 0x71445f806b10e2) (w 0x2ec40a81bd0c36 0x216c30588a5054a 0x2cdc46c89e50d3e 0x1ee62a78e2c8c37)) (q (w 0x3292415c05102bd 0x1d8a416c69500d6 0x25c1558b3f044e 0xcec08389fa9067) (w 0x1a5c57f8c10909f 0x219619e8a4690b3 0x187a0b4c16906f9 0xcec42a48ab9bea))) (q (q (w 0x5841268966915b 0x22be155837b06f2 0x15dc1ef866d0035 0xa1421a80cd0aea) (w 0x24543d386c512fe 0x115c38b871b0e3a 0x3363a58bb48037 0x3aea336c53d15a1)) (q (w 0xcec18d46c5820e 0x2842485c10711e7 0x244e15480871226 0x2ca21d6c3ad2041) (w 0x4f248ec1172022 0x1f9249fc5051de6 0x392c6a6497d857a 0x159464344d589aa)))) (q (q (q (w 0x147e2ac851e9307 0x12f428f8515039d 0x3e74121868b0d0e 0x38a457d8e4f1f76) (w 0x379c099832505c6 0x1a7472e8139024e 0x1d7c7f841cf8642 0x216c6e68ac28a3f)) (q (w 0x233c40a87df1166 0x125c7188a1290b7 0xb8c17582ed072a 0x37f46e58ac2892f) (w 0x1a3c4f08d211b52 0x15640e7885b000a 0x397409c8133024e 0x158c7e441cf85da))) (q (q (w 0x73e0e782ed119f 0x20543ef80011165 0x641f88c7114a 0xbb434e8405039d) (w 0x73e72e8039064a 0xbb424b8a7d0395 0x73c09c81270642 0x101672e813304f6)) (q (w 0x3f241d88b031d39 0x5846908da91bfa 0x183c30684b713c2 0x49c17582ed0d3e) (w 0x4cc00281cf0272 0x3772202ce5d080a 0x9bc12c44978842 0x2c9461e48a5819e)))))) (q (q (q (q (q (w 0x1e8455348b39322 0x184445985490b06 0x262c67b8bcc8f43 0x3ce42e985d10016) (w 0x154e2a98cf69167 0x26761d384a11089 0x26745538c3d1c4d 0x1a7c45987a111ea)) (q (w 0xc9417182eb05da 0x10140e780390272 0x58425b47a19cba 0x267616a81c69167) (w 0x1454553898b1755 0x73c20287a113c6 0x7bc81441cf8642 0x1e860e787af080b))) (q (q (w 0x26c679d824d137d 0xb544d880871955 0x11e431b49db8542 0x55454f805b0bf6) (w 0x1202dc24b07f2 0x1a1c02d82c313b6 0x10143f285d90ffa 0xc9408182e305da)) (q (w 0x1e8419081cf000e 0x13fc5e4813c80b7 0x10162b28a3882ab 0x4dc0b985651661) (w 0x1c176805b026f 0xbb409b405b839e 0x2d6209bc1cf000e 0x140e7800702f6)))) (q (q (q (w 0x63c02980fe88f3 0x177430885550d3e 0x55a07fc68b1836 0x3fc0aa81578aae) (w 0x7bc0378d730cd2 0x1c0b58a6706fa 0x19f479c861080df 0x135434f854d0d2e)) (q (w 0x5544f583a3074e 0x3ffc34f40ff800e 0x306c1218611072a 0x9ec17186010fca) (w 0x1a2c02d8479026e 0x33844df416b8642 0xb8c03780ff02d6 0x16c09b847904f6))) (q (q (w 0xbb41758325039e 0x73a037c6990642 0x17744d9416b937e 0x1bc0b5837714ce) (w 0xbac17680ff0d16 0x9ec19081cf064a 0x1be02d8479026e 0x1bc1bb807d1c01)) (q (w 0x3fe0e789bf039e 0x1744308857b0d3d 0x3fc4c585150d16 0x9ec190805b00de) (w 0x143c74d406f88f2 0x5ae49f868881ff 0x63e75789e91599 0x355c23ccdf11179))))) (q (q (w 0x5540ab81c889ab 0x7bc1218dbd043a 0x55e1ca80072052 0x1574726854905bd) (w 0xbac1ca8e3102ae 0x1bc09b81cf000e 0x1b47af41578642 0x262c2ee83ef14ce)) (w 0x1a2c4c885830d22 0x15740b58e4d01fe 0x6d800e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2698716875655476955910594617955325140001013807),(2,1425454),(5,98967590600839),(7,8781460923237484789902),(8,828762948831117480),(9,74961887318280646809296993),(11,29233222134314316329596799643072931737703702249482),(12,14362787926),(13,436939176444021644564850537494545839562766),(15,8296332496021207130562548075782162),(18,130854837141657),(19,846849518089030855946956030024),(31,869295344000442415),(32,599230989282800131851829887090),(34,9740205157030922625030),(35,15839174826),(37,62870636635062723996123271),(41,123160269013145),(43,4888595568657767060404891605606545),(45,1121528810648789143),(47,19948530528354027813576710),(49,255041945181199821217651351566),(50,3813882065300745560857892824355396323750723615),(51,164715609380843958333816125575734799646738),(53,106115153797167),(54,2776769485678042997709429011372550441854451851),(55,1121509569195303063),(63,12081004712),(64,828762948696744074),(82,932325396946477086),(90,118209245438111),(91,136903694672053),(93,599230081998040517034514833522),(94,927837191354318991),(95,963870386419859607),(96,136351724183706),(102,15237447501882203758617),(105,86448526675474818955157523),(109,8929305101700877901995),(110,103375628089503363965288518),(111,34456821063449881121734662),(120,133605830647955),(122,130305953980587),(130,113647623771502378138214455),(141,8928940288138948984946),(142,1089993717652512882),(145,67102836166825372690341910),(149,2398346971951317467174),(150,131953677688944),(152,64986515114354248252702858),(155,1121496924542984343),(159,72846562281876172924600518),(161,16376553619),(164,18777373921602618687869157904683769870),(170,75263639076759851607670918),(171,1121502422369722519),(173,1085489569879695499),(179,4206235996806088712202),(180,11409809565),(183,1080951332146298992),(186,999912927401263243),(194,36573585126071831024336951),(198,121508115734677),(199,2914918868504595914774),(201,255042247670909128711262617617),(209,1004408832058007711),(210,136355684122809),(222,14899855507),(231,1121496924542918794),(233,599217990968601104712714469402),(236,1441218405574451217),(237,9150675033386802118829),(238,91819019944070),(239,94018043199622),(240,98416089710726),(241,124804368777350),(242,206716307021912),(243,14905419600110310195234),(244,92918531571846),(245,136354341593271),(246,86447125146319662665621518),(250,123314123386407213708361757),(255,2089335797133173826439968242941962),(256,10847144907794660253702),(257,1012665177679264893948108488729),(262,1090001416918327410),(268,264948488105184321962900840462),(269,1035927981531660455),(271,71939572589096243238879400),(272,1035927981531652230),(275,8782530966338704686193726175043598),(276,5030592226601097161536542526013470),(277,16309305525),(278,106115154485423),(280,2271889873848535090615370587144226),(281,297137347494716231541116469282),(285,126455515504777),(296,2170465435547780508135207559380998),(300,95669055742090),(303,131951798304880),(304,596756922740528242234702028969),(306,3579082725447916797974),(307,1121528812863488078),(308,589387172307561375424697627036926494392345),(309,71939609662748169109381262),(315,130302598029450),(318,130845172359183),(319,16308936878),(320,11142342363015744405542),(324,7484456751704997779061102092738574),(329,9150666047630171045977),(332,34154552728566677006180377),(333,1089992070465708237),(338,16712073397),(343,960738189015586725194300145681),(345,71939277616853991556767886),(365,71939277598836844201033870),(367,9187491980684071469263),(368,1378164161628233746),(370,6789226074075668037766),(372,911196412064140109638250856502),(376,1089971177462849682),(383,1949911),(384,8855513639399537377295),(386,164715609380834053907656073093647085805590),(388,1089958530729787416),(391,134700644655253),(394,14965915678),(399,616563963369134864528970277043),(410,1099011914573717679),(415,13578388967447981326353),(420,599230082514652897601833803855),(424,792356587472548405811358867503),(427,123709958013130),(434,9187577554574280925337),(436,157239759593498),(451,30225396227354094496661532),(453,1932106369059225617),(457,767590530032437710360200798258),(463,4169401060405050687558),(464,14794739153262386675778),(470,33615875857147258226051416261281351975910085296162),(474,1089987120515678387),(475,12027736546106405347334),(476,12027736550504451858438),(489,1004408832058056877),(499,133605831205045),(514,14765670559),(521,279805884750227058823260405774),(522,549711876000568456122660438150),(529,1085498366912733360),(532,133605160050823),(535,927853687048913050),(541,7933032281490435760271),(543,8302034753247350743241),(544,936862535504150670),(545,70124486651089690659840030),(550,7600927850414807457873),(551,71939277558301698171216011),(552,133603012305074),(553,1121515067961442441),(557,329430221719009003083166117176064426237983),(561,8781686130709462900941),(562,74962293218733705880248520),(563,116562259992721),(564,1121520016837697739),(567,8892344068353730928655),(569,1085497266461343889),(571,123709286916241),(572,8855446074956477890641),(573,1121528813467713752),(576,1071984816164249742),(577,16644980856),(578,1080963428250927248),(579,1080987069898670224),(580,1008911880251728016),(582,9150593966943838666809),(583,1522279351851835410),(585,133605092925618),(587,111611974221965),(593,1121529909959033000),(598,113652751966364216383176756),(603,73148203404937372401549450),(607,4169401058206027399182),(608,34156139337732942140547119),(618,1080987069696835665),(621,1008923974476578905),(628,123314123386405015691821122),(638,123709622509772),(639,136903762043084),(640,119311441690777),(641,123709890961623),(648,123709622419609),(649,11946803372),(655,747788326878469900157426458666),(673,30226576963107594317611036),(680,16309297365),(681,15101173933),(687,16376553650),(692,569517102945257196904988704902),(695,226503757856816),(700,11745337483),(702,136902151168176),(704,16308936882),(707,136355885244595),(708,120960373612683),(709,1884387),(710,1982691),(711,15906513073),(716,8276094664651234269741028645339202),(723,133606300901530),(728,5030631862748276263157399928823974),(729,1990837),(735,9187577559522553340073),(737,4317051569788533760018),(738,9187568525932267700399),(739,13282160193960348811304),(740,73148535419309650628165746),(752,15839420571),(753,136905372664015),(754,1012721392766761445256419581966),(761,1121523315305463886),(764,1950157048700657686),(767,16174669997),(778,86744892178375571109584952),(781,9187568546825673121906),(788,9187577559523492864209),(790,526949196901974034),(797,13208395741161340067878),(799,222109201236019),(800,299616249334361647757605945369),(801,886468435529128895567408848966),(802,7600923328665922953231),(812,8781483443984602022030),(814,1675403390463148084),(816,1121529913046376658),(817,8296213653474724596234997219958801),(822,1585388571379556377),(831,616568194867789439816921628840),(833,72544072590572630381633702),(848,14351864145614343323654),(849,589328980125787104887958765739),(850,14499438098204019736582),(851,19948530528354027813552134),(852,14315123789751604543522),(853,282280554021248159845097685010),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(857,3449143),(858,4169450593402942357552),(859,3514655),(860,3547439),(861,8486326530506415587471),(862,133605831188658),(864,10552357352159087607822),(865,100949475365900790123339790),(866,34154552728568326877601817),(867,130856917516441),(868,3547409),(871,3449113),(872,3514649),(873,3547417),(874,1292595222710714416),(875,188022327369750),(876,122607627550888),(877,95669055602826),(880,9150593972441799458873),(881,3547423),(882,14499591230488700059682),(883,62871559003796005113151628),(884,14499591248083033849922),(885,132506990665904),(886,122607291908235),(887,931005871429744064899861381174),(889,1950120765420929071),(890,3350823),(891,299616552525258935523852427281),(893,3481903),(895,15973753047),(896,3186995),(897,9150269686871960772624),(898,1020135438933372122259253633049),(899,1777877),(900,170980568432728),(901,299601136580997818180438376462),(904,3547447),(905,106115154436265),(906,80273610948675),(911,4169432579004432842800),(912,3187015),(913,8191327264457543311495),(914,3219829),(915,8523395679382683197575),(916,3318087),(917,14942313105852063088706),(918,15052993570294320398402),(919,15054083459546891345990),(921,711649014735487006),(923,972895730905047175),(924,34156139261164601313984526),(926,2951834876848101343246),(927,3514703),(930,3187027),(932,968389930576674995),(933,3383639),(934,3449175),(936,3514711),(938,1585329197751664719),(939,2398346971950243594254),(943,1080969473349263407),(944,1089951383434608754),(946,1080944184179867760),(947,1585320400987488281),(948,3383655),(949,8929291606847666176205),(950,3481959),(955,9187564034978970435768),(956,1441187618644992029),(957,12618036865563303231567),(958,8191286724913870004366),(960,36574286196933771584536624),(961,4169450606599229603919),(962,1116972981198831736),(963,111532594382886693956493360),(965,80273610948714),(966,188030850195478),(969,20106601897586841678289148997976522786),(971,299616249371394748043229347865),(972,1121530463204909265),(973,453140160302919072618091061399),(977,8892402629995918885040),(978,279807093454510086037289779217),(979,3383631),(982,36724142629893431498221125380561027210),(983,1121528809910419486),(988,14899822749),(996,1089992070465740946),(997,1892559),(1010,98968060395688),(1011,8191322759208849580167),(1015,1089956331773804658),(1022,1121528812863414441),(1036,801725405866311814),(1037,783706608773414958),(1039,819735405792378934),(1041,864771402066083904),(1042,1013431976714764493),(1044,84672194363526),(1045,65289410679054060817121415),(1046,73148719819181000149966895),(1048,1008886590141939808),(1049,18777373921610477701906416211834716191),(1050,1728659),(1052,1441187618577784849),(1054,14765629643),(1056,122060556353741),(1058,123709958013133),(1062,71939646596776410226499790),(1063,2398324453952106733582),(1065,122059884830874),(1066,2066283061724846432270),(1067,1089993169977294987),(1068,133055672402090),(1069,4908912644209517406117676662538319),(1074,4464404830053416173606),(1106,515036255499018370953050669192),(1109,911198831244116011604052148272),(1110,2398324455051618361358),(1111,6567549832735775514638),(1113,73148203404937371864612891),(1125,569500176249437327708670844975),(1127,16242171982),(1135,133605160050886),(1136,8264925050529462878257),(1137,864786793550454801),(1138,122601989398551),(1139,12322934001327489499206),(1140,14832836817),(1141,8781650092016033931406),(1142,911181903773496907051444265040),(1143,11142342353119804121105),(1144,3383583),(1145,11437274089914821189654),(1146,15101190319),(1147,9150621011627119288416),(1148,74962293218733706215817416),(1149,11946811531),(1150,1116980129165262968),(1151,3547457),(1152,238048629948464),(1153,2398328957551734112270),(1154,3449209),(1155,36574175471422335386845231),(1156,1445722008624889912),(1157,11437274089914821238809),(1158,133055269994707),(1159,9150593986187708997784),(1160,1292599621294161976),(1161,2398328957002448101393),(1162,3383599),(1163,3088671),(1164,130871901818182681642713110),(1165,4464634536726975152184),(1166,3210102802481504575502),(1167,4464634536726706651192),(1168,13872496542763753201752),(1169,9150512881256066572303),(1170,34155733486838173420216342),(1171,34155733468823774910734358),(1172,3088695),(1173,15532703509397612847192),(1174,9150512907648506642489),(1175,157786428866640),(1176,36573843430029008950460454),(1177,36574286196931022469922886),(1178,1071952930192629899),(1179,8855148803293056737310),(1180,106110926061674),(1181,4464634531777360625712),(1182,3579064711049407315990),(1184,74962256325246109491986630),(1185,1094496770007425226),(1186,119311240405195),(1187,999920077112467595),(1188,289712427268365146958739079202),(1189,1949921),(1190,11142297321521979711530),(1191,828762948495417479),(1192,34156139369243293977493518),(1193,16308953258),(1194,1441214007528063023),(1195,1734183115005848895502),(1196,1585329197751664657),(1197,8191322754810400415879),(1198,1945617167941238832),(1199,133602676392070),(1200,1040450275608510671),(1201,11437526296992653131814),(1202,999917328803635350),(1203,1771099123350428139534),(1204,1288059732078305294),(1205,16375980203),(1206,121508920557632),(1207,11437814539463432650783),(1208,1771099121151404851214),(1209,1044962122311065775),(1210,136905506832562),(1211,589312355587675658065736359958),(1212,2398346971950243561486),(1213,106115288629401),(1214,8892141389879100956840),(1215,3514721),(1216,34155733486838174628380719),(1217,14094516383),(1218,3481935),(1219,24181431311148993462222862),(1220,157786428899408),(1222,13893214362),(1223,1076465869292830766),(1224,123709286916303),(1225,3383607),(1226,36574286156372784414244886),(1227,4464634531777360658488),(1228,238048629981232),(1229,11843201539279130247199),(1230,72844864978735765625471128),(1231,1544765462205054998),(1232,23878351220449002249248790),(1233,2810143),(1234,3247018808627060531226),(1235,3088727),(1236,2547999),(1237,122056462221451),(1238,1292563332980850710),(1239,2810191),(1240,5128411051113972940814),(1241,1810632),(1242,9150593984536427307062),(1243,3579064714900986707990),(1244,14315123807345938333762),(1245,1445699466153213966),(1246,136905506881720),(1247,1392779),(1248,106115221569709),(1249,1458315),(1250,8929151952371149299727),(1251,122056462221454),(1252,968390482010366106),(1253,7084265876919165763648),(1254,824241204979908742),(1255,999895335215218827),(1256,932341340804694166),(1257,14899863727),(1258,132504104665263),(1259,136905506963634),(1260,1121529911569744025),(1262,15503990991),(1263,3579064711052628934670),(1264,16241639454),(1266,15503966383),(1267,136905507012824),(1270,1085494517078286505),(1271,2941271),(1272,4827763193918320733557128191672454),(1273,3247018808625449869326),(1274,111225344855148633803726895),(1275,968389382498336903),(1276,1044962120432017583),(1277,2398328957551734079502),(1278,116560246309013),(1279,1071953480082661515),(1281,1499283),(1282,101167351931027),(1283,1085498366644265136),(1284,3481969),(1285,65288746528713412862705809),(1286,8523395675534191083655),(1287,1116994424628682904),(1290,1116998273120780461),(1291,1035929631336022183),(1292,67103316034431699526033558),(1293,118211661627592),(1294,417835),(1295,8781650092012006416455),(1296,12416622746),(1297,16040878255),(1298,2028404384168011861222355525255174),(1299,1693481561117065272),(1300,13872496542762679066649),(1301,1103514963975757970),(1302,1116998267818156087),(1303,71939277558301695017074823),(1305,4464580488031405129753),(1306,1116976274834137143),(1307,1094493471136932041),(1309,8486430102296889712670),(1310,132505379938511),(1311,13872496542762075086873),(1312,13208332681418425950255),(1313,136355684163757),(1314,11843354666614263267366),(1316,11806461178466844139537),(1317,111225640025575111036100625),(1320,1802357),(1321,7084261359569871495198),(1322,122059885199560),(1323,1117027414004408500),(1324,1445686270402904086),(1325,2398346976349900914710),(1326,14765433011),(1327,75264524673631866286899405),(1328,122060556353683),(1329,1040449725315334286),(1330,932341341543014542),(1331,100616589492363),(1332,8892330556458223648903),(1333,67707557569797681046585496),(1334,1802349),(1335,1085497268072218825),(1336,11946770591),(1337,1094475325906215047),(1338,1693488158186602552),(1339,8264825944947636494359),(1340,1013416029633888280),(1341,132506252411087),(1342,133055806881949),(1343,16040878287),(1344,1080959577744744497),(1346,1116998270905163831),(1347,932336942758183047),(1348,133605092835482),(1349,3449191),(1351,12618117929806504124441),(1353,999917328870465671),(1354,8191349782456284315798),(1355,999920077649854603),(1356,136904768684213),(1357,122059885224090),(1358,8929224048452725588102),(1359,134704738697353),(1360,100616656593031),(1362,16624574910307145563291670),(1363,136904298930380),(1364,1116998273120706712),(1365,13872496542762007986201),(1367,13577312604387119996945),(1368,9187577558973267247304),(1369,1693488158186733624),(1370,8486326530506415587462),(1371,132506252378321),(1373,133602945056918),(1374,136905573728361),(1375,136905573081145),(1376,133602945089690),(1377,31133086873890275574669337),(1378,136902151110825),(1379,106113140604944),(1380,1589814654229102662),(1381,1094496769738989718),(1382,12322780866295170981919),(1383,1094498969164882074),(1384,1585320401323089945),(1385,1999073),(1386,136905573990569),(1387,999917328870744214),(1388,2398328961401300058134),(1389,136126074233601554334350604022784301588486),(1390,6715263390866586460175),(1391,6715398548333900587023),(1392,8781618566815152193671),(1393,3247018815222519644182),(1394,130304208887976),(1396,1288077324264357913),(1397,133605831098551),(1398,1085497268072161446),(1400,999920077649854668),(1401,2066283061724846407694),(1402,1950089428668399638),(1403,1458335),(1404,34155733486843123370377286),(1405,8228117150570334437518),(1407,16443154602),(1408,3579064710499651502097),(1409,3579060201952221806617),(1410,1040449725517127830),(1411,8781650092566124912779),(1412,3579064711052628934726),(1415,73148203431963372105089228),(1416,1292563883072307222),(1417,2066283061724846440470),(1418,4464503924087350042638),(1419,13577312604388730871887),(1420,133606770385068),(1421,1085494518957400233),(1423,1035925232752582790),(1424,3579060207452397428761),(1427,235860076011608),(1428,1288077325875011598),(1429,133605831123122),(1430,68009973379528992255787142),(1431,4169401058206027432006),(1433,999917878962176135),(1434,8781650092566125297799),(1435,16712081601),(1436,1950088878576943126),(1437,130854837149869),(1438,69521425955105635693084872),(1439,1585329197751697487),(1440,2914918868503522131982),(1441,13577312604388260962352),(1442,1121520017039089872),(1443,8486331036855090659496),(1445,8966153548904489427118),(1446,1288077325875011610),(1447,1067476821644869837),(1448,16174997711),(1449,13208413754460270772294),(1450,599230082293246970658626560138),(1451,1458333),(1452,100617059254406),(1453,1085494517749383337),(1454,4503224825360030010990379807228056),(1456,134156593627341),(1458,5718927562596719779862),(1459,136905507045576),(1460,9187577558973266985127),(1462,4464634540575601393744),(1463,132504104665261),(1464,132505379938449),(1465,3579082725451138416654),(1466,3579082724901046706193),(1468,1585333595798208537),(1469,122059885199499),(1470,193528878342224),(1471,999912377108553866),(1472,11437373169657520209951),(1473,16309387477),(1474,100949475365906288218857546),(1475,8929188018558074085518),(1476,1121528814205788361),(1477,16175128798),(1478,1288072926217846801),(1480,101167352135815),(1481,1121523315976560841),(1482,15503966415),(1483,1085485721857958095),(1484,1012721393541574235948121825294),(1485,133050705985670),(1487,596759038729620380977033912376),(1488,16175055055),(1490,8523395679932774801543),(1491,16308953242),(1492,14899912858),(1493,16175038669),(1494,13577312603837364265008),(1495,71939646596776410427867342),(1496,3247018815222519644185),(1497,827011049595584393299989028878),(1498,12618009843415447429145),(1499,122608499933337),(1500,1292654047455281208),(1501,1855604000876593208),(1502,1544855626588028984),(1504,15532703509395867631641),(1505,122060556288159),(1506,869295895434592406),(1507,16376529073),(1508,136903761952921),(1509,710650429112027053534472577049),(1510,136903963279560),(1511,86446387447654465380212767),(1512,122060555247643),(1513,4169450602750334599185),(1514,75264524646610818211381424),(1516,999917328870269063),(1518,1445717609303179343),(1519,827042477460455760500823244872),(1521,111612108570795),(1522,1085494518957662409),(1523,1085498367919333552),(1524,74054676273597726984421512),(1525,175933739245624),(1526,8892402627796627103889),(1527,113263389532314),(1528,7626485626920758319577906935300162),(1529,133605831139541),(1530,133605830860978),(1532,136904768413877),(1533,297137347494716228791800496162),(1536,4169432588351825379376),(1537,100953497283066848915087374),(1538,16711909557),(1539,16376365165),(1540,1071983720075436198),(1541,4219246330294658328979492876402824),(1542,960671696029296936800586317853),(1543,133605428453530),(1544,133053122248874),(1545,238054401105946),(1546,133605629853907),(1547,69521425955105635894411464),(1548,1121523865061089449),(1550,1998941),(1551,122060556312715),(1553,1288059732078313497),(1554,130307027779789),(1555,136905506889943),(1556,8117513261617339646090),(1557,1392799),(1558,999914029798981786),(1559,1998957),(1560,16376537261),(1561,1121529914052993224),(1562,6715326495144419672203),(1563,123709958062288),(1564,1044962122311327951),(1565,116009685147786),(1567,12322785372643577421855),(1568,1022413884181561479),(1570,569517707961641409315949715604),(1571,8191322730068435910791),(1572,1117022464725639347),(1573,123616834470152191827386402),(1574,1012731670370424791560442249250),(1575,133605562597523),(1576,819750800968704143),(1577,134156727894231),(1578,1999048),(1580,121510599155912),(1581,5030639293109037827459080837816470),(1582,16308715667),(1583,1585333595798167632),(1584,1040449725315375251),(1585,9150593986187239162008),(1586,1121523315305160857),(1587,1949903),(1589,131957301805225),(1590,1117025764602445996),(1591,7711175920355039723542),(1592,1589832797848731696),(1593,4169432588351825109009),(1594,16712098012),(1595,11745312907),(1596,1116998272919207993),(1597,8855504605810728960144),(1598,71939277571812497053409422),(1599,73148535450837597335707783),(1600,8781650099163262214283),(1602,122105197422654854925770786),(1603,122059885199519),(1604,819754099772031030),(1605,1392797),(1606,68010084159090768726950032),(1607,133605831155925),(1608,8781690607368437637255),(1609,69520872399639042279432326),(1611,7637771781922016583734),(1612,8966135533403448066102),(1613,136905506963637),(1614,1392787),(1616,968391031765778567),(1617,122059885183130),(1618,1103514961828012178),(1619,8486466157489234174016),(1620,4827785482278861670450123736801302),(1622,963853891262038105),(1624,999886538719518862),(1625,968374537145409671),(1626,98416425255046),(1627,1071970524324905102),(1628,133605831139506),(1629,133605831139509),(1630,1040450275608486038),(1631,1040432681274704047),(1633,71939609680754869359984774),(1634,1040455773166624934),(1635,1040450824827379878),(1636,1697887849535651862),(1637,3579060207452397232153),(1638,1896045683048497174),(1639,8966158070098450612428),(1640,69823804979453883109982342),(1641,136355684122803),(1642,1090000864411017362),(1643,8781695141207319634086),(1644,1049460773398061206),(1645,1445686270402904102),(1646,1071983720074961031),(1647,122060556312730),(1648,131957301805227),(1649,1990869),(1650,122060556394643),(1651,13577312604388730609711),(1652,963870386017198219),(1653,13873054991866326212696),(1654,15680196381248863199246),(1655,9150269686874108518416),(1656,134156727926962),(1657,8486511180284925698087),(1658,1094496768933560474),(1659,14765629613),(1660,1049465171377447046),(1661,1035947225669755014),(1662,9187564047075276095689),(1663,100949106403997718168330257),(1664,529886094992476300647285866512),(1665,594266230811594686652995780634),(1666,927828394320977935),(1667,12322888959833724805134),(1669,4169401058206027431950),(1670,16376389805),(1671,16040878247),(1672,12617969311018801094687),(1673,3209985700644520189966),(1674,12322934001327489499150),(1675,8855364976073895190575),(1676,7600923336362504347663),(1677,1013429227600077003),(1678,8929021365024385925136),(1679,1089970077414260850),(1680,16242229350),(1682,869293696008708231),(1683,7121253958802984001682),(1684,8781460923787441963176),(1685,1076481271315136687),(1686,1071953480082866331),(1687,130853696299178),(1688,130853696299181),(1689,1035937327380496551),(1690,136355684122804),(1691,1089993169977335947),(1692,824256600088977543),(1693,7084337941660231131200),(1694,4169432579004432842769),(1695,14899822739),(1696,69823805015486530030190735),(1697,8486466149785069477952),(1699,1071983720074371111),(1701,134156459008138),(1703,136353603281051),(1704,11745468570),(1707,1080977169931051089),(1708,1099011915781652655),(1710,36574175471427282584936465),(1711,3579082724901046837265),(1712,999914579822854282),(1713,8191142586083341156487),(1714,711652309847171095),(1715,5050916748534090353766668028158106),(1716,9187577550176100221080),(1717,8929151952371149709393),(1718,16175194339),(1719,16712098028),(1720,7600878270131204579382),(1721,16376529068),(1722,9150454355355390812312),(1724,549710667370013839713662861458),(1725,828762948495392906),(1726,8781442908838773792903),(1727,6494042137350181625991),(1728,788223404620783751),(1729,1071953480082710663),(1730,1004399485672153223),(1731,8228076619823022727334),(1732,1933512),(1733,9003011025299131957398),(1734,963870386419859479),(1735,13577348635934797389872),(1736,111225640025577860217970735),(1737,133605763981519),(1738,1657386791521091632),(1739,134702188167317),(1740,1121528814205984944),(1741,1013430876531966156),(1742,16712040629),(1743,101716973699244),(1746,7464540800160039567491540285898769),(1747,8892344075504718643412),(1748,16242098262),(1749,238056146214968),(1750,122060556353693),(1751,1121523315976298665),(1752,26296534905579585715617823),(1753,1117024664621260968),(1754,1085495067505451184),(1755,497712046973484638866670493838),(1756,9150404799260976144438),(1757,1117024664621293736),(1759,1117015863091470423),(1760,1117015867252736089),(1761,5829855740962542395422),(1762,7896134288640320413774),(1763,1085473625149415595),(1764,616567892525618061064776859854),(1766,8929233021562488823895),(1767,106115221545133),(1769,12282405038),(1770,238046347968526),(1771,1094496770007408846),(1772,96217603432582),(1773,8855364996965891448886),(1775,7600878300365559554063),(1777,108202698242195238399959087),(1778,1071953480082636839),(1779,101167351849095),(1780,1085494517279621265),(1781,136905507078316),(1782,1080990369305968814),(1783,1949855),(1784,8265069165717538734161),(1785,8191291231260732743815),(1786,9150675058121249792105),(1787,133053323591850),(1788,8781519472781755277454),(1789,1116991675178483832),(1790,16241590296),(1791,74962440810696296556298390),(1792,123709823729818),(1793,614090803816416128954730102918),(1794,1080995317645164591),(1795,1933537),(1796,8302034751047991951563),(1798,16175038637),(1799,8191327264458147504329),(1801,584369360253532965990552436874),(1802,124806650757288),(1803,100617327837352),(1804,98967590600871),(1805,810742502202335366),(1807,869295345544585383),(1808,136902151102633),(1809,9150548930945954291766),(1810,13872496542763753201720),(1811,73148314121435013617139916),(1813,123615100178952994481725446),(1815,1085463728873414798),(1816,869295345410384017),(1818,133603012305031),(1819,14161232019),(1820,1094498966681591986),(1821,8818584120807644610764),(1822,8560311685525890449543),(1824,9150688575525657977004),(1825,1080994217596698796),(1826,65288783485251954930753671),(1827,12618036865013211848726),(1828,136903225057464),(1832,1117025764602446001),(1833,8855148803289835233310),(1834,1040432681274671254),(1835,1860035030454681622),(1836,133057081778349),(1837,95669055742099),(1838,100617327558790),(1839,1076490618572988554),(1840,122608969900166),(1841,133605092581515),(1842,1237139),(1843,98967590600810),(1844,824254950418882710),(1846,98967590625448),(1847,927840490828922958),(1848,8486430115490425069607),(1849,8523373161384681005198),(1850,136905507012792),(1851,12987597822153831710808),(1854,86744597003439445391958033),(1855,14832722090),(1856,8191282208666905895050),(1857,963870386016215063),(1858,1008927823170306192),(1859,12322861933837510909966),(1861,9150620988537844391975),(1862,1085495067438227601),(1863,133605092442262),(1864,133606300901577),(1865,133605092892873),(1866,16242311280),(1867,11437373169657520111647),(1868,10588822941716789379103),(1870,16242180192),(1871,36574175471422335386771481),(1873,1441214007528095791),(1874,2398346975798534291481),(1875,828762948294066311),(1876,1121502422369714342),(1877,968367938397724810),(1878,2914801762269296582678),(1879,1288072927291629590),(1880,2398328957001978265617),(1881,100949106403997718168084494),(1882,824252750724522122),(1884,5030624433294504206967720870740120),(1885,34154552728568326877552662),(1886,549710667370013839715072196760),(1887,1076485117055426698),(1888,8781442908838773768327),(1889,614085967522769794793001386134),(1890,7895918111459421577231),(1891,1121528812057993369),(1895,4665464298171224442130085615886358),(1897,828762947891437703),(1898,8929224051753341321373),(1899,10847144907794660253719),(1900,999917878961627271),(1901,614090803816416128956676489358),(1902,8855473044873370263623),(1904,3579082724898160984081),(1905,133605562744979),(1906,8523395675534191108231),(1907,1121496924475957398),(1910,72846562281876172924600455),(1918,1071953480082833423),(1921,4169401053807041249328),(1923,355821206282387470),(1924,8302034753247350784207),(1925,75264524646613017503105200),(1926,10884029392041627942946),(1927,101167352135826),(1928,34456821103982277768069126),(1929,123709823795354),(1930,9150404794861318774800),(1931,16175055023),(1933,549711876111320920978712944654),(1934,14765465781),(1935,36574175471427284128694297),(1940,1950102071441309713),(1944,87421510402190),(1945,1801504180029521972),(1946,122406174417886809864421391),(1947,1044962122311188526),(1949,1771099123350428106766),(1951,8191322754810601742471),(1952,12322906970383876186126),(1953,7969822186296535220247),(1954,8486466127797655748697),(1957,1121523314298642585),(1958,8302034753246813847705),(1959,8929287102148124500114),(1960,11142189240628413808657),(1961,9150404801458388541468),(1962,8154397743114857177230),(1963,12987588750082719842383),(1964,97318457401482),(1965,1071984270166507591),(1966,10588822942266880737311),(1967,8302030242499689406606),(1968,55012581810496695578968118),(1969,8523220015904585826442),(1970,6308998163283954548750),(1971,9039904516195531473100),(1972,1022417731935420554),(1973,8781582520977380917383),(1974,1771099121151404851217),(1975,3209985700644520189978),(1976,10589421956753596620825),(1977,108202661326189092844003375),(1978,8892402596457726746766),(1979,960671696029278924051612762146),(1980,195614474737631948811117150223),(1981,13023946287331674546193),(1982,122607760752670),(1983,8191349782455881261206),(1984,977398780709625999),(1985,9150233632238566301712),(1986,106115221528730),(1987,106394622792065170369339409),(1988,16644423837),(1989,1121523314097250473),(1990,2066283055127776673814),(1991,3210026235790281293849),(1992,75264635291046463315312792),(1993,1071952930192629902),(1994,9150512902143969075257),(1995,450657932477955240280648253454),(1996,8855473062466562695215),(1997,10551929466763308425241),(1998,8781474434036165386382),(1999,8929233037505407426647),(2000,1933469),(2001,1080962878159519856),(2003,75263602025642968384438417),(2004,1000285777286429105597358293021),(2005,8194885798074592952549515871928349),(2006,1085466478256726161),(2007,8486430081957669707854),(2008,35365286378642323902906374),(2009,15839191221),(2010,115459056443467),(2011,1085494517279613073),(2012,1396209346664513558),(2013,98967926169768),(2014,134156325216429),(2015,1544782504635129870),(2016,3247018815224130297870),(2017,123709823729691),(2018,990902980709662867),(2019,14967087282),(2020,16242032718),(2021,15839518898),(2022,8855364983771751915550),(2024,16241918016),(2025,16376529077),(2026,1085495067505336493),(2027,98967724851368),(2028,11807033199947460124720),(2029,673463562138358127848027463694),(2030,106691651544554202632413198),(2031,31132238202052500923998222),(2032,8486322008206566809616),(2033,133602408202394),(2034,133600998670470),(2035,1040455773166362759),(2036,10551893424772149927961),(2037,708174244735740890134583304239),(2038,96218744242310),(2040,91281500151110780208930858),(2041,8855473083357954695207),(2042,2398324453952576544793),(2043,34155069282441684479819793),(2045,594269252609454745176567570470),(2046,31132754692872166214721561),(2048,9150684070823364837528),(2049,1085498365033439385),(2050,16308953227),(2051,8929057396574412693618),(2052,1121528814273003720),(2054,1932092624492609558),(2055,26599578120813523929128985),(2056,1292580927314640918),(2057,529900603209179365515435851790),(2058,569517102317950776764696772622),(2059,4178567610929197779327296697917471),(2060,1914073827399778318),(2061,12323069112615382417487),(2062,75264413790486196592697516),(2063,1288072926217814033),(2064,500915584819723041118006952914951292125218),(2065,6161428719241707831310),(2066,616567892931446430686386995406),(2067,34155069282443883503075345),(2068,12282298507),(2069,1771099123350428106769),(2070,4908895300049325154301762154479638),(2071,100616858058920),(2072,8539466439748039542110470267093014),(2073,5050916749743089991883889011466409),(2074,1085462078800461854),(2075,616559731316969845451484725416),(2076,86446092128651537480409114),(2077,8929224048452121755819),(2078,7084369463005371957271),(2080,586850682121749540961545084950),(2081,616568194240501072015941640328),(2082,8892398118700247040206),(2083,122059885232287),(2085,549711876111320921529072738318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568373 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17741f78f5514cd 0x3fe34589b31c92 0x1bb402985670279 0x5ec20a413d800e) (w 0x1b409e80ff000e 0xb8c190805b02ae 0xc940e7813700de 0x135c1ea40ff85d6)) (q (w 0x11042128d8882d7 0x5541d1840902d6 0xc9409e8b9501fe 0x1bc0ab806d000e) (w 0xc840e7805b026e 0x2782036c2eb05c6 0x2b4002875f1362 0xbb40368085013a))) (q (q (w 0x1bc02d81cf0206 0x3e1202dc13702ae 0x3a72036c359033e 0xbb41e98005007e) (w 0x1b40cf80c0807f 0x3e240e4403f807e 0x2f14718815700db 0x68c1aa8053072a)) (q (w 0xfc17187e50e26 0x8b41028010807f 0x20c4035881a8183 0xcac4e18e6501ff) (w 0x2704060803f1722 0x1b62060c03f0652 0x30401f8355069e 0x306292864e807f)))) (q (q (q (w 0x204a09bcd0512e1 0x23fc3718955032a 0x55622c8434827b 0x6520abc3e10465) (w 0x2884736416b821e 0x42c267419f8472 0x1a7a0e7c4f10347 0xfc34f421d8ad6)) (q (w 0x163c6c4422d91ea 0x3382119c8eb088a 0x8cc2968699083e 0xa746fc830b06f6) (w 0xc863078b3b1ae6 0x385a116c60f0459 0xcb41958dcf040a 0x1a646f38f5e864b))) (q (q (w 0x2e541be8b1f1a66 0xd3e1ac839503de 0xd56224841b088d 0x22f447089711015) (w 0x6cc09b880687a7 0x39ba09bc89b1a2e 0xf561ac8dcf054a 0x10260438cef1d89)) (q (w 0xfa053c0a7088d 0x38841ea44158ab2 0x8b601f822d03d6 0x226c5ca8b4b1d39) (w 0x7ac03583590afa 0x8b61168005007e 0x8141088e1f1c35 0x373c192805b0652))))) (q (q (q (q (w 0x8b42ac81eb06b2 0x8b42ac81ea864b 0x111602d832c87ab 0x2262224c3591d52) (w 0x1f4c084852b152a 0x1a641a78137100e 0x154c13a826d1f0a 0x15b402d8bc5072a)) (q (w 0xd6419280050ab2 0x8b40d981c50386 0x4de1ea844903ee 0xc9409b89c10a25) (w 0x2cdc09bc3d506b2 0x2aea116c41503d6 0x29ca192c03b0072 0x39940ef434f8066))) (q (q (w 0x343c34f43d592a6 0x2baa28ac2ed065e 0x2e9c4a98ae50bc2 0x1944186832f0472) (w 0xcae28a82ed0656 0x200c3e78bb110f1 0xd747b888a68a2b 0x1af41868e6d15d2)) (q (w 0x263c40387d31132 0x94c3078a231ab2 0x1a7c176822d04f6 0x38d45d3816112a6) (w 0xf540998139024e 0x144a2aac32b200a 0x38e22abc2ed03de 0xdd655483751d7e)))) (q (q (q (w 0xdd428982711add 0x38d409385550aae 0xcac802895307aa 0xcae11682ed0d3e) (w 0xdd655a80e91735 0x1b8c09e81951005 0x2b4423687ba827b 0x14f44d98f550a92)) (q (w 0x36a475885558d32 0x1d8c4f08dfd1fa2 0xe40998031027a 0x155e30381610206) (w 0x37f46d489130aa9 0x22c22aac76313c2 0x255440987dd15d2 0x5842aa88ff0dc6))) (q (q (w 0xec0bb8fd10c0e 0x155c19786bb03ee 0x2d1c198835f06ea 0x1e41388fc90c16) (w 0xcac116837b06f2 0x271a1bac1ef000a 0x255474a45558162 0x36a457488f10e2e)) (q (w 0x155e0b089e11bfa 0x3e8434c85490395 0x181c2ab837d04e2 0xcc41af85551fa2) (w 0x1556195805b045a 0xe0c3df80870291 0x2a1c09580cf13c2 0xcb46f381f7005a)))))) (q (q (q (q (q (w 0x3d642aa826f1c92 0x230c69b8a9d2076 0xea41268891106e 0x1446982ab1752) (w 0xb8c69a805b0c1e 0x1fcc34c85491176 0xdf44c68ce11f42 0x1a7417688a10c0e)) (q (w 0x272427f84e28257 0x338469a805b0256 0xb8c4508607131a 0xbb434e8ba906fa) (w 0x306453389cc8257 0xea427f8cd90e46 0x153466f45e18d3a 0x16c2f046bb8d3a))) (q (q (w 0x4c74e45e185d6 0x338400386050906 0x19bc69a8d4b15a6 0x2ea41bd82e306fa) (w 0x1bb65d386bb0d3a 0x33c37e838b0f85 0xb446c88bf0502 0x4ac196868f03ee)) (q (w 0x3d647e8855504de 0x183c11680052076 0x152429e842b0c0e 0x14d45aa843d0872) (w 0x2a7425080070a76 0x1aec376805b0bc2 0xdec12682eb1752 0x4ae34e837d174e)))) (q (q (q (w 0xefc7248de71ea9 0xcc41af85568717 0x3f2430780050716 0x5ec0bc81e102ee) (w 0x35ec1af87de8717 0x10ac1d886111606 0x1f0c02680ce8aab 0x9dc30187a504ea)) (q (w 0x1a6421e84390bea 0x141c582ab0a66 0x3f24116860f1fa2 0x27840b681610aaa) (w 0xea42508da902ee 0x5ec0bc81e100b6 0x348446c869d0256 0x2a9c16f8e268717))) (q (q (w 0x3f4216fc69d0a92 0x182c7a580050002 0xe2c2cb860d0c36 0x19c409581770626) (w 0xb7c45f869d0752 0xd7c5e4882a85bf 0x1a7c30382de8717 0x155642d8fc9119e)) (q (w 0x1524553843f1c4d 0x57a21fc3a90ab2 0x29f419689fd0476 0x16c029835f1792) (w 0x103c21e81a68477 0x321c0bb89ab0d3e 0x10fc11d85550aca 0x155617584a100b6))))) (q (q (q (q (w 0x47478b82df0d3d 0x1a7c5c582de8aaf 0xc7a16fc5570aaa 0x174416f869d175e) (w 0x16342ab85550f96 0x33f400042df8752 0x1a741068565109a 0x3d2c2cb83130ce2)) (q (w 0x62e88973000a 0x13043b185e904d1 0x236429e82ab167e 0x3f440008b8b161e) (w 0x3f246fe800500d6 0x1f2c2e88f4b12e6 0x231c41f858d0b2e 0x10fc45f83a911aa))) (q (q (w 0x94c00540018626 0xa5c1ae8b7f03be 0xa840fb8329065e 0x17b442b861d0b46) (w 0x2e1404283ff0bce 0x1e9c3b48a091a0e 0x115459f87590eba 0x1a7c46a88d90c22)) (q (w 0x36a46908fc90762 0x5845818dfc84d3 0x2d1c09589e106be 0x243428981ef208e) (w 0x1a7c5fc82690c12 0x36a46908fc90762 0x2dc134431f8a7a 0x14f418f85d707ee)))) (q (q (q (w 0x10fc45f83a9161e 0x19fa05bc00105be 0x2f240e542698bba 0x3d5434b826907fa) (w 0x2143e18467009a 0x27841df88af010e 0x3f440bc81770ec2 0x8b4002837b11b2)) (q (w 0x10ac3078d370c0e 0xea434f8a7d016e 0x2de00082df087e 0x9a66fe8dcd201d) (w 0x14c1d889e1000a 0x2dc4678565023a 0x10fc6d480011a42 0xec413489e08003))) (q (q (w 0x14467856500a6 0xcc41ca8884816f 0x1b74359831b1216 0x9a64b881990542) (w 0x3d641688aff1fad 0xb7e16b8bc70596 0x9c44bf866d0d31 0xc6c81d88bf0e1e)) (q (w 0xe541988df7038a 0xc7e43884c705be 0x373427a847b0905 0x1adc38b801709ce) (w 0x1c3c4c988d90da2 0x3f4419d890b0532 0x20fc43881fd063e 0x1f0c04688c7112a))))))) (q (q (q (q (q (q (w 0x34dc6fe8109010e 0x278404b8fc9098e 0x153414d4483800a 0xe942a58bcc8aab) (w 0x39122abc5550002 0x241c3ef87c30662 0x22fc2778e9f0dee 0x183c21c80050b06)) (q (w 0x178648489548bbb 0x29843b085dd0d3d 0x131425c84bd14aa 0x34dc46c86970cae) (w 0x2374215822d1fa2 0x34841d284c70aae 0x2c3a25ec563172a 0x13165d58af10972))) (q (q (w 0x347a2abcbb91845 0x17fc5f385dd8586 0x17fe30489b30d22 0x33f431a85fd0bb9) (w 0x175c3cc85d70c12 0x2c846fe45dd9366 0x367433586288cdb 0x26cc2eb8a988c53)) (q (w 0x1d8c19d89008cff 0x139c5e48e771bfa 0x18a431a82a10cfe 0x182446a8bf910e2) (w 0x26cc2eb854d0a7a 0x18a659b8fd10a92 0x177631485ff0bb9 0x10941d88ec70cd9)))) (q (q (q (w 0x18d43188d210896 0x347c1618daf0bb2 0x38346d488bf10e2 0x233c2b08559023a) (w 0x16342ee8c051e2e 0x31dc61445dd8c12 0x34841d881d302c2 0x347c27782c304c2)) (q (w 0x383425c8da9117e 0x158c2b28559023a 0x3c5c33788cf0ac2 0x17745d588dd0b1a) (w 0x2ee45a641d38d2e 0x3f44130c4ef067a 0x27546d488bf10e2 0x27842b08559023a))) (q (q (w 0x5840bb8f17061a 0x74c52e837b0d2e 0x34820e9c5dd11ba 0x133c3e183b11f6e) (w 0x1d64371874b203e 0x13bc08b85730ec6 0x4746d489e110e2 0x237446785610aca)) (q (w 0x22fc4d9853d0bba 0x74e78b81d30a92 0x19c41068fb31a69 0x2dc69044b98d3e) (w 0x15641068da91b32 0x8360e9869f0ac2 0x83610684b911b9 0x20d41bd8a5d05e1))))) (q (q (q (q (w 0x177620281770973 0x96225cc4b90a69 0x17fe25c817b1486 0x3042314c1f31821) (w 0x18a434b85130616 0xee22ffc5ff0cdb 0xa1c089873503fa 0x3abc0f685e5086a)) (q (w 0x1ae437187a70be2 0x1f0c3b187591abe 0x20fc2258b710aea 0x25c0c88871112a) (w 0x34846a389f28773 0x363405b809704d2 0x36a44f08dcd1bfa 0x15842b2855900a6))) (q (q (w 0x834438869f119e 0x8360e980050b1a 0x34844f98d471d59 0x37f405b80970212) (w 0x14c6d489e11b9a 0x233c2b085650ab2 0x1a7c05bc0050b1a 0x8360e9820d0542)) (q (w 0x99c5e4850d0aa9 0x39da133cb371f92 0x7b427788f10eb2 0x13bc45f41ed917e) (w 0x10d629e85491cee 0x1a742eb84ff1acd 0x13ec1848d6a8aab 0xc2645f8e770aea)))) (q (q (q (w 0x6bc0818a850635 0x2144e281a70352 0x1d8c35c8711050e 0x24342aa88dd0612) (w 0x15241268bef190e 0x14f42a689b30a96 0x21c42ee837d03fa 0x1814690800511aa)) (q (w 0x83434e81d30c0e 0x13f46d3430982ee 0x5dc09583088aab 0x4ac1064309841a) (w 0x1776106869d0972 0x1f0c3148fa71a3d 0xaa4126850d0252 0x242c14282870fbe))) (q (q (w 0x1a62286c87103fa 0x13fa2f2c7232012 0x1bec28685e51756 0x1d8436e86df0d66) (w 0x5b40bd81970202 0x348460285dd02c2 0x25c34e81bd0c0a 0x181c7e4830913c2)) (q (w 0x3f440e98005041a 0x1c8c3f7450d966e 0x1a7430381bd0256 0x401c31b45dd841a) (w 0x1a442ee83b91822 0x1fdc342868b0cd6 0x13fc1ec85d7117e 0x15344d985490a9e)))))) (q (q (q (q (q (w 0x1446a850d0a7a 0x8343038fc903a6 0x305a1dcc30913c2 0x1a741dc83a50e0e) (w 0xee610686070c0a 0x26cc8048f4f1e35 0x7f408b89a08a1b 0x434588710662)) (q (w 0x14341d183a50bae 0x278404b869d037a 0xec40e980050612 0x181c7e483b91b52) (w 0x143610686051a42 0x2f2428d854d1e35 0x1c1c561890d0fbe 0x36a41d8850d09ce))) (q (q (w 0x1814690869d0772 0x3f2418489e1012e 0x74c002820d0c0e 0x1c45981968773) (w 0x7b43b180130dc6 0x2c3c45f853d086a 0x23541d183a51c4e 0x25c34e81bd0c0a)) (q (w 0x181c7e4830913c2 0x23740e98005041a 0x1a5a0f6cda90772 0x1a740f689b3098a) (w 0x2bc20f6c20d0c0e 0x14364d98bab1436 0x2a8412c8c8b0395 0x40ba2eec00703de)))) (q (q (q (w 0x177431b85fd04b2 0x139c73b45dd800e 0x89c34c87630a7a 0xfdc2ee82a10c4a) (w 0x4e4391896509fa 0x23544638895107e 0x3f2418489e1012e 0x14341d181d3000a)) (q (w 0x7ac7e8860703da 0x1776106869d0772 0x4a2aac5490aa9 0x22fc46e86050bba) (w 0x14341d183a50aaa 0x1a740f686070772 0x74c2ff4013841a 0x4c106869d0772))) (q (q (w 0x25fc35785988bbb 0x255c37e8113021a 0x5ec1be824d050e 0x231c44a883f00ba) (w 0x9a2089c871012e 0xf0c4ad8dfd020e 0x177429e81130ec2 0x22fc009887103fa)) (q (w 0xe8c1d283d90aaa 0xee446e81ed0a1a 0x6f418489e1012e 0x18143038d211f92) (w 0x74c002820d0d3a 0x22140df87c28027 0x9a415582ad0fbe 0x3cfc00c411392e2))))) (q (q (q (q (w 0x41c08b87df03a7 0x19b20f6c3130746 0x8361d1869919c2 0x17ca0e9c3a303a5) (w 0x237427389251726 0x152421a8e77117e 0x236446a858d0a7a 0x9ec009820d0026)) (q (w 0xd0c5599000841b 0x16ec2e888dd06a2 0x16340e985b51bfa 0xf14189801311b2) (w 0x1d64690820d1a42 0x7dc0fe89050e2e 0x66408986dd11e2 0x4c0f6831311b2))) (q (q (w 0x74e27789208227 0x167c7e885ef0501 0x146c34585bb037e 0x195c37d81d311ba) (w 0x14b45a686970dbe 0xb7417a837b01be 0x2a2c18d831d0662 0x236446a88950d66)) (q (w 0x8360fe80150026 0x33841788d9d11b9 0x14d41be837b086a 0x9a6004801311aa) (w 0x9a2106c9050419 0x1b743ad8b4d02c2 0x24340e088bf041a 0x6441d184c70906)))) (q (q (q (w 0x23413d81ed0626 0x242e48d210882 0xe9404387c308ce 0x21404b8fc9077e) (w 0x9bc04141ed8226 0xe540678df70376 0x37f414c888505be 0x7f40f680191e7e)) (q (w 0x119c02685c91a42 0x25c0438fc90f86 0x236413d8113010a 0xe8c00480070026) (w 0x302a089c313074a 0x11a0f6c253051a 0x36043148d1f0c06 0x17140d28394841b))) (q (q (w 0x7b423e81ca84d3 0x9a43dc81ed8746 0x134106828d19c2 0x3f2420780890f86) (w 0x1c009869f0c1e 0x1418981910746 0x7b2106c0850226 0xde4050804d02da)) (q (w 0x3fdc16e87c306f6 0x23647e888ad0676 0x41c0c880070026 0x7b63078fc91bfa) (w 0x185c15085c51be9 0x345422a85e70c3a 0x3f240f68041117e 0x28244c2869f0c1e)))))))) (q (q (q (q (q (q (q (w 0x41c10681990dbe 0x236446a8f3f1bfa 0xc4c0c883a30026 0x7b62cb8113000a) (w 0x83667086290c05 0x69469a8be90d29 0xc4c0f6801884df 0x7b47f38d2083db)) (q (w 0x14189858d0032 0x115413241ed8226 0x389c29e8161117e 0x183c6958fc9096e) (w 0xe8c003801311b2 0x128408b8113000a 0xe9400481ed098e 0x2d9425b41138d3e))) (q (q (w 0x24003842b08aa 0x34842f68b5283db 0xf41d583c51612 0x1f7c108808500a2) (w 0x40c0848005032e 0x11540f6883302c2 0x225441f8fc9096e 0x1c00988d9118e)) (q (w 0x14f40f58fd10012 0x1b8c2a488bf09de 0x10d43ac87690ec6 0xe8c00088dd1b52) (w 0x23540898871074a 0xa8422588aa83db 0x183c14e84470b72 0x5aa16fc2110166)))) (q (q (q (w 0x3eac1138f3502c6 0xefc16f80050556 0x23fc3718a0903da 0x10d43fb87630eba) (w 0x225441f858d0a9e 0x4c46c88d5118e 0x7ac7e888dd1b52 0x21c41d283a30002)) (q (w 0x17a46c8416b8226 0x7dc10b82811a42 0x282400988d911aa 0x3b4c3ef41ed8df6) (w 0xc2646e8331069a 0x40c04280510079 0x2ba40ca81970fbe 0xc244aa871711e2))) (q (q (w 0x3cd21dcc01311b2 0x3eac0ca8197021e 0xee40f6871b0dbe 0x23644638895107e) (w 0x1e220f6c8dd0026 0xb7c184829d1b56 0x1410880b30c1e 0xefc3fb816103da)) (q (w 0x5ac5878ed50a6a 0x128400081eb1fa2 0x4c46c858d1b52 0x21c41d283a30012) (w 0x35743e140018226 0x3f9c01e8d210142 0x4c46c858d0422 0x85c2da416b8272))))) (q (q (q (q (w 0x5ac0028e9f1a42 0x7ac45f8fd1069a 0x13fc27e83f911ba 0x1c8c66c8dfd09ce) (w 0x41e181391e7e 0x23642c6811310e2 0x37b2000c3a30026 0x2c405784b718fe)) (q (w 0x240038133034e 0x7cc178411382ee 0x24003837b04b2 0xc844c88a6a82d7) (w 0x46c6f9803710a6 0x2d40d38b87096e 0x44c1be816b015e 0xe94000881502ee))) (q (q (w 0x600480070026 0x26cc009820d0d31 0x46c441138002 0x44d981130ed6) (w 0x7b63b586988237 0x5ae0bb816b06f9 0x119c1e484070881 0x25c0438fc90f86)) (q (w 0x19b216fc3a7010a 0x44c34c860104b2 0x44e00089b3000e 0x1f0a184c83d0751) (w 0x32941bd404b8096 0x14dc20f86930012 0x2b6a190c0011366 0x65c15a82b1021a)))) (q (q (q (w 0x23fc3718391032a 0x37d432b86770f3e 0x237419e89e50d2e 0x225441f82f3180a) (w 0x5400988d9118e 0x44c43880011366 0x3f440bb89e102c2 0x19bc34b410d9f92)) (q (w 0xe9c00082f39366 0x1f0a1dcc321021a 0x185c06787891e52 0x1a642fa8277084a) (w 0x19f41248ed90692 0x23642dd85df0486 0x9264f28161000e 0x12a1a4c7870c39))) (q (q (w 0x22fc22a8349056e 0x9dc2128ae5168a 0x1a6414a828d0bea 0x1a7c12480071822) (w 0x3f2408683b90d2e 0x44d9801311b2 0x27840b681130236 0x12e7e8832102ee)) (q (w 0x2cc1e484070ef9 0x1a7c14685c4821b 0x347437186628493 0x13dc1ca87890e5a) (w 0x2db41868b1709f2 0x92446e866f1bea 0x329445f837908aa 0x1a5c02085f50cae)))))) (q (q (q (q (q (w 0x12c1c489e50d32 0x27843fb810d1f92 0x1044190817702da 0x231c44a883f074e) (w 0x26cc004801311b2 0x44c08d88710002 0x12c1068d888097 0x3282025c0010026)) (q (w 0x12f46d441138272 0x4c1d481138226 0x43414d411b9366 0x12c00089b30236) (w 0xb8c1d382f28237 0x33dc68f42499966 0x35ec171824906ba 0x26cc00381391966))) (q (q (w 0x26cc0f6804b0002 0x12443e442498002 0x26cc00483a915e2 0x46e124811b0002) (w 0x22fc05d80410ed5 0x374c03586990856 0x44d98013026e 0x10608d80050096)) (q (w 0x85c1e686830659 0x4e434f8611174a 0x4de04b88ae8177 0x4c2c680bb03d9) (w 0x46c02580011366 0x1a043008ea68177 0x22bc34b86991a9e 0x295439b89e105be)))) (q (q (q (w 0x2634203813902ee 0x4c46c80bb0536 0x1402580011366 0x1060208fd10236) (w 0x2bc45e1845b13c1 0x1c46c8fc9081e 0x3f441d4811b000a 0x26cc0208bcd03d6)) (q (w 0x44c02580130002 0x26cc02580410752 0x1d82000c0130002 0x4ac34f40419406) (w 0x10405dc17b0097 0xbc428941138002 0x12e42a6820d1b3a 0x46e006837d04aa))) (q (q (w 0xcc428d845302bd 0x27843628db10fbe 0x10f40fe8da9034e 0x328c29d8d21152a) (w 0xb744c6860b14c2 0x6f407380eb106a 0x408d876106f6 0x4c46c82ab04f6)) (q (w 0x1fba073c11310e2 0x336c4aa411b82f2 0x46c073869e83db 0x3f4c17840e78002) (w 0x17a44a64249994a 0xdea14dc2ab1b22 0x3412480010236 0x6f2124c0130226))))) (q (q (q (q (w 0xef465142df8c16 0xb7c66181bd106a 0xa6c69082490ec2 0x1c5c38d89151412) (w 0x21c407388dd06a2 0x23542c683890226 0x408d801311b2 0x69c0e440e784f6)) (q (w 0x10f40fe810b063e 0x1a7c6908dfd1b52 0x1a0430d836b09c2 0x25ac429854903b6) (w 0xb9c43884b9072a 0x32d469f81bd106a 0x1d8402082591eb2 0x22141bd837d04f6))) (q (q (w 0x106000811b01ce 0x1524348882d117d 0x1f412a85371ae6 0xdf41bd8041001a) (w 0x46c00980e7110a 0x161c34b40418002 0x1d8471b853481cf 0x44e000811b0492)) (q (w 0x1344200801f09d1 0x1e9c3a584310996 0x115459f848b0eb2 0x34847e48d610762) (w 0x225441f860d0c1e 0x4c46c88d5118e 0x34402080050236 0x14f400082490ec2)))) (q (q (q (w 0x36a434f8549117e 0x274c6b0401f8226 0x1408d801f0936 0x412487610082) (w 0xdf406d837a8003 0x1b647108c6c803f 0x5840bc902d194a 0x1a7459d8d73003e)) (q (w 0x236446788bf08aa 0xfc43881170026 0x36a42b289e10ab2 0x249a020c0010ac2) (w 0x10400280531b9a 0x236401f8871022e 0x15846d488cf0026 0x156445f856513c2))) (q (q (w 0xaac05b40418002 0x1a7400988d9000a 0x2de0208fd10002 0x3843508f771d2d) (w 0x2ca4688808f04fa 0xecc37187110e96 0x26dc49e87630eb2 0x231c44a883f0aee)) (q (w 0xccc06f40db822e 0x25413e8e97063a 0x1b8c3888b29011e 0x106430b40e1822e) (w 0x1a2c62585bb09d2 0x44e27383310666 0x1a2c690901b0901 0x25dc68f836d1b5e))))))) (q (q (q (q (q (q (w 0x1d8c3c485750226 0x225441f858d0e82 0xadc3e18117118e 0x23746e68f9f09ce) (w 0xad415880db09de 0x3f4405b811d10e2 0x4c46c84550082 0x1a74467856513c2)) (q (w 0x156445f85611b52 0x3845a640db8002 0x1a7444a80db0dc6 0x3f442b08da9119e) (w 0x21c42b289e10082 0x36e00080b7023a 0x347c18e82c11bc9 0x23746a880df054a))) (q (q (w 0x23c04a81610f86 0x407c19e8333010a 0x1c441c88b29169a 0x4c44a88ff0dc6) (w 0x1047e888cf0d3a 0x2dc08e8871022e 0x15846d4856513c2 0x36c4ae80db0002)) (q (w 0x233c2ac88bf08aa 0x600988d90002 0x152434c876b087d 0x365459f40138ab2) (w 0x19a400988bb08aa 0x434788d31ae6 0x1063c48763098e 0xeac1d885af1a41)))) (q (q (q (w 0x37f426d8109099e 0x19a4587869d1d8e 0x163434c86970bf6 0x10ac26380010d1e) (w 0xb545ea40b78bb2 0x112c22b84e70f7e 0x176429e85750ae6 0x4347856d016e)) (q (w 0x3c2a06dc7630ea6 0x160c2878519133a 0x2a9c23d40e18bb2 0x1aea089c55908ea) (w 0x3845538a5f02da 0x15642a481130b06 0x399c02080db1176 0x6441c480010d1e))) (q (q (w 0x2b4c33480128083 0xe943348c548027 0x30c429e8f5681b7 0xb3c3df40e18d2e) (w 0x112c22b85d70c6e 0x1a4459f857511a6 0x234a089c53d1366 0x1a642fa85fd1686)) (q (w 0x4c45d80e10226 0x1d8c26380010d1e 0x139c1b240e18f12 0x22ec56885730fb6) (w 0x4c29e89b30bae 0x104602866b054a 0x131c000868f01c2 0x13bc2b940418ec6))))) (q (q (q (q (w 0x22ec08ec53d0237 0x43478ad30d2e 0x926164863483b7 0x1f6c262869d00a6) (w 0xd342dd88d30f7e 0x112c22a84570a7a 0x15dc2b986790cea 0x10ac263856d09de)) (q (w 0x1a3c46b879f0ec6 0x180a13ec6570002 0x152434c84c50ed6 0x76c13e88bb0ab2) (w 0x235c3b1842b098e 0x3d9a14dc0010d1e 0x19bc2ac85490aa6 0xa6c13e81f31176))) (q (q (w 0x1a3c02088d703b6 0x1063b1842b0002 0x14f416ac8330009 0x17d4690869912e6) (w 0x187c30e85bb0b7a 0x224441b88c30b1a 0x89a179c0010d1e 0x3954690431f812e)) (q (w 0xc860cc8d070206 0x3e7412b8e170101 0x21404487bf1c5e 0x234c52186090642) (w 0x1419886e305e6 0x230c41b8891063e 0xcf4436834d0fb6 0xe44000868f11ae)))) (q (q (q (w 0x1d643d3804111fe 0x190a040c75d1412 0x18d469085bb0762 0x1efc30482c9197e) (w 0x112c22a845711a6 0x1d643a587690102 0x224418f80050662 0x21b427788c3106e)) (q (w 0x434788d7067a 0x20602088ff0722 0x253c6978a0505c9 0x234c3df86090592) (w 0x2042bb845508ae 0xc7c002833109de 0x1f6c46188371122 0x235c19e886d069a))) (q (q (w 0x1a3c02088ff0722 0x2247ed40818002 0x1fcc4698459171a 0x7040dc84c50f7e) (w 0x22ec2ac854915a6 0x235c1a687db0102 0x10ac26380010d1e 0xe3c1c886c90dc6)) (q (w 0x17a040c04111fe 0x32c06c81150306 0x17e5c68089203e 0x21b41be82571af5) (w 0x66459481610206 0x32e000868f032e 0x303206cc12b1f39 0xbc40688f790d42)))))) (q (q (q (q (q (w 0x94c733822301b2 0x230c0b0837d06f6 0x43478891106e 0x36604a808f010a) (w 0xcb46bd82052051 0x65443681030307 0x1efc06580d9169a 0xcc417e82a500be)) (q (w 0xc7c1c8838f000a 0x10447f86e30d92 0x1a3c44888371186 0x15f42e240cb8002) (w 0x22400287bf058a 0x366000868f012e 0x112434f828f0009 0x1ae01f806b0afa))) (q (q (w 0x140708e211ccd 0x2ca41268f3b0dc6 0x1ac4368c11022e 0x4c15288bb01b2) (w 0x434780cb1102 0x319426d406b898e 0x341c2bb8d2109ce 0x1b7c47889850eb2)) (q (w 0x1a3c45d84c71652 0x104403240cb8002 0x319434c8d21041a 0x2cfc27384db0a7a) (w 0x1d344c287590aee 0x20dc36e86df11e2 0x4c45d88d31122 0x30441298e67098e)))) (q (q (q (w 0x19615280010d1e 0x1aa4199838314b5 0xbc40688f790d42 0x2d340b0837b05ba) (w 0x32c047809500ca 0x94c15a82b11cce 0x230c2e28c111fa2 0xa844698891106e)) (q (w 0xa94263801300d6 0x4347886d022e 0x220456384da80cb 0x141558927055a) (w 0x234c436811700ca 0x131c00988bb00d6 0x57a032c0010d1e 0x15409583790f36))) (q (q (w 0x399c2ef8d3104a6 0x15665f80010d1e 0x814505806f0651 0xd7c34582a500aa) (w 0x5b44a78b5880ab 0x26dc27380550202 0x32fc5028d210762 0xa9406d842b06be)) (q (w 0x1a3c26380131176 0x32445ac40558002 0xec40b08d210256 0x37f426d8ccb127a) (w 0x131c00988bb00aa 0xadc3df82ab000a 0xa84032857d1fa2 0x4347806b11a6))))) (q (q (q (q (w 0x1f6c1af818280ab 0x1402a81030212 0x1942be8fd10556 0xa84000868f11a6) (w 0x1114194405580d6 0x1ae5618d2080cb 0x12dc037c0b1034d 0x13344f0810302ee)) (q (w 0x32b4555863d151e 0x37f4000868f1b52 0x25621e869e811f 0x32e15480871fbd) (w 0x3aba06cc52909bd 0x4cc0d340e18206 0x2f020c1c177015e 0x6546fe86dd069a))) (q (q (w 0xc341938103024e 0xa946b988d70cae 0x8440bb89e102c2 0x7cc2898cb31b52) (w 0xdec0bd81790f16 0x1e5a0dcc0010d1e 0x1a3c6fe8cad069a 0x5dc4f081610002)) (q (w 0x3c5c0dc42239b52 0xc9a0dcc1f30a26 0xac6093820b06b6 0xc3c2a6838b1365) (w 0x2b944b586991a6a 0xde409382b11cce 0x5ec0bc878b02da 0x85c03542b186f6)))) (q (q (q (w 0xcbc6d4837509b6 0x15242958a950d3e 0x1a6469a80050a9a 0xde47338ae504a6) (w 0x27840bd81790f16 0xac46fe837b02ee 0x235a035c0010d1e 0x3b9c28981310446)) (q (w 0xde403581ef0416 0xdec0bd81790f16 0x434781b90562 0x52c0c3838c80d7) (w 0xcc415acad10263 0x4c03288bb09b6 0x235c36787170eb2 0x36a411186dd11e2))) (q (q (w 0x40c09c8037032a 0x6e41588dfd00d6 0x5ec3c589e10fe6 0x5840bc817702da) (w 0x1ae000868f06f6 0x235c34f82230255 0x4347813900b6 0x30946c541b980d6)) (q (w 0x12c1118d4f1bfe 0x434788d71a6a 0xac60dc806b05c6 0x1c8a172c54d1efd) (w 0x192179c3a909fe 0xbca105c20b06ba 0xbce06d82e519ee 0x4c40fa83450405))))))))) (q (q (q (q (q (q (q (w 0x1c5c3ac83db15a2 0x23c4581893d0d9e 0x2ba445d84db0dba 0xbcc6d480130212) (w 0x1fcc1058e6704b6 0x5840bb816d13c2 0x6e4158869f0256 0x224441b88c31bfa)) (q (w 0x1ac17180010d1e 0x8ec2a68cf68213 0x1946bd8e67042e 0x1c17180db0416) (w 0x16f431d4131824e 0x290c69088d31242 0xcb473381f7042e 0x1a3c46b81271542))) (q (q (w 0x4c454589050002 0x434781090662 0x7320dcc06b05c6 0x365c52b815f0092) (w 0x235c0dc875b03b6 0x434783310262 0x49c03582e30712 0x6e653e8da90212)) (q (w 0x112c3df8049019d 0x15dc15080c7010a 0x1b743ad8391032e 0x84400240c78e32) (w 0x2140f3803d1e6a 0xe340cb8263045e 0x14447f86e30722 0x26cc3b183ab021e)))) (q (q (q (w 0x1a5c0ed84cb15c6 0x19ec32b863d0cb6 0x31c482874d0cf2 0x230c46b8d3504ee) (w 0x43478891106e 0x4c2063c127000e 0x6e4063813186be 0xb8c000868f1176)) (q (w 0x1ac02581610212 0x31e0c88a7d1b52 0x234c69082b70f01 0x1efc6cd8a7b172a) (w 0x195c2c38a5711ae 0x4c0e0876b0bea 0x31c2a4869915a6 0x1ac17180010d1e))) (q (q (w 0x21c14440c78212 0x34bc15b800511da 0x2e5421c88d31a42 0x163c6cd853314f6) (w 0x161c46b87bf0896 0x4c0e08b4f0b06 0x230c2a4869915a6 0x43478891106e)) (q (w 0x12c1bb81090712 0x6e606384e700d6 0x22ec277813111ad 0x434780c70372) (w 0x31e6d4810900d6 0x1a5c73382f31bfd 0x278406382e51542 0x424093804b02ee))))) (q (q (q (q (w 0x1ac17180010d1e 0x12c05d878a8097 0x4347806b05d6 0x399c0bd8f628097) (w 0x8dc0958a030c22 0x15f434f82a5051e 0x7ac224842b166e 0x1ae000868f045a)) (q (w 0x12e035804b1fa1 0x37f463c855711ad 0x139c283850500d7 0x5841c4804b10da) (w 0x5dc4f080010d1e 0x11c42488d9a8177 0xf246cd40c788ee 0x12443f3410989be))) (q (q (w 0x31c0e381290212 0xe2405d8b4f0b06 0x5ec3c5816d02ee 0x4347869902f2) (w 0x29ec15b88d28177 0x70428883910f7e 0x23c4111833d0e2e 0x1dac5a688d71b36)) (q (w 0x2ec6d480131456 0x5e40b0804b10da 0x5dc4f080010d1e 0xad2009c6970d32) (w 0x99c6fe84db0676 0x1b3c38b8759041a 0x235c36e88f10856 0x98408b8b4d15e2)))) (q (q (q (w 0x21b46d48a2b0ed6 0x1fcc0bc81610096 0x1a640bb89e102da 0x1a3c00988bb0d2e) (w 0x13fc2f140bb8002 0x36d45cb84de818f 0x19dc3ed85bb0252 0x1a3c025886d1452)) (q (w 0x137a084c3c90002 0x65c081808518fa 0x422095c161032a 0x23c4482871717d6) (w 0x5dc4f0812b0dba 0x4c45d86970cae 0x5e40bd878b0792 0x21b419e86070176))) (q (q (w 0x426000868f0096 0x14045dc8c231bf9 0x235c19e810909ce 0x584025886d018e) (w 0x5dc4f080010d1e 0x140403540c78176 0x12c43684e70a12 0x434781610712)) (q (w 0x1ae05d817713c2 0xc343ed81291055 0x195c46b866f1452 0xcc446580048213) (w 0x21b479f87771e2e 0x12441d48be50096 0x4ae2c680010d1e 0x6543ed81031055)))))) (q (q (q (q (q (w 0xc343cf86e31846 0x1ac095866f0212 0x3f2482284910752 0x584025886d018e) (w 0x27840bc817b0f16 0x1a5c187869902ee 0x1a3c00988bb02da 0x72a035c0bb0002)) (q (w 0x2ccc24883a91e7e 0x31c27f8a56818f 0xe24035860303e6 0x1a5c0bb81790f16) (w 0x4c0b6817b0d32 0x1ae05d80010d1e 0x42606780490395 0xadc095c6d51719))) (q (q (w 0x424146869e8263 0x115409887bf0142 0xde4289810d1f92 0x180421285fb11a6) (w 0x4c45d80bb00d6 0x1a5c2fa8277194a 0x5841c4804b0d32 0x5b40bc817b0f16)) (q (w 0x5dc4f080010d1e 0x12c309820c8027 0x29a2035c0130a9a 0xf0c1fe40bb8146) (w 0x1042b9801909ce 0xb24002831f0ec6 0x20dc46182a10c56 0x134000868f1122)))) (q (q (q (w 0x16ec6f18da88373 0x15cc27383fd09be 0x1b744788a8b0eb2 0xc46908197000a) (w 0x37a404280a1006a 0x2ec7e481b90f5a 0x1ac4698c3116e2 0xe24025886d009a)) (q (w 0x5e40bd878b02c2 0x153429e817713c2 0x22ec295854b1366 0x1a44000868f0a92) (w 0x181c09f406b8026 0x22841df820d027f 0x12c03587bf1dc2 0x5e40bd878b02c2))) (q (q (w 0x153429e817713c2 0x22ec296854b1366 0x434780130a92 0x28c2338f5480d7) (w 0xf0c50c41b9877e 0x41c08b87db0032 0x57a101c86d0206 0x136c028826f2086)) (q (w 0x846273869509be 0x175c46b833d0ced 0x16ec7e4845511a6 0xac01883fd1eaa) (w 0xc3c32b886d0422 0x994225806b0d2a 0x15cc27386dd120a 0x80c0ca88f10eb2))))) (q (q (q (q (w 0x1e2c2a689b30a56 0x584025817902f6 0x14f40bb89e102da 0x1a3c00985491176) (w 0x1eb40e642118002 0x10413e82a10226 0xefc01a8da91f92 0x112c3ac82110786)) (q (w 0x65413288f10dc6 0x22ec03586950406 0x15344d985490a56 0x27843c580130a7a) (w 0x5e40bb816d02f6 0x12c000868f02c2 0xefc25b40138712 0x138c00480070786))) (q (q (w 0x5ac46540419366 0x140463c8f17000a 0x234c5f2804109fe 0x12c436858d08aa) (w 0x22ec4d9854d0712 0x3f24000868f0a92 0x1c0098009096e 0x2d605a8c2a80d7)) (q (w 0x3c5c6b9411382d6 0xdf41bd8253194a 0x5ae02580130012 0x41c3ed85010081) (w 0x1b8c0b580051d5e 0x21b403585750ec6 0x152445d854d0a7a 0x27847e480010d1e)))) (q (q (q (w 0x1c00484b70226 0x31a020c04b0026 0x3584089804109a6 0x4c1c4804b096e) (w 0x1c2a785490a9a 0x83466a40418012 0x28c0e6406b86f6 0x153c2a483890162)) (q (w 0x31c534806a818f 0x4c02580090082 0x1b6a020c9b30a9a 0x25c479a81e704b6) (w 0x348408b82ab03fa 0x178c5c989e111a6 0x1f6c46b8cb11792 0xcec19c8333067a))) (q (q (w 0x224441b88c30b1a 0x1534009804b10da 0x1e2c0688da91366 0x434780411a6e) (w 0xb7c34f40c7800a 0x21b46d881fd1a42 0x14000868f0096 0x234c2fe84728227)) (q (w 0x44c15082ab0f5a 0x45c75887bf08ce 0xe24025886d13c2 0x36a42a680131752) (w 0x1a3c0208d370f16 0x31e06380050002 0x31a089ce65034d 0x34dc3c5811313a6))))))) (q (q (q (q (q (q (w 0x104000868f0026 0x23ac16d80d8818f 0x20d403540d98776 0x2ea406c8607152a) (w 0x1aa06cc9b30a9a 0x1372089c6071cca 0x44c47582db0a52 0x12c06383bb01b2)) (q (w 0x26cc2a680131752 0xdfc7b289e0818f 0x36608180eb025e 0x4fc540897113c1) (w 0x1e2c206809d0156 0x334469081fd01b2 0x16340818dd9000a 0x4c5d4804b10da))) (q (q (w 0xeec06380850082 0x366000868f1366 0x234c06583830291 0x2ac09f87bf13c2) (w 0x20dc461840d013a 0x22ec0098ba91122 0x2142a787f30a92 0x12c43681fd018e)) (q (w 0x1e2a065c0010d1e 0x334469080cb0876 0x4c025858d000a 0x26cc1dd80c70082) (w 0x274c06c80010d1e 0x1e2c04a8d3e8197 0x10406380cb1a6e 0x1e2a04ac0010d1e)))) (q (q (q (w 0x31e63b837b1d02 0xdea065c0950379 0x13ec6fe40d98026 0x27844bf81a90ae6) (w 0xaa404b870f0f7e 0x14f4432870b12c6 0xb747e485491176 0x34840fe837d049a)) (q (w 0x15345f7885717ca 0x32946b989b30f16 0x32c06c82f103e6 0x25406380050b1a) (w 0x12c43680130082 0x1dda063c0010d1e 0x2dec06388d709fe 0xc1c6b98bef10ae))) (q (q (w 0x3641788ca503e6 0x10404a80cb0f16 0x12c000868f0a9a 0x12c00984b90026) (w 0xdec1da85348027 0x388478b8c6c8083 0x2b94020817b04b2 0x10634c8c1104e2)) (q (w 0x1efc7e484590255 0x27843c5876b021a 0x234c10682a1058a 0x5840bc817702f6) (w 0xdec28989d5072a 0x1040f9830b061a 0x12c34c86970bea 0x434780131102))))) (q (q (q (q (w 0x23c1f784de8083 0x18d46c189390662 0x184c4ea9003058e 0x2204348820d1a96) (w 0x2414132844b0026 0x15cc27386dd0e9a 0x80c0ca88f10eb2 0x1e2c2a689b30a56)) (q (w 0x584025817902f6 0x22ec29e817713c2 0x434780410a92 0xa341198d56811f) (w 0x9a4163828b058a 0x22041bc8513011e 0x80c132852d0026 0x1e2c2a689b30a56))) (q (q (w 0x14f4025817902f6 0x152445d817713c2 0x584000868f0082 0x2cd422b8fc8811f) (w 0xe5416b86250f7e 0x329418386951fa6 0x80c132844b011e 0x14ac29689e10f16)) (q (w 0x5840bc817702f6 0x14f400988810096 0x152445d89b30a9a 0x7cc000868f0082) (w 0x1a54312869e812b 0xb9c185839500d6 0x12c04a837b1442 0x1042a680131102)))) (q (q (q (w 0x18d2035c0010d1e 0x352c6e385db147a 0x256348820d15ca 0x1c3c6d4897f15a1) (w 0xdac18b8dfd152a 0x3d640fe83950662 0x2e4c00f8d21000a 0x103c04a8d351712)) (q (w 0x3ac0068d3f01e6 0x16341bd82dd05e2 0x26cc2a6853d10da 0x1042a488bb0a96) (w 0x2204035804b1822 0x7e000868f0026 0x11540e481b91141 0x99446981a506d6))) (q (q (w 0x80c72c89c104e2 0xddc4f0878b011e 0x5e40bb817b0a56 0x1ac608801f02c2) (w 0x152c2a4854f1176 0x10429e854d1366 0x1a3c02580131102 0x115402a40138002)) (q (w 0x19c459b8939003f 0x36a44678fcb19a6 0x22ec2b289e10ac2 0x434780130ab2) (w 0xbc41bb8fc48083 0x13bc46b404b94ba 0xdec0b08055127a 0x153420f88590096)))))) (q (q (q (q (q (w 0x233c469820d08aa 0x21b408b85591176 0x15944f080010d1e 0x1ae00985611b52) (w 0x58419886411bf9 0x144c1bd89d52006 0x27842b08da90d3a 0x24e472c80130aca)) (q (w 0x23e000868f0c26 0xbc4025800d081d 0x12e2b1885914ba 0xc64002833113a9) (w 0x1d8c37187111d5e 0xb74025869103b6 0x184c2fd8939011e 0x45c467804100d6))) (q (q (w 0x2784000868f10da 0x4c2b08da90aca 0xcf457a829a8083 0x21b408b88cf0ce2) (w 0x1047e885611b52 0x15944f080010d1e 0xc1c343408f8026 0x235c2df85d71cce)) (q (w 0x12c4d98691011e 0x4c000868f05ba 0x12e03585fd0bf6 0x1d3460280b71ccd) (w 0x2d3413086dd11ae 0x12c1bd81610a4e 0x36a4467806b0bfa 0x3f4443688bb0ac2)))) (q (q (q (w 0x434785590082 0x106009856513c2 0x1bac67e90331f75 0x12e2ac85610d3a) (w 0xdf4025801f11a5 0x152c293830b19a6 0x1a6434a8fcb1366 0x36a44678041003f)) (q (w 0x22ec2b289e10ac2 0x434780130ab2 0x36a400f88ce8083 0x1a3c2ac88bb0ac2) (w 0x4c2b289e10002 0xaac6988004803f 0x15463680811ca2 0x233c34e88d308aa))) (q (q (w 0x3f4445d85611b52 0x1a3c2ac8041007e 0x4c2b289e10002 0x40c73480528097) (w 0x22ec66589b70fb6 0xec42b289e10ab2 0x17f47338b1b1a42 0x104000868f003e)) (q (w 0x36a4467804b0b1a 0x1202ac0130ac2 0x91c6c3832d01c2 0x1542258635047a) (w 0x20427786e30542 0x233c34e88d70536 0x3f4445d85611b52 0x27842ac8041007e))))) (q (q (q (w 0x17f473380130aca 0x4347801f0096 0x19411b8a0680ab 0x36c1ae87fd0752) (w 0x17ec2fe8e6700aa 0x1a74000868f0096 0x600f80410026 0x5e42938f1d1e1d)) (q (w 0x10400082e306f6 0x40141ea40018026 0x7e22880008027 0x7aa020c9530001) (w 0x1561ac804b882a 0x1a6c3158db30c05 0x162c19a8c4113f2 0x199c5fa835304b2))) (q (q (w 0x1c00f81f103e6 0x1ae000834f064a 0x202a040c28d0cb1 0x116415b8ff71e06) (w 0x4246e085151a02 0xe8c21285210b06 0x4b434c82770c06 0x7ac245852b02da)) (q (w 0x2bac59586090656 0x204620829d1b0a 0xc8c081833104b2 0x41a78007003e) (w 0x1ac0b08133024e 0x40c0410272 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,242),(2,1425454),(5,98967590600839),(7,8781460923237484789902),(8,828762948831117480),(9,133602944934022),(11,29233222134314316329596799643072931737703702249482),(12,14362787926),(13,436939176444021644564850537494545839562766),(15,12349530290),(18,130854837141657),(19,846849518089030855946956030024),(31,123160269168823),(32,1499306),(34,9740205157030922625030),(35,15839174826),(37,16644579511),(41,123160269013145),(42,12953526455),(43,4888595568657767060404891605606545),(45,136901480046743),(47,389328223274178019144480450422010779262993),(49,255041945181199821217651351566),(50,136901547188390),(51,164715609380843958333816125575734799646738),(53,824258249557893255),(54,9150593962544584654992),(55,8191286701271417012359),(63,12081004712),(64,74960153126173288602722439),(82,932325396946477086),(83,71939277558301698171461777),(90,14429839519),(93,8892330556458223673479),(94,927837191354318991),(95,963870386419859607),(96,1099011914909606109),(102,15237447501882203758617),(105,86448526675474818955157523),(109,2040021),(110,103375628089503363965288518),(111,34456821063449881121734662),(115,136354207522995),(120,133605830647955),(122,130305953980587),(127,67706967165886084789911686),(130,113647623771502378138214455),(132,37222603098597377640277616519279640711),(141,1585333595798208599),(142,1585388572990251095),(145,67102836166825372690341910),(152,279807092827460409015218159633),(155,6567549840433564999711),(158,1072128616654577519648196214806),(161,16376553619),(170,12322933991431280402446),(171,297137347494756763937762803746),(173,1085489569879695499),(179,4206235996806088712202),(180,11409809565),(183,1080951332146298992),(186,999912927401263243),(193,999899734335545479),(194,36573585126071831024336951),(198,121508115734677),(199,2914918868504595914774),(201,255042247670909128711262617617),(207,833260500540514458),(209,12617969311017995788313),(222,14899855507),(231,12618009843414642122777),(233,113643491678320666228826199),(236,1441218405574451217),(238,91819019944070),(239,94018043199622),(240,98416089710726),(241,124804368777350),(242,206716307021912),(243,14905419600110310195234),(244,92918531571846),(246,34154552733074675485499430),(250,123314123386407213708361757),(255,2089335797133173826439968242941962),(256,10847144907794660253702),(261,136901479964807),(268,264948488105184321962900840462),(269,1035927981531660455),(270,15973605535),(271,71939572589096243238879400),(272,1035927981531652230),(275,8782530966338704686193726175043598),(276,5030592226601097161536542526013470),(277,16309305525),(278,12953509966),(280,2271889873848535090615370587144226),(292,8892402627796626956433),(296,2170465435547780508135207559380998),(300,95669055742090),(303,131951798304880),(304,544730190870670862693202911258),(306,3579082725447916797974),(309,71939609662748169109381262),(315,130302598029450),(319,16308936878),(320,11142342363015744405542),(329,9150666047630171045977),(332,34154552728566677006180377),(338,16712073397),(343,960738189015586725194300145681),(345,71939277616853991556767886),(362,28913001068224460577174149559170121759),(365,71939277598836844201033870),(368,1378164161628233746),(372,911196412064140109638250856502),(383,1949911),(384,8855513639399537377295),(386,164715609380834053907656073093647085805590),(388,120960507797704),(394,14965915678),(399,8782530970267750569991162705494047),(405,133605562441806),(415,13578388967447981326353),(423,133602944868487),(426,8781650092016235233422),(427,123709958013130),(436,157239759593498),(451,30225396227354094496661532),(457,767590530032437710360200798258),(463,4169401060405050687558),(464,14794739153262386675778),(470,33615875857147258226051416261281351975910085296162),(475,12027736546106405347334),(489,39881383564149585715570954143646531598),(499,133605831205045),(514,14765670559),(516,5030567467800606741440113011843087),(521,279805884750227058823260405774),(529,1085498366912733360),(532,133605160050823),(535,927853687048913050),(544,936862535504150670),(545,70124486651089690659840030),(550,7600927850414807457873),(551,71939277558301698171216011),(561,8781686130709462900941),(562,74962293218733705880248520),(563,116562259992721),(564,1121520016837697739),(567,8892344068353730928655),(572,8855446074956477890641),(578,1080963428250927248),(579,1080987069898670224),(580,1008911880251728016),(582,9150593966943838666809),(583,1522279351851835410),(585,133605092925618),(587,111611974221965),(593,1121529909959033000),(598,113652751966364216383176756),(607,4169401058206027399182),(608,34156139337732942140547119),(618,1080987069696835665),(638,123709622509772),(639,136903762043084),(640,119311441690777),(641,123709890961623),(648,123709622419609),(649,11946803372),(655,747788326878469900157426458666),(673,30226576963107594317611036),(680,16309297365),(681,15101173933),(687,16376553650),(692,569517102945257196904988704902),(695,226503757856816),(700,11745337483),(702,136902151168176),(704,16308936882),(707,136355885244595),(708,120960373612683),(709,1884387),(723,133606300901530),(728,5030631862748276263157399928823974),(729,1990837),(737,4317051569788533760018),(739,13282160193960348811304),(752,36574286196931570010882095),(764,1950157048700657686),(778,86744892178375571109584952),(790,526949196901974034),(799,222109201236019),(802,7600923328665922953231),(812,8781483443984602022030),(814,1675403390463148084),(816,1121529913046376658),(848,14351864145614343323654),(849,589328980125787104887958765739),(850,14499438098204019736582),(851,19948530528354027813552134),(852,14315123789751604543522),(853,282280554021248159845097685010),(854,14942159955973048975366),(856,15089887040847405711394),(857,3449143),(858,4169450593402942357552),(859,3514655),(860,3547439),(862,133605831188658),(864,10552357352159087607822),(865,100949475365900790123339790),(867,130856917516441),(868,3547409),(871,3449113),(872,3514649),(873,3547417),(875,188022327369750),(876,122607627550888),(880,9150593972441799458873),(881,3547423),(882,14499591230488700059682),(883,62871559003796005113151628),(884,14499591248083033849922),(887,931005871429744064899861381174),(889,1950120765420929071),(890,3350823),(893,3481903),(895,15973753047),(896,3186995),(897,9150269686871960772624),(898,1020135438933372122259253633049),(900,170980568432728),(904,3547447),(906,80273610948675),(911,4169432579004432842800),(912,3187015),(914,3219829),(915,8523395679382683197575),(916,3318087),(917,14942313105852063088706),(918,15052993570294320398402),(919,15054083459546891345990),(921,711649014735487006),(924,34156139261164601313984526),(926,2951834876848101343246),(927,3514703),(930,3187027),(932,968389930576674995),(933,3383639),(934,3449175),(936,3514711),(938,1585329197751664719),(939,2398346971950243594254),(943,1080969473349263407),(946,1080944184179867760),(947,1585320400987488281),(948,3383655),(950,3481959),(956,1441187618644992029),(957,12618036865563303231567),(961,4169450606599229603919),(962,1116972981198831736),(966,188030850195478),(969,20106601897586841678289148997976522786),(977,8892402629995918885040),(979,3383631),(983,1121528809910419486),(988,14899822749),(997,1892559),(1010,98968060395688),(1036,801725405866311814),(1039,819735405792378934),(1041,864771402066083904),(1042,1013431976714764493),(1044,84672194363526),(1045,65289410679054060817121415),(1048,1008886590141939808),(1049,18777373921610477701906416211834716191),(1050,1728659),(1052,1441187618577784849),(1054,14765629643),(1056,122060556353741),(1058,123709958013133),(1063,2398324453952106733582),(1065,122059884830874),(1066,2066283061724846432270),(1074,4464404830053416173606),(1106,515036255499018370953050669192),(1111,6567549832735775514638),(1135,133605160050886),(1137,864786793550454801),(1138,122601989398551),(1139,12322934001327489499206),(1140,14832836817),(1141,8781650092016033931406),(1143,11142342353119804121105),(1144,3383583),(1145,11437274089914821189654),(1147,9150621011627119288416),(1148,74962293218733706215817416),(1149,11946811531),(1150,1116980129165262968),(1151,3547457),(1153,2398328957551734112270),(1154,3449209),(1155,36574175471422335386845231),(1159,9150593986187708997784),(1160,1292599621294161976),(1161,2398328957002448101393),(1162,3383599),(1163,3088671),(1164,130871901818182681642713110),(1165,4464634536726975152184),(1166,3210102802481504575502),(1167,4464634536726706651192),(1168,13872496542763753201752),(1169,9150512881256066572303),(1171,34155733468823774910734358),(1172,3088695),(1173,15532703509397612847192),(1174,9150512907648506642489),(1175,157786428866640),(1176,36573843430029008950460454),(1177,36574286196931022469922886),(1178,1071952930192629899),(1179,8855148803293056737310),(1181,4464634531777360625712),(1182,3579064711049407315990),(1184,74962256325246109491986630),(1185,1094496770007425226),(1186,119311240405195),(1187,999920077112467595),(1188,289712427268365146958739079202),(1189,1949921),(1190,11142297321521979711530),(1192,34156139369243293977493518),(1193,16308953258),(1194,1441214007528063023),(1195,1734183115005848895502),(1196,1585329197751664657),(1199,133602676392070),(1200,1040450275608510671),(1201,11437526296992653131814),(1203,1771099123350428139534),(1204,1288059732078305294),(1205,16375980203),(1206,121508920557632),(1207,11437814539463432650783),(1208,1771099121151404851214),(1210,136905506832562),(1211,589312355587675658065736359958),(1212,2398346971950243561486),(1213,106115288629401),(1214,8892141389879100956840),(1215,3514721),(1216,34155733486838174628380719),(1217,14094516383),(1218,3481935),(1219,24181431311148993462222862),(1220,157786428899408),(1222,13893214362),(1224,123709286916303),(1225,3383607),(1226,36574286156372784414244886),(1227,4464634531777360658488),(1228,238048629981232),(1229,11843201539279130247199),(1231,1544765462205054998),(1232,23878351220449002249248790),(1233,2810143),(1234,3247018808627060531226),(1235,3088727),(1236,2547999),(1238,1292563332980850710),(1239,2810191),(1241,1810632),(1242,9150593984536427307062),(1243,3579064714900986707990),(1244,14315123807345938333762),(1245,1445699466153213966),(1246,136905506881720),(1247,1392779),(1248,106115221569709),(1249,1458315),(1251,122056462221454),(1253,7084265876919165763648),(1255,999895335215218827),(1256,932341340804694166),(1257,14899863727),(1258,132504104665263),(1259,136905506963634),(1260,1121529911569744025),(1262,15503990991),(1263,3579064711052628934670),(1266,15503966383),(1267,136905507012824),(1270,1085494517078286505),(1271,2941271),(1272,4827763193918320733557128191672454),(1273,3247018808625449869326),(1274,111225344855148633803726895),(1275,968389382498336903),(1277,2398328957551734079502),(1278,116560246309013),(1279,1071953480082661515),(1281,1499283),(1284,3481969),(1286,8523395675534191083655),(1287,1116994424628682904),(1290,1116998273120780461),(1291,1035929631336022183),(1294,417835),(1295,8781650092012006416455),(1297,16040878255),(1298,2028404384168011861222355525255174),(1299,1693481561117065272),(1300,13872496542762679066649),(1302,1116998267818156087),(1303,71939277558301695017074823),(1305,4464580488031405129753),(1306,1116976274834137143),(1307,1094493471136932041),(1309,8486430102296889712670),(1310,132505379938511),(1311,13872496542762075086873),(1312,13208332681418425950255),(1314,11843354666614263267366),(1316,11806461178466844139537),(1317,111225640025575111036100625),(1320,1802357),(1321,7084261359569871495198),(1322,122059885199560),(1324,1445686270402904086),(1325,2398346976349900914710),(1329,1040449725315334286),(1330,932341341543014542),(1332,8892330556458223648903),(1334,1802349),(1335,1085497268072218825),(1336,11946770591),(1338,1693488158186602552),(1339,8264825944947636494359),(1340,1013416029633888280),(1343,16040878287),(1348,133605092835482),(1349,3449191),(1353,999917328870465671),(1354,8191349782456284315798),(1355,999920077649854603),(1357,122059885224090),(1359,134704738697353),(1362,16624574910307145563291670),(1363,136904298930380),(1364,1116998273120706712),(1367,13577312604387119996945),(1368,9187577558973267247304),(1371,132506252378321),(1373,133602945056918),(1374,136905573728361),(1375,136905573081145),(1376,133602945089690),(1377,31133086873890275574669337),(1378,136902151110825),(1380,1589814654229102662),(1381,1094496769738989718),(1382,12322780866295170981919),(1383,1094498969164882074),(1385,1999073),(1386,136905573990569),(1387,999917328870744214),(1388,2398328961401300058134),(1390,6715263390866586460175),(1391,6715398548333900587023),(1392,8781618566815152193671),(1393,3247018815222519644182),(1394,130304208887976),(1396,1288077324264357913),(1397,133605831098551),(1398,1085497268072161446),(1400,999920077649854668),(1401,2066283061724846407694),(1403,1458335),(1404,34155733486843123370377286),(1405,8228117150570334437518),(1408,3579064710499651502097),(1410,1040449725517127830),(1411,8781650092566124912779),(1412,3579064711052628934726),(1416,1292563883072307222),(1417,2066283061724846440470),(1418,4464503924087350042638),(1419,13577312604388730871887),(1420,133606770385068),(1427,235860076011608),(1428,1288077325875011598),(1430,68009973379528992255787142),(1431,4169401058206027432006),(1434,8781650092566125297799),(1435,16712081601),(1436,1950088878576943126),(1437,130854837149869),(1438,69521425955105635693084872),(1439,1585329197751697487),(1440,2914918868503522131982),(1446,1288077325875011610),(1448,16174997711),(1449,13208413754460270772294),(1451,1458333),(1453,1085494517749383337),(1454,4503224825360030010990379807228056),(1456,134156593627341),(1459,136905507045576),(1460,9187577558973266985127),(1463,132504104665261),(1464,132505379938449),(1465,3579082725451138416654),(1466,3579082724901046706193),(1468,1585333595798208537),(1469,122059885199499),(1470,193528878342224),(1471,999912377108553866),(1472,11437373169657520209951),(1473,16309387477),(1474,100949475365906288218857546),(1477,16175128798),(1478,1288072926217846801),(1482,15503966415),(1484,1012721393541574235948121825294),(1487,596759038729620380977033912376),(1488,16175055055),(1491,16308953242),(1493,16175038669),(1494,13577312603837364265008),(1497,827011049595584393299989028878),(1498,12618009843415447429145),(1499,122608499933337),(1500,1292654047455281208),(1501,1855604000876593208),(1502,1544855626588028984),(1505,122060556288159),(1508,136903761952921),(1509,710650429112027053534472577049),(1510,136903963279560),(1511,86446387447654465380212767),(1512,122060555247643),(1513,4169450602750334599185),(1516,999917328870269063),(1518,1445717609303179343),(1519,827042477460455760500823244872),(1521,111612108570795),(1522,1085494518957662409),(1523,1085498367919333552),(1526,8892402627796627103889),(1528,7626485626920758319577906935300162),(1529,133605831139541),(1533,297137347494716228791800496162),(1536,4169432588351825379376),(1537,100953497283066848915087374),(1538,16711909557),(1539,16376365165),(1540,1071983720075436198),(1542,960671696029296936800586317853),(1543,133605428453530),(1544,133053122248874),(1545,238054401105946),(1546,133605629853907),(1550,1998941),(1551,122060556312715),(1553,1288059732078313497),(1554,130307027779789),(1555,136905506889943),(1557,1392799),(1558,999914029798981786),(1559,1998957),(1560,16376537261),(1561,1121529914052993224),(1562,6715326495144419672203),(1563,123709958062288),(1564,1044962122311327951),(1565,116009685147786),(1567,12322785372643577421855),(1570,569517707961641409315949715604),(1571,8191322730068435910791),(1572,1117022464725639347),(1573,123616834470152191827386402),(1574,1012731670370424791560442249250),(1575,133605562597523),(1576,819750800968704143),(1577,134156727894231),(1578,1999048),(1580,121510599155912),(1581,5030639293109037827459080837816470),(1582,16308715667),(1583,1585333595798167632),(1584,1040449725315375251),(1585,9150593986187239162008),(1587,1949903),(1589,131957301805225),(1590,1117025764602445996),(1591,7711175920355039723542),(1592,1589832797848731696),(1593,4169432588351825109009),(1594,16712098012),(1596,1116998272919207993),(1597,8855504605810728960144),(1600,8781650099163262214283),(1602,122105197422654854925770786),(1604,819754099772031030),(1605,1392797),(1606,68010084159090768726950032),(1607,133605831155925),(1608,8781690607368437637255),(1609,69520872399639042279432326),(1611,7637771781922016583734),(1612,8966135533403448066102),(1613,136905506963637),(1614,1392787),(1617,122059885183130),(1618,1103514961828012178),(1619,8486466157489234174016),(1620,4827785482278861670450123736801302),(1626,98416425255046),(1627,1071970524324905102),(1628,133605831139506),(1629,133605831139509),(1630,1040450275608486038),(1633,71939609680754869359984774),(1634,1040455773166624934),(1635,1040450824827379878),(1636,1697887849535651862),(1638,1896045683048497174),(1639,8966158070098450612428),(1640,69823804979453883109982342),(1643,8781695141207319634086),(1646,1071983720074961031),(1648,131957301805227),(1649,1990869),(1650,122060556394643),(1651,13577312604388730609711),(1652,963870386017198219),(1653,13873054991866326212696),(1654,15680196381248863199246),(1656,134156727926962),(1657,8486511180284925698087),(1658,1094496768933560474),(1660,1049465171377447046),(1661,1035947225669755014),(1663,100949106403997718168330257),(1665,594266230811594686652995780634),(1666,927828394320977935),(1669,4169401058206027431950),(1670,16376389805),(1672,12617969311018801094687),(1673,3209985700644520189966),(1674,12322934001327489499150),(1676,7600923336362504347663),(1677,1013429227600077003),(1682,869293696008708231),(1683,7121253958802984001682),(1684,8781460923787441963176),(1686,1071953480082866331),(1687,130853696299178),(1688,130853696299181),(1692,824256600088977543),(1693,7084337941660231131200),(1694,4169432579004432842769),(1695,14899822739),(1696,69823805015486530030190735),(1697,8486466149785069477952),(1699,1071983720074371111),(1701,134156459008138),(1711,3579082724901046837265),(1712,999914579822854282),(1713,8191142586083341156487),(1714,711652309847171095),(1716,9187577550176100221080),(1718,16175194339),(1719,16712098028),(1720,7600878270131204579382),(1721,16376529068),(1722,9150454355355390812312),(1724,549710667370013839713662861458),(1726,8781442908838773792903),(1727,6494042137350181625991),(1728,788223404620783751),(1734,963870386419859479),(1735,13577348635934797389872),(1736,111225640025577860217970735),(1737,133605763981519),(1741,1013430876531966156),(1743,101716973699244),(1746,7464540800160039567491540285898769),(1747,8892344075504718643412),(1750,122060556353693),(1752,26296534905579585715617823),(1754,1085495067505451184),(1755,497712046973484638866670493838),(1756,9150404799260976144438),(1757,1117024664621293736),(1759,1117015863091470423),(1760,1117015867252736089),(1761,5829855740962542395422),(1762,7896134288640320413774),(1763,1085473625149415595),(1764,616567892525618061064776859854),(1769,12282405038),(1770,238046347968526),(1771,1094496770007408846),(1772,96217603432582),(1773,8855364996965891448886),(1775,7600878300365559554063),(1777,108202698242195238399959087),(1781,136905507078316),(1783,1949855),(1784,8265069165717538734161),(1785,8191291231260732743815),(1788,8781519472781755277454),(1789,1116991675178483832),(1792,123709823729818),(1793,614090803816416128954730102918),(1794,1080995317645164591),(1795,1933537),(1796,8302034751047991951563),(1798,16175038637),(1799,8191327264458147504329),(1801,584369360253532965990552436874),(1802,124806650757288),(1804,98967590600871),(1809,9150548930945954291766),(1810,13872496542763753201720),(1813,123615100178952994481725446),(1821,8818584120807644610764),(1822,8560311685525890449543),(1824,9150688575525657977004),(1825,1080994217596698796),(1827,12618036865013211848726),(1833,8855148803289835233310),(1835,1860035030454681622),(1837,95669055742099),(1838,100617327558790),(1839,1076490618572988554),(1840,122608969900166),(1841,133605092581515),(1846,98967590625448),(1848,8486430115490425069607),(1849,8523373161384681005198),(1850,136905507012792),(1854,86744597003439445391958033),(1855,14832722090),(1857,963870386016215063),(1858,1008927823170306192),(1859,12322861933837510909966),(1861,9150620988537844391975),(1862,1085495067438227601),(1863,133605092442262),(1864,133606300901577),(1865,133605092892873),(1867,11437373169657520111647),(1868,10588822941716789379103),(1873,1441214007528095791),(1874,2398346975798534291481),(1877,968367938397724810),(1879,1288072927291629590),(1880,2398328957001978265617),(1881,100949106403997718168084494),(1882,824252750724522122),(1884,5030624433294504206967720870740120),(1885,34154552728568326877552662),(1886,549710667370013839715072196760),(1887,1076485117055426698),(1888,8781442908838773768327),(1889,614085967522769794793001386134),(1895,4665464298171224442130085615886358),(1899,10847144907794660253719),(1901,614090803816416128956676489358),(1902,8855473044873370263623),(1904,3579082724898160984081),(1905,133605562744979),(1906,8523395675534191108231),(1910,72846562281876172924600455),(1918,1071953480082833423),(1923,355821206282387470),(1924,8302034753247350784207),(1926,10884029392041627942946),(1928,34456821103982277768069126),(1929,123709823795354),(1930,9150404794861318774800),(1931,16175055023),(1933,549711876111320920978712944654),(1935,36574175471427284128694297),(1944,87421510402190),(1945,1801504180029521972),(1946,122406174417886809864421391),(1947,1044962122311188526),(1949,1771099123350428106766),(1951,8191322754810601742471),(1952,12322906970383876186126),(1953,7969822186296535220247),(1954,8486466127797655748697),(1958,8302034753246813847705),(1960,11142189240628413808657),(1961,9150404801458388541468),(1962,8154397743114857177230),(1964,97318457401482),(1965,1071984270166507591),(1966,10588822942266880737311),(1968,55012581810496695578968118),(1972,1022417731935420554),(1973,8781582520977380917383),(1974,1771099121151404851217),(1975,3209985700644520189978),(1977,108202661326189092844003375),(1978,8892402596457726746766),(1981,13023946287331674546193),(1982,122607760752670),(1984,977398780709625999),(1985,9150233632238566301712),(1987,106394622792065170369339409),(1989,1121523314097250473),(1990,2066283055127776673814),(1991,3210026235790281293849),(1992,75264635291046463315312792),(1993,1071952930192629902),(1994,9150512902143969075257),(1995,450657932477955240280648253454),(1996,8855473062466562695215),(1997,10551929466763308425241),(2001,1080962878159519856),(2004,1000285777286429105597358293021),(2006,1085466478256726161),(2007,8486430081957669707854),(2008,35365286378642323902906374),(2010,115459056443467),(2011,1085494517279613073),(2012,1396209346664513558),(2013,98967926169768),(2014,134156325216429),(2015,1544782504635129870),(2016,3247018815224130297870),(2017,123709823729691),(2019,14967087282),(2021,15839518898),(2022,8855364983771751915550),(2026,1085495067505336493),(2028,11807033199947460124720),(2030,106691651544554202632413198),(2032,8486322008206566809616),(2033,133602408202394),(2034,133600998670470),(2036,10551893424772149927961),(2037,708174244735740890134583304239),(2038,96218744242310),(2040,91281500151110780208930858),(2041,8855473083357954695207),(2042,2398324453952576544793),(2043,34155069282441684479819793),(2045,594269252609454745176567570470),(2046,31132754692872166214721561),(2048,9150684070823364837528),(2054,1932092624492609558),(2056,1292580927314640918),(2057,529900603209179365515435851790),(2058,569517102317950776764696772622),(2059,4178567610929197779327296697917471),(2060,1914073827399778318),(2062,75264413790486196592697516),(2063,1288072926217814033),(2064,500915584819723041118006952914951292125218),(2065,6161428719241707831310),(2066,616567892931446430686386995406),(2067,34155069282443883503075345),(2069,1771099123350428106769),(2072,8539466439748039542110470267093014),(2074,1085462078800461854),(2075,616559731316969845451484725416),(2076,86446092128651537480409114),(2077,8929224048452121755819),(2078,7084369463005371957271),(2080,586850682121749540961545084950),(2082,8892398118700247040206),(2085,549711876111320921529072738318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568373 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c04080551551 0x2b946b74055824e 0x403580550416 0x4c0008ba70082) (w 0x2b9434c40138002 0x2bac115852b12a6 0x2e9c0bd81791ed2 0x40098abb0472)) (q (w 0x2e2c2c54013803e 0x199424a8652803f 0x15622789f08083 0x26140cb8bd1086d) (w 0x132c3a9874f0dc6 0x15240a9858280d7 0x10602080008103 0x250a047c56302b5))) (q (q (w 0x197c32740958ac2 0x31e2b28bc2816f 0x3392065c60904fd 0x158c0ba40d98ac2) (w 0x3ce3068c9081c3 0x202037c56b00dd 0x158c64040818ab2 0x44e2c48a96821b)) (q (w 0x2dfa093c3a31e7d 0x182c62d412b801a 0x4ce2c88230825b 0x102209fc1f31b3d) (w 0x1c02a41498322 0x56e303846480ab 0x4c202bc3a500ad 0x109c820413188b2)))) (q (q (q (w 0x6e045801a82d7 0x412a0bac4fb0609 0x11fc02b41a59366 0x6e6283842880af) (w 0x76e04382a90ead 0x32e427283cd0b15 0x6408185610932 0x4c0008b4d032a)) (q (w 0x80e2b18a0c83d7 0x10a432984e714e9 0x249c1db420b8932 0xc742cd82010b8e) (w 0x1d1c390848f01c6 0xe844dc86f50eea 0x150425281f50e56 0x2a106c3dd0ae6))) (q (q (w 0x3ec2108c36706c2 0x3a5c5c086790042 0x184594422380c2 0x183c63342318d4e) (w 0xec4044891c8467 0x99e2b089e48477 0x170a134c1211ac5 0xc6417d84b301aa)) (q (w 0x42c1a18a3f0296 0x1d4c38886d309ea 0x1d5206ac74b0f2a 0x2ef4266426f92fe) (w 0x9fe2de8a3284fb 0x108c3d1428983fa 0x246a146cdc71ada 0xff44d9429b89de))))) (q (q (q (q (w 0x6fc0ae8159090e 0x16942d58a0f0386 0x279434f85130c16 0xdec00983950a4e) (w 0x1a44146858b0cbe 0x42af86670cca 0xa2c6fc415986f2 0x5761368f591d7e)) (q (w 0x16dc01a817903d1 0x8e4123869f15f6 0x9c45728e5f0a26 0x5741ca81590d32) (w 0xde41bd80790b16 0x566000855f0cce 0x9141e780bf0079 0x180c1ca83a30422))) (q (q (w 0x183c6928295040e 0x2b9472f85130c12 0x1a640ef869f04e2 0x195435e80f10a5e) (w 0x1e457b801302b2 0x157c333837906f6 0xdfa0acc001098e 0x35bc295842719c2)) (q (w 0x279c2c585cb0d2e 0x57600089d70cbe 0x1a5c103c52b06f5 0x1a7c2928c148423) (w 0xa360b0837a8517 0xad637182b1969a 0xec416fc4d10ea6 0x122c145860d11a2)))) (q (q (q (w 0x8cc453428b822e 0xe4220428b8516 0x1241bd815f0a62 0x15a4206844085c7) (w 0xcc417181450f0a 0x1f843e284671b62 0x22bc14c8085010e 0x3a2c30388db0556)) (q (w 0x1426387cb0d3e 0x21cc0ac88870516 0x40457b88170026 0x125424f856316ae) (w 0x84433384e702ba 0x62408042998002 0x28d4126815f06fe 0xb44d0895706e2))) (q (q (w 0x25c0fb820f1876 0x22bc46d402d800e 0xb466141898c0a 0xec446881890b72) (w 0x122c04b891d0756 0x144398117110e 0xb414c88a6805b 0x84433386470516)) (q (w 0x205c439849f092a 0x4c00084e702ba 0x2b8a016c15915ee 0x62608b815d851a) (w 0x2bdc009881710e6 0x218a016c02d0916 0x4de0c4886f026e 0x4dc42f8d191f81)))))) (q (q (q (q (q (w 0x1a5c2138d6e826f 0xa2e32f85d10752 0xb4000865f0421 0x84634e8e3a805b) (w 0x2bc40ee803305b5 0xfb41d181131dc6 0x7bc10482588533 0xa6436c89c306f2)) (q (w 0x19542c582110b6e 0xfb41fb83a30002 0x21430582b28533 0xaac4198227114e) (w 0x27942b980050ec6 0x29bc7e588c111b6 0xa6429e86910a92 0x2324421889707e6))) (q (q (w 0x162c332866712ea 0xb8e27380010caa 0x194c33288410751 0xb96000802d1366) (w 0x1f14173c2c101e5 0x5e446d81e30262 0x18042fd825902c2 0x270c1bc837b0bea)) (q (w 0x158c45386990db2 0x205c1d489b305ca 0x199c0ac888715ee 0x162c4ba86530cca) (w 0x4c6000802d0caa 0xb9636c8c6b1f95 0xb92175c42f0a71 0x401686530cce)))) (q (q (q (w 0x279416a88c085e3 0xbc4578853d0a92 0x221c57b881711b6 0x2324421889702b2) (w 0xb432a858b12ea 0x10ac09883a30002 0x25c150902285ab 0x1a440028be715da)) (q (w 0x10ac1d18af11e2e 0x144c1e289ec85e3 0xbac0bd817903c6 0xbc47e38e0d1bf6) (w 0x45c21582d51ada 0x2bdc40b801310e6 0x162c4ba86530cce 0xe8c000802d0caa))) (q (q (w 0x1f2c2c541318262 0x229c00082d58caa 0x401689750262 0x152414d880a805b) (w 0x2f401e41318a7a 0x14840e08081009e 0x106c10785ab0b06 0x14cc70a81e30d3e)) (q (w 0x27940bd81790746 0x3c4c6cd85590aa6 0x1a74420404f8b16 0x432986650752) (w 0x173c1618630817b 0xbc62fd8e0d1c2a 0x220c22a828d1279 0x2002179c4ef05e2))))) (q (q (q (q (w 0xb9c3d8430594a6 0x5e470a8b0103c6 0xde41bd825302c2 0x2102173c6c711f6) (w 0x45c19e82f300a6 0x1b84277830505ce 0x162c0ac801318f2 0x2bdc2158667009e)) (q (w 0x131c32986650752 0x432a802d0ce2 0x1b8c75742e7817a 0xbcc33c80050f3e) (w 0x217c43d811709de 0xf9417b813285e7 0x1c5c33b8679071a 0x75415182ab120a))) (q (q (w 0x27ec68986dd11e2 0x45c04b8eaf1342 0x3442dd8066861b 0x78c4fd8d130b6e) (w 0xa74079808507a2 0x25dc70a82090582 0x20bc45b8ff70f76 0x19c426384ef0526)) (q (w 0x1e7a033c1170856 0x19c33c80d1856a 0xc3400288fb05e2 0x2e7a033c5970c72) (w 0x115443780f38bf6 0x26d4433891f0896 0x19c426382f300ce 0x112c0798fcc80cf)))) (q (q (q (w 0x200c40584ef123e 0xea405e82e700ce 0x162c32b81590026 0x199c3328655009e) (w 0xb4338842b0ca6 0x19e00084c715ee 0x38343d58fb70a25 0x13bc48f8fcd08ae)) (q (w 0x10ac0168af71016 0x1b6402b87b0817b 0x2d345c6829905ca 0xf140b080131772) (w 0xbac0bd817903c6 0x19c1d18af1017a 0x10ac3338665009e 0x195c32a858b15ee))) (q (q (w 0x19c400084c70ca6 0x289c2db4057805a 0x14c36e8215120a 0x131c4da8dc1169a) (w 0x4c05e80570ce2 0x199c332804f0cae 0x2bdc01686710ca6 0xf140b08211098e)) (q (w 0xbac0bd817903c6 0x162c1d1842b15e2 0x15e03380010caa 0x8542db85d50db1) (w 0xf1402b8c7900a6 0xbac0bd817903c6 0x19c1d18af10422 0x56457b8013009e))))))) (q (q (q (q (q (q (w 0x194c33286670856 0x162c0168671098e 0x4ca027c0010caa 0xc7c41983470546) (w 0x19d4430881d10be 0x1b8c4828b2903ca 0x46c04b87630eb6 0x19c4370830509de)) (q (w 0x219c186887a80af 0x1402b81310536 0x15247e383d913ca 0x165c027853d1366) (w 0x194c32b86550b16 0x56457b80130002 0x45c723404f805a 0x19e103804e80af))) (q (q (w 0x98c2ca83030f25 0x25c4fd830d071a 0x1c5c4d081f903aa 0x2f608b8eaf11e2) (w 0x13bc43d85591049 0x2ca2079c3a909ce 0x1c443ca81318446 0x2b8c3a9874b0dc6)) (q (w 0x18e443a80f3099a 0x12b2079c1170002 0x1bc439286e90b22 0xea420880bd0402) (w 0xa41d8822505ee 0x2e042688391071a 0x1acc3a687171d2e 0xac436e88f1120a)))) (q (q (q (w 0x62427984eb022e 0x2240e087b48053 0xe5c3e8888d123a 0x62427a84ef0052) (w 0xb40ac863901e6 0x402784950916 0x3f0c681402980ce 0x160c6d381c10836)) (q (w 0x139c4da8db90ab2 0x2ef426540bd898e 0x247a05ec671017a 0x4ce22a80f394a2) (w 0x2e7c32b844b123d 0x21bc5b086050bf6 0x120f2c85f0266 0x4de5c589e5026e))) (q (q (w 0x10ac0f288670ab2 0x1ec47fb886e83cb 0x13242ac81c11716 0x131c0f289b51b72) (w 0xec4435885f0ce2 0x4c01483a9017a 0x122c016815915ee 0x19c000804f092a)) (q (w 0x21ac60a81368053 0x45de84cb0762 0x122c215802d15ee 0x5640098067009e) (w 0xe4426489ba817b 0x21bc15b8ff70112 0x160c6d387b10896 0x26d46dc85590382))))) (q (q (q (q (w 0x4c42f80bd09ce 0xb43388159098e 0x19c000804f092a 0x16c447b8292817b) (w 0x5840fb85371c02 0x2d3474b8677081e 0x1b8c388879511f6 0x25c3a9874b000a)) (q (w 0x19c4263891d09a2 0x19c027848b0856 0x2f408b80290746 0x3cda09bc02d09de) (w 0x21ec14988f7061a 0x16ec2778671098e 0x7dc4d0800483cb 0x23320fcc5b513ca))) (q (q (w 0x7e46a187bd1fee 0x7942ac858308fa 0x139c08b84c70b76 0x19da0f2c3b10756) (w 0x191c09b81e501a2 0x56400086970cae 0xa4033804f005a 0x15646d340d1817a)) (q (w 0x16bc3238696826f 0x22e430281e58b9a 0x4dc16f83ab0762 0x13c24a848b01a2) (w 0x45c01480670002 0xb427784e7017a 0x13c24580bd0312 0x34147a0851e8053)))) (q (q (q (w 0x27943d5800508b2 0x4cc40588e50382 0x1e9c48a842b1026 0x2eac28840bd9776) (w 0x7941d440d1826e 0x18145b88b9f0bf6 0x1eac22b80f28267 0x2f4068880b0266)) (q (w 0x1d2c26583ab1476 0x10ac13e8d651776 0x2f640184950916 0x27942f4851f0009) (w 0x2454504880f0c3a 0x1c7c38b871b0b7a 0x1eac22582b70722 0x4dc0e085831026))) (q (q (w 0x13bc3e3880b0ab2 0x204405e84e709ea 0x4c01488011006 0x10ac016815915ee) (w 0x19c000804f092a 0x1b2402f838e8053 0x1e2415b88ff0dc6 0x160c174886f0896)) (q (w 0x26d43398559026e 0x218421584c709ce 0x19c478a833d103a 0x1d040b08c0280bf) (w 0x1473e831f171a 0x1ac1d8886b13ca 0x224434881d10c2 0x2f4a05ec459056e)))))) (q (q (q (q (q (w 0x15644338d0b0bce 0x2f604482b7017a 0x21ba099c28d1601 0x4cc43380bd01a2) (w 0x19c463c8f1500be 0x9dc084405f867a 0x1824164881f0c66 0x21404b800511f6)) (q (w 0x2e2c43583b100d6 0x125424f848b16e2 0x25c1558fdc80d7 0xec443589e5000a) (w 0x1d543ac874b0996 0x2d5c035886f08aa 0x21b402f81c110ce 0x12540338af7060a))) (q (q (w 0x19c463c80010916 0xa419e804f02b2 0x19c60a8013005a 0x7044da804f0002) (w 0x131c19e886d00be 0x402784950916 0xc143388c7900ce 0x2bdc0ac802d0052)) (q (w 0x13bc0ae405f8026 0x1ae08b81c110f6 0x112c4418e7d0009 0x15642c1813713ca) (w 0x344427384ef0dc2 0x407c43f86dd0e9a 0x45c03587b30476 0xc1402f885f1102)))) (q (q (q (w 0x1254033802918f2 0x4c000804f0916 0xb4338815915ee 0x13e6c985828053) (w 0x5843e7898d0a21 0x45c6888ae301aa 0x101c646405f89ce 0x13c02f848b0a66)) (q (w 0x431c854916ae 0x4c42f802d15ee 0x56401488770ac6 0x19d41a0820c80bf) (w 0x241435987590cf2 0x269400a86dd11e2 0x1fac0b08823169a 0x36b429a81130cae))) (q (q (w 0x21d431c848b0ca6 0x4c42f811710fa 0x158c771802d09de 0x40ac802910ee) (w 0x29a44c68cf480cf 0x103404288831046 0x1d6429b8b2912b2 0x1d4c3a581610dc6)) (q (w 0x3b8c0338d1115c6 0x4c42f81170002 0x1ecc01488770ac6 0x56402f887b09de) (w 0x122c16a406b805a 0x46c3ac874b1a22 0x21ec277806b0a7a 0x217c016800100be))))) (q (q (q (q (w 0x56401488770026 0x111c53f865480bf 0x133c042848b0756 0x1b8c3a58b291a22) (w 0x119c27787630eb2 0x14f42a5896d0236 0x217c08b802d0002 0xa443b85630026)) (q (w 0x2442035c05f02b2 0x13c5a68c7909ce 0x21ec32b81610382 0x122c03386530a6a) (w 0x217c01686710002 0xa443b85630026 0x17e035805f02b2 0x564009818910bd))) (q (q (w 0x13c43d405f80be 0x1ac02f84e709de 0x56400088770ac6 0xeda02fc029005a) (w 0x38c26840678b36 0x12b4170806780ce 0x1aa439487910e02 0xe1411281e70d62)) (q (w 0x1c5c1c6839105ee 0x23c400a89050e9a 0x3e3441887f10dba 0x5ec0b68b4d1ede) (w 0x1b8408b837b02c2 0x13c45b882f136a 0x56426386390026 0x139c02f80290ce2)))) (q (q (q (w 0x3b8c01684f309de 0x3eba035c0010ac6 0xadc002871f13ca 0x2adc3db88a31d62) (w 0x70408b8dd70896 0x218c7ca85590b06 0x13bc035889b0fa6 0x4c00084e709ea)) (q (w 0x17c014802d0ce2 0x9f45dc8bce80d7 0x265a05ec1170ab2 0x18432b80df05ee) (w 0x2ca45c080230ca6 0x2ee44c984cf0916 0x9845dd8bbd04fa 0x45c01680010c72))) (q (q (w 0x3e5405e889b01a3 0x19c400988631112 0x1ac02f8029005a 0x19e448b8b4c817b) (w 0x194c29a865702c2 0xb400081890916 0x4ce05e856300d6 0x11740fa88ff1899)) (q (w 0x247c14d879f0706 0x19420aec679132e 0xe144cc418999d6 0x2fc462586b10f3e) (w 0x105c29f845d0e5a 0x6220f2c11b0aee 0x16f40f2875b120a 0x431c858b10d6)))))))) (q (q (q (q (q (q (q (w 0x2d5c7a9834b068e 0x21a440e88610ce2 0xb419e801310de 0x2f42b1806b172a) (w 0xe140ed41e580be 0x2cc3588e2b000a 0x2ec53481f51e2a 0x33c20fcc01507b2)) (q (w 0x1a4c2128b350c16 0x7940ae42078002 0x2074430806b10de 0x195c5ab87e910d2) (w 0x584130881f040e 0x307c016805f131a 0x101c00980011dc6 0x3bb2103c0bd0ac6))) (q (q (w 0x98440f82070c0e 0x101c60f898d02c2 0x17c020802d0026 0x405e85631dc6) (w 0xbf41a581f8840f 0x38ac5cc81db1772 0x89c3b1811b03ea 0x21405980050552)) (q (w 0x5405d8a690f62 0x181c51e810d103e 0x21841ec85630ce2 0x572086c869103a) (w 0x21bc0f286970cae 0x207443487e9021a 0x17c016801310c2 0x2d5c0008ee300d6)))) (q (q (q (w 0x158c02082070752 0xe6c068410d817a 0x43408b833d04fa 0x346035805f005a) (w 0x17c016833d0265 0x5842889038821b 0x158c2998535080e 0x11040b083688267)) (q (w 0x3a0c2888407131a 0x122c26584cd0756 0x131c5de8bb90266 0x2cd430785128267) (w 0x101c60f8553103e 0x26440998c790a22 0x3440868867009e 0x1ac05e85631dc6))) (q (q (w 0x56457b80130002 0x1ae020802d0ce2 0x162c435818910dd 0x4c000860b0c0e) (w 0x7dc140886e817b 0x3d6400285b70c62 0x27941de85bb049a 0x1a442c5867506fe)) (q (w 0x14b432986550cae 0x17c0008529081a 0x1d8c35c85631366 0x46c3ad8905017a) (w 0x15244da853d10ce 0x218c263867100d6 0x34601680130052 0x1a8415783831819))))) (q (q (q (q (w 0x454087816503b2 0x325c0cc81970f62 0x21844758c4f010a 0x3442b18869103a) (w 0x23fc3718905017a 0x26cc08d87630eb6 0x218c4da88670fd2 0x19c426380130002)) (q (w 0x14f402f8029005a 0x2f6035854f0a92 0x223437187110261 0x344457181230ea6) (w 0x194c245852b0a52 0x431c86790cae 0xcf408b806b0a92 0x346016805f017a))) (q (q (w 0x133c03080231e21 0x2ca45a68b810f1a 0x1b8c388874b071a 0x3443cf879511fe) (w 0x45c26380010c72 0xb402f80bd067a 0x18401080de8047 0x2d3474b8b810706)) (q (w 0x1b8c388838d1652 0xac405e402191fe 0xb84001806681a3 0x1ca43c88701095a) (w 0xe140f386b10d52 0xe341c8822505ee 0x1acc38b8e971702 0xcf408b86dd11e2)))) (q (q (q (w 0x843a9879f01a2 0x22dc446882f0fe2 0x158c01184ef09e6 0x152401480010c72) (w 0x2f419e806b0a9e 0x1d8a011c02d00be 0x226c3f6811b0042 0x2f419e80231112)) (q (w 0x1ac29e85490a9e 0xb4000863900be 0x29141c640218052 0x9c1c182fb0b36) (w 0x1e3c24580dd0cba 0x150c32987210e8a 0xf8432b89b90e56 0x19ec33c8417095e))) (q (q (w 0x1d8c3cf811b0aee 0xa400086390ea6 0x203440288031002 0x2bdc0ac8021060a) (w 0x8e01684ef0026 0x1ac43a1883908c1 0x105c0fa86e91896 0x2e2c47c405f8a7e)) (q (w 0xf6422e88130c0e 0x46c2bb844b00be 0x203440287fb0ce2 0x258a02fc4ef100e) (w 0x9c088859b0c5a 0x1cbc24583dd099a 0x195c35886530e6a 0x241433d8679045e)))))) (q (q (q (q (q (w 0x17c3ac875b0e96 0x200402080010706 0xa418a880d0ff6 0xe44131871109de) (w 0x200c01188ff071a 0x5640168021060a 0xb6a011c01315ee 0xea40e383ed014a)) (q (w 0x204a013c4630a22 0x183c3038005120e 0x139c4ee880f004e 0x202c2a4804f1dc6) (w 0xc545ab87e30046 0x844018305100e 0x4c00080290082 0xb40ac8af7098e))) (q (q (w 0x5ec0bc81e28043 0x7ac0ca81031d1e 0x5e41e681e28047 0x40c74784e502f6) (w 0x19e43cf86e3032a 0x32e4329858b0cae 0x8400c85610932 0x78a013c0010026)) (q (w 0x328c52a840b01d2 0x13842c583c1199e 0x126465c842911be 0x8400c84930ac2) (w 0x3bf2014c0010026 0x139c014402d8542 0x1c9c0f14027804e 0x14044d98c1f01b2)))) (q (q (q (w 0x32e4014858b0a16 0x6463c85610932 0x19c400080130042 0xf3439940418712) (w 0x158474784e502f6 0x7c09e405f8932 0x1b9400186f10402 0xc6c18c82250d56)) (q (w 0x1fec38885610712 0x5e402f4003901a 0x200400181031d1e 0x165c65c863915ee) (w 0xe0c1c288ff0722 0x195c33c89970f3e 0xa4329858b09ce 0x8400c84991972))) (q (q (w 0x10401380010026 0x1f8c01187e88007 0x19e43cf86e316ae 0xa432984e70cae) (w 0x8400c84991972 0x2bdc02080010026 0x283c4e040038006 0x16ac28984e502a6)) (q (w 0xa42b0869f13ca 0x6424c8cb90b16 0x7e00080130042 0x24147558c790415) (w 0x7ac1e686dd09ca 0x200c0bd81791046 0x158457b837b06f2 0x6465c858b0932))))) (q (q (q (q (w 0x7c42f80010042 0xe00180130ce2 0x124c04a82990611 0x126432986670052) (w 0x400980210032 0x25441e82108047 0xd0c48d40278932 0xb8c4d980228083)) (q (w 0x194c0148af7102e 0x12644ba801f110e 0x400980210032 0x42001c28d0006) (w 0x12a008c04b06b2 0x9d470340138afa 0x2da411b866b0022 0x12c1ac801300ca))) (q (q (w 0x1a7c2d4868a8023 0x31ec34c857b0afe 0x19411b8213038a 0xe54008804b06b2) (w 0x26fa008c04b06b2 0x1a7c1478dd31f76 0x19411b8011007e 0x3fc025801306b2)) (q (w 0x374c7dd8c9d042e 0x4401f869f051e 0x12c1ac8065046e 0x1a7c14786110026) (w 0x10ac0098065007e 0x440258359045a 0x205a008c04b166e 0x3aba009c80b16f2)))) (q (q (q (w 0x3e4c002401f935a 0x127417786548047 0xb2c22684788053 0xbd406f403f872a) (w 0x205a025c31d0636 0xcf446d405f860a 0x220a033c86f1106 0x21fc44387cf1e3e)) (q (w 0x37c2035c87b10ee 0x1f5a052c4331a2a 0x1a746be40bd909e 0x90c31740d18582) (w 0x2f443340d98c66 0x204c04b88a2817b 0x3a680f87ba81bb 0x1207fc2c312f9))) (q (q (w 0x264c5dd410d8c1e 0x4ce4b1833d0263 0x403209ec60f1bdd 0x228a0acc70f0756) (w 0x45c407415d9dba 0x42c3ec416590d6 0x5e63bd84cd10d6 0x626441845510ed)) (q (w 0x76e45180631199 0x132c6888d7102c9 0x5962658a3b099a 0x115444f8d8f114d) (w 0x44451241e58c3a 0xdf2088c3410232 0xd0c53c4119852a 0x79e40b880100be))))))) (q (q (q (q (q (q (w 0x1bba0f5c5bd0825 0xab403141f99c46 0x35426742018116 0x36343e3880909ea) (w 0x197c56a42079002 0x83616e80028417 0x128a108c2d316b5 0x116455742138416)) (q (w 0x88e1bb8002842f 0x1b2a112c2ab0c39 0x10c07d83b70e42 0x52c0a684a905f2) (w 0x2c5436e80e30d9e 0x532021c4f50332 0x10c36e801d0d9e 0x13d408388550332))) (q (q (w 0x13b40fa40438686 0x2071c5750aee 0x3dbc40540fb8b66 0x33b436f422d90ce) (w 0x8be80f84570112 0x208a027c559009d 0x208fc11f0252 0x17bc7b9423b974e)) (q (w 0x1cec35c8a8b050e 0x31a130c1fd0e82 0x33fc1ff826392da 0x9861d88261086e) (w 0x9ec4718fdd0ae9 0x27c04c882284ef 0x14f444182770f66 0x98c0638b8b0312)))) (q (q (q (w 0xffc21580850aca 0x98e000800305de 0x139c13bc9bd110d 0xcc43ac85730236) (w 0x9f65948d1311e2 0x126403b8bd91045 0x103a146c0950ac2 0x1a6434f841f087a)) (q (w 0x13bc13b428f80ee 0xcc43a68d1109ce 0x200c5948d130dba 0x133213bc0850162) (w 0x45c44384ef1f7e 0x220a149c8791006 0xffc2078d0b16c2 0x221c14984ef018e))) (q (q (w 0x21413b887718ea 0x21e4176885f05ba 0x122c1778823051a 0x21ea13bc0030c96) (w 0xc325827715a6 0xa36147853284ef 0xa3413b8077128d 0x1b748188ca684ef)) (q (w 0x200c08b8b29123a 0x21413b80c70ac6 0xc176885f05ba 0x1dc0398a8910f2) (w 0x9f613e880284ef 0x357c130826310fd 0x143d989cb010a 0x25b413e8d3b0132))))) (q (q (q (q (w 0x217c43c82770a7a 0xb74176864d1512 0x3404288810006 0x9de245807300ee) (w 0x9f62b0849917b1 0x27644de8aa71f21 0x35f44af428d8cbe 0xc00080fb1c32)) (q (w 0xa3e4ff8f93053a 0x158c149c32b0001 0x21c11342998856 0x3d6445242b18552) (w 0xb2627784ca856b 0xb563e080871025 0x9e216fc031145d 0x213cc3910542))) (q (q (w 0x181c63342e18932 0x2e0c51e80d885c7 0x299400240d98c0e 0x4176800285cb) (w 0xba61558c0085cf 0xbae00380ad1925 0xbc666e82151db5 0x2b82179cbdd12a9)) (q (w 0x33146688c51006e 0xbe67078b3c85ef 0x219c3eb8a331181 0xbf6638857485f7) (w 0x41c61183431621 0xc262ac8052860b 0xc361d884ef099d 0x14d41ff853d16e5)))) (q (q (q (w 0x2df4299430f8a76 0x1cf447883ff0eb2 0xc3e1878161032e 0xc6a18fc0f50d31) (w 0x13d40d143218686 0x29e30780a68347 0x3260a680c90aed 0x1d642678a1f0aed)) (q (w 0xc8e36e88f10e9a 0x335a192c5491c01 0x8c40ca43278c16 0xca600890008463) (w 0xdf4195ce630001 0xa0b9c173065b 0x407a19ac6970b0e 0x21a2c0891766))) (q (q (w 0x1d6419f43499972 0x39046b9433f8efe 0x6740578fe4869b 0x88e1118d2e86a3) (w 0xd6630183a31d71 0x1a7c48f855910cd 0x35cc437865708b2 0xd6e1ca83310022)) (q (w 0x27b44f983b12029 0x36e443987b106b6 0xb747cb901d10aa 0xe5419882ff0032) (w 0x16dc51d435b8022 0xc643878751099e 0xd6c40b880109ea 0x3dac01a90131f2e)))))) (q (q (q (q (q (w 0xb744af82471afa 0xa44111837b1fc6 0x34bc12b8331010a 0xe5459d901d0032) (w 0x88e17f80111b1a 0x8e41bb858100fd 0xd44111419f833e 0x34bc12b819f053a)) (q (w 0x205a0cfc3951676 0x641d88207840e 0x36e40c987b08447 0x404c050822310aa) (w 0x257c6c68f97202a 0x5840ce807305ba 0x21414a811906f2 0x183430786390032))) (q (q (w 0x180c1d183ce80e7 0x1af40f48699007a 0x8ac03f837701e2 0x21546dc89f281e3) (w 0x218a08cc0191f2e 0x229a0c9c7b10112 0x3d120cec7c50112 0x37040ce83011c4a)) (q (w 0x264c3a88795099e 0x4640c98b810e1e 0x81c0088d8d0032 0xf41d583cf1b6e) (w 0x3c41bd82dd12be 0x441988639017e 0x35cc32f865712f6 0x8ac03f82450472)))) (q (q (q (w 0x3c40d34119872a 0xdec2c38d6081e3 0x95c08c80f10336 0x8e41228073052e) (w 0x25ec6b9807f0cbe 0x183c34e83950662 0x1834511822b0c12 0x14ac05b40738022)) (q (w 0x192c34b40f198ea 0x180457841198a56 0x1534709419b8d32 0x193c0bd819b0d22) (w 0x283c0df81b70232 0x94c1be837901e2 0x1a743078a2300e6 0x67a039c3950022))) (q (q (w 0xe540398b3b12f6 0xae458c807e80e7 0x403982c7057e 0x9b432f8d7480e7) (w 0x35d20cdc01112d6 0x4434c8c7518f6 0x7142a4819d83de 0x2dba0dbc00100e6)) (q (w 0x70c0db8b37141e 0x3dbc40b41b78022 0x7a6116829b10e6 0x1b8c103cadf032d) (w 0x383449b879f1ede 0x13bc29e891f0cf2 0x64106822d03d2 0x6fc0d581b700e6))))) (q (q (q (q (w 0x7a6008836b0662 0x1eec40580871a25 0x1a6429e829b10ce 0xdf41bd827105ba) (w 0x6dc00c81e902c2 0x6fc0d58073000a 0x81a0f4c0110662 0x2f4c40942239ede)) (q (w 0x1b8c1118e530f56 0x8b408d84ef0ec6 0x14f416e837d02c2 0x30c42af896b0bea) (w 0x7a432b86950d2e 0x140db80010032 0x6fc0d580730022 0x2e2c46d41e98662))) (q (q (w 0x3a5c1268e8b11de 0xb7435986fb06f2 0x66457986dd0dbe 0x205c3e28117010e) (w 0xcc41b581e910e6 0x140db80530032 0x6fc0d580730022 0x1f147c388c083d3)) (q (w 0x33cc305803e8447 0x22f408b831d1cfa 0x46c43387bb1176 0x23c435987590446) (w 0x81a01fc0110dba 0x14008803f169a 0x17a43058ff0807f 0x16f45e98915101e)))) (q (q (q (w 0x204417e84ef067e 0x204c4058817126e 0x14f434f803f0f56 0xdf434c8d6f02c2) (w 0xb74150826d04ea 0x7a44e0839516de 0x14c00281ab037e 0x403980110032)) (q (w 0x30ac0e4403f836e 0x2dbc165819d0316 0xdf40db8073072a 0x676000803f0336) (w 0x1f8c07b823517f5 0x52c0a68b170ff6 0x1b4c5048ae91fd6 0x404c3b1875d0dc6))) (q (q (w 0x139c04285731f2e 0xf640268685007a 0x78c14585ab0b5a 0x149c34f89b30f96) (w 0x327412d817b0a96 0x35bc2fa853d0ce2 0x2fc03980050b2e 0x30ac0c581c91b1a)) (q (w 0x46405b865f0b16 0x7cc1b98b3718ea 0x6dc1be816103de 0xde416e819d0662) (w 0x64000803f0336 0xcc4615822d0022 0xde40b082dd033a 0x6dc01f819b06fa))))))))) (q (q (q (q (q (q (q (q (w 0xfe00880190002 0x3a12026cb371bd6 0x1fc56282d10a92 0x676335819b807e) (w 0xe5463d81c51f21 0x1cc0cd81f1060e 0x66e59b819d0d2a 0x39626180e501f9)) (q (w 0x72207ec3630621 0x90c168868d0afe 0x3f403f8ac5047e 0x66c1bd818b01ca) (w 0x35ca072c03f033a 0x396c65240fd966e 0x19ac6088af70317 0x1cc00880e501fa))) (q (q (w 0x144a072c04d007e 0x226a07ec03f00e6 0x219c3dd88bd0402 0x66e26a88511172) (w 0x3014608818b01f9 0x4402680e50d2e 0x2bca072c03f00e6 0x1ef207ecf3b143a)) (q (w 0x1ea43e28fe104fe 0x1f620c5c2d5010e 0x3f474581fd0686 0x203a07ec18b12e2) (w 0x200440988170512 0x1acc4b7419d8f8e 0x3e6436e839503fa 0x62c07e81990542)))) (q (q (q (w 0x30ba07ec011033a 0x19d430c818b8cae 0x1b7436f89051412 0x21ac0cc85bd055a) (w 0x2b7c43987b110de 0x36340ce80fd1b72 0x1cc00c81b3000a 0x218a0dbc01101ca)) (q (w 0x21ac4f983b11742 0x646dc8adf0f9a 0x1cc0db855901ca 0x1acc7dc41e98022) (w 0x6644ab86dd049a 0x56418d41f183fa 0x21c3038703088e 0x2140a4846f1a0a))) (q (q (w 0x144a0a4c1fd03e2 0xd0c42a820185ba 0x23443de87d9010e 0xfc00c81e90292) (w 0x140db855901ca 0x440d98d8d00e6 0x133c5d08a3a8293 0x7f418d870f0ea2)) (q (w 0x40d440781e709ea 0x36340a487c71002 0x1cc00c81b3000a 0x156400880e5007e) (w 0x9fa0a4c1c5036e 0x227c45387d31ce2 0x35ca0dbc8a310c6 0xfc28981e78616))))) (q (q (q (q (w 0x16f417d41e980e6 0x230467988b9117a 0xdf45f1853a840f 0x1d8c371819502c2) (w 0x390c34c42358ae6 0x35cc2c382350a7a 0x524103803f1b82 0x1cc002819d1b1a)) (q (w 0x8d6008801901ca 0x25c11fc563036d 0xb441ca833115e6 0x3f6008819d01fa) (w 0x3f44378927047d 0x1fc6e082dd046a 0x524103803f03d2 0x1cc002819d1b1a))) (q (q (w 0x144c008801901ca 0x96207ec073007e 0x5dc6158123081a 0x141038dc1007e) (w 0x64072814900e6 0x67607e856b0022 0x7a661580e104b1 0x8d63ee810b10dd)) (q (w 0x1f843d48a4b0fb1 0x21ac52587b0847f 0x9b611f810b10e6 0xfc0ce810303d1) (w 0x8d20cec0fd00e6 0x62c0f2426d84da 0x21ac4688f99147e 0x26dc0ae83b1047e)))) (q (q (q (w 0x1d6c504890504da 0x6dc26a85770eba 0x81c07e81af033a 0x37040088019000a) (w 0x3f6039814901ca 0x1f4c0aec6070439 0x1d643d38cff0317 0x36340d787a90aee)) (q (w 0x370407e80050fb2 0x4400c814901ca 0x115c0c5419d80e6 0x6bc07e87a9033a) (w 0x218a0cec0111b1a 0x4422b81b782ba 0x33fc0f4886283cb 0x7942bb87590f4e))) (q (q (w 0x674085886b0f62 0x370407e8005007e 0x1cc00c814901ca 0x446c681af0206) (w 0x67453b8866833b 0x6760a480110032 0x93435f80451299 0x184043837d0d4a)) (q (w 0x202c7c681f102c2 0x741d8889b02ba 0x133c26680d707be 0x1b443a8814b029a) (w 0xc6c386870f0df6 0x223443387d70686 0x230467988b9105e 0x3946e080fd000a)))))) (q (q (q (q (q (w 0x1cc00880190292 0xb8c07e4045833a 0x91c09f807e81af 0x79616b8e8d072a) (w 0x38ac4bf81f50ae5 0x170418d8f8d0e1e 0x28cc1a180930fda 0x209c44e81f10376)) (q (w 0x1edc44f88a71112 0x1406b88071ce2 0x640a480e51b82 0x1140ce80730022) (w 0x25fc06482848377 0x1c3438786fb0da2 0x7c481a83430636 0x3142bb40c983fa))) (q (q (w 0x1c3c368897f029a 0x21c81a83430636 0x27ca062c1fd0192 0x203c46880870086) (w 0x30c0e4817d018a 0x3f4002803f0376 0x640a480e51b82 0x1140ce80730022)) (q (w 0xd0c1008af28087 0x1440788d1012e 0xc6c1a190348187 0x1d4c37187111fd2) (w 0x30c0fe83b1099e 0x3f4002803f0086 0x640a480e51b82 0x10e0ce80730022)))) (q (q (q (w 0x261418d8cff0e05 0x133c3a9874f0e22 0x229a061c1fd0762 0x2942062c34302ba) (w 0x229c2b986790a7a 0x264c4bf879502ba 0x30c062831b0e1e 0x370407e800503fa)) (q (w 0x4400c814901ca 0x6bc022819d00e6 0x17e43b140c58086 0x227c22b85770a26) (w 0x23443de834302ba 0xfc02181af018a 0x5240728dc101fa 0x10e022819d00e6))) (q (q (w 0x6740d780c30315 0x1402187d9008a 0x5240728dc101fa 0x30e03980110032) (w 0x21c3e981e50f51 0x30c3e381f1012e 0x1401f80430fb2 0x10e0ce807301fa)) (q (w 0x200406b8ac310c5 0x1cc00c8dc1000a 0x21ac3e680e50292 0x26da061c0110086) (w 0x1ec40db83b108ae 0x10c43580c3035e 0x370407e819d008a 0x4407280190292))))) (q (q (q (q (w 0x144c0f38c6c8087 0x218c3e58042808b 0x161c4c140c38022 0xffc5c585131ae6) (w 0x1d643d38e871efa 0x6cc43384570aee 0x36e4021803f0322 0x211c04580e50032)) (q (w 0x31606180730022 0x15dc433855906ad 0x32624583ff085a 0x11642ac8b8b10dd) (w 0x324743843310ce 0x1b7c47889850eb2 0x200480f89f3162a 0x36e402180c51b1a))) (q (q (w 0x1f3407288730032 0x1cc00888470116 0x31600887b10186 0x112c09f821100fd) (w 0x1d6416b8577072a 0x3abc49388f110de 0x6bc4338d8d1002 0x211c06180c5038a)) (q (w 0x1cc00880191b72 0x30e02180e5007e 0x1c3c3a88f5b099d 0x181428982dd0632) (w 0xc640ac85b4818b 0x35cc1a682dd0c92 0x91c06283310a26 0xb441ca83310472)))) (q (q (q (w 0x32407d807e8193 0x7140d78dc11b1a 0x1cc07280430186 0x32601f80110032) (w 0x394064807300d9 0x30ac2b2903a81af 0xfc03985b301ae 0xcc411c80c481af)) (q (w 0x1fc16985cf072a 0xfc039801901ae 0x370402180c30022 0x18146f740c381ca) (w 0x10c00880c31b1a 0x30c2ac8b8a8187 0xd6470340c38086 0xfc6b980450cca))) (q (q (w 0x1cc2ac80c301ca 0x15945ae8c2a808b 0x341410c40c582ee 0x202c40888071ca6) (w 0x1f2c26a80c50ffe 0x4401f80731b82 0x39402280c90086 0x64403640438186)) (q (w 0x1cc06480450086 0x2e2c16c404381ca 0xe5400882370436 0xfc4bd8bb7037e) (w 0x92022c04300e6 0x8a2012c04300e6 0x203c409880b0886 0x219c6798ccc80db))))))) (q (q (q (q (q (q (w 0x112c0ca82650dba 0x40c0a280311eaa 0x33ca061c53d02c2 0x1bec3ac82850ae6) (w 0x2140cb86df11e2 0x57c27388e91eaa 0x16d4308806d0186 0x1a5429e818d0c92)) (q (w 0x1400c8e430d32 0x5845db81ab0542 0x9041218025008a 0x46416e8c9d05b2) (w 0x44608804d06f2 0x6fc1ca8073090a 0x10c01f897b0386 0x45c04383d2808b))) (q (q (w 0x30e4338cf30f76 0x2b7c0438f831349 0x3fcc19f8fe0818b 0x1b7c47886fb050a) (w 0x1b406180c5032e 0xe5415080050022 0x228c19f87b680db 0x23c44c28c3f1136)) (q (w 0x31626a81970dbe 0x202c4038443097d 0x182c68280c51026 0x13402283ab00da) (w 0x4400280191822 0x5840d581c30542 0xb641218485004a 0x25ec1ca8073037e)))) (q (q (q (w 0x3d62022c03f0086 0xe54039804500f2 0x116021803f12f6 0x1fc2898377008d) (w 0x9402282d30c4a 0x1cc01f897b072a 0x245419f40258086 0x3f84552404591de)) (q (w 0x45c79d8d050c16 0x11443340478f62 0x11c815811710de 0x182c40740458022) (w 0x2454141894d1a0a 0x1eac409880b067e 0x1a7c00880451002 0xdf412682a1000a))) (q (q (w 0x40ea022c37b05ba 0xdf40228dc70b66 0x6fc0d58bb7004a 0x10c4bd83950386) (w 0x4400c8073007e 0xfe4c986cc804b 0x21bc3e0808b03b5 0x181c22340438856)) (q (w 0x3c4a022c0851a0a 0x158c65140478a92 0x1e632a800080db 0x2ce203fc48b0b0a) (w 0x10c45140c585ba 0x32604486c28087 0x2ca206bc9ad203d 0x2bc47e40e59d32))))) (q (q (q (q (w 0x4662b28d6081fb 0x1e1407e8c5d0001 0x2054c0a9015e 0x2400180fd92be) (w 0x26c3c2400d801a 0x1dc5bd413f8142 0x413e84990172 0x4fc01280b98ac2)) (q (w 0x2e20a4c0a9001a 0x2e6054800d027e 0x3a1c2ba864d1f69 0x7dc4c287591a82) (w 0x35c36f88f111a2 0x21cc08b8b29045e 0x21400182dd05da 0x15644608457116a))) (q (q (w 0x205c2ac8489114e 0xeb40aa41598f8a 0x116415b90270192 0x28244c28f1711b6) (w 0x344c36f83390666 0xbb443981171652 0x229c421800305ba 0x2e445a800102b2)) (q (w 0x4fc3e28149110e 0x2a440b8085001a 0x2cc00687848153 0x2d9a054c0a9015a) (w 0x30463a40ad9f7a 0xfb462a40b98cbe 0x14c1b782390b6e 0x32634385590d3a)))) (q (q (q (w 0x8247c58f810cb1 0x4fc6868e14827f 0x1a74343804d0192 0x192417680fb0ac2) (w 0x1362b180030172 0x2b62e880ad1c29 0x192407d804d0ba6 0x59a026c0030172)) (q (w 0x2b5405640c98302 0x192407d804d0d0a 0x2e2026c0030172 0x3a026c04d0b16) (w 0x2b634e82c10576 0x2e622b8989203d 0x209fcdc3102d 0x194c00041498c9e))) (q (q (w 0x566324800082ab 0x20afc64d0001 0x199400041678cbe 0x60624a800082fb) (w 0x20c5c6390941 0xbb4000418d8c96 0x6de1778000833b 0x20ddca890001)) (q (w 0x2b3c00041c395d6 0x76e2a88000838b 0x20f2cbf30001 0x237c00041e79706) (w 0x7d6613800083d3 0x2100cc330001 0x323c0004211981e 0x87651b80008433)))))) (q (q (q (q (q (w 0x2114cce30001 0x326c00042399976 0x90667a8000847f 0x2121cc990001) (w 0x10a4000424793ae 0x9b6629800084cb 0x2138cd6f0001 0x169c00042759cea)) (q (w 0xa2e749800084ff 0x214ace8f0001 0x50c000422b8456 0xab674880008287) (w 0x215bcc750001 0x3b8c00042b9937a 0x4b60968000857f 0x204ac0950001))) (q (q (w 0x333c00042cb9fc6 0xb567f2800085a3 0x216bcac10001 0x279c00040b7816e) (w 0xbb61f3800085b3 0x2065c0cb0001 0x9c00040c18182 0x13e0278000804f)) (q (w 0x2177c6390001 0x198400042fb869e 0x84e109800085fb 0x2105c20b0001) (w 0x36400040298052 0xa36146800081b3 0x213bc2770001 0x2b2c00041b98372)))) (q (q (q (w 0xc1e6c980008603 0x213ec27d0001 0x3c4000419f833e 0x6026800081e3) (w 0x3f2026cf150f65 0xc2e1be837b04ae 0x52a188c2e11ac1 0x55c30c403f807e)) (q (w 0xe8c63141578c3a 0x218c23387b0867f 0x217c3b188330562 0xa2c01289b50aee) (w 0x2074434854b1366 0x14f42b6844b10c2 0x942b08344869b 0x218c3d882b110be))) (q (q (w 0x2074434846b16e2 0xd16371844b10c2 0x1e9c1a2834d10dd 0x26cc2ba87630eb2) (w 0x14f4400844b0a96 0xfd416c434591d2 0xd1647483451366 0xd141a6c54910cd)) (q (w 0x3e6c278892e868b 0xb8420d8af0869f 0x27c40f4351812a 0x122c0a443578132) (w 0x217c63c801686b3 0xab4145862e86b7 0xd7c010801886bf 0xc4c6b6869502b2))))) (q (q (q (q (w 0xe4a1b0c9b30bfa 0x844c982dd1856 0x21ec37082790e2e 0x21c40142798626) (w 0x171c0fe8c2b050a 0x208437286750ee6 0xcdc35c890510fa 0x1d6c19e8341009a)) (q (w 0x13bc08d829b0ec6 0xc4c002825b04f2 0x7dc5768e8a84f3 0x30ac40b81171eda) (w 0x1a5432b82790f8a 0xaf47dd8273000a 0x184c15082cf059a 0x17f40f781f30626))) (q (q (w 0x9ce1ec85490a7a 0x248c22b82a900c5 0xc72031c8a70f8a 0x1f8416e89fd1e86) (w 0x1c443a881cf0042 0xfec6f187710ede 0x11fc31b85bb07ee 0xc4c1b8888700c6)) (q (w 0x3a2c01288a70762 0x7cc460885d11a2 0x181c189801903de 0x17f45f386050c12) (w 0x10c4225863680c7 0x3dcc2d085ed0b76 0xc5c38689850eda 0x22e41d8802105ba)))) (q (q (q (w 0x1b8445d889b19e6 0x112c2b842798626 0x1c3c2dd897f0c6e 0xaf619e89631262) (w 0x24414385ef1101 0xcdc18e8f730222 0xa6c35c87110ed2 0x46c32b87630eb2)) (q (w 0x21f443a88210d2a 0x96c01082dd057a 0x140fe84ef0a7a 0x26cc2fe8be70c12) (w 0x195c61840918762 0x96e49681118536 0x24443f833d0221 0x94002827904b6))) (q (q (w 0x181c304860500c6 0xc4c00c827317ce 0x153c29e85fd03ce 0x3f62031c9b30a92) (w 0x7840938a3514b2 0xdf4615817b1d9e 0xb7400282a11f76 0x3f5431b86070c12)) (q (w 0xd245f2810301d6 0x2a54156828b06be 0xd84031856105c2 0x7bc0f983131366) (w 0x9c4706854d0bfa 0x158426e40638bfa 0x1824129821e8123 0x152415b40eb83de)))))))) (q (q (q (q (w 0x79e05a80248223 0x7ce18c8ed7062d 0x98c4c385e90e71 0x220400c826110fe) (w 0x184c3af808504fa 0x1ecc22c8d3b1092 0xbec42f89cb013e 0x1dc13b8982813f)) (q (w 0x3d6204fc09f1046 0xe541be8d270656 0x219c48d833118f2 0x140427f84fd10e6) (w 0x9b432b823909ce 0x2a6c2c58349036e 0x158417085350a7a 0x1ec47d680ce843f))) (q (q (w 0x96e22a845710de 0xd3412d8ac90ae9 0xfc4431807700e2 0x7a410e881f0756) (w 0xffc145821f04ca 0x6ec54d83a90a7a 0xb842b081c50a6a 0x162c1a481b70472)) (q (w 0x158442284fc838b 0x24ac437421d85c2 0x2bc40ca86070dba 0xab42da886b0d3e) (w 0x2dc439833f0a46 0x86427381030cae 0x58413681e9043a 0x4a401b84051002)))) (q (q (q (w 0x139429a817b0486 0x2a5201bc2e10ac2 0x15cc2a687631826 0x994273821d10ce) (w 0x5ec0bb82431002 0x87e29e82e10ac2 0x2a4c01c85b50389 0xb8414a827f0ac2)) (q (w 0x207c1958e7e838b 0xd240db81bb038a 0x7140b0821e838b 0x108412d8b08838b) (w 0x25141d4886310ce 0xbc2738219043a 0x9f413283c30792 0xffc0bd83ab0486))) (q (w 0x71404a8535006e 0xb842b083490472 0xb842b08840805f 0x2bc46378a0c806f) (w 0x40c2c5853502c2 0x1584273827d005e 0x219c17084051002 0x716132803709fa))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040031),(1,178),(2,1425454),(5,98967590600839),(6,147),(7,8781460923237484789902),(8,1581239),(9,106394622720041111435591705),(11,29233222134314316329596799643072931737703702249482),(12,14362787926),(13,53337301812014360908795231627752177681),(15,23878314304442856693293078),(16,1458263),(17,1071951828801929262),(18,1753281),(19,131407143469271),(20,15168364691),(22,1071952929722081295),(23,124259243835446),(27,14765711565),(31,11474271161402553188372),(32,36574286124867380446683161),(33,39881505337842623694847602782835703855),(34,596754201993279238681049554959),(35,15101214874),(37,6287829247410280234767445055848454),(38,9150449851753615007760),(39,123709823844559),(41,123160269013145),(42,589326561757607511420547874955),(43,103366957998188231465033759),(45,136901480046743),(47,9150449851754554531870),(49,16174653495),(50,136901547188390),(51,9150666030035837517881),(53,5030631862445970944704155878948920),(54,115462614089882),(55,932332544376094855),(57,14362878127),(60,15168323762),(63,11946188883),(64,123709018022039),(71,132505043869835),(72,118761685926086),(74,14765711562),(79,7084265876919166050368),(82,827011653689239581708784320526),(83,8191291231262276444305),(84,136351187067000),(86,8228058602125911007374),(90,14429839519),(91,16711958738),(92,3579082724898160951313),(93,8892330556458223673479),(94,554652149332885408491537424398),(95,963870386419859607),(96,134155587018973),(97,326709292092690155242562633906518168559647),(98,1950157048633409558),(99,14765605023),(100,34457817331762641699512330),(101,16175194293),(102,15237447501882203758617),(104,1004398935513636999),(105,86448526675474818955157523),(106,12655011432797665943577),(107,23878314304437908421132305),(108,132506990534825),(109,2040021),(110,8855364983772758269967),(111,34456821063449881121734662),(112,113810125013131),(113,1010265461218782103424949829661),(114,3209981194295308443662),(115,136354207522995),(116,86446460892362136071954454),(117,8892366571509669814445),(120,16711958683),(121,8117112381319334723640),(122,130305953980587),(125,181),(126,12013617286),(127,1085466478256726191),(130,113647623771502378138214455),(132,37222603098597377640277616519279640711),(134,16040714286),(136,2040033),(137,122060556353675),(140,945869182117036170),(141,1585333595798208599),(142,1585388572990251095),(143,7932964726946336424000),(145,67102836166825372690341910),(147,999917328266371207),(149,122059616346259),(150,74962256293712114732130454),(152,1400740438512173112),(153,66495384587222947348234278),(155,1085491220020134100),(158,13892968607),(159,9150296712870456139806),(161,1998995),(164,16376414418),(170,16376283314),(171,61146921975065661993044060364001869858),(172,16443531443),(173,9150670554527864299720),(174,16174932127),(175,15235440819),(178,846820507706706249576388157522),(179,2040053),(180,11409809565),(181,71637046089821813603557398),(183,1080951332146298992),(185,14429708427),(186,20106885910746344471050343242298236950),(188,846820506821127387566534443087),(190,2007253),(192,1745107),(193,999899734335545479),(194,36573585126071831024336951),(196,8855365002463449587776),(197,963886882650996851),(198,16443400371),(199,2914918868504595914774),(201,7600878292668978028559),(205,4868347825001918953402195382108247),(206,1499315),(207,1071962825998852248),(209,12618117929805699014681),(210,67103131521886788448935950),(219,1466515),(220,123709487784071),(221,14430060698),(222,14899855507),(225,15168323767),(226,8117535766417780039734),(231,12618009843414642122777),(233,113643491678320666228826199),(236,1441218405574451217),(237,1843413),(238,91819019944070),(239,94018043199622),(240,98416089710726),(241,124804368777350),(242,15168364757),(243,12953444511),(244,14497276102),(245,299615645461887276137289482254),(246,34154552733074675485499430),(248,3800277003004276817934),(249,767611684168065468537604784168),(250,16711885015),(252,7626800098753644282063944331755574),(255,2089335797133173826439968242941962),(256,136905372623048),(257,1040445877024571527),(259,5030631862445970836595770831593519),(261,16711876777),(262,51),(264,14765678746),(265,136903694647468),(267,13577312604387052888081),(268,15168381141),(269,1035927981531660455),(270,15101272279),(272,1035927981531652230),(273,871584749913169861407822020695),(274,13577312604387119996975),(275,8782530966338704686193726175043598),(276,213),(277,1851573),(278,554652149554246349471216975898),(279,31133418915283601272782865),(280,47521665582370969321846107249058136070),(281,1695919),(282,8855256894083166822423),(284,15168364725),(285,1499290),(287,16711958709),(288,122059482529946),(289,1017913580605980726),(291,16711958706),(292,8892402627796626956433),(296,2170465435547780508135207559380998),(300,95669055742090),(303,131951798304880),(306,14497276039),(307,15503909039),(308,8191142586083341181063),(309,71939609662748169109381262),(310,16376414423),(311,1932106369059192911),(312,2040044),(314,16712007864),(318,14429577351),(319,15638126746),(320,11142342363015744405542),(324,36574175471421784959868953),(326,1121517817613091000),(327,1071953480082661518),(329,14899667022),(330,14429667478),(332,1695927),(333,4464634536726975143992),(338,16712073397),(342,15638126793),(343,960738189015586725194300145681),(344,1072086299601892661338254336017),(345,71939277616853991556767886),(346,62870562857093628412641416),(347,2040028),(348,16711876792),(351,14899970195),(356,12618117935304398225478),(357,11745427610),(360,1040450275608527052),(362,10335895686),(363,12282314906),(364,16712007896),(365,71939277598836844201033870),(367,8781650092566124880007),(368,1761491),(369,1974479),(370,932338592696614958),(371,183),(372,34155991763778153507987503),(373,1035941725963935883),(374,15168430261),(375,115),(376,74962256325246109491781767),(377,34155733468823776118898735),(379,589329282504820464735093113000),(380,69521425955105635693109454),(382,136904366006482),(383,1949911),(384,122060287959190),(386,4464359791307088150553),(387,15101206735),(388,14966702233),(389,11745312902),(390,103367622153040725921095702),(391,67103131058016026829774862),(392,999917328601923722),(394,14965915678),(399,120960105144491),(400,11437526291493953937430),(401,5821640882809749832906627359629334),(402,15101149338),(403,1044962121573064870),(404,1117026864114180248),(405,14429806731),(406,14429667467),(410,16644800723),(415,1117015867454496920),(418,8154402232967904018479),(420,15168364722),(423,29319661219454987001913369),(424,999920077985423566),(426,8781650092016235233422),(427,6715330995445109481526),(428,16376414291),(429,16071133827032183476529744100741744272034751615313920695386122),(451,30225396227354094496661532),(463,4169401060405050687558),(464,14794739153262386675778),(475,12027736546106405347334),(514,14765670559),(544,936862535504150670),(561,8781686130709462900941),(563,116562259992721),(564,1121520016837697739),(582,9150593966943838666809),(587,111611974221965),(608,34156139337732942140547119),(618,1080987069696835665),(639,136903762043084),(640,119311441690777),(641,123709890961623),(648,123709622419609),(673,30226576963107594317611036),(692,569517102945257196904988704902),(695,226503757856816),(700,11745337483),(709,1884387),(728,5030631862748276263157399928823974),(752,36574286196931570010882095),(764,1950157048700657686),(778,86744892178375571109584952),(799,222109201236019),(802,7600923328665922953231),(848,14351864145614343323654),(849,589328980125787104887958765739),(851,19948530528354027813552134),(854,14942159955973048975366),(856,15089887040847405711394),(857,3449143),(858,4169450593402942357552),(859,3514655),(860,3547439),(864,10552357352159087607822),(871,3449113),(872,3514649),(873,3547417),(875,188022327369750),(880,9150593972441799458873),(881,3547423),(883,62871559003796005113151628),(884,14499591248083033849922),(889,1950120765420929071),(895,15973753047),(898,1020135438933372122259253633049),(900,170980568432728),(904,3547447),(906,80273610948675),(911,4169432579004432842800),(918,15052993570294320398402),(921,711649014735487006),(927,3514703),(932,968389930576674995),(933,3383639),(934,3449175),(936,3514711),(938,1585329197751664719),(943,1080969473349263407),(946,1080944184179867760),(947,1585320400987488281),(948,3383655),(950,3481959),(956,1441187618644992029),(961,4169450606599229603919),(962,1116972981198831736),(966,188030850195478),(979,3383631),(983,1121528809910419486),(988,14899822749),(997,1892559),(1010,98968060395688),(1036,801725405866311814),(1039,819735405792378934),(1041,864771402066083904),(1044,84672194363526),(1045,65289410679054060817121415),(1050,1728659),(1052,1441187618577784849),(1054,14765629643),(1065,122059884830874),(1074,4464404830053416173606),(1138,122601989398551),(1139,12322934001327489499206),(1140,14832836817),(1144,3383583),(1145,11437274089914821189654),(1147,9150621011627119288416),(1148,74962293218733706215817416),(1149,11946811531),(1151,3547457),(1153,2398328957551734112270),(1154,3449209),(1155,36574175471422335386845231),(1159,9150593986187708997784),(1161,2398328957002448101393),(1162,3383599),(1164,130871901818182681642713110),(1166,3210102802481504575502),(1167,4464634536726706651192),(1168,13872496542763753201752),(1171,34155733468823774910734358),(1172,3088695),(1174,9150512907648506642489),(1175,157786428866640),(1176,36573843430029008950460454),(1177,36574286196931022469922886),(1178,1071952930192629899),(1181,4464634531777360625712),(1182,3579064711049407315990),(1184,74962256325246109491986630),(1188,289712427268365146958739079202),(1189,1949921),(1190,11142297321521979711530),(1192,34156139369243293977493518),(1194,1441214007528063023),(1196,1585329197751664657),(1200,1040450275608510671),(1201,11437526296992653131814),(1203,1771099123350428139534),(1204,1288059732078305294),(1208,1771099121151404851214),(1212,2398346971950243561486),(1213,106115288629401),(1215,3514721),(1216,34155733486838174628380719),(1218,3481935),(1222,13893214362),(1224,123709286916303),(1225,3383607),(1226,36574286156372784414244886),(1229,11843201539279130247199),(1231,1544765462205054998),(1233,2810143),(1235,3088727),(1236,2547999),(1239,2810191),(1241,1810632),(1242,9150593984536427307062),(1243,3579064714900986707990),(1247,1392779),(1251,122056462221454),(1255,999895335215218827),(1256,932341340804694166),(1257,14899863727),(1258,132504104665263),(1262,15503990991),(1263,3579064711052628934670),(1266,15503966383),(1270,1085494517078286505),(1271,2941271),(1273,3247018808625449869326),(1274,111225344855148633803726895),(1275,968389382498336903),(1277,2398328957551734079502),(1278,116560246309013),(1279,1071953480082661515),(1281,1499283),(1284,3481969),(1290,1116998273120780461),(1291,1035929631336022183),(1297,16040878255),(1300,13872496542762679066649),(1302,1116998267818156087),(1306,1116976274834137143),(1309,8486430102296889712670),(1310,132505379938511),(1311,13872496542762075086873),(1312,13208332681418425950255),(1316,11806461178466844139537),(1322,122059885199560),(1325,2398346976349900914710),(1329,1040449725315334286),(1334,1802349),(1336,11946770591),(1343,16040878287),(1349,3449191),(1353,999917328870465671),(1354,8191349782456284315798),(1357,122059885224090),(1359,134704738697353),(1368,9187577558973267247304),(1374,136905573728361),(1375,136905573081145),(1377,31133086873890275574669337),(1382,12322780866295170981919),(1385,1999073),(1387,999917328870744214),(1388,2398328961401300058134),(1390,6715263390866586460175),(1391,6715398548333900587023),(1393,3247018815222519644182),(1400,999920077649854668),(1401,2066283061724846407694),(1403,1458335),(1404,34155733486843123370377286),(1408,3579064710499651502097),(1410,1040449725517127830),(1411,8781650092566124912779),(1417,2066283061724846440470),(1427,235860076011608),(1428,1288077325875011598),(1430,68009973379528992255787142),(1431,4169401058206027432006),(1435,16712081601),(1439,1585329197751697487),(1440,2914918868503522131982),(1446,1288077325875011610),(1448,16174997711),(1449,13208413754460270772294),(1451,1458333),(1453,1085494517749383337),(1456,134156593627341),(1464,132505379938449),(1466,3579082724901046706193),(1469,122059885199499),(1472,11437373169657520209951),(1474,100949475365906288218857546),(1477,16175128798),(1494,13577312603837364265008),(1498,12618009843415447429145),(1501,1855604000876593208),(1502,1544855626588028984),(1508,136903761952921),(1509,710650429112027053534472577049),(1510,136903963279560),(1516,999917328870269063),(1519,827042477460455760500823244872),(1526,8892402627796627103889),(1539,16376365165),(1540,1071983720075436198),(1550,1998941),(1553,1288059732078313497),(1554,130307027779789),(1557,1392799),(1558,999914029798981786),(1562,6715326495144419672203),(1563,123709958062288),(1564,1044962122311327951),(1565,116009685147786),(1570,569517707961641409315949715604),(1571,8191322730068435910791),(1572,1117022464725639347),(1578,1999048),(1580,121510599155912),(1583,1585333595798167632),(1584,1040449725315375251),(1587,1949903),(1593,4169432588351825109009),(1596,1116998272919207993),(1602,122105197422654854925770786),(1604,819754099772031030),(1605,1392797),(1611,7637771781922016583734),(1617,122059885183130),(1619,8486466157489234174016),(1620,4827785482278861670450123736801302),(1626,98416425255046),(1627,1071970524324905102),(1630,1040450275608486038),(1634,1040455773166624934),(1635,1040450824827379878),(1636,1697887849535651862),(1646,1071983720074961031),(1651,13577312604388730609711),(1652,963870386017198219),(1657,8486511180284925698087),(1660,1049465171377447046),(1661,1035947225669755014),(1666,927828394320977935),(1672,12617969311018801094687),(1673,3209985700644520189966),(1677,1013429227600077003),(1683,7121253958802984001682),(1684,8781460923787441963176),(1686,1071953480082866331),(1688,130853696299181),(1692,824256600088977543),(1694,4169432579004432842769),(1695,14899822739),(1699,1071983720074371111),(1701,134156459008138),(1712,999914579822854282),(1716,9187577550176100221080),(1718,16175194339),(1721,16376529068),(1724,549710667370013839713662861458),(1727,6494042137350181625991),(1728,788223404620783751),(1734,963870386419859479),(1736,111225640025577860217970735),(1746,7464540800160039567491540285898769),(1750,122060556353693),(1754,1085495067505451184),(1757,1117024664621293736),(1759,1117015863091470423),(1760,1117015867252736089),(1762,7896134288640320413774),(1764,616567892525618061064776859854),(1770,238046347968526),(1772,96217603432582),(1773,8855364996965891448886),(1775,7600878300365559554063),(1783,1949855),(1785,8191291231260732743815),(1793,614090803816416128954730102918),(1794,1080995317645164591),(1795,1933537),(1796,8302034751047991951563),(1798,16175038637),(1809,9150548930945954291766),(1810,13872496542763753201720),(1813,123615100178952994481725446),(1822,8560311685525890449543),(1835,1860035030454681622),(1838,100617327558790),(1840,122608969900166),(1846,98967590625448),(1848,8486430115490425069607),(1849,8523373161384681005198),(1861,9150620988537844391975),(1873,1441214007528095791),(1874,2398346975798534291481),(1879,1288072927291629590),(1880,2398328957001978265617),(1881,100949106403997718168084494),(1882,824252750724522122),(1885,34154552728568326877552662),(1886,549710667370013839715072196760),(1888,8781442908838773768327),(1889,614085967522769794793001386134),(1904,3579082724898160984081),(1906,8523395675534191108231),(1923,355821206282387470),(1924,8302034753247350784207),(1926,10884029392041627942946),(1929,123709823795354),(1930,9150404794861318774800),(1931,16175055023),(1933,549711876111320920978712944654),(1944,87421510402190),(1945,1801504180029521972),(1946,122406174417886809864421391),(1949,1771099123350428106766),(1954,8486466127797655748697),(1958,8302034753246813847705),(1960,11142189240628413808657),(1966,10588822942266880737311),(1968,55012581810496695578968118),(1975,3209985700644520189978),(1977,108202661326189092844003375),(1978,8892402596457726746766),(1981,13023946287331674546193),(1982,122607760752670),(1990,2066283055127776673814),(1991,3210026235790281293849),(1993,1071952930192629902),(1997,10551929466763308425241),(2001,1080962878159519856),(2004,1000285777286429105597358293021),(2006,1085466478256726161),(2028,11807033199947460124720),(2030,106691651544554202632413198),(2032,8486322008206566809616),(2036,10551893424772149927961),(2038,96218744242310),(2041,8855473083357954695207),(2042,2398324453952576544793),(2043,34155069282441684479819793),(2045,594269252609454745176567570470),(2046,31132754692872166214721561),(2056,1292580927314640918),(2058,569517102317950776764696772622),(2059,4178567610929197779327296697917471),(2060,1914073827399778318),(2063,1288072926217814033),(2064,500915584819723041118006952914951292125218),(2066,616567892931446430686386995406),(2075,616559731316969845451484725416),(2078,7084369463005371957271),(2082,8892398118700247040206)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568373 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc0e289f715e1 0x207a01bc56105c2 0x14d403d8037057e 0xde1708561012a) (w 0x249c42341c59366 0x78c4008a931c7a 0xc4210fc17b02ee 0xbc095821f065a)) (q (w 0x139c431850310ce 0xe8c54a8103055a 0xb842b08037038a 0x2fb41ad41c590de) (w 0x2dd40cc80610f62 0x140408187cd032a 0x107413f829509fe 0x207443483ff0a5a))) (q (q (w 0x1b8c47f88e910c2 0x219c2b987630da6 0xdc29e84e70a06 0x35b46f7880110c6) (w 0x211a10fc1c5005e 0x2a4c3d88ddf1eea 0x78c770819704fa 0x6ec69f8b7b02c2)) (q (w 0x35b46f78801043e 0xb842b08863038a 0x15cc3b186e3005e 0x14f4273850310ce) (w 0x4bc36041c5806e 0x103414a81e30206 0x1d8c371802f0a5a 0x139c28188670ae6)))) (q (q (q (w 0x2140e280370a7a 0x5c4400412f84fa 0x584583819703c6 0x21413e812f0376) (w 0x23a401785610566 0x219c2b987630dc6 0xdc29e84e70a06 0xbc0e28a7f038a)) (q (w 0x162c1e089b2825f 0xdc09781e9005e 0xde6e2889a805f 0x2062097c565138d) (w 0x3b401880ab196a 0x7164d3867a82e3 0x7a604e84670881 0x3d3210fc1811321))) (q (q (w 0x87c2208529080e 0xc401c8563017e 0x96e14c80ed028a 0x1a5a130c18108cd) (w 0x14a40018263831a 0x98413bc44104e7 0x3b40a280310072 0x940e642618532)) (q (w 0x14ac078833484f3 0x153c13c427f8b16 0x10e413f853704f3 0xe413b860b0ac6) (w 0x96c07681450062 0xb84130829918ce 0x1ed47f0804a8063 0x1456f80870126))))) (q (q (q (q (w 0x1102025c05d05d6 0x12444c8805d9c12 0x3b459641458ace 0x13640d0814484b7) (w 0x221a0a2c03109a6 0x3f643e7885f01aa 0x1d4c0d988ff0ebe 0x11a426681b10316)) (q (w 0x181c02e84e7096a 0x37cc16f8441000a 0x96c05880390242 0x122c08181450032) (w 0x87c018856b01da 0x83418c405d8532 0x370409182068163 0x30b447483f50d0a))) (q (q (w 0x6401c81210882 0xdec17082d5031a 0x15ac29b805d0206 0x183c00286070062) (w 0xa641398cb70c16 0x88c48c87628073 0x48c4da84ef1d16 0x51600c85370a7a)) (q (w 0x1b8445e81ed10f5 0x1a240a2886719e6 0x54416e818d0ebe 0x2bdc0d581a902a6) (w 0x17407681030282 0x1430380310ad6 0x9cc65b860b0c1e 0xb8401c80070532)))) (q (q (q (w 0xc201cc03102e2 0x35e2018c03902ee 0x42c190403989fe 0x3b632b814880bb) (w 0x67a0a0c26700e5 0x27540a080eb12f6 0x3ae0088609058e 0xc42039c2ff00e5)) (q (w 0x1a740e4857902da 0x506039860f03ce 0xe54285815109c1 0x341708d27034a) (w 0x135434e80fb0006 0x50440587bb0112 0x3ac039860f1136 0x3324712414183ce))) (q (q (w 0xb7432b848d1182 0xc170826d016e 0x6fc16287d7020e 0x183445c8a230282) (w 0x202c07588bd00e6 0x94008886703ce 0x3ae3708b8080e7 0x222a0a0c6571451)) (q (w 0xa644308295123a 0x2b3408181611112 0x1adc39f8199032e 0xe6c1cc83970dfa) (w 0x22340b08046828b 0xc9c44484551e0e 0xb8430e86190b76 0x7c444741718bd2)))))) (q (q (q (q (q (w 0x7dc141878d02e2 0x282436e874d050a 0xa6443081970dbe 0x5847838889028a) (w 0x223c13e8a6282e3 0x7f438a81031116 0x21840bd8171123a 0x3c1c444800d0532)) (q (w 0xa141cd839702c2 0xa0c126837d028a 0x45c3c64145828a 0x158401241719116) (w 0xc465e418b9716 0xfac730419f92c2 0x27b45ad829d006a 0x3fc0318d290412))) (q (q (w 0x2794302800301f6 0x363404b8af2806b 0x1594184880518f2 0xb745c585610002) (w 0x222401a80050006 0xd63e5818b0626 0x22320c5c2c91115 0x1ed20d0c7d1035a)) (q (w 0x22422585bb0492 0x1db421b84310b3a 0x45c3c6874f130a 0x222c1ce8399072e) (w 0x20120d2c035111e 0x6bc43a41ab9bde 0x1ed40d487d10676 0x10dc566808b100a)))) (q (q (q (w 0x168c3b7873f0732 0xe5c1ce884b03fa 0x6aa0d7c035111e 0x69630482ff034a) (w 0x18c0598ec10015 0xc07d80fd01fe 0x222418982eb0c12 0x21d2005c035034a)) (q (w 0x9d41698897067a 0x28f41d485db0c6a 0x181c06c82290bf6 0x1f9419881af1112) (w 0x3ec16e8063062e 0x168c3b887110006 0x223c005884b03fa 0x2e1ce8397006a))) (q (q (w 0x62a01ac8e50d3d 0xe5c4738889025a 0x225c449839b0732 0x4b65a9889681b3) (w 0xc6408180d90069 0x2c4c987a70e96 0x19c419e856f05ba 0x2c44988750556)) (q (w 0x9d481b82d8806b 0x31542a681ef0ba2 0x225c0b382b71ae6 0xc07d8313006a) (w 0x59c55e40358016 0x17a444b83310c32 0x1dfc4a68963062e 0x1dc43b486b90e22))))) (q (q (q (q (w 0xd444781fd0b46 0x21d4155839d072e 0xc16e800b1126 0xe741cb8a40806b) (w 0x212c01a889081b3 0x2d4c3798770806b 0x2c449839d072e 0x2afc18b418b867a)) (q (w 0x17a416e861902ce 0x1c443bf894d0006 0x1dc43b488970d72 0xaac0fe80d90316) (w 0x62e448800b1126 0x40c0d48ebb0fa1 0x21404581a70f6a 0x22320d2c00b1126))) (q (q (w 0x85c4fa87b50362 0x1ae43bf82830bd2 0x69421b87410f4e 0xaac1cc839702ee) (w 0x5120d2c00b1126 0xb740d28805012e 0x2c44982ab0006 0x223c30588891122)) (q (w 0x212c43a869d0316 0x6cc4464035806a 0xe5c56688e7100a 0x2be444641458732) (w 0xb4429e854909ce 0x223c013854b0a9a 0x2a2c1cc839701b2 0x2c44981450e76)))) (q (q (q (w 0x24cc2738300804f 0x2dc32b8103112e 0xb74170826d063a 0x3643b887110006) (w 0x182c447858b03fa 0x1a7401280271112 0x2c449839d072e 0xd44258c67004f)) (q (w 0x20146c6818e81b3 0xe641cb85650612 0x9c34f41459096 0x212c06c8889028a) (w 0xbfa06cc0350626 0x212c01a80d9004e 0x13bc0d08804804f 0xe5c26581710346))) (q (q (w 0x1c5201ac88b0736 0xc4c175802904ca 0xb6a06cc58b004e 0x86438a80b30792) (w 0xc4c2c582eb0052 0x3642b380270c1e 0x1db405b812c81b3 0xc42c586d70e9e)) (q (w 0xe741cb89d10206 0x222c0058893111e 0xd2096c02701b2 0x51644b8b5313de) (w 0x9a096c1770259 0x2d4c44b800113a6 0x20140b8874f0eda 0xe741cb80d9025a))))))) (q (q (q (q (q (q (w 0x3660058893111e 0x3af418082f90101 0xc4c001821d05c2 0x2062ad8027016a) (w 0x4b62c5816704d9 0x1cec5458b53112e 0xe5c040888d11ce 0x224c447839d0732)) (q (w 0x20606c88890016 0x14f42a4839f1119 0x5120b8c399072e 0xe741cb8171056e) (w 0x2224447800b1126 0x26fa040c08101b2 0x36601380fd1fda 0x223401a89af11cd))) (q (q (w 0xe5c6b0894b0ac2 0x222400588930732 0xa7c0428b40806b 0x5840bb8377100a) (w 0x854178815f006a 0xe5c44b80d9000e 0x1f2c444860d0732 0x1a7a005c00b004e)) (q (w 0x3400580358002 0x9c040860d0006 0x2c17388608017 0x9e2ae8c368017) (w 0x1b8c1c8802d0331 0xaec6bf402d91fe 0x3660bb8c468103 0x1f1a0a2c13500dd)))) (q (q (q (w 0x1acc05840138026 0x78403d8a548163 0x2b5c27280ef079a 0x158400182e1052a) (w 0x3be41a807880f7 0x14f42a4811b1179 0x236c02088bc82e3 0x14f427385090a06)) (q (w 0x62e49486788083 0x112c4c885751179 0x6960df87c08343 0x9420d3c1fd00b9) (w 0x2c35641ab8016 0x6ce0058542835f 0x1cb2104c00b0741 0x2c37442158016))) (q (q (w 0x87e00586a08433 0x38aa0ffc00b03fd 0x2c79a42498016 0x96e00586a684a3) (w 0x89a06fc00b01bd 0x2c0ba42278016 0x5e005801682eb 0x38a00dc00b0035)) (q (w 0x2c15840e38016 0x2e005823084c3 0xcb2118c00d0ec9 0xa52118c23104be) (w 0x2c040d2426784be 0x99427381b9117a 0x69617089f71146 0x7d434b817d1d85))))) (q (q (q (q (w 0x15842b685730a7a 0x8c413284e705c2 0x9cc10e88bc84e7 0x1f7461188f10eb2) (w 0x994008886f034a 0x87413241a58462 0x50446d42738462 0x15cc29e81f50d2e)) (q (w 0x24143ac8273117a 0x6543ee86dd11e2 0x139c0d281030252 0x8c4008886f04ca) (w 0x5dc409414182c2 0x17e40aa41418282 0x15cc0aac6570ec6 0x22f446d83430082))) (q (q (w 0x316428180390fba 0x40c09481350a7a 0xa5429a8a9b09ce 0x50417082650a76) (w 0x4443782310012 0x1840ca40098ac2 0x1b8c369801712d2 0x15cc51a876311fe)) (q (w 0x14f401c886f0fba 0x2a6c08181390252 0x20ec46282950a6a 0x139c00682e10ac2) (w 0x15ca01cc19104ca 0x1b3c3ac814b030e 0x3a9461186dd11e2 0xcba020c33b020e)))) (q (q (q (w 0x3e8a0a0c19d0272 0x1415d82c10472 0x108406e81090b16 0xd4452a87c11e36) (w 0xeac1e68b010a9a 0x14044fb84e51146 0x1043ee81270252 0xe40b0816d0fea)) (q (w 0x22f400488830322 0x21bc13284e704fa 0x15841708a930282 0xe406c88128073) (w 0x1d9201cc56104fa 0x10601c800d02e6 0x63c06cc30b0009 0x4ec28080910756))) (q (q (w 0xb5c45180411026 0x40c19583ff081a 0x99c3b2853b1536 0xb842b0803904be) (w 0xb840238039801a 0x21bc51a80b08083 0x6e409c86dd0a0a 0x58412f819504ca)) (q (w 0xe400488830082 0x5bc02340098206 0xb840048813026a 0x87418040098072) (w 0x262b080390012 0xe601d80330881 0x29201dc55d1e11 0x13c456140418856)))))) (q (q (q (q (q (w 0x2962b083108123 0x37608b90111699 0x10342b185490a6d 0x81c6df81228213) (w 0x23a422041279b1a 0x30c405413599f6 0xfbc34240c3800a 0x112c11184411562)) (q (w 0x205a09cc5750236 0x1a144da84ef022e 0xeac67c84cb09a2 0x369440741418032) (w 0x2ca20b7c8130f56 0x5bc08b8b4d0096 0x30b41a283f50d0a 0x1d2c50481410882))) (q (q (w 0x1d643ae86e30e22 0x840c681390ec6 0xb8400c81350186 0x8cc002800705de) (w 0x14dc29e848b0c0e 0x38414c8cb70c16 0x10342b1853b0062 0x10342b185370a92)) (q (w 0x15a450a8d728097 0x72c010818d13fa 0x6fc09341398032 0x6429d81810272) (w 0x14dc2a785490376 0x3840f48cf905b2 0x182c0188181026a 0x6ec65b853b0a6e)))) (q (q (q (w 0x1c2b1804b011e 0x8cc0028299081a 0x23e20681ba8097 0x12c055809d04f1) (w 0x158c29b808f0212 0x1d6a025c17b081a 0xb8429a408f8162 0x2ae32b8358813b)) (q (w 0x34c267801d0015 0x1b4435b8751029a 0x2e0838b810e1e 0x9200ec455061d) (w 0x13bc49740e185fe 0x49e2258bca8213 0x4d62b08ad70751 0x27da09cc2970009))) (q (q (w 0x40c03d41418252 0x15cc0aa829a82df 0x105c1048f3282ab 0x19ec07c80f707d2) (w 0x5342bb8573147e 0x1b444bf87950296 0xb7418c870f1326 0x13ec1a1800305de)) (q (w 0x15840008dc081ef 0x5ce129800481f3 0xadc16c85d11365 0xc7416e807e831f) (w 0x3e203fc1fd1ee6 0x105c0d940f98ab2 0x3e6c093834e8323 0x1d6424580cc824f))))) (q (q (q (q (w 0x1c12066c57302aa 0x26dc3a581a58896 0x6e61d8869d061a 0x32220ddc02510bd) (w 0x1a7407f89ed1a62 0x49e34e8126837f 0x27cc042828f0325 0x1407f81bf0756)) (q (w 0x218c00c869d024e 0xa3a07fc5610376 0x1404280ad815a 0x3fdc0ba81990f62) (w 0x49e434869d0c2a 0x21bc0dc80ff10d5 0x940dd8c79024e 0x3df443180fb0006))) (q (q (w 0x6417780f910e6 0x15842b28d8d0ac6 0x5fc01f40ff85ce 0x3e3c7b783190016) (w 0x9416e8c79110e 0x2e00c88430006 0x2ed451f84b30191 0x1b443a887950296)) (q (w 0xc64030870f1326 0xc16e830515e6 0x3e40058343019a 0x15946c6801905de) (w 0x2e07f82e70ac2 0x14f416e81310631 0x205c1a180cd0006 0x6407c80ff0016)))) (q (q (q (w 0xb9c2b085651b1a 0xfe1a180b08017 0x21400280fb0159 0x1b740748b291d5e) (w 0x158c44d869d007e 0x219c46085651016 0x642b28d8d0016 0x2e2ac856105ce)) (q (w 0xc2a01fc5630fa5 0x143d482cb01a2 0x2bcc0b080970112 0x1f3463c8d8d1ede) (w 0x1f1c00182dd033a 0x159400585610faa 0x1584012800b007e 0x60417e400b8002))) (q (q (w 0x1adc38b8016807f 0x7dc18d40178da2 0x64c759402d805a 0x95c4df40898f62) (w 0x6bc64240c98f0a 0x75c0ea8286819b 0x1a74388802c81f3 0x3fe11787c4805b)) (q (w 0x205c02f84ef01e5 0x2cfc08d88a681e7 0xb43a9830c824f 0x70c29782d68263) (w 0x34e450181e303be 0x2c029819d11f6 0x2e660e80b882ff 0x39b2056c69d0159)))))))) (q (q (q (q (q (q (q (w 0xa742d882530586 0x2e40fb8159053e 0x2a405687c501ae 0x14c34e89b509de) (w 0x158400c85630016 0xc16e80fb02fe 0x115c084901e8153 0x67643987b10213)) (q (w 0x35c0ac8d47136d 0x1a743e280b908ae 0x55205cc00305ba 0x643d98f15183a) (w 0xc0af81590ac2 0x133c1d58ca881af 0x3c54016875301ae 0x67405c81090f66))) (q (q (w 0x6400580530d3a 0x2a6054817f0ac2 0x2e605680a11ec1 0x2b4050809b01f9) (w 0x2c02980a90137 0x2eea054c00301f6 0x264c2b980ad8a7a 0x13bc01683190ec6)) (q (w 0x21dc4538863125a 0x158c00580530152 0xb740bf85610032 0xe0c7d440a98006) (w 0x96c0d781d9055e 0x1d8c20188ff043e 0x115c5808c5f13be 0x21b405c87b10326)))) (q (q (q (w 0x21a440e89b510e6 0x45c08a885f10c6 0xc0db80a9021e 0x158c005805301f6) (w 0x2a62b0817f0032 0xe1441c8f0d03e5 0x1f8c47f87110606 0x14f42a78763030a)) (q (w 0x115c0798c5f123e 0xc16e809b0f56 0x17c18a84ef01f6 0x1fec40188171002) (w 0x14c13d80a9101a 0x642cb85650016 0x3a2054c17f0ac2 0x3ec00186dd0136))) (q (q (w 0x219c37088e50162 0x2a405cc80b1136 0x15942b1800b00a6 0x34b416a40a982fe) (w 0x24d47c982bb0142 0x2c029869d04a6 0x2a600080a88143 0x1e9c22b875918bd)) (q (w 0x90a044c0890f62 0x322416080d113fe 0x224050858b05da 0x14c34e887310d6) (w 0x5fc00c85630016 0x2342044c0a90ac2 0x3c5409840a181fe 0x28408487bd0f66))))) (q (q (q (q (w 0x26c2b08019022e 0x2242c582ed0006 0x5fc054800b00a6 0x133405586788113) (w 0xb42c587530f3e 0x218c49684ef022e 0x14c0448877114e 0x2a400c85630016)) (q (w 0x302016c17f0ac2 0x115c48f80f30cae 0x3ec001809b0f56 0x17c18a84ef0b16) (w 0x2c029802d102e 0x158405480190aca 0x2c02980b902fe 0x40bf85650ac6))) (q (q (w 0x2e7ae8b288003 0x15642b080250001 0xb60ee8cc48003 0x18ca029c1a30f9d) (w 0xb842a7904506a2 0x434f40898002 0x2860008b8a8137 0x2c2054c00113c9)) (q (w 0x1d5403d875b0206 0x754140883a8157 0x78c22582de8173 0x182c0b08c61127a) (w 0x4081819f09ce 0x151c28182d08183 0x346c04a40d18a8a 0x3460cf80d101af)))) (q (q (q (w 0x3c5a053c001014d 0x376c62f40e98002 0x1e408981e081e7 0x400e40798002) (w 0x1e0c2f38b2e803b 0xc343aa88cc81ff 0x3e4113410989de 0x3a400240f98d72)) (q (w 0x44e536895081d3 0x4092098c1f5031d 0x4170816703ea 0x59c0fa8dc882ab) (w 0x120bfc00105c2 0x78c016407380e6 0x1d8c0428dd4805b 0x14f425d85731ce6))) (q (q (w 0x139c02580c1013a 0xb845828103033e 0xbd406f40c18002 0x7f4049831d0636) (w 0x6540cc806180c2 0x68a049c6e30e22 0x1c440d340df838a 0x427241858ea6)) (q (w 0x66600085828327 0x14ea0cec001088d 0x429941a78002 0x6e60008534835f) (w 0x2bc20ddc0011525 0x461241bf8002 0x71600082408387 0x328a0e5c00114a9)))))) (q (q (q (q (q (w 0x46bc41d58002 0x7760008dac83b3 0x2f620f0c0011ac1 0x477241e98002) (w 0x82600082be83e7 0x48a10ec0011d85 0x442941238002 0x88e00089ce843f)) (q (w 0x1a8a113c0011d79 0x4822422f8002 0x4ae000812a8463 0x6f20b5c00102d5) (w 0x414941bd8002 0x2ee00080ba8473 0x1520c1c0010305 0x41aa40558002))) (q (q (w 0x94e00082688483 0xbe212dc00104d5 0x4187425f8002 0x116000804484cf) (w 0x1ee2134c0010645 0x456b426b8002 0x6000809c84e7 0x2765da81790fa5)) (q (w 0x120f1c1e31c05 0x9ec10d4205840a 0x88613d82208437 0x12059c0b30009) (w 0x9ec12c40af815e 0x95e12b800484b3 0x285a13ac2910009 0x349c002427784f6)))) (q (q (q (w 0x9fe6ec800484f3 0x12111c2230009 0x9ec11740a98152 0x3e0078004845f) (w 0x12142cd810009 0x60c00242338466 0x15613d80548307 0x12129c2530009)) (q (w 0x9ec17b413d827a 0xa3e13d82b48517 0x120cdc27b0335 0x2d400242919fda) (w 0x79e0f38004816b 0x30a040c0810009 0x32400240c384f6 0x1605380048193))) (q (q (w 0x16f433d826f0f39 0x135469e87ba814f 0x1f5c6e080de84df 0x37e13781a91152) (w 0xada029cca700a5 0x122c0d7426f8a7a 0x9ee24581b8835f 0xa4e4d9898d1799)) (q (w 0x9c429e85f50981 0x17ac2194271856e 0x3d4410b808b08b2 0x204c1388806842f) (w 0x253214bc8031016 0x91a127c24f0546 0x9bc2b9429985ba 0x87c07a8c4884df))))) (q (q (q (q (w 0x5b41358b570a9e 0x9ac2a7831e81eb 0x434172800e84d7 0xa4407e80ee801f) (w 0x7840c68d7281df 0x8cc0b9800306ee 0x59c6b9423384ae 0x3c01181cc8523)) (q (w 0x3ec00180fd0166 0x4341198c8b01c2 0x9e41ca400f8096 0x229c7128331125a) (w 0x6ec09c4023913e 0x9e40bd80fd04fa 0x8a09cc2e106fa 0x8e3ac87950eaa))) (q (q (w 0x4d44d9883d0395 0x31e418c413584e6 0x264c09a81030252 0x3f413284e70046) (w 0x794170802f05ba 0x162c136865702fe 0x5ec06c40238272 0x40c58940d9800e)) (q (w 0x58440586e1026a 0x4e406c80a50046 0xbc17081e502fe 0x3c119858b0012) (w 0xc16e80fb001a 0x3741ff81ae8047 0x14f446883b1170a 0x26143ac81270212)))) (q (q (q (w 0x23c4033892d0e9a 0x2d347b786dd0dbe 0xec407f40d9822e 0x218c43689b50b7a) (w 0x64437887310d6 0x17c27780a681bb 0x204c403880f102e 0x3fe0b0837c814f)) (q (w 0xb7406e80a701b2 0x8b2053c0190006 0xb7405386e101fe 0xada053c0190006) (w 0x29c05b837d0a56 0x8cc2c58023004a 0x192007c2e7001e 0x229a011c35d040a))) (q (q (w 0x13bc40b88d100ae 0x15e00c8165136a 0x192007c0e9001d 0x5cc13a8e6d06a6) (w 0x4f400740238046 0x370412980c880cb 0x29e0bb80b509de 0x31e404e8103133d)) (q (w 0x122c0578253025e 0x2d400c81e101fa 0x88a04ec2dd02ee 0x37404e800704fe) (w 0xc03281e701d2 0x640bb800d014e 0x37a04ec00f016a 0xec407488bd11ee))))))) (q (q (q (q (q (q (w 0x230443d86e11136 0x27443388b900e6 0x3c05a801900ca 0x27606a81a280e7) (w 0xae2039c2e700e5 0x88c674815302a2 0x1cc05a800301fa 0x9ac64540a7801e)) (q (w 0x3a40b98290816b 0x20414287e48193 0x79c05a81d10192 0x4bc0f08c3b04a6) (w 0x5dc003823f015e 0x1942c580a70006 0x4ba032c00f00e6 0x8e12b80231d6a))) (q (q (w 0x29c402d82231cb9 0x1cc03281830046 0xefc0ce400f801e 0x3c4a011c9910752) (w 0x8a02dc5450302 0x1bfc07784630166 0x434025837d0b16 0x11a011c00f00b6)) (q (w 0x95c077405b85c2 0x1524073804680cb 0x162c00780650702 0x7842a4821080cb) (w 0x8c0328007001e 0xfb400281c68047 0x15241d4804f0a22 0x4340ed80e1060e)))) (q (q (q (w 0x3c0b686ff08c6 0x6fa002c10d0046 0x2b4c34c818d0386 0x19600180238a92) (w 0x3a002c00f000a 0x2b4a002c0050222 0x3c0018047031a 0x21ba002c00502ee)) (q (w 0x14c443400f83f2 0x1ce075886680a7 0xe32002c0a90009 0x40c57940819336) (w 0x1d3402b8072814f 0x1342054c0190d66 0x2e4410407f80fe 0x62462f40af83ae))) (q (q (w 0x13d41a1818a8167 0x8f4145405d80ba 0x2d63058cc51872 0x1de205cc0f51915) (w 0x3e43b140c9868e 0x3abc4d1830c81b3 0x164c67388c481bf 0x36ec10140e78b22)) (q (w 0x2646748f3081d3 0x3ae41480998352 0x30aa04fc09f1105 0x3be35c8283049a) (w 0x3d673888f30fa5 0x12c084ccb506f5 0x1fe1d8807e821b 0x405443380910f99))))) (q (q (q (q (w 0x3540e7412795e6 0x202c4008a3b102e 0x3ff443f41398f8e 0x1f3c401885f10ee) (w 0x202c09f82f2827b 0x1f3c0c4834e82cb 0x218a0b9c87b10ee 0x21ba0c1c7d30676)) (q (w 0x27ec36e82ab0162 0x2c600280971d5e 0x1419d807f0fb1 0x1fe545874d0d66) (w 0x219c3e6809110d5 0x1475786dd00fe 0x21fc0c2805280ff 0x7d463c40538f9e))) (q (q (w 0xb743a4831903b2 0x24600180fb001a 0x3fa436e86b3020e 0x1f3c43b885f1006) (w 0x2840b94185800a 0x1440181850032 0x31e414c831c82e7 0x162c43f813d03fa)) (q (w 0x41c36e86b302e6 0x217c43b87cf1fd2 0x2f209ec0051006 0x55400482ab04e2) (w 0xba05ec005012e 0xc03d82dd014e 0x1404b80bd18f2 0x5ce1068eba814f)))) (q (q (q (w 0x3dc7d680890fd9 0x1814453800301f6 0x1edc0b988a302aa 0x218c0c181071d62) (w 0x29c44e889b0fa6 0x25544374089800a 0x59c6b440a79702 0xcc405080a6830b)) (q (w 0x29e00c8005030a 0x18143e681a510e5 0x1cc0588b810aee 0x1d640538c791b82) (w 0x23c416e86b30e2e 0x1475780210dba 0x28445140738032 0x1cc3e9886302e6))) (q (q (w 0x4f400280891b1a 0x2940958c3480e7 0x26a40484089852a 0x872048c0051d5e) (w 0x794048810305c2 0x4f405e80730b16 0x5840444091805e 0x39c40c181071f1a)) (q (w 0x1404887d310c6 0x49a048c073027a 0x25c03f802105ba 0x1fe6c68019000a) (w 0x1c3c4c9808d002d 0x60c01b80f50016 0x209c3e988631ce2 0x646c6807f113a)))))) (q (q (q (q (q (w 0x4f400280730122 0xa5c0b280088017 0xcec40380050142 0x2c3e3813d1002) (w 0x4fc0568012802f 0x264c0aa897f102e 0x5cc18d88130e1e 0x143e3880b0676)) (q (w 0x1d240bf821c8027 0x162c11581e50006 0x7f4009810300e7 0x20040028017101e) (w 0x4e2009c00b027a 0x204c03187af0142 0x4c00c8d8d02e6 0x4f400587c71002))) (q (q (w 0xb9c032800505de 0xd40988e048017 0x5e0aa8013800a 0x21dc00480ab00d5) (w 0x1f3c43d888709f6 0x40c07b87ea80d7 0x1ac05080730172 0x21f400b8c79110e)) (q (w 0x5e43d885f0f9e 0xb7418c83310309 0x1d9c3b180210e22 0x1d4a035c7cf10f6) (w 0x7f40e78021018a 0x624050887f194e 0x40f442f800500d6 0x1f3c43d80170032)))) (q (q (q (w 0x21ec04780b280d7 0x221c02980a1110e 0x6481e806b18f2 0x5e42f8005002e) (w 0x14c00c406b8222 0x16e0bb805a80a7 0x133422c90190e9d 0xffc24587b30c8a)) (q (w 0x5dc19280470362 0x13d4002888310ee 0x2c02d8019207a 0x1ac44380170f9e) (w 0x28402d805280e7 0x5c035888700e6 0x5e005800510be 0x31a029c1770475))) (q (q (w 0xb9c00b406b8a7a 0x1ce7028034802f 0x219c03fc10b02e5 0x7bc6b9408d8fae) (w 0x59c152818506de 0xffc06340138026 0xf9410c873117be 0x1c7c29e84190956)) (q (w 0x11544c089f50eaa 0x1c5c3d382ab098e 0x2824073871d12fe 0x5ca047c9550e36) (w 0x1f5c433809182de 0x24443140a7800a 0x165c053808f0fa6 0x31e400280170016))))) (q (q (q (q (w 0x26a047c0090026 0x23e002808f1c0a 0xbcc3e9807f10c5 0x3dc3fa407f811a) (w 0x8d446d88c50172 0x1fc43788bd0fba 0x31e404780191b82 0x4e00b80050026)) (q (w 0x5e43a5875904dd 0xdbc245820b09ce 0x35b400c8185016e 0x2840aa809b0196) (w 0x12c40c8407f8026 0x15dc1c683e3030e 0x1c5c0a6814b0ae6 0x1c3c4c986d112fe))) (q (q (w 0x60c01b810b01ea 0x1fc44e87d310c6 0x5c0aa8019000a 0x2da01bc0130142) (w 0x1c3c3a884d10916 0x42c19d83b10636 0x226c4338cf31172 0x55400c80370fae)) (q (w 0x1404d80a11ada 0x29201bc013002e 0x1fe0bb8c2b0656 0x1f412c408d8016) (w 0x1408581231856 0x14f4384407d82ee 0x1f640fe8133062e 0xb74002807d0fc2)))) (q (q (q (w 0xec404e407d8042 0x1f5c44d88c11172 0x6403182ef00fa 0x31e404680a11b82) (w 0x2c00b8013006e 0x4bc015828e802f 0xd5c04c80eb16e2 0x2e41148c2b03a2)) (q (w 0x4c0bb81bd002e 0x2c0468005006e 0x6413180208027 0x4c02d8549008e) (w 0x2e173800b02ee 0x220c43f8289110d 0x18fa009c7cf10be 0x129c4fd80d304a2))) (q (q (w 0x24ec40787d9099a 0xc6c74581fd1e8a 0x1b3c057800f0632 0x24544c9874b120a) (w 0x255438b871911e2 0x31e40098d8d0556 0x182c01a400f8032 0x200c060887a802f)) (q (w 0x82413e802c806f 0x112c29e8055033a 0x1c744bf85770ae6 0x2401b8955014e) (w 0xf1c00280b50c16 0x8e463c819f09ce 0x5c068800b0856 0xde096802d8016))))))))) (q (q (q (q (q (q (q (w 0x16f427d879f0cf5 0x21fc44381070126 0x200c3e7885f10f6 0x10ac11c8c79000a) (w 0xc6202dc2ef0016 0xb844c9821d0206 0xc38b82dd005e 0x31e4002805b12aa)) (q (w 0x16e005842b0472 0xb842a480d7044d 0x79401b805b0006 0x8e4004802d0b16) (w 0x2a016c00b0856 0x2a016c02d16a2 0x5b410f4017802e 0x3dc68887eb0916))) (q (q (w 0x217c43d888701aa 0x8e4401887d0f9e 0x25540d040378856 0x1c5c0ce853d0a96) (w 0x264c04281b912fe 0x2bcc1e581610e1e 0x3f40af8b130632 0x182c002802105ba)) (q (w 0x5d4439405b8096 0x21a43e6886f10ce 0x204a03ec2ef000a 0x36ea046c7c702e6) (w 0x16bc4a0819d0baa 0x16c07e83cb19ba 0x86010860b0096 0x370401b807d011a)))) (q (q (q (w 0x31e40028d8d0032 0x10ac11c802d002e 0x78a01bc2ef0016 0x1540ce82090066) (w 0x9c29083bd198e 0xdc18381db0a92 0x2c002860b002e 0x48c0614017805a)) (q (w 0x82c01e84e70146 0x14a413b836f048a 0xefc34b8549051a 0x3c407e898d0526) (w 0x59c12380b70096 0x363400c8005054a 0x8e400b858b017e 0x9e016800b0856))) (q (q (w 0x344425383031291 0x35402e82a3054e 0x3fcc7fa808109ea 0x1f74462883b11b6) (w 0x4c007881310de 0x1400b802718f2 0x10ac11c802d0032 0x2a007c2ef0016)) (q (w 0x3e007801785c6 0x9e09987630239 0xb622581f30f61 0x101c22088e90129) (w 0x3f427f83c904fa 0xb84014834903b2 0xce025842b0472 0x20a201bc7cb0015))))) (q (q (q (q (w 0x1560bb804b00de 0x59c05b81430062 0x2c00780370b16 0x12c0a280fc80b7) (w 0x6402ec00302ee 0x10ac11c800f0026 0x1401b805b0016 0x3dc4a5887a8027)) (q (w 0x8bc81e81690fd6 0x181c17f80630032 0xdc00780050026 0x8e442f87cf10fa) (w 0x16c443800b0856 0x370459382068027 0xc6402384050e1e 0x5dc02a81030062))) (q (q (w 0x64001800d05ba 0x31e4007800500ba 0x10ac11c803700b6 0x241a00bc0170016) (w 0x14437805d1c46 0x21ac0098c79001e 0x16c00b8873006e 0x574005842b0472)) (q (w 0x72005c00b001e 0x5641bc400f812e 0x9f40dd828f0b6a 0x135c54f83f70276) (w 0x87419f8523121e 0xb840bd81d90392 0x4404481bd0172 0x4c4194817d000a)))) (q (q (q (w 0x2c0708605004a 0x20c13e80ce8027 0x3f45b8833f153e 0x7240ec80631f5a) (w 0xbc136834902f6 0x4404480b905c2 0x2cdc01281e50052 0x162c00580e10196)) (q (w 0x38400280131c0a 0x1f2c009c0650016 0x942c58032802f 0x3fc0ca401d8016) (w 0x1c3c3e286b7051e 0x3a2c0f8831d010e 0xce008800511a2 0xde1a18cc9147d))) (q (q (w 0x1f6449080930f3d 0xb740028033006e 0x4d4015810303d2 0x942c581e505c2) (w 0xc17780fd0016 0x1f1c01b88168057 0xac183890e8067 0x76408184e70066)) (q (w 0x12c17082dd026a 0xa40f280090006 0x195c00880250b16 0x181c00b801d0652) (w 0xbc005801301c2 0x460058011004a 0x1104198808515e5 0xb740c685290d12)))))) (q (q (q (q (q (w 0x5e02e807e8027 0x2e00580250022 0x21dc44380df10fd 0x760308b4c8023) (w 0x377c1558ddb03d5 0x21cc437886310d6 0x72015c85f10ce 0x1be437e86b30d6e)) (q (w 0x7608b82ef000a 0xce44185bd1ff5 0x25c401bc33d1d15 0x153415b404793f6) (w 0x16e005818f1792 0x4e16c83f50025 0x2dc109851b0401 0x17611f800b00c6))) (q (q (w 0x40c08b82950031 0x3e007800480c3 0x9742f4878902ad 0x25e479d80f90666) (w 0x19615581171a26 0x17dc4bf86b101c5 0x1ad438e83390666 0x1f608b838f14b6)) (q (w 0x4a039c0730009 0x3f428d8697077e 0x59c005804b0526 0x2dc078806100e6) (w 0x17402d858b048e 0x732009c05b0b16 0x14413b803d192e 0x90c28d882b077e)))) (q (q (q (w 0x218c02582930062 0x3c413881b713fa 0x2c0028247016e 0x162c01f886710be) (w 0x153c15b403f90de 0xb6201fc03f00a3 0x2dc100851b0bae 0x16c2c5803f0016)) (q (w 0xcc40f640138026 0x404149851b1056 0xb740db80310e66 0x12c06d805101e2) (w 0x2c14b8247016e 0x7f42c5823f1006 0xfe4098005101e 0x16c01f80630f5d))) (q (q (w 0x21da009c0131002 0xb8408f800f0096 0x1eca01fc00b00f6 0x24f4134845f0146) (w 0x395a028c117169a 0x46c39a8759076e 0x1fac1ec853d0492 0x208410f806d0372)) (q (w 0x1760b0887709de 0x33742d7820f01d1 0x1740e2815f1812 0xf2c0288161131a) (w 0x182c0258823002a 0x45c277892710ee 0xc006803f0032 0x220c44380050b2e))))) (q (q (q (q (w 0x12c496403f90f6 0x4a40078ad901fa 0x1ec17082ab0206 0xb7400580050012) (w 0x210c04b806480a3 0x28b419e892d1192 0xc16e82ab15b2 0x19c058405d822e)) (q (w 0x142cb805d1146 0x2824810405d822e 0x24f403e86df09da 0x7740b087f9169a) (w 0x11b40c0854b038a 0x9043e2844b08ce 0xaac04280870406 0xf2c464884300ca))) (q (q (w 0xce4199833d00ce 0x12c01081e3145a 0x6408b805d0c16 0x34002859700a2) (w 0x62010c00305ba 0x2b64081811700f6 0x8445e86e10556 0xfc002800305ba)) (q (w 0x36407940218026 0x21bc15588691bbe 0x317c4ac802c807f 0x5f46038224805b) (w 0x80c12d844b068a 0x3e4504808515ba 0x78c01687630eba 0x21bc1558869001a)))) (q (q (q (w 0x6401f804b0c16 0x26d40028873005e 0x4c433885f005e 0xaac56c40218042) (w 0xfe4969016805b 0x4d2010c0a10041 0x1400f80518206 0x208a02ec2dd05c2)) (q (w 0x21dc025811f13ee 0x1443f81fd00ba 0x7b202ec2e10016 0x14007892d1ce2) (w 0x7c01b8af2801f 0x1a4431b401f812e 0x16ec5b88001006f 0x265468281610542))) (q (q (w 0x229c5798b1315b2 0x1400f892d1ce2 0xb74136865703ca 0xb84028858b0692) (w 0x1782000c58b03ca 0x3c47b88c10dc2 0x195c17080010012 0xd2402e82dd04da)) (q (w 0x4c2c581e50052 0x3f2000c021000a 0xd24000804b0282 0x842c5800b05c2) (w 0x1adc1248b4c8003 0x105c38781b3042a 0xc7400a84a5075e 0x3444267811b18be))))))) (q (q (q (q (q (q (w 0x1d4c3b182dd1046 0x24c001800d0096 0x21fc00884ef03fa 0x208443e887b110e) (w 0x2608b82ef000a 0x9a007c11d0265 0x229c44d809309de 0xb7400f889f1ce2)) (q (w 0x45c17780050006 0xe1c0b181aa8023 0x93c1408b4d1d46 0x264c00e86b70e2e) (w 0x11c19c83330e1e 0x3a2c15581ed063a 0x234442188d711b6 0xb7408b80051192))) (q (q (w 0x5c413d401d8006 0xaac3a8897f1a22 0x3dbc56c870f02c2 0x7419e84ef1702) (w 0xc16e8117000a 0x1141508046803b 0x176c1df80bb1b6a 0x8a43f28a3d11f2)) (q (w 0x5400e80630c0e 0x1400180fb01fa 0x22f200ac04b022e 0x26340f681c50176) (w 0x1eec0b082dd01fa 0x1b847588f8d0006 0x44025801519e6 0x400c81170012)))) (q (q (q (w 0x60098021000a 0x2a45de875b0239 0x7fa004c01900ae 0xa8c20187170192) (w 0x240c5a087e911e2 0x21a40b0816d032e 0x1dc03886e68023 0x560f081d5034e)) (q (w 0x115c3d880111f5a 0x2424582670896 0x26d4436885f0016 0x43c01583b11bbe) (w 0x21cc433886301be 0x14010886b0026 0x3ec000802f0032 0x7fa008c00305ba))) (q (q (w 0x65c21b82a300d2 0x1d4c36e873b01f2 0x641d880570152 0x259c20180cc803b) (w 0x58400a40279682 0x115c3d88fad004e 0x7424582670896 0x7ec00883470356)) (q (w 0x217c434881d0016 0xec40158ddf10da 0x218c06f810f022a 0x21ac009887310ce) (w 0xbc00c80050042 0xc16e80fb0002 0x8c434881488023 0x16ec7d68b710c6e))))) (q (q (q (q (w 0x2449887b10916 0x21cc433885f1226 0x21ac43183b1136a 0x64009802b0452) (w 0x162c0028001005e 0xc16e80fb0042 0x17b421b40098022 0x1bf4545873f0b46)) (q (w 0xd1c0d582870df2 0x21a400880090696 0xec46ef886d10be 0x218c06f810f022a) (w 0x21ac009887310ce 0xbc00c80050042 0x26340e240098002 0x2b8c01e8161077e))) (q (q (w 0x74a008c48b0062 0x65436e890501da 0x125a00ac37d02c2 0x8dc0f780cf036a) (w 0x124002821b0072 0x4400a401d8016 0x311464581008023 0x5600581810a3a)) (q (w 0x101c1d4817d0291 0xf41df80150396 0xa3c00e80110206 0x112c3d88c970092) (w 0x241c1748c730662 0x162c00580050b7a 0x64435887310ce 0x3407d802f136a)))) (q (q (q (w 0x46025800301fa 0x8400882e310dd 0x24000801310be 0x204c081802c8003) (w 0x200400280a100f6 0xbcc05088128013 0x462778005100e 0x7dc48281050b6d)) (q (w 0x564aa81ed0e32 0xf2c00a82e31025 0x44305804b0e66 0x200400280090032) (w 0x16ec01b400985ba 0x40c094899500f2 0xb8413681350cae 0x3a008c2290016))) (q (q (w 0x2dc4008801909de 0x204c4bf87ab0452 0x7b438782a10552 0x203c0fe896310ca) (w 0x3416e80090b16 0x200c40080050006 0x4405881700be 0x8a000c2e70026)) (q (w 0x26000800313ba 0xb8401d825f0331 0x62007c00b0a0e 0x7f4043800f01ca) (w 0x21fc3d985490452 0xc16e800510be 0x4004800b0382 0x14440b58e068023)))))) (q (q (q (q (q (w 0x7c01f804f09ce 0xc16e8005022e 0x64008800b0382 0xadc0048229001e) (w 0x44a007c0010a92 0x142de8d910bd2 0x145c0ad80228027 0x4c43781370a22)) (q (w 0x21cc43582610f12 0x21a443687b115ba 0x8a415b800f103a 0x70400180050a92) (w 0x4400080090016 0x201c10b88128013 0x1e9c50489dd0142 0x1c5c38d880f122a))) (q (q (w 0x205c4328a4903fa 0x15243d582b70552 0x200c40088110382 0x1400182dd0012) (w 0x617380010016 0x1042ba83ff00d5 0xaac07787410ec6 0x3e090806e8013)) (q (w 0x2cc43b86451fb9 0x1ecc00c810d08be 0x6a409281210ebe 0x220c04f8177025e) (w 0x1443d8881110e 0x4600680010016 0x1e2445d8bad0081 0xaac07780090e82)))) (q (q (q (w 0x1340818ad88013 0x214045812f0f62 0xaac00182dd0012 0x218c7bd8c5e8013) (w 0x2444d87b7114e 0x2c00281a909aa 0x5c00c805b0022 0x6c1c840138002)) (q (w 0x228c0d4875f0f82 0x19c45e88c50fea 0x51c00280b90026 0x402d80110016) (w 0x154090810c8023 0x400581770022 0xb52006c0a1001a 0x2a007c04b001e))) (q (q (w 0x3a008c0010352 0x3814007c00b02ee 0x340008005006a 0x21dc0fe80328027) (w 0x5642f887f110e 0x244538e7110c9 0x640cd804301ba 0x54001807f05ba)) (q (w 0x1d7c006800109aa 0x3c00280130022 0x1fc00040098002 0x3cc40a983fc8023) (w 0x164003807707ae 0x188c31081c5081e 0x6343f2869316c2 0x2c20280c71c1a))))) (q (q (q (w 0x1e0bb80fb0006 0x176c125862707f9 0x53c0a882551cda 0x8841eb8c2b02a6) (w 0x2c00281210212 0x1c4d9817701f6 0x352c0c68118800b 0x140978c2b00ea)) (q (w 0x404d81770006 0x3c00680110012 0x3f41bc40038002 0x6b4001400583be) (w 0x402980010016 0x940bd832c8003 0xf340c940038002 0xb8400180050252))) (q (w 0x4012800b037a 0x4d409480fc800b 0x2c17080030692 0x162c000802503ca) (w 0x2001c0050003 0x30f96 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h55 h59 h61 h80 h93 h94 h95 h97 h109 h114 h117 h123 h125 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568373 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3964,(R u1 Z8 1),(R u1 Z8 1)⟩,Z940,Z1855,(R u126 Z2799 126)⟩,⟨⟨(R Z295 u66 66),(R Z4074 u117 117),(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1151 u31 31) u55 55),Z2057,Z3113⟩,⟨(R Z510 u66 66),(R u18 Z1305 18),Z2253,Z3553⟩,⟨Z678,(R (R (R u93 Z1499 93) u95 95) u125 125),(R u80 Z2476 80),Z3828⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3987,(R u1 Z100 1),(R u1 Z100 1)⟩,Z969,(R u98 Z1938 98),Z2886⟩,⟨⟨Z332,(R Z4109 u117 117),Z332,Z332⟩,Z1182,(R Z2114 u97 97),Z3317⟩,⟨Z543,Z1370,Z2273,Z3620⟩,⟨(R u80 Z755 80),(R u34 (R Z1729 u2 2) 34),(R (R Z2619 u55 55) u59 59),Z3866⟩⟩,⟨⟨⟨Z146,Z4012,Z146,Z146⟩,(R u82 Z1008 82),Z2006,Z2922⟩,⟨⟨Z352,Z4139,Z352,Z352⟩,Z1214,(R u98 Z2160 98),Z3359⟩,⟨Z562,Z1403,Z2344,Z3688⟩,⟨(R u80 Z821 80),Z1780,Z2655,Z3914⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4036,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1083 18),Z2034,Z2994⟩,⟨(R u1 Z424 1),(R Z1260 u29 29),(R Z2219 u123 123),Z3465⟩,⟨Z618,Z1432,(R u127 (R u109 Z2420 109) 127),Z3763⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),(R Z2697 u114 114),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3970,(R u65 Z25 65),(R u65 Z25 65)⟩,Z950,Z1882,(R u127 Z2841 127)⟩,⟨⟨Z309,Z4079,Z309,Z309⟩,Z1156,Z2062,(R (R Z3120 u123 123) u128 128)⟩,⟨Z519,(R u82 Z1322 82),Z2257,Z3572⟩,⟨(R u80 Z698 80),Z1606,Z2513,Z3832⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3994,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z973 18),(R u98 Z1950 98),Z2897⟩,⟨⟨Z340,Z4115,Z340,Z340⟩,Z1190,(R u34 Z2126 34),Z3323⟩,⟨Z547,(R (R Z1389 u95 95) u123 123),(R u109 Z2307 109),Z3637⟩,⟨(R u80 Z808 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2627,Z3895⟩⟩,⟨⟨⟨Z172,Z4019,Z172,Z172⟩,(R u82 Z1012 82),Z2010,Z2947⟩,⟨⟨Z372,Z4149,Z372,Z372⟩,Z1218,Z2179,Z3399⟩,⟨Z574,Z1411,(R u126 (R u109 Z2358 109) 126),Z3706⟩,⟨(R u80 Z825 80),Z1790,Z2671,Z3921⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4042,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1094 18),Z2042,(R u126 Z3003 126)⟩,⟨(R u65 Z443 65),(R u93 Z1268 93),Z2224,Z3493⟩,⟨(R u93 Z647 93),Z1438,(R u127 Z2427 127),Z3784⟩,⟨(R u82 Z901 82),(R u34 Z1815 34),(R u61 Z2709 61),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3976 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,Z960,Z1905,(R Z2855 u117 117)⟩,⟨⟨Z316,(R Z4093 u117 117),Z316,Z316⟩,Z1167,(R u109 Z2091 109),(R u126 Z3220 126)⟩,⟨Z528,(R Z1337 u94 94),Z2262,Z3579⟩,⟨Z724,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3849⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4000,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z984 18),(R (R Z1979 u47 47) u55 55),(R Z2907 u128 128)⟩,⟨⟨Z344,Z4120,Z344,Z344⟩,Z1197,(R u34 Z2135 34),Z3328⟩,⟨Z554,Z1394,(R u109 Z2320 109),Z3644⟩,⟨(R u80 Z812 80),Z1763,(R Z2642 u123 123),Z3901⟩⟩,⟨⟨⟨Z176,Z4025,Z176,Z176⟩,Z1039,Z2016,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z406,Z4156,Z406,Z406⟩,Z1225,(R (R Z2196 u47 47) u59 59),Z3437⟩,⟨(R u80 Z597 80),Z1423,(R u126 Z2367 126),Z3722⟩,⟨(R u80 Z829 80),(R Z1794 u97 97),Z2681,Z3926⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4047,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1109 82),Z2046,Z3071⟩,⟨(R u65 Z450 65),Z1285,Z2230,Z3500⟩,⟨(R u109 Z657 109),Z1442,(R (R Z2457 u16 16) u47 47),Z3792⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),(R u61 Z2720 61),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3981,(R u1 Z90 1),(R u1 Z90 1)⟩,Z964,(R u34 Z1922 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z328,Z4103,Z328,Z328⟩,(R Z1177 u95 95),(R u109 Z2102 109),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨Z532,(R (R Z1364 u31 31) u59 59),Z2268,Z3616⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2597,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4008 u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z998 82),Z1987,Z2912⟩,⟨⟨Z348,Z4135,Z348,Z348⟩,Z1210,(R u98 Z2151 98),Z3339⟩,⟨Z558,Z1399,(R (R u109 Z2327 109) u125 125),Z3680⟩,⟨(R u80 Z816 80),Z1770,(R Z2646 u123 123),Z3907⟩⟩,⟨⟨⟨Z187,Z4030,Z187,Z187⟩,(R Z1072 u117 117),Z2021,Z2968⟩,⟨⟨(R u1 Z417 1),Z4162,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1231,Z2211,Z3460⟩,⟨(R u80 Z608 80),Z1427,(R u127 (R u109 Z2411 109) 127),Z3758⟩,⟨(R u18 (R u1 Z838 1) 18),Z1799,Z2691,Z3934⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4068,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1126 u94 94),Z2053,(R (R Z3094 u59 59) u64 64)⟩,⟨Z472,(R u18 Z1296 18),Z2240,Z3539⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R Z2461 u16 16) u64 64),Z3803⟩,⟨Z922,(R u98 Z1840 98),(R Z2778 u62 62),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3966,(R u1 Z9 1),(R u1 Z9 1)⟩,Z941,Z1868,(R (R Z2802 u114 114) u117 117)⟩,⟨⟨(R Z298 u66 66),Z4075,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1153 u31 31) u55 55),Z2058,Z3117⟩,⟨Z512,(R u18 Z1306 18),Z2254,Z3559⟩,⟨Z679,Z1512,(R Z2482 u128 128),Z3829⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3988,(R u1 Z101 1),(R u1 Z101 1)⟩,Z970,(R u98 Z1942 98),Z2888⟩,⟨⟨Z333,Z4110,Z333,Z333⟩,Z1184,Z2117,Z3318⟩,⟨Z544,Z1375,Z2275,Z3632⟩,⟨(R u80 Z757 80),(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z3868⟩⟩,⟨⟨⟨Z159,Z4013,Z159,Z159⟩,(R u82 Z1009 82),Z2007,(R u61 Z2929 61)⟩,⟨⟨Z353,(R Z4143 u117 117),Z353,Z353⟩,Z1215,(R u98 Z2161 98),Z3378⟩,⟨Z563,Z1404,(R (R Z2354 u45 45) u62 62),Z3690⟩,⟨(R u80 Z822 80),Z1781,Z2664,Z3915⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4038,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1087 18),Z2039,Z2995⟩,⟨(R u1 Z426 1),(R u93 Z1262 93),(R Z2221 u123 123),Z3467⟩,⟨Z619,Z1433,(R u127 (R u109 Z2422 109) 127),Z3764⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1812 34),(R Z2699 u114 114),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3972,(R u65 Z26 65),(R u65 Z26 65)⟩,Z951,(R u109 Z1887 109),(R u127 Z2849 127)⟩,⟨⟨Z310,Z4081,Z310,Z310⟩,Z1158,Z2064,(R (R Z3122 u123 123) u128 128)⟩,⟨Z522,(R u82 Z1323 82),Z2258,Z3575⟩,⟨(R u80 Z701 80),Z1617,(R (R (R Z2537 u97 97) u114 114) u117 117),Z3843⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3995,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z981 18),Z1958,Z2898⟩,⟨⟨Z341,Z4116,Z341,Z341⟩,Z1191,(R u34 Z2128 34),Z3324⟩,⟨Z548,(R (R Z1390 u95 95) u123 123),(R u109 Z2309 109),Z3639⟩,⟨(R u80 Z809 80),Z1746,Z2632,Z3897⟩⟩,⟨⟨⟨Z173,Z4020,Z173,Z173⟩,Z1021,Z2011,Z2948⟩,⟨⟨(R Z377 u16 16),(R Z4153 u117 117),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1222,(R (R Z2191 u47 47) u59 59),Z3412⟩,⟨(R Z588 u16 16),Z1412,(R u126 (R u109 Z2361 109) 126),Z3716⟩,⟨(R u80 Z826 80),Z1791,Z2678,Z3922⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4044,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1095 18),Z2043,(R u126 Z3004 126)⟩,⟨(R u65 Z446 65),(R u93 Z1273 93),Z2226,Z3495⟩,⟨(R u93 Z652 93),Z1439,(R u127 Z2428 127),Z3787⟩,⟨(R u82 Z902 82),(R u98 Z1826 98),Z2710,Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3977,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z961,(R u34 Z1910 34),Z2859⟩,⟨⟨Z317,Z4095,Z317,Z317⟩,Z1168,Z2093,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z529,Z1341,Z2265,Z3602⟩,⟨(R (R Z746 u16 16) u47 47),(R u80 Z1649 80),(R u34 (R u18 Z2560 18) 34),Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4003,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z985 18),(R (R Z1982 u47 47) u55 55),(R Z2909 u128 128)⟩,⟨⟨Z345,Z4121,Z345,Z345⟩,Z1199,(R u34 Z2137 34),Z3333⟩,⟨Z555,Z1395,(R (R u109 Z2323 109) u125 125),Z3649⟩,⟨(R u80 Z813 80),Z1764,Z2643,Z3903⟩⟩,⟨⟨⟨Z184,Z4026,Z184,Z184⟩,(R u93 Z1051 93),Z2017,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z411 1),(R Z4158 u117 117),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1226,Z2200,Z3439⟩,⟨(R u80 Z598 80),Z1424,(R u126 Z2369 126),Z3724⟩,⟨Z830,(R Z1795 u97 97),Z2682,Z3928⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4048,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1114 82),Z2047,Z3091⟩,⟨(R u65 Z452 65),Z1288,Z2231,Z3505⟩,⟨(R u93 Z658 93),Z1444,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3794⟩,⟨(R u82 Z910 82),(R u98 Z1836 98),(R Z2723 u55 55),(R Z3956 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3982,(R u1 Z91 1),(R u1 Z91 1)⟩,Z965,(R u98 Z1932 98),(R Z2882 u55 55)⟩,⟨⟨Z329,Z4105,Z329,Z329⟩,(R Z1179 u95 95),(R u109 Z2103 109),(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨Z539,(R (R Z1366 u31 31) u59 59),Z2269,Z3617⟩,⟨(R u80 Z751 80),(R u34 (R u1 Z1668 1) 34),Z2604,Z3862⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4009,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z999 82),Z1997,(R u61 Z2917 61)⟩,⟨⟨Z349,(R Z4136 u117 117),Z349,Z349⟩,Z1211,(R u98 Z2154 98),Z3341⟩,⟨Z559,Z1400,(R (R u109 Z2328 109) u125 125),Z3683⟩,⟨(R u80 Z817 80),Z1777,Z2647,Z3909⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4031,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1076,Z2025,Z2969⟩,⟨⟨(R u1 Z420 1),Z4163,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1233,Z2214,Z3462⟩,⟨(R u80 Z609 80),Z1428,(R u127 Z2414 127),Z3760⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1800 34),Z2692,(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4070,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1129,Z2054,(R (R Z3096 u59 59) u64 64)⟩,⟨(R Z484 u2 2),(R u18 Z1297 18),Z2242,Z3540⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R u80 Z2465 80),Z3817⟩,⟨Z924,(R u98 Z1841 98),(R u126 Z2793 126),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3967,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z948,(R Z1877 u45 45),(R u127 Z2837 127)⟩,⟨⟨Z300,Z4076,Z300,Z300⟩,(R (R Z1154 u31 31) u55 55),Z2059,(R (R Z3118 u123 123) u128 128)⟩,⟨Z513,(R u18 Z1308 18),Z2255,Z3560⟩,⟨Z681,Z1514,Z2488,Z3830⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3991,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z971 18),(R u98 Z1943 98),Z2889⟩,⟨⟨Z335,Z4111,Z335,Z335⟩,Z1186,(R u34 Z2122 34),Z3319⟩,⟨Z545,Z1381,(R u109 Z2303 109),Z3633⟩,⟨(R u80 Z759 80),(R u98 Z1736 98),Z2621,Z3875⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4014,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1010 82),Z2008,(R u61 Z2931 61)⟩,⟨⟨Z360,Z4145,Z360,Z360⟩,Z1216,(R u98 Z2163 98),Z3395⟩,⟨Z564,Z1406,(R u109 Z2356 109),Z3697⟩,⟨(R u80 Z823 80),Z1782,Z2665,Z3916⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4039,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1089 18),Z2040,(R u126 Z2997 126)⟩,⟨(R u65 Z437 65),Z1265,(R Z2222 u123 123),Z3488⟩,⟨Z620,Z1436,(R u127 (R u109 Z2424 109) 127),Z3765⟩,⟨(R u18 Z891 18),(R u34 Z1813 34),(R u61 Z2705 61),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3973,(R u65 Z28 65),(R u65 Z28 65)⟩,Z952,(R u109 Z1893 109),(R u127 Z2850 127)⟩,⟨⟨Z314,Z4085,Z314,Z314⟩,Z1159,Z2080,(R Z3123 u128 128)⟩,⟨Z524,(R u82 Z1329 82),Z2259,Z3577⟩,⟨Z704,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z2539 u97 97) u114 114) u117 117),Z3847⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3996,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z982 18),Z1959,Z2901⟩,⟨⟨Z342,Z4118,Z342,Z342⟩,Z1192,(R u34 Z2131 34),Z3325⟩,⟨Z550,(R (R Z1392 u95 95) u123 123),(R u109 Z2311 109),Z3641⟩,⟨(R u80 Z810 80),Z1751,Z2633,Z3899⟩⟩,⟨⟨⟨Z174,Z4022,Z174,Z174⟩,Z1023,Z2013,Z2958⟩,⟨⟨(R Z378 u16 16),Z4154,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1223,(R (R Z2193 u47 47) u59 59),Z3432⟩,⟨(R Z590 u16 16),Z1413,(R u126 (R u109 Z2363 109) 126),Z3719⟩,⟨(R u80 Z827 80),Z1792,Z2679,Z3923⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4045 u117 117),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1103 82),Z2044,(R u126 Z3010 126)⟩,⟨(R u65 Z447 65),(R u93 Z1274 93),Z2228,Z3496⟩,⟨(R u109 (R u93 Z654 93) 109),Z1440,Z2435,Z3789⟩,⟨(R u82 Z903 82),(R u98 Z1827 98),(R u61 Z2717 61),Z3949⟩⟩⟩,⟨⟨⟨⟨Z88,Z3978,Z88,Z88⟩,Z962,(R u34 Z1912 34),Z2878⟩,⟨⟨Z318,Z4097,Z318,Z318⟩,Z1171,(R u109 Z2096 109),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨Z530,Z1349,Z2266,Z3613⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u34 (R u18 Z2561 18) 34),Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z986 18),(R (R Z1983 u47 47) u55 55),(R Z2910 u128 128)⟩,⟨⟨Z346,Z4122,Z346,Z346⟩,Z1200,(R u98 Z2145 98),Z3335⟩,⟨Z556,Z1397,(R (R u109 Z2325 109) u125 125),Z3651⟩,⟨(R u80 Z814 80),Z1768,(R Z2644 u123 123),Z3904⟩⟩,⟨⟨⟨Z185,Z4028,Z185,Z185⟩,(R u93 Z1057 93),Z2019,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z414 1),(R Z4159 u117 117),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1227,Z2203,Z3445⟩,⟨Z600,Z1425,(R u126 Z2374 126),Z3745⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1796 u97 97),Z2683,Z3929⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4065,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1115 82),Z2051,(R (R Z3092 u59 59) u64 64)⟩,⟨Z460,(R u18 Z1290 18),Z2233,Z3506⟩,⟨(R u109 Z659 109),Z1446,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3799⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1837 98),Z2753,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3983,(R u1 Z92 1),(R u1 Z92 1)⟩,Z966,(R u98 Z1936 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z330,Z4106,Z330,Z330⟩,(R Z1180 u95 95),Z2106,(R u127 Z3260 127)⟩,⟨Z541,(R (R Z1367 u31 31) u59 59),Z2270,Z3618⟩,⟨(R u80 Z752 80),(R u34 (R u1 Z1669 1) 34),(R (R Z2615 u55 55) u59 59),Z3863⟩⟩,⟨⟨⟨Z139,Z4010,Z139,Z139⟩,(R u82 Z1000 82),Z2000,(R u61 Z2918 61)⟩,⟨⟨Z350,Z4137,Z350,Z350⟩,Z1212,(R u98 Z2157 98),Z3351⟩,⟨Z560,Z1401,Z2329,Z3684⟩,⟨(R u80 Z819 80),Z1778,Z2652,Z3912⟩⟩,⟨⟨⟨Z194,Z4032,Z194,Z194⟩,(R u18 Z1081 18),Z2028,(R Z2990 u62 62)⟩,⟨⟨(R u1 Z421 1),Z4165,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1235,(R Z2217 u123 123),Z3463⟩,⟨(R u80 Z610 80),Z1429,(R u127 Z2416 127),Z3761⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1802 34),Z2693,Z3936⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4071,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1135,Z2055,Z3111⟩,⟨(R Z507 u66 66),(R u18 Z1299 18),Z2250,Z3542⟩,⟨Z671,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R u80 Z2468 80),Z3823⟩,⟨Z935,Z1850,(R u126 Z2794 126),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3969,(R u65 Z24 65),(R u65 Z24 65)⟩,Z949,(R u109 Z1880 109),(R u127 Z2840 127)⟩,⟨⟨Z308,Z4077,Z308,Z308⟩,(R (R Z1155 u31 31) u55 55),Z2061,(R (R Z3119 u123 123) u128 128)⟩,⟨Z518,(R u82 Z1316 82),Z2256,Z3561⟩,⟨Z690,(R (R Z1525 u29 29) u62 62),Z2512,Z3831⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3993,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z972 18),(R u98 Z1948 98),Z2895⟩,⟨⟨Z336,Z4112,Z336,Z336⟩,Z1187,(R u34 Z2125 34),Z3321⟩,⟨Z546,(R Z1388 u95 95),(R u109 Z2306 109),Z3635⟩,⟨(R Z776 u95 95),(R u98 Z1739 98),Z2623,Z3881⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4017,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1011 82),Z2009,Z2946⟩,⟨⟨Z363,Z4147,Z363,Z363⟩,Z1217,Z2170,Z3397⟩,⟨Z565,Z1407,(R u109 Z2357 109),Z3703⟩,⟨(R u80 Z824 80),Z1789,Z2670,Z3919⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4041,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1093 18),Z2041,(R u126 Z2998 126)⟩,⟨(R u65 Z440 65),(R u93 Z1267 93),Z2223,Z3489⟩,⟨(R (R Z643 u29 29) u45 45),Z1437,(R u127 Z2425 127),Z3773⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1814 34),(R u61 Z2708 61),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3975,(R u65 Z29 65),(R u65 Z29 65)⟩,Z953,(R (R Z1901 u97 97) u117 117),(R u127 Z2852 127)⟩,⟨⟨Z315,Z4091,Z315,Z315⟩,Z1162,(R Z2089 u45 45),(R u63 (R u61 Z3135 61) 63)⟩,⟨Z525,(R u82 Z1334 82),Z2261,Z3578⟩,⟨(R Z722 u94 94),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),Z3848⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3999,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z983 18),Z1965,(R Z2906 u128 128)⟩,⟨⟨Z343,(R Z4119 u117 117),Z343,Z343⟩,Z1196,(R u34 Z2134 34),Z3327⟩,⟨Z551,(R (R Z1393 u95 95) u123 123),(R u109 Z2315 109),Z3642⟩,⟨(R u80 Z811 80),Z1754,(R Z2641 u123 123),Z3900⟩⟩,⟨⟨⟨Z175,Z4023,Z175,Z175⟩,Z1027,Z2014,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z402,Z4155,Z402,Z402⟩,Z1224,(R (R Z2195 u47 47) u59 59),Z3434⟩,⟨(R u80 Z596 80),Z1421,(R u126 (R u109 Z2365 109) 126),Z3721⟩,⟨(R u80 Z828 80),(R Z1793 u97 97),Z2680,Z3925⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4046,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1108 82),Z2045,(R Z3015 u114 114)⟩,⟨(R u65 Z449 65),(R u93 Z1280 93),Z2229,Z3498⟩,⟨(R u93 Z656 93),Z1441,(R (R Z2456 u47 47) u64 64),Z3791⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),(R u61 Z2718 61),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3979,(R u1 Z89 1),(R u1 Z89 1)⟩,Z963,(R u34 Z1916 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z320,Z4099,Z320,Z320⟩,(R Z1176 u95 95),(R u109 Z2097 109),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨Z531,(R (R Z1363 u31 31) u59 59),Z2267,Z3614⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2594,Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4007 u117 117),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z997 82),(R (R Z1984 u47 47) u55 55),(R Z2911 u128 128)⟩,⟨⟨Z347,Z4133,Z347,Z347⟩,Z1202,(R u98 Z2148 98),Z3337⟩,⟨Z557,Z1398,(R (R u109 Z2326 109) u125 125),Z3670⟩,⟨(R u80 Z815 80),Z1769,(R Z2645 u123 123),Z3906⟩⟩,⟨⟨⟨Z186,(R Z4029 u117 117),Z186,Z186⟩,(R u93 Z1063 93),Z2020,Z2965⟩,⟨⟨(R u1 Z415 1),(R Z4160 u117 117),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1228,Z2205,Z3449⟩,⟨(R u80 Z604 80),Z1426,(R u126 Z2375 126),Z3756⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1798 u97 97),Z2690,Z3931⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4067,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1121 82),Z2052,(R (R Z3093 u59 59) u64 64)⟩,⟨Z471,(R u18 Z1293 18),Z2235,Z3536⟩,⟨(R u109 (R u93 Z660 93) 109),(R u93 Z1490 93),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3800⟩,⟨Z917,(R u98 Z1839 98),Z2757,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3984,(R u1 Z99 1),(R u1 Z99 1)⟩,Z967,(R u98 Z1937 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z331,Z4108,Z331,Z331⟩,(R Z1181 u95 95),(R u109 Z2109 109),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z542,Z1369,Z2271,Z3619⟩,⟨(R u80 Z754 80),(R u34 Z1723 34),(R (R Z2616 u55 55) u59 59),Z3864⟩⟩,⟨⟨⟨Z141,Z4011,Z141,Z141⟩,(R u82 Z1007 82),Z2005,(R u61 Z2919 61)⟩,⟨⟨Z351,Z4138,Z351,Z351⟩,Z1213,(R u98 Z2158 98),Z3352⟩,⟨Z561,Z1402,Z2342,Z3686⟩,⟨(R u80 Z820 80),Z1779,Z2653,(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4035,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1082 18),Z2031,(R u126 Z2992 126)⟩,⟨(R u1 Z423 1),Z1251,Z2218,Z3464⟩,⟨Z615,Z1430,(R u127 Z2418 127),Z3762⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1803 34),(R Z2696 u114 114),Z3937⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4073,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1150 u31 31),Z2056,Z3112⟩,⟨(R Z509 u66 66),(R u18 Z1303 18),Z2252,Z3543⟩,⟨Z677,(R (R (R u93 Z1498 93) u94 94) u125 125),(R u80 Z2474 80),Z3826⟩,⟨Z936,Z1852,Z2795,Z3963⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
