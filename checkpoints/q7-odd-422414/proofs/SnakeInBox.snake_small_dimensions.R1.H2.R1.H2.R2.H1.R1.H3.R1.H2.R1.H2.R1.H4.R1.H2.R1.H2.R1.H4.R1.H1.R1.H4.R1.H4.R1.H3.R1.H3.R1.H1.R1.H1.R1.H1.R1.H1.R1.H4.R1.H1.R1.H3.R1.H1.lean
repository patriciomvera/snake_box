import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2521792 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11289920813158069854226) (lf 15906726093) (lf 141838208024582)) (node (lf 927837190347636870) (lf 4362575901) (lf 16846315707) (lf 927837190347636870)) (node (lf 7969714099905612644488) (lf 495439394686681102) (lf 1425454) (lf 7969714099905612644488)) (node (lf 58827831894059) (lf 16711884953) (lf 58827831894059) (lf 58827831894059))) (node (node (lf 13356032135) (lf 531455546046693398) (lf 132506990543024) (lf 13356032135)) (node (lf 7674638256168252850312) (lf 106115221553312) (lf 8658034801) (lf 7674638256168252850312)) (node (lf 102265051635850) (lf 114912858284177) (lf 126456320278586) (lf 102265051635850)) (node (lf 1400973) (lf 63229100089443) (lf 1400973) (lf 1400973))) (node (node (lf 11476885643) (lf 66524279136281) (lf 133605898215603) (lf 11476885643)) (node (lf 116558434312338) (lf 14027399367) (lf 3342691) (lf 116558434312338)) (node (lf 2214830105) (lf 14564368595) (lf 133054732320846) (lf 2214830105)) (node (lf 97318524510375) (lf 1044962122311188646) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 5301739535) (lf 103916399648939) (lf 7986896951) (lf 5301739535)) (node (lf 101715094462613) (lf 128656552321162) (lf 100065759117336) (lf 101715094462613)) (node (lf 1368103) (lf 14564253847) (lf 136355683172466) (lf 1368103)) (node (lf 12953460911) (lf 495455339820105770) (lf 12953460911) (lf 12953460911)))) (node (node (node (lf 9799024774) (lf 133603213598867) (lf 7584211023) (lf 9799024774)) (node (lf 97317584773263) (lf 12953559197) (lf 70376529690684) (lf 97317584773263)) (node (lf 7969822190145161560200) (lf 122609573945487) (lf 102266795671606) (lf 7969822190145161560200)) (node (lf 12550791339) (lf 6241804315) (lf 12550791339) (lf 12550791339))) (node (node (lf 110511187435657) (lf 101717107957911) (lf 531488535422451762) (lf 110511187435657)) (node (lf 3422740499) (lf 14228750536) (lf 3293443) (lf 3422740499)) (node (lf 121508719763613) (lf 1080978823360118984) (lf 136351925076026) (lf 121508719763613)) (node (lf 1941681) (lf 16242229475) (lf 1941681) (lf 1941681))) (node (node (lf 86321394720907) (lf 136902151184567) (lf 1099011914909499570) (lf 86321394720907)) (node (lf 1677910023) (lf 14564335817) (lf 95667175669776) (lf 1677910023)) (node (lf 4362346521) (lf 14832836821) (lf 1966192) (lf 4362346521)) (node (lf 792729753094504590) (lf 66528037642343) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 5301985295) (lf 138001260044443) (lf 4722911483303528562776) (lf 5301985295)) (node (lf 101715094462601) (lf 15906480331) (lf 1245208) (lf 101715094462601)) (node (lf 100617059360903) (lf 14966907031) (lf 100617059360903) (lf 100617059360903)) (node (lf 132504104607919) (lf 138004481728715) (lf 132504104607919) (lf 132504104607919)))) (node (node (node (lf 9597689991) (lf 3825639475) (lf 7449960495) (lf 9597689991)) (node (lf 97317584773257) (lf 576496490458316832) (lf 1056879) (lf 97317584773257)) (node (lf 3959660571) (lf 999913480378695822) (lf 126456051843126) (lf 3959660571)) (node (lf 15772115115) (lf 5503533082) (lf 15772115115) (lf 15772115115))) (node (node (lf 2885804043) (lf 101167352135830) (lf 138005152948435) (lf 2885804043)) (node (lf 12013723795) (lf 127007486189767) (lf 3162411) (lf 12013723795)) (node (lf 8117414157133615939724) (lf 1080978823225868432) (lf 128655746220096) (lf 8117414157133615939724)) (node (lf 1062952877965000844) (lf 4353927054535982596134) (lf 1062952877965000844) (lf 1062952877965000844))) (node (node (lf 112710479093899) (lf 136352328261814) (lf 136905641320661) (lf 112710479093899)) (node (lf 10268893331) (lf 15638012041) (lf 113259361976336) (lf 10268893331)) (node (lf 106113677893785) (lf 14832803989) (lf 131956831289446) (lf 106113677893785)) (node (lf 96218677297294) (lf 136905372803273) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 113809185431687) (lf 1126003273486385306) (lf 136905641107641) (lf 113809185431687)) (node (lf 119307817394325) (lf 14027432077) (lf 105563585773596) (lf 119307817394325)) (node (lf 100067236438150) (lf 118761350283414) (lf 100067236438150) (lf 100067236438150)) (node (lf 16174686353) (lf 1126029664987136170) (lf 16174686353) (lf 16174686353)))) (node (node (node (lf 11208351879) (lf 65424767508519) (lf 132507057856721) (lf 11208351879)) (node (lf 6493974569610265067656) (lf 106115288670369) (lf 2048222) (lf 6493974569610265067656)) (node (lf 102814874558611) (lf 62127843434513) (lf 136351656640566) (lf 102814874558611)) (node (lf 129204361715851) (lf 14832795804) (lf 129204361715851) (lf 129204361715851))) (node (node (lf 13624254603) (lf 1515577) (lf 134706483585203) (lf 13624254603)) (node (lf 14161436819) (lf 13893165191) (lf 3342663) (lf 14161436819)) (node (lf 2147696654) (lf 14295916691) (lf 1687630) (lf 2147696654)) (node (lf 495422350444281894) (lf 128108608413863) (lf 495422350444281894) (lf 495422350444281894))) (node (node (lf 13758505101) (lf 32989308665898) (lf 8121147507) (lf 13758505101)) (node (lf 12282159251) (lf 129206509478091) (lf 131951059927056) (lf 12282159251)) (node (lf 105563922071704) (lf 14564352199) (lf 133056611369066) (lf 105563922071704)) (node (lf 62126769446959) (lf 136355549880520) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 783705509597364358) (lf 35738222026781) (lf 136905573990584) (lf 783705509597364358)) (node (lf 101715631349897) (lf 1695823) (lf 128653330300956) (lf 101715631349897)) (node (lf 1035927981531652230) (lf 16711885013) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 63225610018867) (lf 1941613) (lf 63225610018867) (lf 63225610018867))))) (node (node (node (node (lf 1138823) (lf 102816619585683) (lf 16175177933) (lf 1138823)) (node (lf 88520417992845) (lf 12953559227) (lf 16846250171) (lf 88520417992845)) (node (lf 7969822190145161576596) (lf 114912858300615) (lf 126455514972206) (lf 7969822190145161576596)) (node (lf 58827026554891) (lf 136903762026649) (lf 58827026554891) (lf 58827026554891))) (node (node (lf 7305658333200028598407) (lf 531455546046595094) (lf 132506722107568) (lf 7305658333200028598407)) (node (lf 7674638256168252833928) (lf 1679561) (lf 8658034753) (lf 7674638256168252833928)) (node (lf 102264984453258) (lf 132505178595473) (lf 128655343566906) (lf 102264984453258)) (node (lf 1941675) (lf 194621209362531) (lf 1941675) (lf 1941675))) (node (node (lf 13624369291) (lf 66524816023605) (lf 1126034063570518226) (lf 13624369291)) (node (lf 116558702747794) (lf 14564270279) (lf 3187075) (lf 116558702747794)) (node (lf 2214830097) (lf 14832804051) (lf 136353267253326) (lf 2214830097)) (node (lf 97318524510351) (lf 127558852591782) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 43433863553039) (lf 103916399648923) (lf 7986798647) (lf 43433863553039)) (node (lf 119307280507029) (lf 128656686538890) (lf 102264782405656) (lf 119307280507029)) (node (lf 30239724216359) (lf 14967005383) (lf 30239724216359) (lf 30239724216359)) (node (lf 11879702673) (lf 495455339819909162) (lf 11879702673) (lf 11879702673)))) (node (node (node (lf 1543626759) (lf 102266796662930) (lf 7584210991) (lf 1543626759)) (node (lf 114909770817679) (lf 105565801365660) (lf 70376529559612) (lf 114909770817679)) (node (lf 1269787) (lf 999913480378728646) (lf 105565330604086) (lf 1269787)) (node (lf 11745452171) (lf 6174687306) (lf 11745452171) (lf 11745452171))) (node (node (lf 109960827576454) (lf 101717107859607) (lf 531488535422320690) (lf 109960827576454)) (node (lf 10403094675) (lf 1630279) (lf 3326211) (lf 10403094675)) (node (lf 6936696433977169445004) (lf 941365585509941392) (lf 113262583201856) (lf 6936696433977169445004)) (node (lf 1548429) (lf 16242262243) (lf 1548429) (lf 1548429))) (node (node (lf 9731940491) (lf 136901614297241) (lf 1126033512673722546) (lf 9731940491)) (node (lf 3691192343) (lf 15638077641) (lf 100065222246416) (lf 3691192343)) (node (lf 4362346513) (lf 16443449557) (lf 1982578) (lf 4362346513)) (node (lf 96768768688294) (lf 136905372803303) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 96216999387275) (lf 846779546229620890) (lf 4722911483303528562744) (lf 96216999387275)) (node (lf 119307280507017) (lf 13758980237) (lf 136349643374616) (lf 119307280507017)) (node (lf 127005875364007) (lf 122060287918278) (lf 127005875364007) (lf 127005875364007)) (node (lf 132503030849681) (lf 138004481728683) (lf 132503030849681) (lf 132503030849681)))) (node (node (node (lf 11208302727) (lf 4094107701) (lf 7449927759) (lf 11208302727)) (node (lf 114909770817673) (lf 576496490458251296) (lf 974959) (lf 114909770817673)) (node (lf 221203) (lf 999912930287337614) (lf 128655075131446) (lf 221203)) (node (lf 15771984011) (lf 1810525) (lf 15771984011) (lf 15771984011))) (node (node (lf 2885902347) (lf 828762948696850582) (lf 138005152948403) (lf 2885902347)) (node (lf 14161207443) (lf 15503794375) (lf 3326251) (lf 14161207443)) (node (lf 8117414155484147122316) (lf 1728595) (lf 131954281152576) (lf 8117414155484147122316)) (node (lf 1433647) (lf 4353927054535982366758) (lf 1433647) (lf 1433647))) (node (node (lf 13758472331) (lf 136351858475160) (lf 16645005554) (lf 13758472331)) (node (lf 100615582834823) (lf 8560262142083443769480) (lf 1179664) (lf 100615582834823)) (node (lf 106113677893777) (lf 16443416725) (lf 133056342933606) (lf 106113677893777)) (node (lf 1450033) (lf 136355549880550) (lf 1450033) (lf 1450033))) (node (node (lf 113811198713999) (lf 1126002723126591642) (lf 136904835801273) (lf 113811198713999)) (node (lf 101715094446217) (lf 15906611405) (lf 113260167282716) (lf 101715094446217)) (node (lf 126456052433063) (lf 122060287819926) (lf 126456052433063) (lf 126456052433063)) (node (lf 132504104607889) (lf 1062978719843958954) (lf 132504104607889) (lf 132504104607889)))) (node (node (node (lf 13355835527) (lf 65424767508503) (lf 132506789224625) (lf 13355835527)) (node (lf 7674566190327676371080) (lf 106115490054320) (lf 1056889) (lf 7674566190327676371080)) (node (lf 102814874558603) (lf 132505178595533) (lf 105565599039546) (lf 102814874558603)) (node (lf 129205167022219) (lf 14832730268) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 10403045515) (lf 35737953558569) (lf 138005018599635) (lf 10403045515)) (node (lf 7748434236364146507923) (lf 127007486173319) (lf 3293523) (lf 7748434236364146507923)) (node (lf 2147663886) (lf 16309182611) (lf 126457662455886) (lf 2147663886)) (node (lf 495422350444281870) (lf 127008828350631) (lf 495422350444281870) (lf 495422350444281870))) (node (node (lf 13758603405) (lf 32989308665882) (lf 8121147495) (lf 13758603405)) (node (lf 12282159239) (lf 113813212455051) (lf 133050571571216) (lf 12282159239)) (node (lf 105563922071696) (lf 14564352151) (lf 136355146301546) (lf 105563922071696)) (node (lf 62125695688721) (lf 61030211084363) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 927820697673220230) (lf 4362575931) (lf 1121530463204868280) (lf 927820697673220230)) (node (lf 119309428072601) (lf 495439944778072134) (lf 133051376877596) (lf 119309428072601)) (node (lf 3825541159) (lf 14564368537) (lf 3825541159) (lf 3825541159)) (node (lf 32439284424723) (lf 7584194667) (lf 32439284424723) (lf 32439284424723))))) (node (node (node (node (lf 1204359) (lf 133603213631667) (lf 7584211051) (lf 1204359)) (node (lf 88520417992841) (lf 106115557187741) (lf 138004951548090) (lf 88520417992841)) (node (lf 7969822186296669536392) (lf 114912858300559) (lf 128654538260526) (lf 7969822186296669536392)) (node (lf 1342104577880973322) (lf 136903761928345) (lf 1342104577880973322) (lf 1342104577880973322))) (node (node (lf 84122371432583) (lf 531454995955236886) (lf 1085497268139327664) (lf 84122371432583)) (node (lf 1204243) (lf 1745097) (lf 8657969217) (lf 1204243)) (node (lf 121506840682651) (lf 132505178579089) (lf 131953878499386) (lf 121506840682651)) (node (lf 1548465) (lf 133606435250403) (lf 1548465) (lf 1548465))) (node (node (lf 13624500363) (lf 66524816023577) (lf 1126034063570518194) (lf 13624500363)) (node (lf 1237015) (lf 15638012103) (lf 83572547584016) (lf 1237015)) (node (lf 4362346525) (lf 16443416787) (lf 1884262) (lf 4362346525)) (node (lf 97318524477583) (lf 127008761233574) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 3154239499) (lf 138001394393267) (lf 2039929) (lf 3154239499)) (node (lf 101715631349911) (lf 14027432139) (lf 105563317338136) (lf 101715631349911)) (node (lf 30239724199943) (lf 14967005335) (lf 30239724199943) (lf 30239724199943)) (node (lf 16174686383) (lf 495454789460115498) (lf 16174686383) (lf 16174686383)))) (node (node (node (lf 2617434119) (lf 133053122240658) (lf 7449960551) (lf 2617434119)) (node (lf 97316510998665) (lf 1581121) (lf 70375992688700) (lf 97316510998665)) (node (lf 3959660571) (lf 936862535504150670) (lf 113261912113206) (lf 3959660571)) (node (lf 15772016811) (lf 6174687258) (lf 15772016811) (lf 15772016811))) (node (node (lf 109961364447366) (lf 100617327796375) (lf 531487984525656114) (lf 109961364447366)) (node (lf 12013707411) (lf 1468229558448218118) (lf 3178789) (lf 12013707411)) (node (lf 8117288054694580748428) (lf 1080978823360118928) (lf 1572928) (lf 8117288054694580748428)) (node (lf 1941693) (lf 1892455) (lf 1941693) (lf 1941693))) (node (node (lf 112709673787531) (lf 136902151184537) (lf 2007157) (lf 112709673787531)) (node (lf 3691175943) (lf 14027399305) (lf 102264245534736) (lf 3691175943)) (node (lf 35736342700049) (lf 14564368533) (lf 2031736) (lf 35736342700049)) (node (lf 96768768688270) (lf 132506789404873) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 113809185431691) (lf 1126003273486450858) (lf 136905641238745) (lf 113809185431691)) (node (lf 119309428007063) (lf 14832771277) (lf 100066027552796) (lf 119309428007063)) (node (lf 127005338427527) (lf 999917878626533526) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953460881) (lf 138004481532075) (lf 12953460881) (lf 12953460881)))) (node (node (node (lf 13355786375) (lf 1499191) (lf 7449927727) (lf 13355786375)) (node (lf 114910844559497) (lf 576496490189815840) (lf 8590901358) (lf 114910844559497)) (node (lf 221195) (lf 1712209) (lf 131953610063926) (lf 221195)) (node (lf 102816082649227) (lf 761885) (lf 102816082649227) (lf 102816082649227))) (node (node (lf 9597722763) (lf 101167352037526) (lf 134706483716307) (lf 9597722763)) (node (lf 12013756563) (lf 13490512007) (lf 3309875) (lf 12013756563)) (node (lf 8117414157133615890572) (lf 1522279351851835410) (lf 133053792796736) (lf 8117414157133615890572)) (node (lf 26941189349391) (lf 128108608643271) (lf 26941189349391) (lf 26941189349391))) (node (node (lf 10537279629) (lf 136352328261784) (lf 16443654356) (lf 10537279629)) (node (lf 10268893319) (lf 1663051) (lf 126453501706256) (lf 10268893319)) (node (lf 106113677861009) (lf 9003002018649834406036) (lf 136354877866086) (lf 106113677861009)) (node (lf 35737416622121) (lf 131957033582792) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 113811198697611) (lf 1548349) (lf 136905574121688) (lf 113811198697611)) (node (lf 119307280490633) (lf 14832738445) (lf 1277980) (lf 119307280490633)) (node (lf 126455515504774) (lf 122059885166742) (lf 126455515504774) (lf 126455515504774)) (node (lf 1466419) (lf 1126029664986939562) (lf 1466419) (lf 1466419)))) (node (node (node (lf 11208417415) (lf 65424633159703) (lf 132506990739664) (lf 11208417415)) (node (lf 7674638247921714299016) (lf 106115490054304) (lf 1056881) (lf 7674638247921714299016)) (node (lf 85772310036618) (lf 114912858316945) (lf 113262180548666) (lf 85772310036618)) (node (lf 1450155) (lf 1827023) (lf 1450155) (lf 1450155))) (node (node (lf 11476787339) (lf 35737953558553) (lf 138005018599603) (lf 11476787339)) (node (lf 86321931657363) (lf 15503777927) (lf 3318163) (lf 86321931657363)) (node (lf 1745010702) (lf 133055135768722) (lf 128656685744206) (lf 1745010702)) (node (lf 495422350444249102) (lf 127558852821190) (lf 495422350444249102) (lf 495422350444249102))) (node (node (lf 1171471) (lf 32989308600346) (lf 8121147447) (lf 1171471)) (node (lf 819738705199775878) (lf 129206509461643) (lf 136349106503696) (lf 819738705199775878)) (node (lf 105563922038928) (lf 14967054535) (lf 133057014022256) (lf 105563922038928)) (node (lf 35737416572945) (lf 59930564976683) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 927837190414786698) (lf 4094124061) (lf 136904768684216) (lf 927837190414786698)) (node (lf 119309428007049) (lf 495439944778072078) (lf 136349911810076) (lf 119309428007049)) (node (lf 1400875) (lf 16711885001) (lf 1400875) (lf 1400875)) (node (lf 63225878470707) (lf 132507057873101) (lf 63225878470707) (lf 63225878470707))))) (node (node (node (node (lf 1204363) (lf 133602945163411) (lf 7584211047) (lf 1204363)) (node (lf 114908697059465) (lf 12685107357) (lf 70376529690716) (lf 114908697059465)) (node (lf 7969822190145161576584) (lf 114912858267791) (lf 131953073193006) (lf 7969822190145161576584)) (node (lf 1342130966965346314) (lf 1117012018828214424) (lf 1342130966965346314) (lf 1342130966965346314))) (node (node (lf 110511187370119) (lf 101717107957927) (lf 1990771) (lf 110511187370119)) (node (lf 1812127763) (lf 1745101) (lf 3162371) (lf 1812127763)) (node (lf 103914654638221) (lf 132505178546321) (lf 133053390143546) (lf 103914654638221)) (node (lf 1450125) (lf 15705358563) (lf 1450125) (lf 1450125))) (node (node (lf 7453250302387237781643) (lf 106115288719513) (lf 1126034063570387122) (lf 7453250302387237781643)) (node (lf 1677910035) (lf 13490512009) (lf 85771570872336) (lf 1677910035)) (node (lf 2214797329) (lf 14295916693) (lf 1917034) (lf 2214797329)) (node (lf 96218744414351) (lf 1908841) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 3154239495) (lf 138001260109979) (lf 66528440393785) (lf 3154239495)) (node (lf 119307817394327) (lf 14832738507) (lf 113259898847256) (lf 119307817394327)) (node (lf 56628540203047) (lf 14161600663) (lf 56628540203047) (lf 56628540203047)) (node (lf 106114751783057) (lf 130307900334283) (lf 106114751783057) (lf 106114751783057)))) (node (node (node (lf 4764917767) (lf 133053390676114) (lf 7449960527) (lf 4764917767)) (node (lf 114910844559501) (lf 576496490458316848) (lf 1056887) (lf 114910844559501)) (node (lf 237595) (lf 999913480378728590) (lf 1490998) (lf 237595)) (node (lf 12550758539) (lf 6174621722) (lf 12550758539) (lf 12550758539))) (node (node (lf 1138699) (lf 101167352135846) (lf 138005152948451) (lf 1138699)) (node (lf 10403111059) (lf 13893181639) (lf 3309861) (lf 10403111059)) (node (lf 8117414157133615939732) (lf 1080978823360086160) (lf 126456722931776) (lf 8117414157133615939732)) (node (lf 1941645) (lf 4353927054535982596166) (lf 1941645) (lf 1941645))) (node (node (lf 10537246859) (lf 105565532897432) (lf 8121131123) (lf 10537246859)) (node (lf 100615582834835) (lf 15638143177) (lf 105562780467216) (lf 100615582834835)) (node (lf 88521223381137) (lf 16443482325) (lf 128658296356966) (lf 88521223381137)) (node (lf 96768768655502) (lf 136904835915977) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 96216999387271) (lf 1126003273486450842) (lf 136905641238713) (lf 96216999387271)) (node (lf 101715631349909) (lf 15906513101) (lf 102265050841116) (lf 101715631349909)) (node (lf 127005875298439) (lf 122060287918230) (lf 127005875298439) (lf 127005875298439)) (node (lf 16174817457) (lf 1126029664987136202) (lf 16174817457) (lf 16174817457)))) (node (node (node (lf 10134610055) (lf 31339772698647) (lf 7449731119) (lf 10134610055)) (node (lf 114910844690577) (lf 106115557171361) (lf 2056415) (lf 114910844690577)) (node (lf 483355) (lf 44535523123217) (lf 133053121708086) (lf 483355)) (node (lf 129205167055019) (lf 14832795852) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 10403029131) (lf 100617260679318) (lf 134706483716275) (lf 10403029131)) (node (lf 14161240211) (lf 15503843527) (lf 3350935) (lf 14161240211)) (node (lf 2147696662) (lf 16309199059) (lf 136352327729216) (lf 2147696662)) (node (lf 216198623455920142) (lf 128108608643239) (lf 216198623455920142) (lf 216198623455920142))) (node (node (lf 112710479126669) (lf 1531963) (lf 16645005524) (lf 112710479126669)) (node (lf 12282175639) (lf 7181295691) (lf 128652524994576) (lf 12282175639)) (node (lf 88521156264080) (lf 14967054547) (lf 131957099724906) (lf 88521156264080)) (node (lf 35737416622097) (lf 136355080093896) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 113811198697607) (lf 35738222026805) (lf 136905574121656) (lf 113811198697607)) (node (lf 119309428007061) (lf 8707854109071898132620) (lf 126454307012636) (lf 119309428007061)) (node (lf 126456052375686) (lf 1777753) (lf 126456052375686) (lf 126456052375686)) (node (lf 32439284441139) (lf 1126029114627145898) (lf 32439284441139) (lf 32439284441139)))) (node (node (node (lf 13355901063) (lf 531455546046693414) (lf 132506990739632) (lf 13355901063)) (node (lf 7674638256168252850316) (lf 106115489988768) (lf 1056833) (lf 7674638256168252850316)) (node (lf 102265051635858) (lf 132505178595529) (lf 1523770) (lf 102265051635858)) (node (lf 1548459) (lf 1859683) (lf 1548459) (lf 1548459))) (node (node (lf 13624270987) (lf 66524816023607) (lf 138005018468531) (lf 13624270987)) (node (lf 117108525703317) (lf 1035941177416278150) (lf 3309923) (lf 117108525703317)) (node (lf 1318945) (lf 6241820755) (lf 131955220676686) (lf 1318945)) (node (lf 495421800352890894) (lf 127558852821158) (lf 495421800352890894) (lf 495421800352890894))) (node (node (lf 3154255887) (lf 32438948806682) (lf 7986896999) (lf 3154255887)) (node (lf 84122774184073) (lf 113263389532298) (lf 85772107743256) (lf 84122774184073)) (node (lf 19596214312) (lf 14967054487) (lf 136355548954736) (lf 19596214312)) (node (lf 62126769446929) (lf 495455339820105802) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 927837190414786694) (lf 4362575925) (lf 16846315755) (lf 927837190414786694)) (node (lf 6789122479188201341064) (lf 495439944778039310) (lf 105564793733166) (lf 6789122479188201341064)) (node (lf 32438747488267) (lf 14564270233) (lf 32438747488267) (lf 32438747488267)) (node (lf 63225610002451) (lf 16175177963) (lf 63225610002451) (lf 63225610002451))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x158e26981db0a01 0x77e0ed81df09fd 0x77c26481d9099d 0x101c204853a83bf) (w 0x159616482a88993 0x159e18982c1061d 0x140e2a8840b0a05 0x140c20384150a0d)) (q (w 0x15a60eb82948a07 0x15ae2a283c90a99 0xc3a2b6c117026d 0x15c6039856f863a) (w 0xef22b9c1170a3d 0xdfc1544575874a 0x15e608b85208aef 0x8c22bdc4070929))) (q (q (w 0x5c188457d8472 0x160617285648aff 0xc8415445838622 0xbdc1544585863a) (w 0x162616d82a88b0f 0x6e22c5c19703a1 0x5f4138458d82ce 0x16460ec82948b1f)) (q (w 0xdca2c9c0c50461 0x10342a8459581aa 0x45c09c4597880a 0x160e2c183128b33) (w 0x166e22d845d0a21 0x166c28c84630aa9 0x16760c081ba8b37 0x222cfc14b09a5)))) (q (q (q (w 0xb6c18545a18412 0x169613d828e8b47 0x107a0dcc1d90371 0xdca2d3c42305de) (w 0xeca2d4c2c10592 0x125c2d145ab8792 0xafc18d82a88b47 0x32c09d45ad8582)) (q (w 0x16c613d82908b5f 0xf2c2d9c16b077d 0x14cc27f850b0a5e 0xe0423e45b58a6e) (w 0x46408d80088b6f 0x16ee0d282a08b73 0xadc18545bd853a 0x15de1bd85768b7f))) (q (q (w 0x47e0908007023d 0x4862a1845d0a19 0xa7a2e0c18b0399 0x5ac11b45c383c2) (w 0x14b411f854c8b8b 0xec0e845c78a1e 0x9bc020826c8b93 0x120c0cb83f48b97)) (q (w 0x14dc22c85348b9b 0x142c22e85368a6b 0x174622e854c8b9f 0x7a414d45d38a1e) (w 0x175e1d283f08bab 0x15322ecc2af0621 0x12842a645db8936 0x14b4251854c8bbb))))) (q (q (q (q (w 0x17860f7829e8bbf 0xc44185803f00f1 0x17960b583c28bc7 0x13e22f3c16b03a1) (w 0x105c29545e98502 0x172413845eb89fe 0x151a2e4c497032a 0x43c27a45ed8742)) (q (w 0x17c60ca81cc8bdf 0x7942d345f380ea 0x17d619c836e8b4f 0xb2c1eb45f786f6) (w 0x155a2fcc421083e 0x83a2fdc40d080e 0x17742a445fd8866 0x33c10182308bbb))) (q (q (w 0xb241678422819f 0x155c20885068bff 0x102c20285048c03 0x10442a345058c02) (w 0xe5427a46018a02 0xc7c1e682d28c07 0x67c0d683f48c0b 0xa9415383308c0f)) (q (w 0x182e14082908c13 0x183613e818104b9 0x6fa307c1fd04b5 0x130c25346118302) (w 0x129e0af8001095a 0x75c0dd41838306 0x18561d083e08c27 0x122230bc3fb0919)))) (q (q (q (w 0x113c2154619889a 0x7340be825c8c37 0x9d409f82908c3b 0x18860e982928c3f) (w 0x88a311c2750521 0x8fc275462582c2 0x9d42c74627847a 0x18a618f82a88b1f)) (q (w 0xfda315c167037d 0xfda316c0410086 0x6f2317c03d007e 0x8fc14a463182ce) (w 0x18d613c82908c67 0x88231bc1fd043d 0x18ee12086398196 0xdb62bb80d106d9))) (q (q (w 0x18f60cf81a50399 0x1362216c3330859 0x6cc0ec850703ae 0x90612085368a0f) (w 0xaa231fc2b70625 0x16a41b786418692 0xabc185464385da 0x7401083728c8b)) (q (w 0x19261eb841c8c8f 0xaa2325c2b906e9 0x115423a464d8686 0xc0e181836a8c9f) (w 0x8da328c3d508e9 0x7ec253465382ea 0xa24095465583ee 0xa7232cc04f0caf)))))) (q (q (q (q (q (w 0x81411b465b84a6 0x197e10282728cbb 0x122a330c28304e1 0xe542464663889a) (w 0xe64153839a8ccb 0xe6e02183128733 0x110a2cac5770b29 0x8142254667869e)) (q (w 0x9ec12d46698902 0x19b622c84948cd7 0x19be16582c10785 0xa42305c49f0c15) (w 0xfec1ef46718946 0xb1c0164673880a 0xf2c2114675802a 0x19e60a8829c8cef))) (q (q (w 0xe3a33dc117071d 0x107233ec2d7021e 0x2233fc4230352 0x11fc19e46818316) (w 0x1a1603081388d07 0x1262343c10d026d 0x4401646898902 0xdd2345c0a3013e)) (q (w 0x178a346c39d056e 0xc3a2f1c3110032 0x1252347c0430076 0x814222469188b6) (w 0x1a5622b84428d27 0xfda1d7c3c7075d 0xa1433c46978346 0x1a6e23f84988d33)))) (q (q (q (w 0x1a761b5801f06dd 0xc2a34fc1170cd5 0xc4a350c30f0036 0xafc1b546a3802e) (w 0x740ba46a58d3a 0x962353c22f0462 0x2cc11846a984f6 0xf1400f82368d57)) (q (w 0x1ab61ec83bc803f 0xe32357c3cb08e9 0x11c4118438d8216 0x1ace08b825e8d63) (w 0x11f235ac0cb026d 0x115c22346b787aa 0x1aee19284208d73 0xfd435ec19d0841))) (q (q (w 0x1b0603082fc8d7f 0xb7a1d7c3af08e9 0x1b0e1f883ef008a 0x1262362c2b706d5) (w 0x127424a46c7873a 0x1b2e12286708d93 0x1b36118801d045d 0x30a367c24908f1)) (q (w 0xe742df46d1815a 0x175e23f85d68b7f 0x17da369c34f08ad 0xac430245f781a2) (w 0x18161ce864a8563 0x2325c49f0929 0x12ac00044a98952 0x12ae256815e8003))))) (q (q (q (q (w 0x12c20afc4af02bd 0x12f425d44ad8986 0x12a625e84a8895f 0x2258c4b70965) (w 0x127c2d24001896e 0x12de20684948967 0x82a25dc3d70845 0xb5c1c544bd8452)) (q (w 0x169617984208987 0x1b56139819f04dd 0x199a36bc27b0525 0xd1422546678686) (w 0xb5c33946d9888a 0x1b7620784948db7 0xc2c36fc03f05c1 0x9f433246e18622))) (q (q (w 0x1b8e22886ae8ccb 0x19f2372c289053d 0xc6436046e7872a 0x1bae22e84948dd3) (w 0xdd2376c3cb0cfd 0x118424a46ef857a 0x12341fc84208de3 0xe54140848a8de7)) (q (w 0x6400446f5889e 0x164e0fa85928def 0xbea37cc2390529 0xa7a37dc40f05ae) (w 0x1bfe0f786fd8506 0xdd2380c3ff083d 0x113c24347038036 0x1c1e1b186ac8e0b)))) (q (q (q (w 0xdcc1b580b30679 0xacc1e683bc8e13 0x1c2e15983bc879b 0x1c3621082cb083d) (w 0xe8c19a84af097d 0x12be0f98422866b 0xdca25fc3a507dd 0x36c377470f81ae)) (q (w 0x1c4636881048ddf 0x1c4e1e282c5077d 0xe9425f82e70d85 0x1c5e15e83728e2b) (w 0x9c238cc20d04e5 0x1c760cd871b8236 0xfda38fc4830931 0x64413847218322))) (q (q (w 0xb0438447238506 0xacc3844725854a 0x8141174727854a 0x1cae16b82fc8e53) (w 0xa82396c2390521 0x1a5c1f7472f83e6 0x1cce124829a8e63 0xefc1de802102e1)) (q (w 0x1cde10782368e6b 0xfba39cc3410b01 0xf44154473b87fa 0xdf41bc82a88e7b) (w 0x1c2e1e7870a8e7f 0xe0e1c283830551 0x193a1c2c24d0541 0xf2c3578741869e))))))) (q (q (q (q (q (q (w 0xd2417685648e87 0xa941e8864e8acb 0x1d1e126847c8e8b 0x9b413880b50419) (w 0xa94165864e8e93 0x1d3610182368e97 0x8d41a283b906e1 0x92c06b847d08f2)) (q (w 0x1d461c9838c8e9f 0x11123a9c1170d09 0xd6c11846b18d62 0x1d5e102826e8eab) (w 0x1a9a3acc2830535 0xe94385475b840a 0x1d7e15b83bc8ebb 0x15fe15c857f06e5))) (q (q (w 0x5d23b0c06d0625 0xabc38447638796 0xf41874765854a 0x1cee16c873a8ecf) (w 0x122a3b4c0d90d19 0x640b8476b889e 0x1dbe0a9829c8edb 0x19023b8c2490539)) (q (w 0x8ec0af477385ce 0x1dd616e830e8477 0x1dde19d80d906dd 0x1de619b84510885) (w 0x10722b7c2d90add 0xc6c1e585bf05d2 0x18a618d86288ef7 0xaa418f83d10cfd)))) (q (q (q (w 0xc7e18f86448efb 0xadc2df86df0621 0x1b7e15786e08c8b 0x19323bfc20904e5) (w 0xaec1e1464d85ce 0xd0419e42bb82de 0xdcc05986c48f03 0x1a323c1c2b7073a)) (q (w 0x11e23c2c0b7015e 0xb3c35647878456 0x16841374789877a 0xaa4179841c8f17) (w 0x1e3e1e583bc8f1b 0x11dc3c8c34b08a9 0x1e561cf83b08f27 0x223cbc2cf07b1))) (q (q (w 0xdca3ccc01d0166 0x91428c479b8572 0x1e7e1d283f68f3b 0xae41b983410b05) (w 0x18840e647a18c0a 0x1e8e0ec82928c43 0x9fe121827f0521 0x12a2255c1d50955)) (q (w 0x57a089c113022a 0xb642b8415f83aa 0x640e281708ae3 0xd2c1a084428f4b) (w 0x1ea603781ce8f4f 0x1e9a3d5c19704e1 0x7940e647a7874a 0x1ebe03a83128f5b))))) (q (q (q (q (w 0x7423d8c17703a1 0x73a3d9c1cf033a 0xb9417047b583d6 0xfc417482de8f6f) (w 0x7b437247b987ee 0x4c405581348f77 0x28c168868a8f7b 0x12fc1d286968f7f)) (q (w 0x9c405a826c8d2f 0x1f0e0d284208f83 0x4ba3e2c2f30c91 0xe3a3e3c12d0356) (w 0x7b403c47c985ae 0x1f2e003800503c2 0xc423e6c10f0271 0x6f23e7c2b900e2))) (q (q (w 0x1d0423a47d182c2 0x1f4e1ea864e8e83 0x1f561b5879906e5 0x17e2312c6250789) (w 0xb9419547d783ca 0x1f6e3c083728fb3 0x112a3eec0b10011 0x1edc18847df8416)) (q (w 0xc4439c83728f6f 0xdbc16182be8e73 0x1cfc23c47e186ea 0x1f960b582348fc7) (w 0x107a3f3c1610449 0x5c41e247e98346 0x1fb634d85468fd7 0xae4302834106e5)))) (q (q (q (w 0x152419184d28fdf 0xf123f8c1d903ae 0xadc3f547f3856e 0x1fde3ed83748feb) (w 0xcc23fcc1db0999 0x1ce434647fb85da 0x1d6239cc2b70c7e 0xadc1e147fd83de)) (q (w 0xb3c16283728fff 0x200e0c082589003 0x201600c801b0789 0x6ea403c161037d) (w 0xe1c1b7480983b2 0xa8c2d486de9017 0x203e0b38544901b 0xb82408c3cb077d))) (q (q (w 0xee40ba481387d2 0x15f62be8290902b 0xfda214c3a10851 0x134240bc3f105d2) (w 0x4ea40cc06900be 0x2076065881b80d2 0x13d2407c80f0a1d 0xffc1f8481f8502)) (q (w 0x167e2cf852c9043 0x9c41ce804305bd 0xfdc1f881ad0932 0x2e41058191102e) (w 0x9c2411c4450886 0x14aa412c3f1035a 0x67c0e5482780d2 0x72c01d86f69053)))))) (q (q (q (q (q (w 0x120410646f7839a 0x1bda415c27104d6 0x624416c2710f82 0x20c60f286f6905f) (w 0x20ce22286d908ad 0x9c241ac22704a1 0x17e241bc1890c7a 0x20041eb483987fe)) (q (w 0x20ee19d87e09003 0x1d7a41ec169046d 0x202a41fc78308e6 0x202e15182a7067a) (w 0x20aa3fbc4810fed 0xfda420c26b0162 0xe7c1f04843832e 0x20140b681ce87c3))) (q (q (w 0xb2c20c8328908b 0x740e7441985de 0x21263ee8847802e 0xfd41f9847f0751) (w 0x21360c688209097 0x11dc23c82cf07a9 0xd2c15286b6909f 0xcba35bc84f08aa)) (q (w 0xcaa196c32d0546 0x6a40e5432f854e 0x10dc1d448518346 0x2156014810090a7) (w 0x72a42bc3cb083d 0x20640dd4859876e 0x217619382a890b7 0xcf43848005057d)))) (q (q (q (w 0x2186239879690bf 0x15d616782c30ae9 0x1d62431c0430245 0x127c29648658492) (w 0x21a6124822e90cf 0x17e2435c2cb07b1 0x92423e486d835a 0x10e405c820e90df)) (q (w 0x1a92439c23110e3 0x72a43ac36b058a 0x2c41074877807a 0x73a43cc235045e) (w 0x11fc411487790ee 0x21e4132822e9047 0x21f60a086b490f7 0x21fe12682850539))) (q (q (w 0x4e2440c2c70055 0xbbc1fa4883821a 0x221e086860c910b 0x222613e810d04b5) (w 0x1672445c0690a19 0x11fc25f488d8822 0x1c8e2418722897f 0x18fa3d3c47f0f4d)) (q (w 0x54443f463f873a 0x1b161ce86c490ff 0x1b5a38ec4830e39 0x12043bf488f893e) (w 0xc7e1ce831e8eff 0x1fba3e7c39d0f9d 0x126c3b547ef873a 0x185e24e86168ed7))))) (q (q (q (q (w 0x20f2448c18d0f59 0xb24392483d81b6 0x15fe1ce857e8e4b 0x9fa3b2c39d0ec9) (w 0x125c3fb427f8936 0x19161ce86448fef 0x2032390c4830e41 0xe7439c480d873a)) (q (w 0x1a5e23f86968e73 0x121a449c49b0cd9 0x126c37a4487893a 0x1d3e1bc874e8deb) (w 0x1caa38ac47f0e29 0x10143644895881e 0x189622e8624912f 0x1f603e800300fd))) (q (q (w 0x202203fc37d0ec9 0x102437447658816 0x1e861ce87a08dd3 0x1642404c45f096d) (w 0x5c3814591894a 0x841dc81768e07 0x226e0d181ca9133 0xb7a44ec3ed0399)) (q (w 0x140ba489f85ca 0xafc1b948a1841e 0x22960b585f89147 0x213a453c0170469) (w 0x2dc22548a982d6 0x22b610386809157 0x1bda457c8a90469 0xfac1d548b18082)))) (q (q (q (w 0xefc38983d89167 0x22d61e584768e27 0x14e245bc1690011 0x47245cc4d30632) (w 0x6340e548bb815e 0x22fe14185d4917b 0x55a460c2d10059 0xec41548c38646)) (q (w 0x231e0f78864918b 0x8c2464c35f0931 0xe543b548cb81ae 0x233e240826c919b) (w 0x472468c2051065 0x5ac38948d3800a 0x235e0f0875891ab 0x157246cc34508a9))) (q (q (w 0x10a427c48db889e 0x9c4021811c89f3 0xd3c3e948dd8f82 0x120c0cb882c8fa7) (w 0x23861ca861691bf 0x233a471c28704e1 0x46413548e5840a 0x120c1f848e7850a)) (q (w 0xdd4161864091d3 0xaf41e142c386de 0x644534641874e 0xb2c164847c914f) (w 0x23b6102845491d7 0x9b4139803b0c79 0x23c60d2887691df 0x9cc479c0af0461)))))))) (q (q (q (q (q (q (q (w 0x80c479826a91eb 0x23de0d483f091e7 0x8ba47cc0d90461 0x1e4c43748fb82d6) (w 0x1e463c8847c8f27 0x93c23c447788ee 0x14ec0b3850c91fb 0x1054208854e91ff)) (q (w 0x240e1e587349203 0xf8a482c05f0379 0x14e2483c1810822 0x59c31b490985ae) (w 0x118431b490b88c6 0x191e24b86468c6f 0x134a486c10f09dd 0x17c3184147828e))) (q (q (w 0x1f32487c4cd0a42 0x6ea488c4ef00be 0x244e208818100be 0x239248ac3230845) (w 0xd2c22b49178322 0x8f40a482909233 0x247606a80089237 0x1a429c491f81a2)) (q (w 0x248e03481bc9243 0x51427a4925882e 0x24a602f813a924f 0x13d2495c39d0a71) (w 0x166428f492d8c16 0xb34043802a925f 0x141c0ef8532810f 0x105c208853c83bf)))) (q (q (q (w 0x24c6003820a8a0f 0x72a499c1e7053d 0x111a49ac26d044e 0x7b414f4937840a) (w 0x9dc121828e9273 0xe4c0984243891e 0x24ee02e859884ef 0x23ba49ec42710f1)) (q (w 0xb5433d48ef832a 0x25060cc81cc927f 0x7322f8c06b0be1 0x1dc3d9494380ea) (w 0x122c2338290928b 0x122e0e9888e88cf 0x9ec4a3c49f0521 0x252e0d188569293))) (q (q (w 0x25224a6c11704b5 0xf741c7494f847e 0x9f447043dd891a 0xe0c37182a891c3) (w 0xc9e33b8325064e 0xa524a8c01902ed 0x1fec1874953894a 0x76444745678ace)) (q (w 0x9ec24f872c8ff7 0x255e03481ba92ab 0x25661fd82d7120d 0x10842ff82f30551) (w 0x1e7e23f879e92b7 0x245210bc2170275 0x434307491583e6 0x5940b1865492bb))))) (q (q (q (q (w 0x194254495f82fe 0x2e4105406780ce 0x256e1a4895a92c3 0xfd2233c4670929) (w 0x1cf24b1c19d0352 0x1cf621084230806 0x1cf4192c32510b9 0x259602a809e90bb)) (q (w 0x1f9411788771091 0x1a42cc484982d6 0x165c2fd854e92cf 0x17ee00981048b2f) (w 0x163e149858f0375 0x8d40be8161036d 0x9d408580c504e2 0x125c14981390276))) (q (q (w 0x1c6e0ca871a836f 0x1b524b4c11b11c5 0x68c138496b892e 0x171c305496d835a) (w 0xa4a305c52d09ea 0xa1c137496f83ae 0x25ce1d2881692e3 0x13ca4bac40107e9)) (q (w 0x69442b49778502 0x21724bdc1ad12f3 0x6444ba485d83e2 0x25f603b81d092eb) (w 0x25fe20784050a7d 0x19824c0c2d10055 0x260e24b8759033a 0x261620b84150a75)))) (q (q (q (w 0x23b22e5c4970b95 0x12742a44987869e 0x6240f181cc9313 0x189c3ce84e09317) (w 0x189c12084e489c3 0x189e0c888208483 0x15a2318c4150c61 0x6de0eb81b70472)) (q (w 0x1e7620b840b0a7d 0x4e24c6c56909a5 0x263e085813f1032 0x30a4c8c2d70601) (w 0xa9401481050156 0x2ac1a980c29327 0x83421b83f68157 0x125c13687c111ba))) (q (q (w 0xf541da8370932b 0x41404980910842 0x2dc068814f1326 0x6b402183f1023a) (w 0x125c0c889950c0e 0x151a048c14f0156 0x24429c84f50cfa 0x180c1c085b708f2)) (q (w 0xe74280898f029e 0x14b430984d28123 0x1404283817d1032 0x125c14382710322) (w 0x2460ad8091073a 0x1b42049c0690f99 0x125c4b640ab86a6 0x25b63e684f08c27)))))) (q (q (q (q (q (w 0x24c27a498f904e 0x53c280813f0a72 0x14b2048c39d0122 0x219c280813f131a) (w 0x472049c0910472 0x24b4296498d8076 0x24411c8093029e 0x85c0de4091827e)) (q (w 0x134c20b81d70ad2 0x24e29685390a1e 0x24a10bc2bf06e1 0x24e433813f1032) (w 0x244049814f0c15 0x246280839d027e 0x5d2049c7cd09f9 0xe043a780bf0bf6))) (q (q (w 0x15a612580d7046a 0xe040ad847911da 0x17ee048824b1196 0x1d3c1dc833d06e1) (w 0x2ac082802502ea 0x16dc1028479046a 0x53c465838101ae 0x24412580cf0bf6)) (q (w 0x17ee3e88234819f 0x125c10283a51065 0x19740be88068c17 0x6dc269474f91ca) (w 0x1d3a0dbc5011032 0x4fc0db474f81ae 0xe7406785df0122 0x1bd42a041b78a5a)))) (q (q (q (w 0x141c20a853b0c16 0x150c279828108ce 0x9d439644678c06 0x182e102874f1196) (w 0x152c27a82810ed5 0x177c03480930c16 0x177c23384170c06 0x33c280839d027e)) (q (w 0x263c0db814f0122 0xe7428081b7029e 0x5fc32a4091827e 0x4ec06285fa8127) (w 0x5fe02f8598819f 0x223c12e81b50b31 0x8d20dac11704f6 0x6f414a81610472))) (q (q (w 0x147c4b38538836f 0x244280813f08cf 0x209c2cc4091873a 0x7c44b245fb8a36) (w 0x163e24b858e8c17 0x1b4232ac00311a5 0x1bd608380ff069a 0x238a3a7c19d0131)) (q (w 0x4aa403c497031e 0x125c14382710342 0x8d400986f491a7 0x1082069c0d30d9a) (w 0x48a366c70d0fb2 0x182a37ac003000a 0x45c28447d98646 0x259602b812c925b))))) (q (q (q (q (w 0x264e17b87bd10c5 0x201a488c9110999 0x42c2c748078236 0x864492458f8272) (w 0x150622c85408433 0x21c4009881506e1 0x232c23c8235020e 0x35c1c0824b0b6e)) (q (w 0x105c37c80ce902b 0x46400440cf80d2 0x19c11d82228df3 0x7ec0fb895f027a) (w 0x19e13d825d04b6 0x96a0fbc0490135 0x219c24a41fb8b26 0x134a4cac4170477))) (q (q (w 0x7640eb8549064e 0x164c09e432783a6 0xffc2a3459384b6 0x265e0be81810362) (w 0x163e03484170b1d 0x26561ce89950a71 0x6f4085821d0279 0x125c3b2817d04e2)) (q (w 0x247c15e8370843b 0x10d413785cb0b72 0x125c23a8735086e 0x8742a445cb8702) (w 0x1a420b85cb0796 0x152c280839d0a72 0x143c22e854d08c2 0x51427a8995050e)))) (q (q (q (w 0x1a431885450b1e 0x143c280839d0a72 0xc9c2a5421d90ce 0x118c230854d0a8a) (w 0xffc0d8432788ba 0x12522c7c0550322 0x105c433821d064e 0x143c280839d0a72)) (q (w 0x23b423c421d8a3e 0xe7406785388b97 0x23b446540cf8a02 0xe04125856908f2) (w 0x5bc2dc89708ad3 0x152c2a282050cba 0x15a42a6845908b6 0x33c0a284f5092a))) (q (q (w 0x14e420b849710ce 0x33e06b8501073a 0x147a3b2c3151129 0x1d8a067c21d019e) (w 0x16dc2b4823501a6 0x61a069c0d70496 0x3418081bf1212 0x12ac08984ad001e)) (q (w 0x4e413f811502be 0x14e403484171036 0x202007c54d073a 0x27c30980110236) (w 0x1d9402a84210146 0x13d4143858f0a8e 0x1a4069800f028a 0x134c0e9839d0a72))))))) (q (q (q (q (q (q (w 0x33c0ec854903ae 0x147c10e80910a02 0x33e4c98130801f 0x16c25f871505ca) (w 0x1d743bc82a90802 0x34e1d2839d092e 0x6d2089c5c70965 0x152c06984f5028a)) (q (w 0x18c42a281130c1e 0x151c12b80910a1e 0x14e4034827b111a 0x14040078117073a) (w 0x12cc11c859281a7 0xe7429c806904f6 0x205a0afc501022e 0xe943bc82a9033e))) (q (q (w 0x183c2a2854b0eba 0x143c08980d30c62 0x125c446854702be 0x14041ce853900d2) (w 0x34e007827b022e 0x97412d80cd0125 0x75413d832700ce 0x6bc2eb85f880cf)) (q (w 0x5f40c089970a8e 0x175c2a3409384ba 0x67c12e85f90302 0x19b42a58093035a) (w 0x19c28788150a9a 0x34c0e981d90a92 0x105c048886704f6 0x95c280839d0a72)))) (q (q (q (w 0x1ee2007c00f022e 0x125c3a44067892e 0x24e1fd84868123 0x14fa066c3fd0d75) (w 0x213a069c53d07f6 0x6b420f411390a6 0x125c0cf83f082bf 0x110c4b08444830f)) (q (w 0x173c24a41d5892e 0x3e007852c843b 0x2213fc1810d65 0x5f412f4327840e) (w 0x118422f851084bf 0x125c141826e890f 0x12b612685b68957 0x1252259c2d70dd1))) (q (q (w 0xcec1b844bf8b36 0x55414f456981a2 0xd941ab81028b1f 0x173e2de800e8b27) (w 0xbda309c10d0d09 0x155a046c095011a 0x97204ac5250302 0x1b9413a84f50222)) (q (w 0x223235dc51f053e 0x220a372c4d300c6 0x5440aa84f51032 0x1b9429c4765827e) (w 0x1aec0e981ed0dcb 0x3c28f81810eca 0x185a35dc5470a02 0x1d9613a86178c06))))) (q (q (q (q (w 0x9342a6845d0d91 0x1bfc2a48283053a 0x143c2808507001e 0x1b9c27a47b98d76) (w 0x14e42a387b902a2 0x1c4446547b9801e 0x554397471181ae 0x20560a885bc8e5f)) (q (w 0x1d623fcc7f90a49 0x13424b0c1ef048e 0x13d2268c53f03b6 0x184e09f81510c26) (w 0xa844b8c1d31119 0x1cbc26980630c26 0x258428f4993848e 0x151c00785011326))) (q (q (w 0x184e30984d292c3 0x3c34c87650535 0x12ce25984d28ecb 0x152435d876503da) (w 0x91c29c854712c2 0x13ba35dc00f0f72 0x1b3430347658f9a 0x147a366c49707fe)) (q (w 0x173c0aa85390c26 0x105c37545cf801e 0x176c29c850f0a9a 0x3c2e7824d0a02) (w 0xa140a8829e8b9f 0x23743cf85f88c27 0xa0c0c883ff0122 0x184c3ac824d092e)))) (q (q (q (w 0x173c00786bb03de 0x64446e89628f73 0x125c34c82830536 0x173c00786bb0f9b) (w 0x152445c82fa92c3 0x3cc01182ab0a72 0x5cc17380d5026a 0x1f416a82df0012)) (q (w 0x258c08c80910bae 0x6440d381a903da 0x54438e86130e46 0x2584141879d092e) (w 0x1aec28085cf0f72 0x1a142694091801e 0xa7c09f81550a72 0x1c8c08588dd12c6))) (q (q (w 0xa0c04884970322 0x2462e7800f0d76 0x13d2079c1a50d99 0x1cbc07942fb8286) (w 0x3c35d8091048e 0x152437484d281e7 0x55430382d50a72 0x125c07981a50542)) (q (w 0x3c35d8091048e 0x147444484f281e7 0x58440c81bd082e 0x35c465823503ea) (w 0xa740aa86790a02 0x91c079829b03a6 0x1aec3e6800f0122 0x3e0078091048e)))))) (q (q (q (q (q (w 0x147c048c75309a5 0xe7400740f38a72 0x145422e855e801f 0x184e46184208b9f) (w 0x123235dc6030ed5 0xd4406046cd81a6 0x1472374c12b0262 0xdba3a9c81b0ada)) (q (w 0x76c446434b8696 0xa6c0d381328f73 0xb9c02347cd8512 0x1dbe144876e91bb) (w 0xa6a4b0c3b906e9 0x184a4c9c1ef02be 0x10824cac289035a 0x19142df899785d2))) (q (q (w 0x266e19181f31333 0x1eea4cec2ed072d 0x10ec35647bb82a6 0x126434682b7101a) (w 0x116c294443b8d36 0x12c04e480d8a42 0x17c08b84cc933f 0x224d0c13b026e)) (q (w 0x13ca4d1c0d901b6 0x116c2a949a58c1a 0x121424c455388b2 0x26a622f8560934f) (w 0x1a323c9c2490f25 0xd0431449ab8172 0x1a3415b85e306e6 0x1576449855c8bc7)))) (q (q (q (w 0x1ab23b0c2dd0ec1 0x1e2615b87890e4e 0x154e2a989a90aa9 0x1ada2aec55d0abd) (w 0x15042a149a98492 0x26b615b83728a83 0x178e3f9899b0bc5 0x23424cdc9010929)) (q (w 0x16f2468c917074e 0x16ec3b84917827e 0x5d24d8c13f135f 0x228443c49b38042) (w 0xd1436248a18d4e 0x126421e8804936b 0x27c166802c936f 0xa242f042cd8132))) (q (q (w 0x21e00880868bc3 0x77a49bc481126d 0x120434941df8366 0x25d624189748d27) (w 0x24a24b7c14b12dd 0x120c41249b98296 0x26ee20b81ba904b 0x1b22308c4110c21)) (q (w 0xe743c446c9881e 0xe9423f84428f13 0x1d2e164874a937b 0xcba251c4a30c65) (w 0x6c3ed432f854a 0xfec2a346338e06 0x14e448a84d28fb7 0x147a48ac06900be))))) (q (q (q (q (w 0x9f446649bf8ada 0x239e10188e69383 0x152a4e1c71f0a09 0x1a1a35dc54d0d76) (w 0x91c2de49c58282 0x151c401851e938f 0x15142b587949393 0x272e10180088ad7)) (q (w 0x13242a884130a7d 0x14024e6c4950993 0x14e24e7c2470baa 0x134a4e8c5450826) (w 0xa242e142fb85f6 0x5ac414829e8b87 0x21b42ea482983c2 0x1034290486d83d2))) (q (q (w 0x26dc11b49d38a46 0x7a40b581cf108e 0x21b64368500936f 0x224eac14109e9) (w 0x17ce2f989d780ee 0x15124ecc5970929 0x15344ec89db88b6 0x212c0e1830e93b3)) (q (w 0x277e0c681cc93bb 0xa244f0c1e10535 0x1254203854493c7 0x276434d85490aa6) (w 0x2796336854a93b3 0x1c7c1d588d51386 0x9f435d49c393b2 0x270c35dc4f50a3e)))) (q (q (q (w 0x147c44385469387 0x1a6c344850109ea 0x1c4a4f3c9c3110f 0x27a60b5822f087a) (w 0x21dc21e89a3046d 0x5ac4f4829911aa 0x27644e189e70932 0xf0c115843a9387)) (q (w 0x20a44f3443b856e 0x1b224e1c9d91386 0x14e42a486c988b2 0x1e2438f854b0a8e) (w 0x276438f86890756 0x19b6205866c93cf 0x1a6c4f5c9130a8d 0x134c2b1866d0a96))) (q (q (w 0x270c0a9851f0a92 0x14724f6c9e70a02 0x149e29385230d92 0x149c446866d0ab1) (w 0x76c26d45279032 0x140428285271126 0xeac28287890aba 0x202a293c9d913ce)) (q (w 0xf0c3e583310456 0xa244358725053e 0x1e241f4863f0616 0xcc624c8247056e) (w 0x1574280866d0a95 0x16f429383310f3a 0x27644e189ed0a02 0x151a198c9c30f76))))))))) (q (q (q (q (q (q (q (q (w 0x19121f4c51f0dca 0x10ec1ec886b0546 0x16f41f4843b8d36 0xfa628089d90d36) (w 0x13440ed895909ad 0x16f421d83e90ff2 0xfa628089d90d36 0xa2414f81d31225)) (q (w 0xfa4292855709b2 0xcc43dd869b0a02 0xcc64e189e713da 0xeac1f581e10395) (w 0x27640b588d50932 0x21dc4d143e98662 0x8dc414829907d7 0x23541f4843d13d2))) (q (q (w 0x2764198816b0932 0x4fc2cc43318a9a 0x1c7c4cd850087d3 0x1b7c1eb443b8aa6) (w 0x230c30984230806 0x5fe0bf84d287af 0x4fc28f86bb02a6 0x2452268c43b0a02)) (q (w 0x50409c80c51002 0x149e28f810d138a 0x13a429385e109e9 0x10ec2808331138e) (w 0x178c29c443b89a2 0x13d409b80c50cfa 0xeac2a385ef0c06 0xcc421d871f027e)))) (q (q (q (w 0x12e418b82ac89a3 0x242400088950602 0x4e42f181150a72 0x4ec06280c70192) (w 0x151c26984e900be 0x13440a981510c02 0xeb438f83ab0a02 0x609f83310876)) (q (w 0x5fc28f40c78d76 0x140406380c982a6 0x1aea000c13f0002 0x178419880010dfe) (w 0x1a52000c3310002 0x221c00040c78cce 0x1a2428080c9022b 0x452000c13f0002))) (q (q (w 0x619880010bc2 0x91c4e782650461 0x7a41eb40c981ae 0x1f2429c41158e3e) (w 0x91e207853a82ff 0x32408a817f0a8d 0x1c7c0d986030bde 0x32619880010932)) (q (w 0x17cc03d811b04d5 0x7344738169044e 0x3240d181530396 0x7a414185d50bf2) (w 0xcc437f83310002 0x7a441c89a68193 0x32606483310002 0xaa419b834b0891))))) (q (q (q (q (w 0x89c40084230b52 0x1f5c201889b0456 0x32434d886d074e 0xcc400081e90366) (w 0x1fcc402807a8193 0x1da208ac4991166 0x26dc004807b0676 0x108414f808b022a)) (q (w 0x73c43b81a3033e 0x7a4064816b0396 0xbda000c3310002 0x101c29040c980a6) (w 0x4443e441158a4a 0x134c03189ba82ff 0xc5e10188f8855b 0x2502198c20711f1))) (q (q (w 0x1240ac434b80d6 0x2721ebc0a1013a 0x194a093c0a1024e 0x9ba21dc20301b2) (w 0x1b43ba44b99396 0x149e06c874c89a3 0x197a2acc0290135 0x2464224455d8902)) (q (w 0x178e1a981328b53 0xcf415283411145 0x191602287668be7 0x1f5a2f9c5f30fc1) (w 0x104c28e465f87fe 0x2e4355466d8a42 0x91e123854e8d57 0x14f2185c6290615)))) (q (q (q (w 0x91e123840d0826 0xe5a2a7c0b51155 0x5a44a246bb8cce 0x1b7e0c481d08d93) (w 0x143f7833d0c09 0x18ce00286328dcb 0x11041e188610465 0xfc18842338fe6)) (q (w 0x17060f085c08e4b 0x81c3b3c33b0895 0x1dd6447851c8ed3 0x1c423e5c1f1133d) (w 0xb1415f47118496 0x1e0e3c180088faf 0x194230dc1fd0c35 0x18c3dc47d38fa6))) (q (q (w 0x1ee6127847c80c7 0x144a3fcc2e10625 0x904285480188ba 0x144c30684ec8483) (w 0x25fc20485568c1b 0x202e0c089ba8aaf 0xdca414c89b0841 0x14c241cc01b002e)) (q (w 0x21b629984f111c2 0x1474291867d09dd 0x52c0a284c68cfb 0x221e197899c898f) (w 0x153244ac4630db9 0x103c451c50f0dd6 0x151c484867a9157 0x11fc459c3930cf7)))))) (q (q (q (q (q (w 0x23860a384e89187 0x239e296814909d1 0x230e24088c30a3d 0x23e6278814109c9) (w 0x156a26fc14909bd 0x118c24a48019002 0x245640c85989227 0x12624a0c0cb0ad9)) (q (w 0xa941cb49459186 0x53426949598546 0x167c48a414d89d2 0x14ac20785309337) (w 0x269e447852c933f 0x26de29c840f0a8d 0xe4c44781d30de5 0x2532379c27b10ce))) (q (q (w 0xd0c1a7844703ea 0x9ec37982ed072e 0x20a60b588288de7 0xafa379c8c30de5) (w 0x26ee1b98107002a 0x1c541d282f30d75 0x2403788908d77 0xd0c1a78447040e)) (q (w 0x7ac066834b072e 0x35c00789ba819b 0x153428780cd0496 0x1514274845b08c6) (w 0x4fc2cf8149092a 0x1aec43389590de6 0x33629688c31166 0x3322d2c2ed0b49)))) (q (q (q (w 0x230c45986bb13a2 0x31e1cf80c6819b 0x1bce37686e31339 0x169238ac13f0bc1) (w 0xe9c333839703de 0x1f1617687c4933b 0x15344ddc6910a89 0x270e46188b30d76)) (q (w 0xe5c17389630b49 0x143a4e3c6cf069e 0x3342a289c71226 0x270c46188b30d76) (w 0x5444a084e89227 0x271c28783991387 0x1c5446183990bc2 0xe6445989130bb6))) (q (q (w 0x20a41294913819a 0x278c3dd8151110e 0x14040f486f30bc2 0x20a61cc8507048e) (w 0x271e00280b1042d 0x230c41486bb13a1 0x10941c287be9053 0xbcc17681f302a6)) (q (w 0x271c10547bf85ea 0x3344148912938f 0x111c36789c6819b 0x14ba414c343069e) (w 0x14f2489c53708b6 0x27322abc97f0aae 0x1aec2a685dd13b6 0x25fe45980cd1186))))) (q (q (q (q (w 0x19ea4e3c1db0c61 0x273646183930d76 0x14ee29d84630a19 0x232a25ec0b10979) (w 0xe4c33149cf8496 0x25644e6897f0ca2 0x9ec2964663819a 0x14ca331c66313b3)) (q (w 0x198c4edc49d093e 0x258c14f40cd819a 0x4fc04846638512 0x14e433189e782a6) (w 0x20a415482e70cf6 0xe4c4e6839912b2 0x25fc06682571186 0x5160a284de819b))) (q (q (w 0x152226fc6490991 0x219c4dd46498fb6 0x42e946638a9a 0x27c0f385008fb7) (w 0x51c09e805d00d2 0x279c28780cb0ada 0x5442e14147822e 0x1aec26f86629053)) (q (w 0xe1c00788291166 0x256446185650732 0xd244a2839705e6 0x1aa429644df819a) (w 0x1074236844703ea 0x10761fa817d0aca 0x14041188853115d 0x143c2d881d90472)))) (q (q (q (w 0x9ec0a4891b111e 0x107429684e90a92 0x137c1c0835f10ce 0x1dcc45983ef0d76) (w 0xbcc4ac88c306ae 0x3341a48945072e 0x14044c2885a883b 0x1efc4ad81d303d2)) (q (w 0x92408982308cc7 0x14e40a384e88227 0x5f420e86630226 0x22cc35d83ef07ea) (w 0xbcc17a84df0702 0x25641cb85650ee6 0x230c4a2835f0732 0x1652066c0cd0692))) (q (q (w 0x5fc27a4113856a 0x5fe493852c828f 0xdbc3ef80b10895 0x107639687e4856b) (w 0x137e05e80d10201 0x14e22cac0c5026d 0x15220a3c547028e 0x14b2331c52d12a6)) (q (w 0x118c287414d829a 0x1cb60a989328d53 0x23e23dfc4570d25 0x132425f4145828a) (w 0x20640ef81ba90a7 0x14bc315850a90b7 0x6241384827904e 0x4a609281291167))))))) (q (q (q (q (q (q (w 0x1c6c3c548f98a3e 0x249e066851e8f17 0x22ae29c88ab0a8d 0x22aa499c2871165) (w 0x35c12a48ab90ce 0x8140b582370e52 0x221c37689271156 0x1ea60b687a88e53)) (q (w 0x221e2dc82870f15 0x249c39481eb0f52 0x1bca394c8c30732 0x1b52379c6ed0aca) (w 0x141c45148ab8b42 0x1ca44a9c50110ce 0x5bc06d865c8e53 0x1d5c02086f892ff))) (q (q (w 0x25fc14388e591ca 0xe6446187291377 0x228a394c6f3124e 0x1f141cb49cd90ce) (w 0xe9c461866712b2 0x7942d247c58e52 0x1ca41d38667072e 0x225428749e79186)) (q (w 0x125244ac5470a8a 0x219c123853b8a76 0x1ba2123c867112a 0x1ca412349e982ba) (w 0x1ac61ad86b0848f 0x1a4c3ad846f0cfd 0x249c1cb82ed048e 0xe9c33387c513ce)))) (q (q (q (w 0x170a123c8c30e52 0x1a4e06688c311f2 0x1d64092875704a5 0x126400781ef0bc2) (w 0x1a4c4618927050a 0x1512349c399048e 0x1bcc4ce46a98d52 0x91e12388c30d26)) (q (w 0x130c19980c70db5 0xe4c28e85230a4a 0xe361c6826e818f 0x19060b683d90c81) (w 0x1a4e38d86f90f15 0x190606382870c82 0x190433387070d29 0xd9432e46418932))) (q (q (w 0x19044dd89528de7 0xe6412380c712b2 0x1f22063c8c3019a 0x130425881850066) (w 0xfec33983e30746 0x1474291852505ae 0x19060d983ad0aae 0x1be62a386db0a91)) (q (w 0x5b41b880170dbd 0xe32383c887057a 0x1c1c1998441050e 0x17409c438d8726) (w 0x42c0e8859f0e0f 0x22cc0c481b103c6 0xbd4143869302da 0x19041c6873f05e6))))) (q (q (q (q (w 0xf121c6c393084e 0x221c38dc2bd02da 0x109c1c98641071a 0xe640638247019a) (w 0xe7c37c438d9186 0x1b32320c2470a72 0x25fc47246cd90ce 0x1ca621c88fc8df3)) (q (w 0x9bc138818f0b41 0x1f1628f878b8b72 0x3543a8872904dd 0x1f1434e87170666) (w 0xa1c28f86f90a3e 0x16e445546f98a3e 0x1b563a886d48e53 0x741b883330872))) (q (q (w 0xaf44bf83c511fa 0x3c40387290a3e 0x13a237cc51f0df2 0x4fc3e2c50f103a) (w 0x1ca42dc80070dd2 0xe0447285010a72 0x13a40a487c48dd3 0x140429c87298a5a)) (q (w 0xe0417a86e912fe 0xe04394850085eb 0x1ac433446cd8d9a 0xbd413a86cd040a) (w 0x199c1cb851f0df2 0xe4c063838d0c82 0x91c1cc80cd1186 0xbd6142878a818f)))) (q (q (q (w 0x12c4004802f0309 0x1a5438d84c10676 0xf8c1cf83a30cce 0x149416b83fb0ce6) (w 0x155c213851d0a46 0xf0a017c1b3075a 0x1a4c15e816d07b2 0x147a017c02f050a)) (q (w 0x31c46180cd05ea 0x3541c341858732 0xbd634e83750692 0xaf417a83330ea1) (w 0x1104356438d92b2 0x147c142838d04de 0xaf417a88c3019a 0x91c063839912b2))) (q (q (w 0x94c4c142f5830a 0xbd4007865b024a 0x147c142818512fe 0x3344618959005e) (w 0xbe06382470732 0xa1445981250b85 0x15242b182ac830b 0x4940a9827102fa)) (q (w 0x42c09c42ad850a 0x1eec13888e105eb 0x1a4156829f033a 0x140429c887f050a) (w 0xbc28f8185830a 0xe6406688c3018e 0x130c291402f848e 0x12fa063c3930a3a)))))) (q (q (q (q (q (w 0x155c06680c70f7e 0x1a5419982470bba 0xbc1d388c30cce 0x276c2ab853a818f) (w 0xab44ed8894855b 0x1b52156c247005e 0xab410286690666 0xbc1d380cd0a3e)) (q (w 0x33428f81851186 0x31c46182470732 0x19b44068494805f 0x126c01788c30d76) (w 0x1732063c0cd0a52 0x214a0c2c2f305ce 0xa1441642478bbe 0x24dc32f824703c2))) (q (q (w 0x6141cb8343069e 0xe6446181970d76 0x12fa123c0c7005e 0xd2435242ad930a) (w 0x176c156438d8686 0xbc35d82470a02 0xb9c4ba42479186 0x24da1d1c397055b)) (q (w 0xe8e1d18343069e 0x31e0638247005e 0x261429f88ff0371 0x4a441888d28373) (w 0xd441a784470412 0x65c0c283970686 0x91e1a788fc8253 0x5f42d281d312ad)))) (q (q (q (w 0xe5c17982e707ea 0x91e4c28539048e 0x91c3b989750e7d 0xe64094800f0a02) (w 0x1aec4a2851f12b2 0x33401780c71186 0x1cfc1a786508253 0x6e2123c959072e)) (q (w 0x14040be88270e52 0xb9c0c2884b001e 0x4a4264824705e6 0x1aec06380cd0a3e) (w 0x3364a288c3005e 0x49639181250bc1 0x249c09282ad048d 0x1aec0638399019a))) (q (q (w 0x249a063c8c3005e 0xbe063802f0746 0x1522063c0690271 0x217a066c5470966) (w 0x49601786a5071a 0x4a622e84610ac1 0x4a428b84590a31 0x150c207855a8253)) (q (w 0x6e606c8008830b 0x1e42123c237107a 0x1722156c8b50796 0x1b7c280435191e2) (w 0xe8e0e68500871b 0x14221e1c7550891 0x7bc39e43e3921e 0x12ce1ff86be8963))))) (q (q (q (q (w 0x1d9225fc0c50275 0x231c45044c18b32 0x72c4a881cc8987 0x4dc2b6890c8a2f) (w 0x15861ca893e8a77 0x6c22e6c0170c65 0x236435745df8312 0x1906024812c8c67)) (q (w 0x21f232dc48f0529 0x42c09b4667821e 0x74c42485008cdb 0x17409d46738472) (w 0x1e8c33982908d27 0xd1419e46738526 0x1ac61d583c48d5b 0x17d235dc06d0621))) (q (q (w 0x1540ac45f581b2 0x36c3cd46bf813a 0x1a417f46cd873a 0x32620180c88dab) (w 0x177e14380550bbd 0xca236fc39d0621 0x5ec25346e985ca 0x6ec0538033001a)) (q (w 0x84c09d8139037a 0xce0d68130801b 0x3614a800d0525 0x215a053c6bf0141) (w 0xe744d6417b87fe 0x84e192809a8377 0x84a35fc40b0929 0x1252109c0df017e)))) (q (q (q (w 0x159408446f9882e 0x45c09e4109825a 0x23e04781348e53 0x23a8c0690279) (w 0x1b40fb475590de 0x1e2e204849483ef 0x28a3c8c0071161 0x1e6e02b812d01ea)) (q (w 0x262a3dfc07b0c79 0x1d400447c580d6 0x23d2418c97d104f 0xc4a429c4970406) (w 0xc6417f486f8f6e 0x21f618c872a85ff 0x13c2443c63d04d5 0x6940e54895919a))) (q (q (w 0xc6417e48ab84da 0xc660b583c485fb 0x7a458c02110dd 0x1a41c6401f82de) (w 0xb5c1c8438d80ba 0x233609f81369187 0x1fa60f287e90f59 0x134a469c3150df5)) (q (w 0xb6c02348e593d6 0x906270824091e3 0x14b217ec2fd099d 0x17c09c41498292) (w 0x147c31a84f489c3 0x13a231ac8670a5a 0x219c296850f1236 0x23e6206854691eb)))))))) (q (q (q (q (q (q (q (w 0x1d8c01080030ff1 0xfbc17286c28ff3 0x23fe0f2882e91fb 0x73a24ec49d0a7d) (w 0x125c4b9490d83c2 0x249e1918420921f 0x21623abc4810ead 0x2f409648598836)) (q (w 0x24fe1428270926f 0x20b210cc2190cb5 0x196e0c4828303c2 0x237a416c97b11fd) (w 0x8324a2c1ad0352 0xeac39a49518172 0x101424a49538906 0x25660b6897c92af))) (q (q (w 0xc42338c23f0ce1 0x104424a47a58f4a 0x12341ed838e92e7 0x123620a858c87b7) (w 0x974018800b094d 0xa7a018c1370272 0xe543e444a7833a 0x1f262de88668b1b)) (q (w 0x19a4a9c48112a5 0x45c2924975874a 0x18d612b8634930b 0x24d24cec249135d) (w 0x235c0f081890506 0x117c2a54935892e 0x26be02f89c6935b 0x4124ddc0c50e71)))) (q (q (q (w 0x53c42a4027804e 0x263605a898c90ab 0x40a11ec23d0c71 0x4aa042c105010a) (w 0x25c04741058232 0x25e2b2895a811f 0x1f446c86c51351 0x1d6446b87fd03da)) (q (w 0x256e11482050d9e 0x1c8c1b086b11351 0x1ff40f680790076 0x8b4102875911ae) (w 0x1ac64ad8229002e 0x1ac2cf805d097d 0xb3c2e544bf8d62 0x81423b83d5054a))) (q (q (w 0x1c8e0f281ca859f 0x272a4adc19d039d 0x7b415049c781b6 0x276e09f88e111ce) (w 0x134a2f6c5ed0a89 0xb9444249e79252 0x27ae0ca8722910b 0x1352410c4831041)) (q (w 0x26426b84db0852 0x17c08582710356 0x10a609d813700ba 0x10a426dc9ad0a89) (w 0x5fc06b802d02b2 0x231c28083d1018a 0x11e422683a91042 0xe7440c813c8853))))) (q (q (q (q (w 0x69413884990216 0x23244b4842903e2 0x63c00180c503ea 0x814156850108ee) (w 0x8b44e3822913d6 0x1354140896e8853 0xa06433852f09ee 0x4ec02f864b099d)) (q (w 0x7c40bf8281135a 0x43c27c84fa9193 0x13e408784f689f3 0xc8c04e44f9826e) (w 0x21d4025802d00da 0x13e44d6828101ae 0x113446c88c902fe 0xc06281f508f2))) (q (q (w 0x63c410890107a2 0x231c28083a908ee 0x8a44f58205055a 0x10a424b822d138e) (w 0x4ec16d88188503 0x21740d8841b0192 0x14c201817f0732 0x314140873f054e)) (q (w 0x231c2808477031e 0x10a443d89c713d6 0x14e1168229040a 0x4ec02e88f11031) (w 0x1cfc153885d0b3e 0x23b2064c0c508f2 0x13c06489870bc6 0x10a4133887b00a6)))) (q (q (q (w 0x814463818f0a02 0x8b44e3822913d6 0x65411681d080a7 0x3264e384bf138e) (w 0x38c2e541958a02 0x46c024812b017e 0xa744ed817f0b3e 0x99e11489c7027e)) (q (w 0xa06099800f0181 0x654062881b0a71 0x1ab423c426784ce 0x1e8c4c742ad8f02) (w 0x262413a817f0a92 0x10a6029819504ce 0x267429c813f1035 0x238c0ca80c50852))) (q (q (w 0x99c130826304ca 0x14fc3d1852a832b 0x99e40f852c84c7 0x167a214c2cb0dd1) (w 0xeaa25fc13f0132 0x13e63f9863f05ba 0x6540298205059e 0x8a411689c70d62)) (q (w 0x12543f984da89f7 0xeac27d8867045a 0x65438f8505040a 0x6541ce80530192) (w 0x66c316882480a7 0x12c16640c9892e 0x1a1429c404b8006 0x42c09f84d3073a)))))) (q (q (q (q (q (w 0x1d644c1829d03da 0x116437c41958506 0x14042a6854b0a72 0x176c49a8205073a) (w 0x23a20cdc1950492 0x9240ca44db832e 0x151430a854a832b 0x180a27dc49711a2)) (q (w 0x1c141d5801f0b72 0x18042a384fb084e 0x9b40be84ab0322 0x66c49a8283092e) (w 0xf84419401f832a 0x5f4324801f0a96 0x9b40c885470c02 0x66c49a84970506))) (q (q (w 0x165432e401f832a 0x279424b8833076e 0x180400f841f0bf2 0x6440ce81a30216) (w 0x125c13684a7027e 0x12ac0ca89350506 0x15340ca85db0336 0x1b1c017401f832a)) (q (w 0x5ac45e4195892e 0x12ae02e88828337 0x24340e681a31149 0x13d409f84aa89f7) (w 0x1ccc4f182a10c7a 0x7c28f81e10492 0x141622d857a8957 0x72c0b5857b8a8a)))) (q (q (q (w 0x17742a681e1033e 0x15322cac5490956 0x24ec486457b8af6 0xa7c09f857b02d6) (w 0x7842ee85490b2a 0x15ee255801f0a3e 0x26da27dc1e109f5 0x151a2cac9d10336)) (q (w 0x14e42ca85cb8e56 0x72c18a8309031a 0x1740f088a50842 0x1656255857b09f6) (w 0x16540d683e9053d 0x13ec02e801f0a3e 0xfa60f084ab0af6 0xfbe24b856107dd))) (q (q (w 0x24aa255c68709e9 0x253428f44fb92ce 0x4fc27d4561803e 0x140428f8249053a) (w 0xa7613a801f07d2 0x13ee26985631209 0x4fc343457b8816 0x7b43dd82a109ea)) (q (w 0x7c28f85010af6 0x8bc0b083e90a92 0x15840fa8231018a 0x222214ec249053a) (w 0x13d4353856183ea 0x7bc14d828912f6 0xfa400f851f053a 0x504441429d8492))))) (q (q (q (q (w 0x506274851f09ea 0x259a2bdc53900d2 0x14e42bd87bb11c2 0xe74280800f0a3e) (w 0x147a2bdc01f07d2 0x6f20a3c603028e 0x23bc45d45959032 0x78c28045dd8b8a)) (q (w 0x10f621e84988bc7 0x12621e1c46d0785 0x1f9435b843307d2 0x41248231115e) (w 0x21a430c88a88c2b 0x9d434d80d30ac2 0x212414d86b709e6 0x412481e113c6))) (q (q (w 0x1d40dc40d38a3a 0x92414d88470c7a 0x185406981e10002 0xc4c172831081a7) (w 0x185606289a089e7 0x7b43b88501027e 0xaa230cc001034a 0xf3c1dc84f3136a)) (q (w 0xf3e00087550d9e 0x147c27489c509e9 0xf3c073829b0512 0x92430c82a1018a) (w 0x412486a70002 0x102c0de43cf845a 0x5840dec5490ac6 0x1866280856380ba)))) (q (q (q (w 0x22639980890ee1 0x54c062813f0a75 0xf3c30c80890b76 0x1fb2044c0010492) (w 0x147c13a88791006 0x4fc0a9853a879f 0x16ee00080c5133a 0x16ec062813f13cd)) (q (w 0x7d41e745bb8a02 0x1dc4000824910d2 0x140400080890b76 0x13d42b082308113) (w 0x2244ce81530a3e 0x102c27d80010492 0x22411a81610a92 0x14e428080010492))) (q (q (w 0x2652044c98901a6 0x7bc3e4829b01ce 0x8d405885fd0d9e 0x22424c824910d2) (w 0x7bc15040d38bb6 0x1ccc13a89c881cf 0x7d410781ef0d36 0x21a411a80010162)) (q (w 0x22406980010492 0x1a6c18d87f881a7 0x1d8c2618421114e 0x1ccc4c9897b035a) (w 0x21e7c1ef0492 0x34c1e780018bb6 0x34e29c80890a02 0x20fdc1fb026d))))))) (q (q (q (q (q (q (w 0x114431443cf8492 0x212c1c186cf090a 0x1084309831b060a 0x278c0cf863d035a) (w 0x21242ea80010932 0x14e40f483cf0542 0x2262bd808901a6 0x34e12482cf0d4d)) (q (w 0x22167c01f0931 0x23cc13583b90736 0x7b40ce87930ac6 0x34c124822f02de) (w 0xab44b043058e66 0x14c1018793046a 0x120414180d3060a 0x9242808539059e))) (q (q (w 0x235c044801f0002 0x22400f80010492 0xc161dc83d4859f 0x21a41cdc0530469) (w 0x231c04443cf8492 0x22400f8001059e 0xcec06c8374803f 0x67c2ae4089856e)) (q (w 0x24a426742cf8eae 0x8be1cd822e8987 0x131c2788143099d 0xe6e2bd88668287) (w 0x210a263c4830f55 0x64441044fb8906 0x10ee002843a8ac3 0x1e8a2b1c48f0fb5)))) (q (q (q (w 0x105c36a45bb894a 0xbfe20482fe8c27 0x22ca2d5c4070b55 0xa8c08946198902) (w 0x136e4a284da8227 0x18aa32ec3810e21 0x1e7442d462b882a 0x1a1e25086908d0b)) (q (w 0x1e6a252c4a50ce5 0xa941944673829e 0x8ce119868c8d23 0x84a10ec8670439) (w 0x11cc1e14213829e 0x98e24e82628787 0x212c20f83b707e5 0x72c1ff87ad007e))) (q (q (w 0xa4a24ec1e5031a 0x16aa146c28d10ce 0x128428245ab88b6 0x141620586868943) (w 0x8ca343c2a70d21 0x1744374233856e 0x1ac60a7874e8d23 0xdaa367c151094d)) (q (w 0x15ec00046e9886a 0x1be603488828003 0x1402201c4030841 0x1c1602e806913be) (w 0xe441c5810b04ed 0xb16162830484ef 0xdd2182c8650001 0x1a9c4d98439045a))))) (q (q (q (q (w 0x92442786b7053a 0x4fc4ce438b8002 0x8d4062881b0e23 0x4124801f0716) (w 0x54c4ce438b8a02 0x1a6c2a3806309a6 0x222427a829d10f2 0x21a41e781f50a3e)) (q (w 0x15240008249003e 0xb141ba40638a02 0x8b41038793053a 0xa7600082490d56) (w 0x1a409d87110001 0x2414e8231018a 0x14041c5806302de 0xa760008249003e))) (q (q (w 0x1f943ee88a70f65 0x4124816b11f6 0xa740f088468717 0x240008249046a) (w 0x92443482350162 0x6e411843cf8002 0x5a424c86b70866 0xe2c12483cf109e)) (q (w 0x6e6000829d07d2 0x214ec871109d 0x2424360438b9352 0x1a6c2a383cf85f2) (w 0x152426988b90716 0x15ec00f82f90992 0x140440c81bc8717 0x6f60b0801f05f2)))) (q (q (q (w 0xc12069c0d30001 0x34e1c580d303ce 0xe2c0dc806b0b81 0x3140a984aa87d3) (w 0x41248235133a 0x34c1f481750a3e 0x26c40dc80030716 0x2122069c0010492)) (q (w 0x4124806303c2 0x5ac0de406381a6 0x7a0dcc0d300c6 0x5ac2808161124a) (w 0x1be20dec0d300c6 0x6f40e982a1027e 0x1dbc27a851f003e 0x140400082490372))) (q (q (w 0x6e6069806302d6 0x6e418281d31245 0x5840b58501082e 0x18e00f80d300c6) (w 0x7a069c001118e 0x34c28f813f12ce 0x4124806301ce 0x26b42f683b081a7)) (q (w 0x19740ab40e78a96 0x10840458087065e 0xbe44f1863d035a 0x7a415085d5003e) (w 0x412480d30a02 0x25bc266400180c6 0x574096810b04b6 0x3c35381f510ce)))))) (q (q (q (q (q (w 0x7e28080010a5a 0x30419282a90b4a 0x17f42288499001e 0x69421081ab04ea) (w 0x2284103828b035a 0x18e000897b0d4e 0x125c043c3570885 0x212c1bc858081a7)) (q (w 0x12a069c0d3074e 0x1a6c4e4404b8076 0x7d40cf827501a6 0x14040d681a50842) (w 0x11e44bd86a71142 0x1512031c3d100c6 0x58448080d381ce 0x25ec3ad8501045e))) (q (q (w 0x1d6c13283a90c4e 0xf1c4bd86a700c6 0x18e0d681a5083e 0x160442583a7010d) (w 0x107c236819f12f6 0x6b40d284210932 0x111c0358326810f 0xc240438341065e)) (q (w 0x107c23684210932 0x134a043c1ad034a 0x39e2a38539079e 0x72c0b4897b0fc1) (w 0x10fc41381a5033e 0xe9c1e1822d040e 0x25ec043849708fe 0x1eb40e58169083e)))) (q (q (q (w 0x6940d68063033e 0x6e63148420810f 0x112a0dec32500f5 0x11440de4249845a) (w 0xdc20dec16908f2 0xd9443942498492 0x1a92124c4970492 0x11e412484990862)) (q (w 0x6e40de849d074e 0x21c23c84510b5a 0x72c0b4870d12f6 0x18c210819f0f5a) (w 0x22043c1a5035a 0x814240885311de 0x72c0b480870d12 0x18e03181a5033e))) (q (q (w 0x111a043c15d0f8d 0x5fc26041b9897a 0x275427441bd8002 0xaa40c688168493) (w 0x114424b875d074a 0x18bc47b81cc860b 0x1c6c00481990613 0x125c4de83a50676)) (q (w 0xe7432f84c8864f 0x21321c5c4170a02 0x24c441943b1892e 0x23540c684db12ea) (w 0xe2c1d283b1092e 0xe2e20b8501073a 0xfd2182c305064d 0x12740f28421113e))))) (q (q (q (q (w 0x1324193c3ff031a 0xe7424b838b060a 0x20ba182c4170a02 0xc144db438b850e) (w 0x125c1934305873a 0x6344ba43b1873a 0xff447e86bc8787 0xc1429c43cf902e)) (q (w 0xffc3614305873a 0x4fc097814487a3 0xfd60bb85c887d3 0x10ce28f869f0a59) (w 0x4d221fc0550265 0x47e091811f006e 0x14b224ec0011145 0x147c08b849d0cd6))) (q (q (w 0x176c36c81f5060a 0x228a24ec4970ef2 0x8143bc85db060a 0x127624b86d9093a) (w 0x11b6221846d06e1 0x56c41a85930d29 0xd443e2865b0da2 0x3c24e8497100e)) (q (w 0x20b43e280cc82b7 0x125c007815b09b6 0x824004839d0a72 0x17bc1248136819b) (w 0x32c1048009100e 0x81428780cd09d2 0x23843dd8148819b 0x32c333881b09ea)))) (q (q (q (w 0x14e4287815b89d2 0x15414381328957 0x3c255850089b7 0x814066871b0af7) (w 0x6444ba40cd873a 0x151a2c9c4970c5a 0x164c2d2c5391186 0x112c199896b0216)) (q (w 0x3361ce8497019a 0x78c0d4832d05ed 0x1fac0c580370dee 0x164e37a88630246) (w 0x13d22d6c1170a39 0xbac0c6819f0502 0x1a5c487840107de 0x164c28f81170b4a))) (q (q (w 0xf2c23782a90462 0x12740ca839d0e16 0xcec1b28333019a 0x112c1b183bd088a) (w 0x45c4614281892e 0x125c140883287df 0x27448a89108503 0x6a420c83e90266)) (q (w 0x64c01c85d7035a 0x100634b862d0c5e 0x4d401d809d02b9 0x10640a3809d8266) (w 0x6541ce81a9035e 0x51a20cc001001e 0x31c3ba4147873a 0x10409f81b103a6)))))))))) (q (q (q (q (q (w 0x106409981350216 0x14042968195073a 0x10660a3804f0002 0x13322c9c9670a49) (w 0x164c21083251336 0x14e414981d903ae 0x238402587c68527 0x6b4149804b827e)) (q (w 0x51c20c8275034a 0x2304200852d0736 0x5bc004849d0182 0xf140b5800f0a02) (w 0xef419d820b0002 0x654066828106c6 0x8d20a3c497073a 0xefc1e2846f06d2))) (q (q (w 0xd741dc847c8527 0xf1623683bc86d3 0xa4c116822706d2 0x127422b84970886) (w 0x125c0a384430502 0xa4e24b83c4844f 0xa241e2c05d0281 0x20c0d844018c7a)) (q (w 0x147a041c07b038e 0x1acc33e41b184b2 0x5f40d081330c06 0xe740ca8083039a) (w 0x73409983c48107 0xa7c04181a3035e 0x65412781e10802 0x16c4436408382e2)))) (q (q (q (w 0x2624301817f0cfa 0x4cc0a787be838f 0x1d1c0e3805b0f8e 0x5c40ca839d0106) (w 0xda41e185a70472 0xd741ce81710772 0x1d9413d896c8107 0x129c09683e90362)) (q (w 0x72c045817d033e 0x1640f1808505ee 0x21443d9805d00f6 0x1661ce82e3032a) (w 0x50403489a50a79 0xe74301867d022e 0xc5436a8262810b 0x9d409f81a5024e))) (q (q (w 0x4b43e6813302ba 0x204016808500b6 0xe7402c800f0a02 0x216a02cc305032a) (w 0x20414d802d014e 0x6740cf800f0a02 0x25d41e1842902fa 0xf2c23780590d2e)) (q (w 0xaac1ae8083077e 0x1a5438582a90526 0x1c2a780ad0162 0x110c11387df000a) (w 0x33414081f5028e 0x1274182839d092e 0x20642cc83e280b3 0x18bc1eb84bf03be))))) (w 0x6bc14d80670192 0x1b0c0d681a90346 0xf5415188eb05a2 0x20e280800f092e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1581239),(6,38689684804124716904480782),(7,14966702233),(15,2564889266259858006274731880499333670447972412),(19,65289410679054060817121415),(23,16309264590),(24,18136064244229308351201298),(25,8744747570827816550540),(37,66497414039867264685137953),(41,1121499123834839191),(44,133606166773983),(49,9187573055920643965111),(51,8670987650768647307402),(62,113261375783055),(63,136905439699145),(65,2776769487340105429186406978584820177213702254),(67,66498004335678723170926736),(68,8966158073396448387219),(70,71334740848004539675189385),(71,66498631664601462463430801),(72,79170139283488),(73,63779258589276),(74,8855491099955487432747),(75,132505983983792),(78,299483046713004418214886203216102736093320),(85,134702188167317),(99,43433863675930),(100,1058470172212813963),(103,4787193422950786419182440184782988),(105,8929278100439447699494),(115,1053955572166934608),(121,113262181089312),(130,56826413324833400558870668),(132,4239479217460481894408915371786376),(137,122059280818311),(138,1080990366889271354),(143,66497856892333821424468114),(144,1117005969500332110),(146,8486502194534202065096),(148,136355683680375),(160,102265051611150),(161,105563586428961),(162,105563586494497),(164,12885172249),(166,105563317993505),(173,83568185761839),(175,132506721951920),(189,1121528814138876080),(191,12886179873),(193,32340684347767820887670790),(194,1117021364273741935),(195,1062978719844131005),(202,16309280989),(205,1058472918307438767),(218,35738087710752),(219,3712052378169726105789533627088910),(220,75566866831512464336035991),(221,127008090218646),(222,102266863583246),(227,72544183180951335390642232),(234,9003105606939492958390),(239,1080969473349263407),(251,62871780292669494613074056),(253,6789226010846232313882),(265,596734554919356978718689050764),(267,69521204567150204940370054),(268,35968458011863079627120672),(270,1116998272918863936),(279,1121499123901980838),(281,601711403165244848336144744598),(285,12885868654),(286,531460493849018393),(288,1116998272919207993),(289,4464648029931456340016),(291,824256600089084042),(292,10470228001),(303,94012204007450),(307,12886179901),(315,6936696433976229380170),(319,58827831918639),(326,35738154827808),(334,75264487744109971965935795),(342,1121529362283692178),(344,8892371093803075444872),(346,619043470225159965367269277878),(349,1044962121035997319),(353,999920627405652118),(354,131957033328807),(358,53198639705774138227523718),(359,133603213631642),(378,10402136078),(381,10470162465),(382,475412500584551752264598421518),(383,508950193299922958),(385,8191327261709301309643),(386,16309280879),(388,9224430507023767257227),(389,8892330559207405863110),(395,102816686727315),(396,1040455772025577647),(399,132505044336841),(402,132505379938449),(403,1126032413766041775),(406,131955422773392),(407,117112015798416),(408,133603012305043),(410,4206317070399232958482),(421,1058442681200550027),(424,1004405532986228875),(438,8191300236812263563411),(449,136903761952921),(450,1121502421899804825),(453,1126002722992414877),(454,102815477915663),(460,1810588),(461,14966775937),(465,96768432914478),(471,616567892008640794358029500486),(472,132506923557039),(486,132506655146185),(487,9224457533572756652237),(488,9224457533572756652236),(491,515041091275998237371667669128),(493,4722866441258329931802),(494,4722848418611335618586),(496,1022377595801264170),(500,66498004475290311619412001),(501,824255500577456279),(503,58829375660091),(506,569519822622536486942500020358),(513,132505111470256),(526,571983612963129092403693584416),(534,950324400279535666),(537,12886425650),(541,1035930730914758803),(542,133605898305715),(543,8117414155484147122321),(563,113262180294688),(571,136905439903928),(579,126456051982451),(581,97311141617696),(582,463901001410535466),(590,133605831205077),(592,8121098343),(593,544971292731113504),(594,8523219982912391184416),(595,106115489947808),(596,222652312666118),(597,113261912719407),(598,136904768495769),(599,1085495067505336465),(600,1121528812595183809),(601,1126032413766058186),(603,70376663900263),(604,75564800543959784178663558),(605,9150670554527931367600),(606,102266997989527),(607,7084342435913606955041),(608,102265050628110),(609,7084198277838335639574),(611,1058449279075868826),(612,131956832059503),(616,8670969628123867521163),(621,8117409651884519751825),(623,7969714102104837218440),(624,25840670949393),(633,999912930488664206),(636,8929264576999940276363),(637,1058470170803527855),(641,131956831797359),(642,66528037625903),(643,128656685785135),(651,1035927981665935530),(659,102816619479187),(666,1117025761380720704),(669,102265050628118),(672,1117025762320244814),(679,1126033512673271955),(681,136355684073591),(683,131957100494959),(684,62871558931738411075223692),(686,1094477526070542490),(688,132506923581627),(689,136354341593207),(690,14832836817),(691,72543740526655808182812814),(692,1094493469995638931),(693,74961887340762909408870438),(694,3959685142),(695,8670969627573977489550),(696,8670969627573977735313),(697,1523739),(698,1094503917571219657),(699,14564294809),(700,126456320278555),(701,122609372414126),(702,55314923963869842555502624),(703,118761216139399),(704,119311240405195),(705,8191331766408306016398),(706,116562259992721),(707,71334740879533037279838348),(708,954876934080757899),(709,1058448728514674830),(710,58829173923866),(711,869298093987930257),(712,508942495779250208),(714,7600707137191037755430),(715,131957100691567),(716,3959685134),(717,136354878374007),(718,4058765613815044628494),(719,12886081569),(720,1094477525801844870),(721,9261202387537900388491),(722,128656685547546),(724,9150679559528766914738),(725,544997684231585830),(726,113262180548635),(727,30238717452302),(729,1044962122311065775),(730,559606930624056423382736355374),(731,136904768422041),(732,102814874558598),(733,508942496047685664),(734,12953518240),(735,127007553347786),(737,106114617442461),(738,1040432131183337622),(739,136352328237113),(741,1053902791313580046),(742,133055806300295),(743,1117024661198004336),(744,16643973175),(745,16644489335),(746,1085473625686343855),(747,1094504467595583658),(748,999913480378720398),(749,2031745),(750,619039842008679422451862700187),(751,8707705472689995227281),(752,132504104468637),(753,11879456814),(754,1044962120432017583),(755,1040432130981970062),(756,1053928081825734717),(757,927847088032440384),(758,128658296430691),(759,1277979),(760,842269899086766219),(761,73148498588871348504903814),(762,999917878827737235),(763,122060086124691),(764,1117025214578606256),(765,7600923351755667136544),(767,132505715417264),(768,15704899695),(769,1278045),(770,115462613680263),(771,137454725710013),(772,131955691233424),(773,8892267480221964443790),(774,70728875764892618084179994),(775,517946946456313882),(776,481917598876090382),(777,43985767284783),(778,837752553482870816),(779,85769491144764),(780,1094478076094832794),(781,4464643553821163216951),(782,6494042121949904592922),(783,851268848849526840),(784,52896777140706607834300448),(785,851250702679736352),(786,69823804902845401987997718),(788,132505379938511),(789,463901001343385614),(790,1126029114626760843),(791,1126029114626662539),(792,463901001410535438),(793,9187568552323835429075),(794,864776894321983520),(795,517946396499173414),(796,531455546046693401),(797,545000429789265945),(798,12685009038),(799,127007486197902),(800,66496823744058005491163275),(801,999920627405693078),(802,999913480378474635),(803,138003206168711),(804,16108044397),(805,7919747137),(806,121510196502728),(807,1121529363693240532),(808,9187577558973267247304),(809,8486326530506415587462),(810,10470252679),(811,7121163874714264961164),(812,7121163874714264961163),(813,137451907014831),(816,1126006022265454746),(817,1080969467443675168),(818,70375992418333),(820,1094498968359362743),(821,35738087735322),(822,10402136086),(823,127007620407462),(824,544971293066715168),(825,4462667441652123926058495919726737),(826,13355909257),(827,1121528813870252208),(828,869298094524833945),(829,128656685629499),(830,8634004070284359598138),(831,16175136976),(832,96218744242310),(833,1130532713315066002),(834,8855365002466603425834),(835,131955691233486),(836,16309272763),(837,62871522110311706454532236),(838,127007687565462),(839,999913480378343563),(840,8634076139426088566799),(841,9596829718),(842,9224489063168194805970),(844,869297544769020057),(845,16309379294),(846,122060287918215),(847,4362559538),(848,999913480378728583),(849,8191286724913869807751),(850,8486502191785020342472),(852,15436529783),(854,134706416476306),(855,1121530463808970968),(856,51687371755295009129201800),(858,30238717460505),(860,9224489063167255265458),(861,8191291231262276198539),(863,70376663949359),(864,495439944778072081),(865,9224435015574619799756),(866,127008090243279),(867,2048207),(868,113811735830663),(869,544971293066526745),(870,118761148833927),(871,869298093652418713),(873,16645005533),(875,576496490391142432),(877,62129588420687),(878,70376663900239),(879,114363102445710),(880,8634076139976448901318),(881,9187573055923462799573),(882,133054799724679),(883,7181295645),(884,9039999095636601012422),(885,70376865251383),(886,136905372786896),(887,1040453573807628423),(888,70376462598199),(889,8966122038550773293222),(890,12483518599),(891,792729753094414482),(893,58829241442374),(894,106115422879904),(895,132504104689824),(896,132506923630768),(897,122059884716167),(898,129204428070927),(899,9596829722),(900,1089993170111594694),(902,132506990485680),(903,999917877821104281),(905,1117024664487215270),(906,132504104443937),(907,1040453574210011271),(908,75566792792319196128297106),(909,127008761045127),(910,1058449279075721355),(911,15772401851),(912,129207784521915),(913,132502896591014),(914,8191291231262612177035),(915,1089998118316605641),(916,3959603214),(918,869298093920854161),(919,1085473625417654417),(920,137454725906634),(922,1044962122311057582),(923,8929061901822569136274),(924,127007485771918),(925,9224457533572756660429),(926,1121528812595183792),(927,16711885004),(928,1121529363693281496),(929,9187568552323835470040),(930,1121529364297220297),(931,1121523865061171353),(932,9224462011331243327658),(933,136905439715529),(934,842273746773524627),(936,43433863626774),(937,927843780974084118),(943,127558852821199),(944,8670969627573507727499),(947,1126033512673460371),(948,1126033512673501331),(949,66528171753532),(950,100067236438159),(951,106115221397649),(953,121510599155912),(954,7600896270784342130720),(955,1094496769738727571),(957,1121528813870244045),(958,1121528812595175628),(959,1094477525197996179),(960,133055471313042),(961,1040450275071049862),(962,127007485812883),(963,9187577545775973195927),(964,9150675063626660593871),(965,70376663949391),(966,8892375600151817486536),(967,1121528813870399686),(968,96768768565387),(970,8375353294700285845542),(971,136355549880537),(972,116009685147786),(974,131955220668463),(975,1094503917571096746),(976,113809520967815),(977,4722875425365692899360),(978,67103057766500569101770919),(979,1094503917571219669),(980,1040428282691068039),(982,132502896590990),(983,8191286724913870004363),(984,8486322025257252274310),(985,11745411214),(986,1085463728604979342),(987,70730351734181270345859210),(988,9187523502581048852632),(989,12953297041),(990,8117414157133615882380),(992,1126003273486385299),(993,132506990543037),(994,102816082436235),(995,990879889489084564),(997,8892267471974620553352),(998,8117436688325892325524),(999,114363102011527),(1000,752161614132011022),(1001,75264561576132710787383496),(1002,999917877820973194),(1003,1049465170840576134),(1004,8892262976622337073294),(1006,98416425255046),(1007,75566829861463123251609746),(1008,8486502188486216564870),(1009,136905573892280),(1010,1040432681274695830),(1011,752166012648308758),(1012,132506721837198),(1015,117111881121927),(1016,941366125936386095),(1017,127008761307302),(1018,8523413689381267292294),(1019,1130512370671730834),(1021,508942495980576800),(1022,132504104689848),(1023,127558852665510),(1024,1117021362663121002),(1026,127008760782983),(1028,70376462573671),(1029,3947959048583220944910),(1030,1117019163908300858),(1031,126456051392551),(1032,1121528813870399654),(1033,1130528314731618442),(1034,106115221397657),(1035,1126029114627170474),(1036,113259361722383),(1037,43433863675926),(1038,355814610286411801),(1041,1099011915513610422),(1044,106114617417881),(1045,6936818044912077586578),(1046,9224493565668645888175),(1047,1126003273486434479),(1048,7637740269920173834383),(1049,1126036262593773746),(1051,1126002722925133966),(1052,122060287369351),(1053,73450730043775005798588550),(1054,100617260753031),(1055,9187519004479986278547),(1056,6936818044912077586583),(1058,1040455770549117063),(1061,1062978720112394410),(1064,15906234534),(1066,65289410557456870878118033),(1067,1121528814205984944),(1068,72846377854976078946623658),(1070,136905372631185),(1071,599232500440079157037668876488),(1072,131957033476281),(1073,111612913737874),(1075,1572993),(1077,136355549880529),(1078,8855491103256975245371),(1079,8634076139426088599690),(1080,134704335896755),(1083,96768768655499),(1084,1089973376754573478),(1086,4169459615446543245326),(1087,1121502422637977753),(1088,109411071762566),(1090,1126029113486319786),(1091,6899884020519721451662),(1093,927841582420713487),(1094,481917598943272974),(1095,35738087718944),(1096,132506923163790),(1097,8121114734),(1098,7084252352374509142076),(1099,7919771755),(1100,128106460790951),(1101,130303940485286),(1102,9261323982526869790862),(1105,136351656706158),(1109,9224214307853374406822),(1110,8965941876972687024262),(1111,75264635363083714307678358),(1112,70730351734161475378430087),(1114,1121530463808970936),(1115,824254950284607626),(1116,113259362263121),(1117,85772310077578),(1118,129204428857510),(1119,1085473625619234991),(1120,128103306305670),(1122,56826413423919739052351627),(1125,101167352135833),(1126,10804740118),(1127,1094478076094857386),(1129,114906146398278),(1130,9150666051479267631279),(1131,106115422945455),(1132,16443654355),(1133,1090003059340124272),(1134,66800715464475091397607563),(1135,1058449279075877039),(1136,10201727009),(1138,1053921481601712175),(1139,12886147105),(1143,1126002723126632587),(1146,105565331324988),(1147,1126029114626941098),(1148,15704383591),(1149,1040432681274720431),(1150,9224435015574619824334),(1151,1126032410611769519),(1152,128658296397871),(1153,9187564043226314096814),(1155,486447588594638895),(1156,13825302603),(1157,4243215040154167599151),(1158,106114617491598),(1160,6862891436130552897568),(1161,1117019164310954048),(1163,12953518113),(1164,16645005529),(1165,576496490458308633),(1166,84122774159498),(1167,10268893322),(1168,13824811023),(1171,1085497266461343889),(1173,1826894),(1174,102266795638811),(1175,12482510862),(1177,1126002722925158554),(1179,66496823744058005826723980),(1180,106115489857681),(1181,9597050912),(1182,837770698042949747),(1183,9224241334398605303962),(1184,32439284269081),(1185,932341891634380939),(1187,35738154893344),(1188,35738087784480),(1189,1121528813869990059),(1191,544971292999606304),(1192,133055068422323),(1193,9261310487121888723118),(1194,101709188128800),(1195,70376663949419),(1196,1040445325121503367),(1197,96218744406158),(1198,517946946456313885),(1199,2176963526717933445159),(1201,137454725710001),(1202,66498483964537087903039633),(1203,43434669105184),(1204,1126002722589614219),(1205,122608097312922),(1208,797195961876471822),(1209,70376663900207),(1211,927827290380312637),(1212,1121528814205984957),(1213,136905372786877),(1214,932341341542989959),(1215,1094501715594895495),(1216,128102769434758),(1218,131953878499355),(1220,1966209),(1221,102816082436238),(1222,98416760938639),(1224,495454788185014286),(1227,1085481873164558512),(1228,8892384612848361922736),(1231,1053955575388168256),(1232,837748698682490902),(1233,12282159242),(1235,105557076082720),(1237,1040445325389774995),(1239,508963386433069073),(1243,15705161839),(1244,35737282199569),(1245,127007485706263),(1247,12482510870),(1248,66528171483165),(1249,7121168378307516227616),(1253,842273747645841542),(1254,136352328237166),(1255,136901480038553),(1256,15436726383),(1257,1053968769125048378),(1259,932341339932188810),(1260,12885401659),(1262,4787230567801684267853193982386351),(1264,106115490054319),(1265,106115221545117),(1268,475425800392079190192571941004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521792,get4 s2521792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151428780690c55 0xe7404140858a72 0x208c2378059060a 0x13a44a0851e8107) (w 0x63428b40a78a1e 0x125c0ce88f68163 0x2ac3b380c2819b 0x53c09f80f28157)) (q (w 0x33606680b08187 0x332041c0590106 0x5f404240cd80b2 0xe74280805901e7) (w 0x51e09f80a6824f 0x1cfc0d687b9053e 0x205c1f888f70192 0x334007812700ce))) (q (q (w 0x20e24b839d0106 0x326064819100cd 0xe74041845703aa 0x1a2c3424083893a) (w 0x23f436181590546 0x6840d181230266 0x5f40ce819f0326 0x3040008501032a)) (q (w 0x125c3b480c9001e 0x3261ce849d0106 0xb3440c85ef0271 0x6b41f4813302b2) (w 0xc316862f0072 0x19c1fb83f111ee 0x3c28080c10192 0x1da424e8195073a)))) (q (q (q (w 0x20e0418001092e 0x20c0c6830900cd 0x1302033c39d092e 0x824225408380ba) (w 0x166448840c98676 0x19c1e783d0819b 0xfa2033c39d092e 0x19a2093c13f023e)) (q (w 0x16ec2a441718de6 0x13c160809d04ea 0x27600482bf0096 0x4fc0c9c5910a91) (w 0x14b404e86f50f8e 0x402c8195073a 0x125c3b4849d0182 0x6c004409d8cea))) (q (q (w 0x2742808877039e 0x11c412581c706e2 0x12741ce84430d2a 0x424b876900ce) (w 0x27611a823902e2 0x17403780870379 0x21dc0e780090246 0x4ca043c001032a)) (q (w 0x6f402a80a30c3e 0x1bd4011805d00fa 0x8e41cd8195073a 0x8e000852d046a) (w 0x6f203ec04b0325 0x8c004807d1242 0x30404385010a5a 0x194412582d10596))))) (q (q (q (q (w 0x12740ca839d08ea 0x424b876900b2 0xd8c1ab82350472 0x8dc0b8809d10e2) (w 0x1f616985868047 0x6840088087865a 0x226c171800900de 0x3c43b81cf0396)) (q (w 0xd8c011825507a6 0x6541ce809d06ae 0x40338059093a 0x8e11a84970ed2) (w 0x9542fc889b001d 0x6840998140813b 0x72c091805d033e 0x13020c9c877039e))) (q (q (w 0x167c0ae88190f8e 0x6c60008195073a 0x6f43e38623023d 0x21742cf815d1032) (w 0x3040c985010a5a 0xe74011809d0496 0xe6c02c849d032a 0x5c400084970ed2)) (q (w 0x14b2011c2350472 0x49c000839b052a 0x74c00081950182 0xec091409d834a) (w 0x4c407781328327 0x1742cf81930982 0x27400781d103c6 0x8c0d381a5033a)))) (q (q (q (w 0x12740ca82350472 0x5c424b87690002 0x7443a985008047 0x4cc09180410326) (w 0x1f1a04ec001024e 0x154027815d0246 0xf5c0258692824f 0x72c165801f0fba)) (q (w 0x18c0d2819f07aa 0xe74093809d04ea 0x5c40008059032a 0x23043b480c1018a) (w 0xd7c225822908fa 0x125c24e83650d2a 0x7e01180db01ae 0x31400f817f0a75))) (q (q (w 0x7e00081710046 0x125c11683650895 0x74c36b886c8047 0x1a043d681cd0cfa) (w 0x1402025c00102d2 0x6f402e804b1242 0x1da41cd8067073a 0x5fc301801f092e)) (q (w 0x7d4219404b8002 0x424b844500c7 0x10e43eb8370813b 0x92c4e783810b6e) (w 0x3c0b4809d08ae 0x8c02c849d073a 0x64c31e4023803e 0x48a04ec1350f8e)))))) (q (q (q (q (q (w 0x18f40e681330316 0x6f6035800882e3 0x6f409381e302e1 0x49c0b4809d02ba) (w 0x1e8c2a4409d8002 0x4cc3e38275027e 0x14b437a81b110ba 0x49c04e850102ea)) (q (w 0x41cd8059032a 0x8c060804b003e 0x7e24b8769093a 0x125c00f80631065) (w 0x42c2d2401f8002 0x7c33482cf0666 0x198a00fc067073a 0xdc421c84790472))) (q (q (w 0xb4a011c59f0e7e 0x8c34a83d306ae 0x9b419682f70552 0x23fc0e981a70352) (w 0x196c41781891316 0x18f40ca839d092e 0x6a40f180868097 0x18d433e4087834e)) (q (w 0x1f419686b10c06 0x145c0d181a1097e 0x11f411c87b9010e 0x27412680a6813b) (w 0x1f41968099027e 0x21c28b81a30342 0x6541ce847d0fd2 0x278425f80a6810f)))) (q (q (q (w 0x145c0d0863d08de 0x125c3ef8357010e 0x12c0ea8457000a 0xe7400182e3003a) (w 0x127403381730042 0x7c0bb80130032 0x30c055409d80b2 0x274013c027020e)) (q (w 0xd5c04383d508de 0x115c00284970fbe 0xb8c00e804b03aa 0x64010839d0006) (w 0x7c0b981770026 0x27624e805900ce 0x1f7c1ab839d004d 0x7c0ea8005092e))) (q (q (w 0x78c2cf80a7093a 0x11bc4f083d5013a 0x125c3ef8357010e 0x12c0ea8457000a) (w 0x841ce800305c6 0x1274033801d0026 0x5cc0bb80190c7a 0x29a013c059003e)) (q (w 0xc5407340878b3e 0x79442e873d013b 0x12c0ea8457004e 0x4c00c802105c6) (w 0x5cc0bb8003003a 0x16424e8305073a 0x1402009c01f00ce 0x153c0c940218f66))))) (q (q (q (q (w 0x1744908020804f 0x4c1ce817f0982 0x72c0cf829a8097 0x2ae007824d03c2) (w 0x1a4306894109cd 0x45c02e890d0a02 0x2ac0a082490cfa 0x19c1ce86030096)) (q (w 0x7c0ea84570026 0x2384053404b893a 0x115c055804b0f76 0x4c24e801f03aa) (w 0x14003807a8157 0x5743e380c1024f 0x4cc056844a8283 0x72c0de819f0676))) (q (q (w 0x6540f1805500de 0x4c2037c497004e 0x69c0d280c38186 0x125c013806f0282) (w 0x12c05580130f66 0x5c61ce8195093a 0x72c0cf81a10185 0x9c037814102e2)) (q (w 0x6541ce84970f66 0x2ac025849d0026 0x304056876680df 0x2ac00f80868187) (w 0x26a043c06f001e 0x23041ea82cb028e 0x9c3ef83570f72 0x2ac02c86f50a9e)))) (q (q (q (w 0x115c42e806f001e 0x125c00f849d03aa 0x9e025808700aa 0x30c01381470f8d) (w 0x125c025806f001e 0x9e00f849d032a 0x12e0ae84db02b1 0x5f40c480850a01)) (q (w 0x6541ce804b0cc2 0x30c013801f00b2 0x129a025c497093a 0x1be24b86610506) (w 0x186441580f30a01 0x21413a88f4810b 0x1641ce804b00de 0x125c01380c9003e))) (q (q (w 0x32c1c6813c8097 0xe7429c850f09d2 0x42c0138013003e 0x1bfc4c4404b8096) (w 0x1ad4274406f90ce 0x1f401183d2810b 0x9b419682f70aee 0x1ec00b80110036)) (q (w 0x69c0d281e303ca 0x145c0e881d303c2 0x21441a8818905c6 0x4c013804b001e) (w 0x12740ca839d092e 0x4600f806700b2 0x5fa009c00f11c1 0x14e200fc13f0262))))))) (q (q (q (q (q (q (w 0xb0419540238b96 0x47432a83f4804f 0x3040ae81348097 0x134c45c86c080b3) (w 0x1f629c80678a92 0x21e2ed82051145 0x173c09086db1001 0x151c16b807c8157)) (q (w 0x3260f180c38a72 0x162043c305010d 0xa8c15386510702 0x258c025804305be) (w 0x78c0d380c9074a 0xe74417865b11fe 0x10dc1028209060a 0x125c13881950022))) (q (q (w 0xe74255404b810e 0x814025800f0a02 0x1662ed88a28097 0x15ea043c0ab0929) (w 0x8141ce804b0312 0x243e280c28097 0x3c31e81cb0032 0x824182839d11ea)) (q (w 0x6941308275040a 0x23d2055c04b0506 0x107c42c80f3801e 0x8141d380ab0842) (w 0x6b40d2826104ea 0x2ae008804b0506 0x2ac1d280b101e5 0x12c13a8283034a)))) (q (q (q (w 0x23d2025c011040a 0xdc423883810462 0xa9c22382bf08ae 0xb7c45d833b0546) (w 0x181c32a80430012 0x9b413a8283050e 0xe7424b8191074a 0x2ae008804b12d6)) (q (w 0x125c14184a704d9 0x111c48c837081e7 0x22ec0e5833b0776 0x9b414381a5023a) (w 0x4424b818911de 0x3c042411d92d6 0x143c4b5810b023a 0x3c0ad8500823b))) (q (q (w 0xa1c30b41218a72 0x20b4136854904ea 0x125c08e81210312 0x143c1ce8011074e) (w 0x624007411d8a8e 0x52414384e904da 0x47409f80f302fe 0x3ce055804b092e)) (q (w 0x177428080c70a71 0x44bf85b902fe 0x42c1ce849701e6 0x2ac1d3804b12d6) (w 0xdec35c404b8022 0x2c2055c49706ae 0xc5437640f3874a 0x278c03e80e704a6))))) (q (q (q (q (w 0x4144872d1052 0x19ea03ec5471212 0xe9c28f807d0c06 0xc141ce81e101e6) (w 0x1f602580010022 0x1f40078001014d 0x170c009407d8096 0x22009c13f0f76)) (q (w 0x6403583bb0ad2 0x2ac31e85170396 0x16f4000824d001e 0xbec0f6829f033e) (w 0x4403e813f0026 0x1f603e80130492 0x16f4124824d00b1 0x4182813f0026))) (q (q (w 0x3cc33d851e8027 0x12c008839d03c2 0x140202cc6030002 0xe7402c80e788ce) (w 0x39a02cc0130096 0x49c14c81a1039a 0x1eec09781330f9a 0x2b400980590512)) (q (w 0xe7403e820b016a 0x4e000804b032a 0x32202cc7750a55 0x19241ef407d83ca) (w 0x151c16b83150842 0x8c02e861c8193 0x14b413d81170192 0x22011c5390a3e)))) (q (q (q (w 0x1543de81310f22 0x1f401140c9829e 0x1ea406440e7873e 0x130208ec59f02fe) (w 0x39c428816d0192 0x654182807d023a 0x17400783a7073a 0x3c423e89cc8193)) (q (w 0x1304099813101de 0x17406481270dee 0x6bc42881cd076e 0x65408e80e70346) (w 0x4c007807d074e 0xe7418280110096 0x21e43380868193 0x39407086f70f8d))) (q (q (w 0x11d421a837101a2 0x440ca83810b6e 0xeec20f8087001e 0x6b414581cb076e) (w 0xe9c03e80c9033e 0x441cf8305073a 0x21e00780130096 0x167c16a806700b1)) (q (w 0xc9c0e981e312c6 0x125c007808701e6 0x12c0088305073a 0x12c05340598026) (w 0x24ba033c05911c2 0x9ec48d40878096 0x147429584e7014f 0x8a064c8670a1a)))))) (q (q (q (q (q (w 0x21c02e81cd0346 0x12c009839f060a 0xe7403381e301e6 0x239c23340238022) (w 0x12c1ce80230a02 0x8e009805911ce 0x166202cc48b0a59 0x239c1d380590e0a)) (q (w 0x16628f839d0a72 0x10740b5807d07d5 0x14b4233827b0a02 0x239c02c83a50a3e) (w 0x1664338305073a 0xdc407b81330981 0x6840cf82bd003e 0x1f443b81cb0012))) (q (q (w 0x1104103805d0326 0x5ac2e287e50f66 0xc140ca839d074a 0x85a033c0d7001e) (w 0x273c22b80ab054a 0x125c19d8207088e 0x16403380d7073a 0x4402580130046)) (q (w 0x18c06b857c80fb 0x4c011805910ce 0x22ba031c04b0022 0x3c4e7824b086e) (w 0x9ec031408781ae 0x2ae489823a80c7 0x2ac031880d0475 0xe9c1938087060a)))) (q (q (q (w 0x125c1ce800f00ce 0x8c025801300b2 0x78c1a540638022 0x4c2cf8062810f) (w 0x21c45b81ca80c7 0x634103806303c6 0x1640078067074e 0x12c00880230026)) (q (w 0x2404380628157 0x3c055883d00fa 0x8c02c8067074e 0x46008804b0026) (w 0x14b2009c57709bd 0x2ea011c867014e 0x47c097404b81a2 0x18e008843c80b3))) (q (q (w 0x742033c4810d8d 0x101c297407d9062 0xe0c3a340878a66 0xd242b2878c814f) (w 0x18a4392831e8157 0x2f408240bb855e 0x24e226809281cf 0x81c19884710891)) (q (w 0x112c2d484970eee 0x81c19d8089074e 0x1d0a077c0110eee 0x148a055c3cb0156) (w 0x9b2078c525080a 0x13ba079c271131a 0x7ea082c10f022e 0x1a41d1411d8472))))) (q (q (q (q (w 0xfc17b411f80ba 0xc4401f87828243 0x20ea0a0c57f0b7e 0x1d120a3c0050022) (w 0x129c1384149884e 0x4424c41598902 0x215c177867682b7 0xe9423f854e82e3)) (q (w 0x6560a584e082e7 0x4419b837b06dd 0xdec16c830a8343 0x4434d41af8aee) (w 0x96c4af825c8363 0x75616e87ae838f 0x7ee3d385750551 0x32102c00111cd))) (q (q (w 0x1362104c1d700be 0xf2c15d421780be 0x1c5c11986e4844f 0x5bc001839d1346) (w 0x4b4066416f844e 0x1e0434486f50182 0x57417582050a02 0xdf4326805d00ee)) (q (w 0x1f3c350873f0702 0x36c30287ef0f42 0x4002839d0d9a 0xc6c39f86cc8183) (w 0xa7411840c18182 0x3040b780db0c0a 0x3044aa851e8183 0xe7400287810d12)))) (q (q (q (w 0x14b436680db0c0a 0xe0436640c18002 0x1c7a060c0c1040a 0x67c28b40cd873a) (w 0x11a06dc5d503d2 0x1a3c16d804d0c8a 0x2a4018404d80da 0x96c09b81dd0422)) (q (w 0x127c13d888f0522 0x82c36984468063 0x7763bd873e82df 0xaa416086e90799) (w 0x1b8c35780110cfe 0x8161e581710e7e 0x794481842f0931 0x167429842118d5e))) (q (q (w 0x239c06480690432 0x140412b82150926 0xe040e983a503de 0x44102821103ba) (w 0x1cd410a84610a96 0x8140f282150796 0x1e92064c4610a96 0xadc3af87f30836)) (q (w 0x32606485d083bb 0x1e82108c21b1291 0x1fd43b68219803a 0x13cc154421b8fe6) (w 0x8c649d8310844f 0x15120dcc1b908f1 0xdba064c4630192 0x4419b84510372)))))))) (q (q (q (q (q (q (q (w 0x11fc16c84b28373 0x118c2a242338636 0x56e0ad854a846b 0xcdc113c2b7044d) (w 0x145a11dc0110d8a 0xf2c06d425592f6 0x1e3c183832a81b7 0x20b424083ab0e96)) (q (w 0x95e0c485170f5a 0xeac1de8307004d 0x94c0a880f30902 0x1eb428b808b04ae) (w 0x62437f88d70506 0x420f842305de 0x1ec09388c4804f 0xa0c0e587ad0032))) (q (q (w 0x6ea079c0010312 0x235c28b80e501f6 0x3cc37e80010312 0xa1412985d481cb) (w 0x396072800102ae 0x3941e581890a2d 0x145a072c0270002 0x40c482530796)) (q (w 0x9c37f80e502aa 0x5ac2aa4027917e 0x9a072c40d0396 0x5c2c5402783d2) (w 0x120c3a440f3803a 0x55e13d825c82ab 0x95e189804510dd 0xc4212cc16b0e99)))) (q (q (q (w 0x98621181cf1132 0x71639c81c50fe5 0x22aa131c16b0e45 0xb5417e426d82d6) (w 0x162c02e896303c6 0x1f429584090396 0x98c299816b0406 0x9b400081970906)) (q (w 0x146a03ec1970906 0x174062807d0e52 0x98e00085c50bce 0x5ac1318199048d) (w 0x72c42288ac84c7 0x6a42eb426d82d6 0x98c1d2826d033a 0x2e4346807a8503))) (q (q (w 0x83c25e8005000e 0x5ac2f381e310f2 0x67403e828104c6 0x427f816b117a) (w 0xc64183842080fb 0x1252107c16b0e26 0xeac433820f133e 0x83e00084ff00fa)) (q (w 0x1f429889910a55 0x427f83190556 0x11944ab85b484c7 0xeb44338215041e) (w 0x403e83ab0a62 0x124c3f98262841f 0x1740e1889b041e 0x13fc03e83ab02d6))))) (q (q (q (q (w 0x13fc0b587b30002 0x1fcc29541c38002 0x78c29984cf05fe 0x179c0e5805d03ca) (w 0xeac18c82ab0386 0x403e84ff02d6 0x81c06c85c48387 0x13fc03b80750012)) (q (w 0x21da06cc1c30002 0x83e00b807b03ca 0x17140f2806304d9 0x5ac0e180d9041e) (w 0x14ca031c00109fe 0x267c29884cf10fa 0x364295806300fa 0x256c2f340638002))) (q (q (w 0x13fc0b5806301b3 0x17406c40638002 0x427f816b00c6 0x40f184fe80c7) (w 0x81c12340d980c6 0x36443b87a90012 0x13fc0b581c300c6 0x126c23440638002)) (q (w 0x2ea0e1c44f01b3 0xadc0a040bb854a 0x183c1c4842a8283 0x117422781fd0ed6) (w 0x91e34d854a841f 0x147a131c1170ea1 0x60a0c0c5470302 0x58c0b281ff03f2)))) (q (q (q (w 0x58e24782230442 0x6020b2c6ff10cd 0x233c2a5406f80de 0x152a0b1c16303ea) (w 0x1a242a541838902 0x6043fe886683f3 0x58c11041ff9312 0x123c0ff8239052e)) (q (w 0x5f40c088670a8e 0x4287406f80de 0x1ff20ffc86702c7 0x219c2ed84e9049a) (w 0x26240ff806f0196 0xa0c433406f8302 0x26240f788668303 0x88e1fc83e08443))) (q (q (w 0x13a40ff848f0c71 0xa6c11c85db049a 0x88611081f510ce 0x134c0f981ad124d) (w 0x219c034805f0a72 0x1512140c22104db 0x176c308816712f6 0x604110428b83fe)) (q (w 0x604145851e8303 0x26242a382210502 0x9ac0d189268303 0x14e402f810b09a6) (w 0x32c40e813b026e 0x93448584e90a3e 0xa7c14d813f0472 0x176c2a581ff0302)))))) (q (q (q (q (q (w 0x54c27a422190ce 0x4dc02f810d09a6 0x93427480cb0276 0x219c14f829b027e) (w 0x54e28f81ff0bb6 0x4fc274810b0d69 0x12040b2824d04de 0x219c11081530536)) (q (w 0x54e0ff85db0302 0x1bc0a981d30919 0x88c20f415383fe 0x12441e5890303de) (w 0x6fa0b2c8670002 0x15140b3815304da 0x151c2ed81ff02ca 0x262403781b30922))) (q (q (w 0x54e0f9892680df 0x61c42583030d49 0xd1414d83a9033e 0x107c154846f08a2) (w 0xffc38688570842 0x219c037873f03de 0x219c0f7870082cb 0x11fc303829a8303)) (q (w 0x12c422a846f05ca 0xa9c43381ef0302 0x152a0b2c06f02ca 0x5943f141878362) (w 0xa6c0cf884b05ca 0x1bc1ff842110ae 0x1e520d8c86703de 0x152a0dfc491091e)))) (q (q (q (w 0x1584411851f0c6e 0x59c0d88239037e 0x60442b83c70a8a 0x7fc0b281ef07fe) (w 0x262403788670002 0x428b406f8bb6 0x219c037850103d2 0x29c2d784e882cb)) (q (w 0x4fc0b283cb02e2 0x7a40e6805d0bb6 0x7fc433806f0a02 0x29c12a829e814f) (w 0x219c0f485db0002 0x29e4c4806f0a02 0x7a4053819f053d 0x596037850110ce))) (q (q (w 0x93427480cb1199 0x1404053819f0baa 0x5940ff886700de 0x147c08b85db1312) (w 0x29c03785010312 0x2402187ae80df 0x29e3c2839d056e 0xae403b819704ad)) (q (w 0x8644be4165873a 0x12520b2c07702ca 0x59437a418180de 0x202438f855a82cb) (w 0xe74344854b00de 0x156a0d8c0a70aaa 0x140d841bf896e 0x29e4ac80a68363))))) (q (q (q (q (w 0xea440484fb0ab5 0x155402186890a96 0x59400441ff80de 0x1882053c0a703fe) (w 0x1bc141853704ea 0x22442af41658d26 0x155420684070ab6 0x7fe03784950bce)) (q (w 0x240d8820304d5 0x5940ff807500ee 0x1a4c3f381d083ff 0x9ac0fa81ff0a32) (w 0x22c44be416582ca 0x19b40b241ff80ee 0x1bc24181be82cb 0x125c15b886e837f))) (q (q (w 0x18a44cc42198906 0x32c27581c50bee 0x52c2af8165018a 0x1cc0c084dd080a) (w 0x14dc47d85190432 0x125c003828304ca 0x1dfc24183ab0ab6 0x52e0df85550362)) (q (w 0x52c13587dd1355 0x1c00281bf0aaa 0x1a3428b414b8362 0x2e412881e102cb) (w 0x1c00282030fba 0x6940728180837f 0x6fc135828304a2 0x120c2ad81b10296)))) (q (q (q (w 0x2e40d2816481cb 0x1f0413982030fba 0x1400381b101ca 0x18f44a189d681cb) (w 0x52e0728271034a 0x394053c39d014d 0x7fc004414b8296 0x1bc404855482cb)) (q (w 0xc4420d886a837f 0x250c0df82b7077a 0x156c1d5816500ea 0x125c24084830a96) (w 0x154a072c0e50296 0x20da0a5c55d0bce 0x1d40a581290902 0x1dfc004416581ca))) (q (q (w 0x3942cd812912b2 0x149c00441bf82ca 0x52c2a9807702d6 0x3940b281bf0aba) (w 0x1dc0d880a680ef 0x29e03786dc80ef 0xf6a072c1470a95 0x6d428e414780de)) (q (w 0x5963dd88e08297 0x73a0d8c1fd0cd5 0x1bc3c541bf9276 0x7fe0f288bc838b) (w 0x152a101c06f0de1 0x1bc37542198bae 0x88e223854a8443 0x152a12ac4490a95))))))) (q (q (q (q (q (q (w 0xe942a5426d88fe 0x9ce213845484df 0xeaa140c5a10a95 0x11042a5428b884e) (w 0xa4e03782948523 0x832147c06f051d 0x109c19e420d884e 0xa5e037846a852b)) (q (w 0x152a14cc3370a95 0x10c42a5429d8676 0xae60378488854b 0x114a15dc4270909) (w 0x11442a542cb884e 0x81e103854a859b 0x193a167c4270a69 0x1a542a542d1884e))) (q (q (w 0xb7e213870885a7 0x1992172c6e30a95 0x109c3a142eb80de 0xbfe213872685fb) (w 0x1fa181c4270e95 0x109c39b407f884e 0xc262138740860b 0x152a18cc06f1011)) (q (w 0x109c46d431f9066 0xcb63ef854a8657 0x152a198c06f07b9 0x109c2a943378f3e) (w 0xcf621387888677 0x17321a4c4270a81 0x109c372434b884e 0xd5e21385f286a3)))) (q (q (q (w 0x4a21aec06f0839 0xbc2a54129884e 0xad615a854a805f 0x18ca1afc4270fa5) (w 0x1bc0064363884e 0xd962138748801b 0x217a0dbc06f036d 0x109c46c4369884e)) (q (w 0xe0e213847686e3 0x1c62156c4270559 0x109c3c04389884e 0x34e21380d28737) (w 0x1ab21d2c42709f1 0x2242a543a9884e 0x19e033854a8113 0x25ca0acc1590a95))) (q (q (w 0x442a543ab80de 0x3be077854a8023 0x2aa104c06f0411 0x5cc2a540ab884e) (w 0x7ee0fd854a82e7 0x1afa0b7c16f0a95 0x109c0aa406f80de 0x8ee11d854a82ab)) (q (w 0x152a0dcc1b90a95 0x109c4a841a18342 0x816102854a876f 0x602119c2330a95) (w 0xce416843bb88be 0xcc412e433986de 0x446088839504fa 0xcc628e840f0a45))))) (q (q (q (q (w 0x70640881c11295 0x4c21cac4110a01 0x26a1dec7bd0246 0x4a401740f581ea) (w 0xf0e4808180877f 0x80a1e2c18b1285 0x102429243cd8816 0xf5e037854887a7)) (q (w 0x6020dbc0c5036d 0x45c30743db881a 0x56e0c1815a87bb 0x221f0c285053d) (w 0xfa62cf83e380da 0xfae32887870749 0xe7405d85890615 0x1b42c2830c87e3))) (q (q (w 0xf8c1ce8312861b 0xfd61ad86cd0166 0x4062859f0275 0xe74189805d07ea) (w 0x26841dd81f887eb 0xcea1fbc4d5082a 0x22200c1f9045e 0xfda20cc90105ba)) (q (w 0x4261839d1372 0x42cf84c287ef 0x19bc11d441b818a 0x1b2c26e423b874a) (w 0x7e41358275055a 0x26e411584c51342 0x10c20d823b045a 0x167c1fb8783008a)))) (q (q (q (w 0x35c1fa83110002 0x314059835b0d9a 0x57413b41f9873a 0x41998391020a) (w 0x8b401c88870c7a 0x24022804303a2 0x1404059835b0d9a 0xfd416a80d703f2)) (q (w 0x8b647c854483f3 0x3142cf869303f1 0x117c03741f98002 0xd6c366800880df) (w 0x1bc29042ad8166 0xcec1eb406f8a4a 0x140414c83450ca2 0x161419183210476))) (q (q (w 0xd6c1ce831103a2 0xab40fc806d0456 0xab61fa82ad008a 0x117c200856d0a41) (w 0x74411d85030302 0xa641ad839d018a 0x15141e480d28477 0xf5423d854d0a92)) (q (w 0xcf2069c1610b2e 0xd6c11d80d307d6 0x239c14c828b068a 0xc442c283230642) (w 0xab406b839d0002 0x11416e81f900da 0xd6c366800907ea 0x53c32040d38166)))))) (q (q (q (q (q (w 0x34e1b380d2829f 0x7e624c81e91139 0x7e40ae87c70a75 0x238406280f30246) (w 0x2cc06e80170006 0x1c7c470861481e7 0xc4c30480f30a02 0x34c06e80170afe)) (q (w 0xb7c1a183470166 0xe741ad8367030e 0x48e0a8812c81e7 0x268428081d50011) (w 0x48a066c39d019a 0xb74189803b006a 0x3342cf82fb0012 0x2cc06280f301aa))) (q (q (w 0x61c16f8343068e 0x3361ce835b06ce 0x59c11281fd0a3d 0x1fcc280854501e7) (w 0x120c40983ed12fa 0x5c189849908c2 0x143c059891f01ba 0xb7c153879901a6)) (q (w 0x61c1ce835b06ce 0x9d41ee41d5818a 0x1d840ea41f98a3e 0x3361b3839d019a) (w 0x77403a82571285 0x756145839d0fea 0x5e403a82570f61 0x7561ce87d503aa)))) (q (q (q (w 0x1f140bcc7f502f1 0x79c4a1423b803a 0x5e411d853b02fe 0xc4c0228043029e) (w 0x1b840ea860900da 0x3143ea801d01ba 0x33414580b301a6 0xb7c1a18347054e)) (q (w 0x761ce835b06ce 0x5e603a825703a1 0xd9c0bc83c30a01 0x743f98487073a) (w 0x7606980cd0516 0xb84004839d0d45 0xb7c15380b3003a 0x3341ce835b06ce))) (q (q (w 0x3144df8067003b 0x5e61d584d680cf 0x76c2a3888d0a3d 0x7562a4817900be) (w 0x1d412b81e11285 0x76c0ea850083b7 0x3341ce85850b3e 0xd9c00e829907e2)) (q (w 0x26bc0bc41d580ce 0x76c28085450a92 0x156415441798b3e 0x1b418682db0072) (w 0x7540a0817903b7 0xfc4066835b073a 0x3741b3801d0532 0x143c09f80b30006))))) (q (q (q (q (w 0x5620bcc0d300ce 0x167c17d82850236 0x16140ed4159827e 0x11e4152849883ab) (w 0x5e422e854d049a 0x143c0ea859f02b2 0xc06e8067027e 0xd6c1ce80d30166)) (q (w 0x19e00e829906ce 0x34e00480d511c1 0x31406986910275 0x3341b3839d0166) (w 0xd9c36f40cd80ce 0x7414c80cd0b0a 0x7400b8008803b 0x13d200bc0670166))) (q (q (w 0x1b3c415401d85d6 0x62c3d84067850a 0x5c00180010d8a 0xdec2c140b380ea) (w 0x2cc066c39d06c2 0x3cc28740b380ea 0x1542069c4870a8a 0x14a2079c511079a)) (q (w 0x7f43a385250b56 0x59c1d98225078e 0x424380f30a1e 0x7bc01d856681e7) (w 0x69c0f6812b026a 0x54433c829f01c2 0x9b41d3825482b3 0x410580f302cf)))) (q (q (q (w 0xe74144815881e7 0x566000800301ba 0xaa41a780bf0245 0xdac15582af01e6) (w 0x1b141ce800100ce 0x24fc06982b480cf 0x10c1ce80c500ce 0x1064022803905b6)) (q (w 0xe9c06e80b30a02 0x5c362815905ba 0x195a022c0010006 0x11405d82a9017e) (w 0x56402182db0072 0xc1ce80dd02a2 0x34c0b740438002 0x42414285bf0b46))) (q (q (w 0x544000812b0246 0x11602882db0a02 0x15dc022803b0199 0x38c076838101d6) (w 0x5c059804306c2 0x400180dd018a 0x11614a802e8087 0xc06e81510cb1)) (q (w 0x237409840678002 0x38440a405180a2 0x400180dd00ce 0x14040f081cc80cf) (w 0xec02081810f3a 0x162059c04300ce 0x544070824d077e 0x10c03382890236))))))))) (q (q (q (q (q (q (q (q (w 0x2cc000800301ba 0xc06e82890cf2 0x3740a885e10002 0x112021c0010006) (w 0x1cec1e74067854e 0x2ee0f784028167 0x602059c26d0165 0x170c27a40c98192)) (q (w 0x12640c1851f0222 0x151c0c084610022 0x152420280010a1e 0x51c0c040cd8a8e) (w 0x13d4069c10d0c06 0x151c2e982531052 0x1bfc28f82750002 0x3340f4829f0542))) (q (q (w 0x38442b851681c3 0x7a414f81ad033e 0xf6a066c001019a 0x1eb2070c5450d52) (w 0x32c070894b0d26 0x143c2a3824d09d2 0x7a4066813f0002 0x175406d815e81c3)) (q (w 0x36e0f4800101c2 0x235c4f180830c79 0x20e2ea80cd027e 0x20a427a827d01a5) (w 0x151c013851f04a6 0x20c00080db0ba6 0x151c44b8548804f 0x11840ad4083804e)))) (q (q (q (w 0x20e000850f0106 0x143c32489c30039 0x20c28f813f0002 0x177a00ec0cd004e) (w 0x59c111402783c6 0x108417485768107 0x6ea066c1410b7e 0x1cfc00bc6c5002e)) (q (w 0x5ea06dc77b01a7 0xe744ee40e183d2 0x5c2b285be81db 0x42638e84b881e7) (w 0xa2a088c26f0e41 0x392091c1830906 0x39614e8375055e 0xb0a0a0c3230f9d))) (q (q (w 0x14920a3c3970686 0x14cc28a855f129e 0x426241810882b3 0x18fa08ec11d128d) (w 0xd940ad415f8f6e 0x59e00082850d9e 0x18c41e389530aa1 0xcac2808297042e)) (q (w 0x8e40e9818303c2 0x173c34c829f02ce 0x21fc14285150abe 0xcf20a8c00102a2) (w 0x5520b3c0170702 0x194a0aac2870322 0x61c2ab416f8366 0x62e15d849882f3))))) (q (q (q (q (w 0x14b2025c29d0095 0x1c02141918002 0x2261ce80888087 0xf7a0ddc39d03b9) (w 0xe6c34641db881e 0x65428041dd802e 0x148c4a7855a832b 0x6020f3c5130a62)) (q (w 0xa443774217882e 0xa4a111c011074e 0x104c0c0422583a6 0x9560fa869e8477) (w 0xcb2142c5070301 0x1cfc357429184de 0xc9c280429782e2 0x6740d282708543))) (q (q (w 0x7942804271892e 0x105c1508548854b 0x125c4db85390812 0x105c0a542a1873a) (w 0xab60fe863a8297 0x66e264819b0aad 0xbf41a9897b087d 0x1bb419283790d5e)) (q (w 0x8bc49e42b58022 0x3c125801102d6 0xb6e2f285008587 0x6fa16ec1170a35) (w 0x143c22f854502d6 0x60400882a10406 0x78c04841bf8542 0x246495851f037e)))) (q (q (q (w 0x45c04880c70a01 0x1512048c92b0a3e 0x134c15a81bf8776 0x440ec81d70a92) (w 0x42c000852d0542 0xe2c28041d78bde 0x4e42f7849703ae 0x224c2a641d78122)) (q (w 0xa8400881d7056b 0x14b4150800c83af 0x24cc28042e18002 0x125c08585ef05c2) (w 0x75e09c81d70122 0x5ac16b85ed07c9 0x5f40cb81cf0a8e 0x174034811f0a02))) (q (q (w 0x24ac150801103ae 0x80c287411f8122 0xa84008811f032f 0x143c0068190823f) (w 0x3c49084e9103a 0x24ac150839d0a02 0x9c20ebc11f03a6 0x15140b5838d05ea)) (q (w 0xa84008818108be 0x75c08f80911256 0x2461508011032e 0x239c08fc1650491) (w 0x1bf40fc829e82cb 0x45c0d841d7827e 0x4404881d70a5a 0x237c4db819683f3)))))) (q (q (q (q (q (w 0xa1c0088165001e 0x75c0bf81f90a3e 0xe740088091042a 0x26dc1d8819a83af) (w 0xe740488165001e 0x66e0eb850f0302 0x151428782c30a99 0x59422f846108b2)) (q (w 0x167a008c0110122 0x66c0ebc1e303c2 0x2440b2800f0022 0x463b5854c801f) (w 0x6e2048c60f0a1d 0xf34287416586f2 0x61c00e419b8002 0x7e600784988373))) (q (q (w 0x7b4144858f023d 0x9c609f89388493 0x82c2fb829d05a5 0x147a105c00f063e) (w 0x143c13a84f512ba 0x9c412482830002 0x8642b5820a8543 0xeac0e3854704da)) (q (w 0x67c0d683850ac6 0x4287800f03da 0x13d428f810d04ea 0xa840dc85010816) (w 0x4fc08f824904e2 0x6e613882830a92 0x4f20e3c13f0dfd 0x3a404c805d020a)))) (q (q (q (w 0x1f0c19281a1018a 0x7cc150813f0e5e 0x6ac08f81b9038e 0x3a61248271035a) (w 0x47c06880430011 0xbea082c0e905f6 0x69c1f0413d8512 0x22041b641ab8dea)) (q (w 0x2405b805b0026 0x4bc09a80370356 0xbec08f813f001e 0x3a417d828901d2) (w 0xdfc1638372806f 0x3a408f802b001e 0x4f414f402b820a 0xba097c13f01d2))) (q (q (w 0x14040cd85450b7e 0x15942a481d70942 0x9342a6837f0ee6 0x4bc0f780370202) (w 0x4fc082802b01fe 0x102c110402b823e 0x1bd443f81510a9a 0x7840f7812b0a02)) (q (w 0xa24000850f034e 0xac07482fb027e 0xbec144829f023e 0xbea015c0e9027e) (w 0x260201bc0e90e2a 0x3c0838373002a 0x54021891c802b 0x4fc1c0824d0e8e))))) (q (q (q (q (w 0xbec08f802b017a 0x354082401581d2 0x1a0c0fc40ff823e 0x117405f88970a8e) (w 0x428780150a9a 0xdc05e836f0a92 0x245c07b80e905f6 0x3fc007811f0056)) (q (w 0xae11a8180802b 0xde05082f10131 0x3c01288390135 0x239c00a859f027e) (w 0x1542cf40a1802a 0x540bf80150142 0xb8c0d482f68143 0x1c0c1a58067030e))) (q (q (w 0x28c0028003001e 0x4fc012809b00e2 0x167c0bf857700ae 0x5447380a1002a) (w 0x28600a859e80e3 0x54050802511cd 0x3a62ab8180804b 0x3fe14a81830779)) (q (w 0x118c2a6824b0a1d 0x41647388970a0a 0x3fc08288850a8d 0x1c5c2a280050006) (w 0x6940ce82f10d3a 0xdc08381d70a02 0x152441c81130552 0x35408080bf064a)))) (q (q (q (w 0x1c40bf88e7004a 0x4fc00a859f001e 0x44c34e82a900ce 0x2fc2c28005001e) (w 0x9409f80d50202 0x542cf817f11ce 0x69401b406780e2 0x15dc012813f0036)) (q (w 0x542cf88e700ce 0x239c06a83748037 0x153207fc00f002a 0xc942a483810942) (w 0x167c473806706f6 0x76a080c01500e2 0xf641e0839f1212 0xfec0d280370032))) (q (q (w 0x4fc14a81870a8e 0x14e41c082c9004a 0xdec19285490b0a 0x1c408085450b3e) (w 0x15dc00d80ff000a 0x6600a88e700ce 0x4442a382d704ed 0xaf41ba8333052a)) (q (w 0x35400284a10a8a 0x15242c083810a9a 0x161429c800f064a 0x4fc00c859f06f6) (w 0x5fc038857705e2 0xef400a88e700ce 0x15942bb82f10032 0x1c4473817f00ce))))))) (q (q (q (q (q (q (w 0xe00a813f0006 0x1602481a50261 0xa5200cc27b041d 0xa9c17682f1126e) (w 0x2fc0a780088037 0x6c15481470bea 0x5fc001813f001e 0x5447380d70b3e)) (q (w 0x179c3098500804b 0x2dc00481930082 0x1bec2a38187004a 0xafc1558539062a) (w 0x961ac82c10006 0x14e201bc6fb0a8d 0x1522033c2ab11a6 0x61c22c8071838a))) (q (q (w 0xc942a680670a8e 0x941b7837b0702 0x167c473800f01ae 0x61a012c0150a72) (w 0x153437d8547041e 0x14e447383150702 0x186a033c0150556 0x3c1b781870666)) (q (w 0x9b414840d588ba 0x3441b3801901ff 0x143c28f88e701aa 0xffc1944019802a) (w 0x25e402c40d585de 0xb4418480bf0d0e 0x540bf88e7027e 0x4041e580708203)))) (q (q (q (w 0x3441b380ff08c2 0x642a680d50a72 0x94287827b00ce 0xb0400182bf0a3e) (w 0xa52038c01511ce 0xa9c00dc01b016e 0xdbc0c383630652 0x3c00c854d00e2)) (q (w 0xafc0bf88e7027e 0x9ec03382c10006 0x5428f80250a1e 0xaac29c8315006e) (w 0x9620485488033 0x153201bc00f06e9 0x5447383810442 0x5ac0f1887680cf))) (q (q (w 0xb5c1fd89070a02 0x61c14e85470012 0x143c00a859f0006 0x1524250854500ce) (w 0x5447383810a9a 0x5fc09f80370036 0x15dc1bd859f064a 0x12fa00dc01511ce)) (q (w 0x9d40c9828f03a6 0x143c02c812d047e 0x3ac06b80d101c6 0x147c0bf813f0036) (w 0xe042a680190a72 0x239c2bb82f10aca 0x167c1928025002a 0x54473837b0a72))))) (q (q (q (q (w 0x16413a860e8037 0xc9428782990686 0x15242f38213022e 0x664035837306d6) (w 0x105c2a285470a02 0x3c2048413081e 0x14e428f88e7027e 0x24024801b0032)) (q (w 0x542cf817f0006 0x3c14c836a80e3 0x38e007870e81ab 0xc9406ac20301a9) (w 0x167c47380e30a1e 0x8642a340eb802a 0xe440e482d702ee 0x4b4177810b0082))) (q (q (w 0x26401480df0652 0x239c09f806b03c6 0x167c0bf80490a72 0xb7c02282630a02) (w 0x3ac47380e30a72 0x147c001800900e2 0xdac1998373018a 0x6400780150036)) (q (w 0x38c287807101aa 0x5447380190036 0x10406883728083 0x239c00780190036) (w 0x6600a852d002a 0x117c28780d70341 0xb34041401b88c6 0x101c0c040418532)))) (q (q (q (w 0x5c2a2801b0a92 0xc7419185850aee 0x6400a88e70b3e 0x8e446585c68033) (w 0x14040f584ba8037 0x60420384150a92 0x153422d80190142 0xa741b740458a8a)) (q (w 0x7dc009800880e3 0x5fc02282a30052 0x2840018015027e 0x11600a88e70032) (w 0x20e22789d90571 0x15142a6845b0475 0x1402022c0450a72 0x74c0f1805d0c62))) (q (q (w 0x12406f80a30136 0x194404985488133 0x7dc2a380290fb2 0x239c09f806d09a2) (w 0x24e1c9859f02fe 0x24c00480d100e1 0xe04001800f005e 0x2172038c01511ce)) (q (w 0x22050c00f0bee 0x1fc1af80a10126 0xe042cf8003001e 0x24e038801511ce) (w 0x2861ab80d7032d 0x104c15180290026 0x1c40498539024a 0x167c0bf8003001e)))))) (q (q (q (q (q (w 0x4fc47383810a8a 0x3c0504013802a 0x21541b440718006 0x34405e85f70fc2) (w 0x3c29c841300e2 0x15142cf817f0006 0x1c600a88e70702 0xdbc15480b712c9)) (q (w 0x3c06880bd0bee 0xea415583ae8127 0x117c007836f06e6 0x37c0d280588143) (w 0x151c20683a10142 0x12426881f7013e 0x1fc049800907d2 0x5fc001800f00e2))) (q (q (w 0x239c1c085450b3e 0x11400a813f0026 0x23415440718032 0x4d443181a9017e) (w 0x27c01481a5000a 0x241f4804903ee 0x167c0bf88e7027e 0x3440728092811b)) (q (w 0x64c04f40a1801e 0x1640a780d5834a 0x26428740e58092 0x1204cc13f01ae) (w 0xb1c051809b0326 0x39404c8373057e 0x284004808d0092 0xc007801300e2)))) (q (q (q (w 0xe042a2859f02fe 0x5409f801911ce 0xed419c4013808a 0x1184053854707e6) (w 0x2042e2850f04a2 0x4ac0d2819f013e 0xdcc08180b70172 0xc09f800f06de)) (q (w 0x34400380130032 0x11600a8539017a 0x102404081eb0a91 0x3f40c080a30136) (w 0x362038c539027e 0x11641bb8425078e 0x19e20480668103 0x19c2a481eb0101))) (q (q (w 0x3cc29c87e50a1e 0x224a033c54d089e 0x1c40338501082e 0x1141c0854d08b2) (w 0xb9c0798539005e 0xc154805705e6 0x17dc06880070032 0x2152022c00f0026)) (q (w 0xcfc19a406786fe 0xfe41c7839107be 0xb8c20782d705ee 0x1c1d681730a8e) (w 0x1c629c810b014a 0x20600a83f90105 0x20e20b89210601 0x20c28085c50121))))) (q (q (q (q (w 0x1c404082f705aa 0x15341ba85390556 0x2d43c282750a3e 0x4d41c0810b016e) (w 0x11402b8093025a 0x6409f80670552 0x3c00985f701a2 0x5fc00a859f017a)) (q (w 0xb141824045802a 0x35c071824b08fa 0x44055860f0a1e 0xbfc1c980450a3e) (w 0x4c0078017005e 0x14b428f827b022e 0x71429c4011802a 0x143c2308013002e))) (q (q (w 0xa5405f80e480af 0x4fc00780d706de 0x242cf817f0032 0x4400a8003008a) (w 0x19c02b854880cf 0x10840c9803280af 0x4fc02b81f10c16 0x11400480490032)) (q (w 0x542cf817f0006 0x7ac28040338022 0x19e0d2809e80af 0x4fc09680d500b1) (w 0x11400480490032 0x542cf817f0006 0x202c2a340598022 0xfc01e8501066e)))) (q (q (q (w 0x26c0e981e300ba 0x6409f80df0146 0x4c00b85390a3e 0xc02280090092) (w 0x5fc02c80330b3e 0x48404f4033802a 0xacc15481a5035a 0x6409f803306e6)) (q (w 0x240248013001e 0x442cf8003008a 0x540bf8059017e 0xaa40d480ce8067) (w 0x64c04d809f0052 0x16405f8033003e 0x167c00480490022 0xc00a813f02fe))) (q (q (w 0x3d2008c0450032 0x4fc00f81350326 0x1daa014c59f02fe 0x1dcc079802f13b2) (w 0x4c00c80290726 0xe042a6851f06fe 0xc02280090092 0x54008859f02fe)) (q (w 0xce1c9876a8053 0x4fc01980050ce5 0x151a002c59f02fe 0xbc19b867312e2) (w 0x1ac0c98501000a 0x1741f4803f007a 0xaa428f80130032 0xe042a6837b06fe)))))))) (q (q (q (q (q (q (w 0x5fc00180450012 0x9d400a80110b3e 0x12401480670052 0x1140bf859f0012) (w 0x640018015027e 0x12a002c01511ce 0x241408119017a 0x5fc47380050006)) (q (w 0xa1c00f4011802a 0xc02383e9005e 0x124002811b000e 0x542cf817f0022) (w 0x140c780108027 0x75415782a88033 0x4ac028802f017e 0x4c01f82870262))) (q (q (w 0x4408d80490032 0x5fc4738005027e 0x2642008c0150b3e 0xaac1ca853900ba) (w 0x1f14321804d00a2 0xa541cb87f70a8e 0x20ac4b480d70212 0x63c098812b017e)) (q (w 0xa1c07380090236 0xc09f800f00aa 0x167c0bf88e7000a 0x1402001c011002a) (w 0x62428040058cb6 0x4e13d811c8023 0x56280814b0bd5 0x662a4827b0949)))) (q (q (q (w 0x13b200fc1e50161 0x1eb428040298dce 0x40f080b0805f 0x151c18c85448067) (w 0x45400f89d2807b 0xfe0438180803f 0x1404022c1870a0d 0x1260b587b2808f)) (q (w 0x122025c4590a99 0x134a026c13900ba 0x4e402e80610f6a 0x1462b985d302d6) (w 0x1442808069125d 0x1462028c0030302 0x133202ac5370362 0x3141ae40598412))) (q (q (w 0x19e0b581fe80c3 0x45c026406b8a46 0x103c20b850100d6 0x45c0d8850e80d7) (w 0x144035851f0a5a 0x1842b6406b8006 0x45c02a406184f6 0x61c030833080ab)) (q (w 0x79a038c50100c6 0x103c17c8071030e 0xc0358051082e 0x166402e89ba80a3) (w 0x1432038c56d00d7 0x14ac28e8543129e 0x184307850c8103 0x14742d6801504f6))))) (q (q (q (q (w 0x18428040838a56 0x6d4280408d836a 0x147c0c5852d00ce 0x6bc2724067801e) (w 0xadc28782ad0362 0x2460078493002e 0xa2c3af83c70385 0x15400b809106ee)) (q (w 0x20c033851f022e 0x15602882b50926 0x1474040808d0a55 0x7ec00b405180a2) (w 0x19e137826d0e76 0x2403a82570bcd 0x22040c00f0d92 0x3c19181410d76))) (q (q (w 0x204280839500b2 0x148c28d82b70112 0x16602a805100ce 0x20e00782b70461) (w 0x20c19187f111c9 0x22404085010a5a 0x1540288067056e 0x9044a4405580b2)) (q (w 0x5c041831b0aee 0x154028851f0a5a 0xadc044808080a3 0x146001805080ab) (w 0x136063804d0a01 0x147402cc1c50a49 0x6c428640678252 0x246204864a8103)))) (q (q (q (w 0x1474294845900b1 0x145202cc08d00a2 0x16403381170362 0x16409481c500a2) (w 0x16403381170102 0xc28f807100a2 0x19e0e2852a80b3 0x19c040c0710a35)) (q (w 0x16416785330006 0x1340ac405980a2 0x19e028853f130a 0x1c4c10382230379) (w 0x14040b585c50092 0x3140c380c312ce 0x24e28f8493137e 0x2a410084a90969))) (q (q (w 0x764032827f0486 0x61c29e80490a02 0x16642b6805d0016 0x85428f854d0126) (w 0x5e40c0400b8ba6 0x14402c80670016 0x12602c81868017 0x218c01c813309e9)) (q (w 0x18fc0af827504f2 0x16641a6805d051a 0x7642b288e50b0a 0x22402a80830a02) (w 0x147c0248017056e 0x2c02c80510a92 0xeac2804039801e 0x196078818080b3)))))) (q (q (q (q (w 0x19201cc0390ba5 0xe6024803900a2 0x2e01c80710015 0x102410e82dd0099) (w 0x14400585330a56 0xe400580808073 0x5ac49e400b8006 0x13a412a801a8073)) (q (w 0x252428f854d048a 0xaa200dc52d0a3e 0x12600785850bb2 0xc00d404d8342) (w 0x15cc03081948037 0x118428784d30a3e 0x23c0bd40518302 0x3141a9853b12f6))) (q (q (w 0xde41b1836f0d5e 0x1bb418183250156 0x62c028800f0036 0x2cc1e84051801e) (w 0x6a030c26f04da 0x18404e80658dda 0xde4172406180a2 0x1440308065064a)) (q (w 0x118404840518036 0x18629c85490a1e 0x18400cc0190a3d 0x14400c406180a2) (w 0x151c10888968033 0x1524287856d030e 0x14403080190a3e 0x15cc009851e8033)))) (w 0x4c35481808027 0xdc41b740138032 0x3c0b882970e7e 0x33)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581239),(1,33),(2,137451907014702),(5,136354945564858),(6,4058576456583313883150),(7,223),(8,12550758446),(9,7600923351758754291744),(10,7600923351763049635872),(11,15503917263),(12,9187564043222958391411),(13,16644571322),(14,15705055407),(15,8486340043504387743802),(16,11141234734),(17,105557076140057),(18,16107036751),(19,1062952328141971601),(20,819740901269692470),(21,15435939895),(23,132502560817198),(24,292766413519798289),(25,129208052883631),(27,14094483606),(28,8523233532751855870067),(30,15705358451),(31,1080990367291981888),(32,1121522765348094066),(33,106113409409163),(34,113257348980783),(35,113261375537263),(36,954876934147416206),(37,16643973235),(38,62569438125772349379821682),(41,1121499123834839191),(42,8634116671821728571506),(43,132503030603822),(44,11677909099),(48,571990564913943297470352597024),(49,127005874454574),(53,1040445317335744535),(55,8855473085557179367471),(59,9150517408498885935224),(62,1058472918306521134),(63,136903090839667),(64,8523328112742277578784),(66,83566574960666),(67,1080990367291924544),(70,1040432123599085600),(74,8855491099955487432747),(75,132505983983792),(83,7919722575),(85,9187564043225978699891),(93,132505111470273),(96,136903090692231),(99,43433863675930),(100,132498533605431),(102,72846304027456941967409305),(105,136904701501644),(108,545000433883349080),(109,136905372786895),(112,9187564045425672986799),(116,131957100494966),(118,584378731421040985658298343599),(119,1053956124540297330),(138,1080990366889271354),(145,16846184635),(147,113259563843727),(148,136351656632435),(161,105563586428961),(162,105563586494497),(164,1121528812863561843),(166,105563317993505),(169,1085497266461483153),(170,1058448728984363123),(171,35738087669786),(173,1532018),(177,1581110),(178,1126036810335993970),(179,8855477611153214087283),(183,8486326530504804843567),(189,1121528814138876080),(191,12886179873),(192,966766),(194,1117021364273741935),(195,1925234),(197,128657760141427),(200,1499200),(218,35738087710752),(219,453119302236781511120410304526),(221,8892371099300633428145),(223,15435980910),(224,9187564043226314039467),(238,1040445323443585139),(239,1080969473349263407),(252,250),(255,132506923163814),(257,7718420535),(258,1121528813869990002),(262,100067571810419),(267,7919493167),(269,1040455772629549230),(274,97311141593120),(275,8523395677733214814350),(278,15705358447),(279,1121499123901980838),(281,1085496716705767538),(282,15436013623),(286,531460493849018393),(288,1116998272919207993),(291,15772401778),(300,8523238035801190350995),(303,94012204007450),(304,596754201993319784273983955086),(307,12886179901),(310,16846250098),(311,129208120270962),(313,16443408499),(322,128656685842479),(325,15705333875),(329,35737886392352),(332,14295916658),(338,16174686254),(342,4464643553819619680281),(344,8892371093803075444872),(346,16643940462),(349,138004414283891),(357,16645005427),(358,136905641074802),(360,1121523865061326963),(365,1044962120432017454),(385,136903225057395),(389,8892330559207405863110),(395,102816686727315),(407,117112015798416),(414,9150666051479267827827),(420,1117005965272440910),(424,113809520910451),(449,136904768422003),(452,75564763627946491797192819),(460,1810588),(465,96768432914478),(475,116010692010099),(477,7718420583),(481,128658296455215),(482,113811266068619),(489,1080966172600033338),(497,932325396946477190),(503,58829375660091),(534,950324400279535666),(541,1035930730914758803),(543,8117414155484147122321),(579,126456051982451),(593,544971292731113504),(598,136904768495769),(599,1085495067505336465),(611,1058449279075868826),(612,131956832059503),(624,25840670949393),(641,131956831797359),(643,128656685785135),(683,131957100494959),(689,136354341593207),(694,3959685142),(695,8670969627573977489550),(696,8670969627573977735313),(697,1523739),(699,14564294809),(700,126456320278555),(710,58829173923866),(711,869298093987930257),(712,508942495779250208),(714,7600707137191037755430),(715,131957100691567),(716,3959685134),(717,136354878374007),(719,12886081569),(729,1044962122311065775),(746,1085473625686343855),(753,11879456814),(756,1053928081825734717),(760,842269899086766219),(762,999917878827737235),(764,1117025214578606256),(765,7600923351755667136544),(767,132505715417264),(768,15704899695),(786,69823804902845401987997718),(788,132505379938511),(795,517946396499173414),(803,138003206168711),(824,544971293066715168),(838,127007687565462),(847,4362559538),(852,15436529783),(883,7181295645),(886,136905372786896),(891,792729753094414482),(895,132504104689824),(899,9596829722),(909,127008761045127),(911,15772401851),(913,132502896591014),(920,137454725906634),(924,127007485771918),(927,16711885004),(937,927843780974084118),(943,127558852821199),(951,106115221397649),(958,1121528812595175628),(962,127007485812883),(971,136355549880537),(974,131955220668463),(997,8892267471974620553352),(1000,752161614132011022),(1006,98416425255046),(1011,752166012648308758),(1017,127008761307302),(1018,8523413689381267292294),(1021,508942495980576800),(1023,127558852665510),(1026,127008760782983),(1031,126456051392551),(1032,1121528813870399654),(1037,43433863675926),(1044,106114617417881),(1045,6936818044912077586578),(1055,9187519004479986278547),(1056,6936818044912077586583),(1072,131957033476281),(1093,927841582420713487),(1095,35738087718944),(1096,132506923163790),(1098,7084252352374509142076),(1099,7919771755),(1114,1121530463808970936),(1130,9150666051479267631279),(1131,106115422945455),(1139,12886147105),(1146,105565331324988),(1152,128658296397871),(1167,10268893322),(1174,102266795638811),(1181,9597050912),(1211,927827290380312637),(1213,136905372786877),(1218,131953878499355),(1227,1085481873164558512),(1228,8892384612848361922736),(1235,105557076082720),(1243,15705161839),(1244,35737282199569),(1247,12482510870),(1248,66528171483165),(1253,842273747645841542),(1256,15436726383),(1268,475425800392079190192571941004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521792 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xfba028c37d0291 0x3c062836f0666 0x19e1c084e880cb 0x151c03380650a71) (w 0x147c2b681870196 0x1960c0800f0ac6 0x143a033c01d0a01 0x58c101800100ca)) (q (w 0x1742cc84e280cb 0x32c00b87390702 0xde41134071818a 0x26fa041c00f002e) (w 0x19628f806500d6 0x1802035c0710275 0x1f9c0e74071803a 0x9429c408980ba))) (q (q (w 0x23e1e9851c804b 0x246249842d0d19 0x3143cb87e70ffd 0x143c1cf81fd0122) (w 0x124c0008017067a 0xf9c0a9409180ca 0x1c3fa80790616 0x1a340ee83510682)) (q (w 0xadc00b80010e72 0x3341c34079801e 0x17fc34683410c52 0x1522049c00f002e) (w 0x19428080998816 0x13d4021891e8137 0x153415689c109d2 0x58c300849300f2)))) (q (q (q (w 0x10e28f80650136 0x10c0c3860100c9 0x1e6048851e8087 0x45c09b80c50125) (w 0x147c021807903d2 0x1e4123801c80f3 0x13d2021c00f0086 0x140427488291382)) (q (w 0x143c2a68417055a 0x19424980010a72 0x3c0c540438086 0x10e021851e80f3) (w 0x10c007824700e1 0x24ec041404380ca 0x1c628f804300fe 0x139a048c065004a))) (q (q (w 0x14343a980cb095a 0xaea04dc001082e 0x26c280849901c2 0x19404883cb00e2) (w 0x1522038c00f0086 0x1941238547080a 0x36c048c00f00e2 0x7a4102409b8086)) (q (w 0x1c4048809b008e 0x10e00180650086 0x58a023c4870301 0x19602185970056) (w 0xaa019c0430066 0x1c602180330a06 0x11a024c56f0091 0x11e00080430a06))))) (q (q (q (q (w 0x122048c88b0b31 0x138409c84cb00ba 0x6042cd81650122 0x11c280892d04da) (w 0x19401980430a06 0xc007800100e2 0x191c23985f88067 0x107c13a81770baa)) (q (w 0x12640be81a304ba 0x4e402e81cd039e 0x3c02181e90002 0x982023c033022e) (w 0x126007832300e6 0x732032c0890275 0x1c609c805d04be 0x1ce28084150af1))) (q (q (w 0x20a427480cb00c9 0x428786a903d2 0x194039818080cb 0x10c354810d09ea) (w 0xcc000850f03fa 0x7f40f4807080cb 0x19401980010a1e 0x134c11c876e80e3)) (q (w 0x9f4270863709ea 0x1c4280880f04b6 0x428781fd00ca 0x7402c40658086) (w 0x10c00086a90a8e 0x134c02e804c803b 0x31411984e10272 0x31c04281370a72)))) (q (q (q (w 0x15cc00e80470a02 0xcc000850f00ca 0x20a00ec51f0006 0x3c187403380fe) (w 0x11e007836e8087 0x1c7a026c00f0ae1 0x3c2fa4059801e 0x1960c68500801f)) (q (w 0x1402038c1690a01 0x72c280407382da 0x2260f48500810b 0x1402048c1d10a01) (w 0x1d4280409b82d6 0x2760d9817480eb 0x1402026c04d0a01 0x235c280409f8dee))) (q (q (w 0x28e2d985008143 0x1402052c8d50a01 0x6cc21d40a981da 0x2ce38d85008163) (w 0x140205ac8910a01 0x1c8c28040bd898e 0x30e2f88500817f 0x1402063c1b30435)) (q (w 0x1dc28040cb84b2 0x3360ff850080ef 0x1402067c8290a01 0x70428040d1878a) (w 0x9e013850081ab 0x140200ac1b30029 0x124280401f803e 0xe601c85008093)))))) (q (q (q (q (q (w 0x6a02ac0550a01 0x7401f401b803a 0xb640548420807f 0x7a054c3fd0636) (w 0xac2908415042a 0x35e00e852c803f 0x7e00f81fd0d3e 0x37e20a81b50a5d)) (q (w 0x12200fc01f030d 0x2c00f404980ae 0x174019400b803a 0x7c00e806100d6) (w 0x5c01240578016 0x2c00f80570702 0x74296823d09d2 0x186230851f03fa))) (q (q (w 0x1ae00f80d30015 0x1ac012c0250405 0x1342cf806080d7 0x96012806b003a) (w 0x146c292840b00ad 0x6d4299404d803a 0x7402682030816 0x36c012c0250006)) (q (w 0x182026c01f0016 0x15e00f800b01b6 0x9cc45a8381049d 0x5ec0f8832f05a2) (w 0x15c03083cb0dda 0x7c0058215003a 0xb4407b88b480af 0x50c197813504e6)))) (q (q (q (w 0x7c40d380ab029a 0x1bb40bd897b0606 0x4fc02680250796 0x7c005801d00ae) (w 0xe0400b400b830e 0x7c01184e8803f 0x8e00d851f003a 0x225c20282350026)) (q (w 0x2c00e85490a8e 0x17ea012c00301ae 0x8b4015404d803a 0x32428d402b8016) (w 0x4a02bc025003a 0x9402b801d01b6 0x96001801b0056 0x2c4db80230055))) (q (q (w 0x8e287800b804a 0x223c03281d30745 0x14bc012c59900ba 0xae00e845f0a42) (w 0x60408a8025010d 0x602012c01d0056 0x1512012c0250b2e 0x61c012c02508be)) (q (w 0x74c4d3851e8057 0x74077800901a2 0x6c012802b0182 0x89404240258046) (w 0x8e4031809b00ca 0x1e401280230072 0x34c15180828057 0x8c0c380548073))))) (q (q (q (q (w 0x96001802b004a 0x124265892d0061 0x142400e850b004a 0x2d4012402b8016) (w 0x1cfc00782a88063 0xc403a800900a2 0x9400d80a90182 0x342007c0790056)) (q (w 0x22018c025054a 0x3040c3803101de 0x3e015800f0036 0xb6c01083070dd9) (w 0x3c04d801b0796 0x3e00180250056 0x117c01f402580de 0x3a015c01d0a5e))) (q (q (w 0x940158031836a 0x76402e800c804b 0x3c00e851b0a4a 0x960128186801b) (w 0xfe012801d0101 0x1494205800d0065 0x36012801b001e 0x360068031007d)) (q (w 0x9bc39882d901a5 0x6c012800d04da 0x1fec007400d8006 0x55a012c0d70a3e) (w 0x147c0128095130a 0x36006800f01ae 0x32012c05d0071 0xeec297400d8006)))) (q (q (q (w 0x147c06f8031003a 0x3406d800f003a 0x8a4023400f8036 0xb3423c80410532) (w 0x10a018c77d0e7e 0x223c02e81d3132e 0x35c08b831b0272 0x6c011851f0062)) (q (w 0x3406d800f001a 0xaa006c0030036 0x4a007c02300fa 0x3c015c00d003a) (w 0x23c04684c88063 0x34011800f0062 0x4c06b400f830e 0x3c3ce8013803a))) (q (q (w 0x155c009400f801a 0x132007c00d001e 0xc0074013801a 0x35c4e8802a801f) (w 0xac0094023801a 0x26c066828a8027 0xf2c005850f0146 0x8c026800b801e)) (q (w 0xaa018c00d0036 0x740058031002a 0x2e011801b001a 0x3c10282a5001d) (w 0x3c0228012801f 0x8c00d800d0016 0x36241800b8006 0x2a007c11b0015))))))) (q (q (q (q (q (q (w 0x464005401384d2 0x6e135800a802b 0x2a008c0110015 0x994005401d8506) (w 0xae143800a8047 0x2a018c15b0015 0x2104005403380b2 0x106415800a807f)) (q (w 0x2a021c0a10015 0xc5c00540458162 0x13605e800a8093 0x2a002c0050015) (w 0x14c0054051845e 0x1561c4800a80a7 0x2a02bc0c30015 0x1dc00540598196))) (q (q (w 0x19637f800a80c3 0x2a013c0270015 0x48c005406b9396 0x2e0aa800a80df) (w 0xf601880330079 0x13c2009c01303f1 0x1d6298852b0b1a 0x15c042807100d5)) (q (w 0x17404840578bc6 0x4a40c0406b8272 0xa2c19e803c80e3 0x1c62ab807080ef) (w 0xcc038803300ed 0x225203bc03100e3 0x6140c040798ce2 0x143c338852c80fb)))) (q (q (q (w 0x13c408780748103 0x144c014850c8107 0x150c37384fc8053 0x29c4bb40878ab6) (w 0x1e4287408d8bd2 0x1413a800b02fe 0x16006854d009a 0x15dc06282410c49)) (q (w 0x143c00e831b0126 0xadc00b81bb1332 0x3601e828b00c2 0x3403e82750101) (w 0x1dc00d801d0252 0xaa2006c0050022 0xd5415886290176 0x163c07d8399024e))) (q (q (w 0xb2c12980f9019e 0xe8c14d80b9015a 0x194044820d003a 0x76008803d00ee) (w 0x6ec06887dd0125 0x10fa026c03d0166 0xbc023807b012e 0xa9401f8007015a)) (q (w 0x2cc011820d076e 0xf400881f9009a 0x1dc002828b001a 0x87c0b08084800f) (w 0x21c11f84a303a6 0x13400380830052 0x740fa828b0252 0x1dc0088005001a))))) (q (q (q (q (w 0x4c002c0310006 0x2bc05b8036800f 0x42c38383a2801b 0x1c40dd8005000e) (w 0x4e019828b007a 0x76032808b095d 0x7403a808d00f1 0x214085800d0772)) (q (w 0xf404f80150746 0x153400a81270052 0x1c00283a3013e 0x4c01980710252) (w 0x150c2c684fc801b 0xa403a84a30ab6 0x24039806a803b 0x22400e8015001e))) (q (q (w 0xcc009800d03a6 0x14085803d00e2 0x160188003000e 0x294003c06f03f1) (w 0x2fa006c03d000a 0x14006809b0022 0x11840144005807a 0x59c06e400d81d2)) (q (w 0x154037801383ba 0x1a3200ec011007a 0xac00d803f076e 0x23d2014c011007a) (w 0x7c41f804304ce 0xcc145803d000a 0x10200ec01d0052 0x19c0ae401f8056)))) (q (q (q (w 0x4ac09982f3004e 0x11c1c0873f00b6 0xedc056802b000a 0x7c015801b007e) (w 0x7400680110016 0x1e14009400b8066 0x2c01e80330516 0x5400780088027)) (q (w 0x2c0098033001a 0x24400388048017 0xf4008800b00e6 0x2bc04f40078062) (w 0x25ec1528019007e 0xcc018828b01aa 0x1e0028007007a 0x15c01181a713d1))) (q (q (w 0x92c0008059046e 0x144008808503f2 0x1c01e80050136 0x14c015801a8017) (w 0x1c00280110016 0x2c0a282928017 0x92c11c80630002 0x144008808503a6)) (q (w 0x1c01e809b000a 0x447387068017 0x84005810b0496 0x1c04d800500a2) (w 0xcc1e14005807a 0x12003c487000a 0x2e0198461050a 0x14019828b018d)))))) (q (q (q (q (w 0x1e28780070016 0x76403481b71035 0x1c29c879d0322 0x1652005c549000a) (w 0x8ac00c81d303e2 0xf2c40881610706 0x1c01985070516 0x6fa005c0050016)) (q (w 0x1400580330a0e 0x12c10b80048017 0xcc142400d8016 0x340058349000a) (w 0x143e887f28017 0x77c02483e2801b 0xe43af800d10c2 0x3040008005002e))) (q (q (w 0x2c01980250516 0x3600580db000e 0x8e4007c09d00a1 0x140c885510b22) (w 0x2c00380c108be 0x1f2a008c181001a 0x13c4f440138646 0x43c0b784f70046)) (q (w 0x26e409c80c50216 0x7e4000801309aa 0x5606080450012 0x5bc27b802313d1) (w 0x26e409c80c5021e 0xec01a806d09aa 0x4125802d002a 0x30400280450012)))) (q (q (q (w 0x4c26a400183f2 0x4016805d00be 0x1fc008800f0496 0x64400680450012) (w 0x304002818108be 0x12000c0070016 0x2c06d80010132 0x1c0198900800f)) (q (w 0xad4000c0050002 0xf1c1bb80d8800f 0x156c3af8017089e 0x2c019828b1202) (w 0x1c20884930002 0x188003000a 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h31 h48 h79 h84 h86 h95 h107 h109 h112 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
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
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u61 := (R u63 (R u62 (R u45 Z3127 45) 62) 63)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2521792 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1259 u17 17),(R u86 Z2789 86),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z352 u79 79),(R u62 Z1516 62),(R u127 Z3163 127),(R Z352 u79 79)⟩,⟨Z613,(R (R Z1984 u47 47) u167 167),(R (R Z4025 u48 48) u112 112),Z613⟩,⟨Z1038,(R u107 Z2259 107),Z1038,Z1038⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1364 u31 31) u155 155),(R (R Z2909 u119 119) u128 128),(R u65 Z130 65)⟩,⟨Z404,(R (R Z1657 u95 95) u128 128),(R u63 Z3269 63),Z404⟩,⟨(R (R Z668 u79 79) u109 109),Z2044,Z4059,(R (R Z668 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2499,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨(R u65 Z237 65),Z1404,Z2958,(R u65 Z237 65)⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z1826 98),Z3774,(R (R Z509 u66 66) u90 90)⟩,⟨(R u15 Z778 15),(R u98 Z2145 98),Z4111,(R u15 Z778 15)⟩,⟨Z1156,(R Z2644 u123 123),Z1156,Z1156⟩⟩,⟨⟨(R u15 Z309 15),Z1478,(R u63 Z3031 63),(R u15 Z309 15)⟩,⟨Z594,(R (R Z1903 u97 97) u109 109),Z3923,Z594⟩,⟨Z917,(R u107 Z2205 107),Z4165,Z917⟩,⟨(R u86 Z1210 86),(R (R Z2722 u61 61) u181 181),(R u86 Z1210 86),(R u86 Z1210 86)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1280,(R u63 Z2814 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z387,(R u86 Z1540 86),(R (R u62 (R Z3199 u61 61) 62) u190 190),Z387⟩,⟨Z617,Z1993,Z4034,Z617⟩,⟨(R u86 Z1051 86),(R u45 Z2283 45),(R u86 Z1051 86),(R u86 Z1051 86)⟩⟩,⟨⟨Z185,Z1370,(R (R Z2934 u61 61) u185 185),Z185⟩,⟨(R u1 Z420 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3325,(R u1 Z420 1)⟩,⟨Z713,(R Z2058 u112 112),Z4063,Z713⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨Z275,Z1427,(R Z2962 u123 123),Z275⟩,⟨(R u15 Z517 15),(R u98 Z1836 98),Z3900,(R u15 Z517 15)⟩,⟨(R u15 Z783 15),(R u98 Z2154 98),(R (R Z4137 u48 48) u112 112),(R u15 Z783 15)⟩,⟨(R Z1176 u95 95),Z2652,(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨(R u15 Z320 15),Z1493,(R Z3092 u188 188),(R u15 Z320 15)⟩,⟨Z599,(R u98 Z1937 98),(R (R Z3931 u48 48) u112 112),Z599⟩,⟨Z960,(R u107 Z2214 107),Z960,Z960⟩,⟨Z1217,Z2743,Z1217,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1290 18),(R u63 Z2821 63),(R u65 Z115 65)⟩,⟨Z396,(R (R Z1629 u31 31) u160 160),(R u63 Z3234 63),Z396⟩,⟨(R u45 Z628 45),(R Z2009 u119 119),Z4044,(R u45 Z628 45)⟩,⟨(R u86 Z1058 86),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),(R u86 Z1058 86),(R u86 Z1058 86)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1390 u95 95) u123 123),Z2944,(R u1 Z206 1)⟩,⟨(R u65 Z446 65),Z1778,Z3517,(R u65 Z446 65)⟩,⟨Z721,(R Z2063 u112 112),Z4074,Z721⟩,⟨(R u86 Z1126 86),(R Z2616 u179 179),(R u86 Z1126 86),(R u86 Z1126 86)⟩⟩,⟨⟨Z282,(R (R Z1442 u84 84) u90 90),Z2994,Z282⟩,⟨(R u107 Z542 107),(R u98 Z1841 98),Z3906,(R u107 Z542 107)⟩,⟨Z815,(R u98 Z2161 98),Z4154,Z815⟩,⟨(R (R Z1181 u95 95) u119 119),Z2690,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z333,(R Z1497 u95 95),Z3113,Z333⟩,⟨Z604,(R u98 Z1944 98),Z3946,Z604⟩,⟨(R (R Z964 u81 81) u84 84),(R (R u107 Z2220 107) u123 123),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u86 Z1224 86),(R Z2748 u119 119),(R u86 Z1224 86),(R u86 Z1224 86)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1350,Z2897,(R u65 Z126 65)⟩,⟨Z400,Z1649,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z400⟩,⟨Z650,Z2021,Z4048,Z650⟩,⟨Z1065,(R (R (R Z2378 u109 109) u112 112) u126 126),Z1065,Z1065⟩⟩,⟨⟨(R u65 Z227 65),Z1394,Z2948,(R u65 Z227 65)⟩,⟨(R u65 Z452 65),(R u107 Z1790 107),Z3651,(R u65 Z452 65)⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u107 Z2094 107),(R (R Z4105 u48 48) u112 112),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1151 u31 31) u151 151),Z2630,(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨(R u86 Z289 86),(R (R (R Z1469 u31 31) u61 61) u157 157),(R u63 Z3019 63),(R u86 Z289 86)⟩,⟨(R u107 Z554 107),Z1881,Z3914,(R u107 Z554 107)⟩,⟨(R (R Z826 u79 79) u112 112),(R u107 Z2198 107),Z4159,(R (R Z826 u79 79) u112 112)⟩,⟨Z1191,(R (R Z2699 u84 84) u114 114),Z1191,Z1191⟩⟩,⟨⟨(R Z347 u79 79),Z1503,(R (R Z3120 u123 123) u128 128),(R Z347 u79 79)⟩,⟨Z608,Z1958,Z3956,Z608⟩,⟨(R Z969 u81 81),(R u107 Z2252 107),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1239,Z2753,Z1239,Z1239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1273,(R u86 Z2795 86),(R u65 Z24 65)⟩,⟨Z381,(R u86 Z1528 86),(R u127 Z3165 127),Z381⟩,⟨Z614,Z1985,Z4028,Z614⟩,⟨Z1039,Z2265,Z1039,Z1039⟩⟩,⟨⟨Z139,(R (R Z1366 u31 31) u155 155),(R (R Z2910 u119 119) u128 128),Z139⟩,⟨Z405,(R u98 Z1735 98),(R u63 Z3271 63),Z405⟩,⟨(R (R Z670 u79 79) u109 109),Z2047,Z4060,(R (R Z670 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R (R Z2512 u17 17) u33 33) u50 50),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨(R u65 Z238 65),Z1407,(R Z2959 u123 123),(R u65 Z238 65)⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1827 98),Z3866,(R (R Z510 u66 66) u90 90)⟩,⟨(R u15 Z779 15),(R u98 Z2148 98),Z4112,(R u15 Z779 15)⟩,⟨Z1158,(R (R Z2645 u119 119) u123 123),Z1158,Z1158⟩⟩,⟨⟨Z310,Z1479,(R u63 Z3036 63),Z310⟩,⟨Z595,(R (R Z1904 u97 97) u109 109),Z3924,Z595⟩,⟨Z922,(R u107 Z2207 107),Z922,Z922⟩,⟨(R u86 Z1211 86),(R (R Z2724 u61 61) u181 181),(R u86 Z1211 86),(R u86 Z1211 86)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1282 u81 81) u90 90),(R u63 Z2815 63),(R u1 Z99 1)⟩,⟨Z388,(R (R Z1549 u90 90) u126 126),(R (R u62 (R Z3200 u61 61) 62) u190 190),Z388⟩,⟨Z618,(R Z2005 u119 119),Z4035,Z618⟩,⟨(R u86 Z1052 86),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),(R u86 Z1052 86),(R u86 Z1052 86)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1375,(R (R Z2935 u61 61) u185 185),(R (R Z190 u66 66) u84 84)⟩,⟨(R u65 Z437 65),Z1746,Z3327,(R u65 Z437 65)⟩,⟨Z718,(R Z2059 u112 112),Z4067,Z718⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨(R u86 Z276 86),Z1430,(R Z2964 u123 123),(R u86 Z276 86)⟩,⟨(R u15 Z518 15),(R u98 Z1837 98),Z3901,(R u15 Z518 15)⟩,⟨(R u15 Z785 15),(R u98 Z2157 98),(R (R Z4138 u48 48) u112 112),(R u15 Z785 15)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2678,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z329,(R Z1494 u95 95),(R Z3093 u188 188),Z329⟩,⟨Z600,(R u98 Z1938 98),Z3938,Z600⟩,⟨Z961,(R (R u107 Z2217 107) u123 123),Z961,Z961⟩,⟨Z1218,Z2744,Z1218,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1299 18),(R u63 Z2823 63),(R u65 Z117 65)⟩,⟨Z397,(R (R Z1630 u31 31) u160 160),(R u63 Z3241 63),Z397⟩,⟨(R u45 (R u15 Z631 15) 45),(R Z2010 u119 119),Z4045,(R u45 (R u15 Z631 15) 45)⟩,⟨(R u86 Z1059 86),Z2329,(R u86 Z1059 86),(R u86 Z1059 86)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1391 u123 123),Z2945,(R u1 Z211 1)⟩,⟨(R u65 Z447 65),(R u107 Z1780 107),Z3525,(R u65 Z447 65)⟩,⟨Z722,Z2064,Z4075,Z722⟩,⟨Z1129,(R Z2619 u179 179),Z1129,Z1129⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z1444 u84 84) u90 90),(R (R (R Z3013 u90 90) u114 114) u126 126),(R u86 Z283 86)⟩,⟨Z546,Z1850,(R (R Z3909 u48 48) u112 112),Z546⟩,⟨Z817,(R u98 Z2163 98),Z4155,Z817⟩,⟨Z1182,(R (R Z2695 u84 84) u114 114),Z1182,Z1182⟩⟩,⟨⟨Z336,(R Z1499 u95 95),Z3117,Z336⟩,⟨Z605,(R u98 Z1948 98),Z3949,Z605⟩,⟨(R (R Z965 u81 81) u84 84),(R (R u107 Z2221 107) u123 123),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1228,(R Z2749 u119 119),Z1228,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1351,Z2904,(R u65 Z127 65)⟩,⟨Z401,(R (R Z1654 u95 95) u128 128),(R u63 (R u62 Z3265 62) 63),Z401⟩,⟨Z652,Z2040,Z4050,Z652⟩,⟨Z1069,(R (R (R Z2379 u109 109) u112 112) u126 126),Z1069,Z1069⟩⟩,⟨⟨(R u65 Z231 65),Z1399,Z2955,(R u65 Z231 65)⟩,⟨Z455,Z1791,Z3704,Z455⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R u107 Z2106 107),Z4108,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1153 u31 31) u151 151),Z2636,(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨(R u86 Z293 86),(R (R (R Z1470 u31 31) u61 61) u157 157),(R u63 Z3023 63),(R u86 Z293 86)⟩,⟨(R u107 Z558 107),Z1882,Z3915,(R u107 Z558 107)⟩,⟨(R (R Z827 u79 79) u112 112),(R u107 Z2200 107),Z4160,(R (R Z827 u79 79) u112 112)⟩,⟨Z1192,Z2703,Z1192,Z1192⟩⟩,⟨⟨(R Z348 u79 79),(R u62 Z1504 62),(R Z3121 u123 123),(R Z348 u79 79)⟩,⟨Z610,(R (R Z1979 u47 47) u167 167),Z3958,Z610⟩,⟨(R u18 Z972 18),(R u107 Z2253 107),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1247,(R u62 Z2755 62),Z1247,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1274,(R u63 Z2808 63),(R u65 Z25 65)⟩,⟨Z384,Z1529,(R (R Z3175 u109 109) u126 126),Z384⟩,⟨Z615,Z1988,Z4029,Z615⟩,⟨(R (R Z1044 u17 17) u22 22),Z2269,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩⟩,⟨⟨Z172,(R (R Z1367 u31 31) u155 155),(R Z2911 u128 128),Z172⟩,⟨Z406,(R u98 Z1736 98),(R u63 Z3273 63),Z406⟩,⟨Z701,Z2053,Z4061,Z701⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2525,(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R u65 Z239 65),Z1413,(R Z2960 u123 123),(R u65 Z239 65)⟩,⟨Z512,(R u98 Z1828 98),Z3895,Z512⟩,⟨(R u15 Z780 15),(R u98 Z2151 98),(R (R Z4135 u48 48) u112 112),(R u15 Z780 15)⟩,⟨Z1161,(R (R Z2646 u119 119) u123 123),Z1161,Z1161⟩⟩,⟨⟨(R u15 Z314 15),Z1480,Z3071,(R u15 Z314 15)⟩,⟨Z597,(R u98 Z1932 98),Z3925,Z597⟩,⟨Z934,(R u107 Z2209 107),Z934,Z934⟩,⟨(R u86 Z1212 86),(R (R Z2726 u61 61) u181 181),(R u86 Z1212 86),(R u86 Z1212 86)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1285 u81 81) u90 90),(R u63 Z2817 63),(R u1 Z102 1)⟩,⟨Z391,Z1606,(R (R u62 (R Z3201 u61 61) 62) u190 190),Z391⟩,⟨(R u15 Z621 15),(R Z2007 u119 119),Z4038,(R u15 Z621 15)⟩,⟨(R u86 Z1053 86),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),(R u86 Z1053 86),(R u86 Z1053 86)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1381,(R (R Z2938 u61 61) u185 185),(R (R Z191 u66 66) u84 84)⟩,⟨(R u65 Z440 65),(R (R Z1770 u33 33) u43 43),Z3488,(R u65 Z440 65)⟩,⟨Z719,(R Z2061 u112 112),(R (R Z4070 u48 48) u112 112),Z719⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2594,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨Z277,Z1439,Z2965,Z277⟩,⟨(R u15 Z529 15),(R u98 Z1838 98),Z3902,(R u15 Z529 15)⟩,⟨Z794,(R u98 Z2158 98),(R (R Z4139 u48 48) u112 112),Z794⟩,⟨(R (R Z1179 u95 95) u119 119),Z2679,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z330,(R Z1495 u95 95),Z3111,Z330⟩,⟨Z601,(R u98 Z1942 98),Z3944,Z601⟩,⟨Z962,(R u107 Z2218 107),Z962,Z962⟩,⟨(R u86 Z1222 86),Z2746,(R u86 Z1222 86),(R u86 Z1222 86)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1341,(R u63 Z2824 63),(R u65 Z118 65)⟩,⟨Z398,(R (R Z1631 u31 31) u160 160),(R (R u63 (R (R (R Z3247 u31 31) u47 47) u61 61) 63) u191 191),Z398⟩,⟨(R u45 (R u15 Z633 15) 45),Z2011,Z4046,(R u45 (R u15 Z633 15) 45)⟩,⟨Z1063,(R u62 (R u45 Z2339 45) 62),Z1063,Z1063⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1392 u95 95) u123 123),Z2946,(R u65 Z221 65)⟩,⟨(R u65 Z449 65),(R u107 Z1781 107),Z3560,(R u65 Z449 65)⟩,⟨Z723,(R (R Z2088 u33 33) u43 43),Z4076,Z723⟩,⟨Z1132,Z2623,Z1132,Z1132⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1446 u84 84) u90 90),(R (R (R Z3016 u90 90) u114 114) u126 126),(R u86 Z287 86)⟩,⟨(R u107 Z547 107),Z1852,Z3912,(R u107 Z547 107)⟩,⟨Z820,Z2166,Z4156,Z820⟩,⟨Z1187,(R (R Z2696 u84 84) u114 114),Z1187,Z1187⟩⟩,⟨⟨Z342,Z1500,(R (R Z3118 u123 123) u128 128),Z342⟩,⟨Z606,(R u98 Z1949 98),(R (R Z3952 u48 48) u112 112),Z606⟩,⟨(R (R Z966 u81 81) u84 84),(R (R u107 Z2222 107) u123 123),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1235,(R Z2750 u119 119),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1361,(R (R Z2906 u119 119) u128 128),(R u65 Z128 65)⟩,⟨Z402,(R (R Z1655 u95 95) u128 128),(R u63 (R u62 Z3266 62) 63),Z402⟩,⟨(R (R Z666 u79 79) u109 109),Z2041,Z4053,(R (R Z666 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u127 (R u107 Z2425 107) 127),(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨(R u65 Z232 65),Z1400,Z2956,(R u65 Z232 65)⟩,⟨Z486,(R u107 Z1792 107),Z3756,Z486⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R Z2115 u97 97) u109 109),Z4109,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1154 u31 31) u151 151),(R (R Z2641 u119 119) u123 123),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z300,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u63 Z3025 63),Z300⟩,⟨(R Z559 u79 79),Z1894,Z3916,(R Z559 u79 79)⟩,⟨(R (R Z828 u79 79) u112 112),(R u107 Z2201 107),Z4162,(R (R Z828 u79 79) u112 112)⟩,⟨Z1199,Z2710,Z1199,Z1199⟩⟩,⟨⟨(R Z350 u79 79),(R u62 Z1510 62),(R (R Z3122 u123 123) u128 128),(R Z350 u79 79)⟩,⟨Z611,(R (R Z1982 u47 47) u167 167),Z3959,Z611⟩,⟨Z1023,(R u107 Z2257 107),Z1023,Z1023⟩,⟨Z1248,Z2782,Z1248,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1277,(R u63 Z2811 63),(R u65 Z28 65)⟩,⟨Z386,(R u86 Z1534 86),(R (R u62 (R Z3198 u61 61) 62) u190 190),Z386⟩,⟨Z616,Z1991,Z4030,Z616⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z2275 u112 112),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩⟩,⟨⟨Z176,Z1369,Z2912,Z176⟩,⟨(R u1 Z417 1),(R u98 Z1739 98),Z3317,(R u1 Z417 1)⟩,⟨Z711,Z2056,Z4062,Z711⟩,⟨(R u86 (R u82 Z1114 82) 86),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨Z244,Z1426,(R Z2961 u123 123),Z244⟩,⟨(R u15 Z513 15),(R u98 Z1829 98),Z3896,(R u15 Z513 15)⟩,⟨(R u15 Z782 15),(R u98 Z2152 98),(R (R Z4136 u48 48) u112 112),(R u15 Z782 15)⟩,⟨Z1167,Z2647,Z1167,Z1167⟩⟩,⟨⟨(R u15 Z317 15),Z1492,Z3075,(R u15 Z317 15)⟩,⟨Z598,(R u98 Z1936 98),Z3928,Z598⟩,⟨Z935,(R u107 Z2211 107),Z935,Z935⟩,⟨Z1216,Z2732,Z1216,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1286 u81 81) u90 90),(R u63 Z2820 63),(R u1 Z103 1)⟩,⟨Z395,(R (R Z1628 u31 31) u160 160),(R u63 Z3233 63),Z395⟩,⟨(R u45 (R u15 Z622 15) 45),(R Z2008 u119 119),(R (R Z4041 u48 48) u112 112),(R u45 (R u15 Z622 15) 45)⟩,⟨(R u86 Z1057 86),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),(R u86 Z1057 86),(R u86 Z1057 86)⟩⟩,⟨⟨Z194,(R (R Z1389 u95 95) u123 123),Z2943,Z194⟩,⟨(R u65 Z443 65),(R u107 Z1777 107),Z3495,(R u65 Z443 65)⟩,⟨Z720,(R Z2062 u112 112),Z4073,Z720⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z2615 u179 179),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z1441 u84 84) u90 90),(R u62 Z2966 62),(R u86 Z281 86)⟩,⟨Z541,(R u98 Z1839 98),Z3903,Z541⟩,⟨Z814,(R u98 Z2160 98),Z4153,Z814⟩,⟨(R (R Z1180 u95 95) u119 119),Z2681,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z332,(R Z1496 u95 95),Z3112,Z332⟩,⟨Z603,(R u98 Z1943 98),Z3945,Z603⟩,⟨Z963,(R (R u107 Z2219 107) u123 123),Z963,Z963⟩,⟨(R u86 Z1223 86),(R Z2747 u119 119),(R u86 Z1223 86),(R u86 Z1223 86)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1349,(R u63 Z2826 63),(R u65 Z125 65)⟩,⟨Z399,Z1644,(R u127 Z3255 127),Z399⟩,⟨(R u45 (R u15 Z634 15) 45),Z2018,Z4047,(R u45 (R u15 Z634 15) 45)⟩,⟨Z1064,(R (R (R Z2376 u109 109) u112 112) u126 126),Z1064,Z1064⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1393 u95 95) u123 123),Z2947,(R u65 Z225 65)⟩,⟨(R u65 Z450 65),(R u107 Z1789 107),Z3613,(R u65 Z450 65)⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u107 Z2093 107),Z4077,(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1150 u31 31) u151 151),Z2624,(R (R Z1150 u31 31) u151 151),(R (R Z1150 u31 31) u151 151)⟩⟩,⟨⟨Z288,Z1447,(R (R (R Z3017 u90 90) u114 114) u126 126),Z288⟩,⟨(R u107 Z548 107),(R u45 Z1866 45),Z3913,(R u107 Z548 107)⟩,⟨(R (R Z825 u79 79) u112 112),(R u107 Z2197 107),Z4158,(R (R Z825 u79 79) u112 112)⟩,⟨Z1190,(R (R Z2697 u84 84) u114 114),Z1190,Z1190⟩⟩,⟨⟨Z345,Z1501,(R (R Z3119 u123 123) u128 128),Z345⟩,⟨Z607,Z1955,Z3955,Z607⟩,⟨(R (R Z967 u81 81) u84 84),Z2223,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1236,(R Z2752 u119 119),Z1236,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1363 u31 31) u155 155),(R (R Z2907 u119 119) u128 128),(R u65 Z129 65)⟩,⟨Z403,(R (R Z1656 u95 95) u128 128),(R u63 (R u62 Z3268 62) 63),Z403⟩,⟨(R (R Z667 u79 79) u109 109),Z2043,(R (R Z4056 u48 48) u112 112),(R (R Z667 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2488,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨(R u65 Z233 65),Z1401,Z2957,(R u65 Z233 65)⟩,⟨Z498,(R Z1795 u97 97),Z3773,Z498⟩,⟨Z777,(R u34 Z2122 34),Z4110,Z777⟩,⟨(R (R Z1155 u31 31) u151 151),(R (R Z2642 u119 119) u123 123),(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z1473 u31 31) u61 61) u157 157),(R u63 Z3029 63),(R u15 Z308 15)⟩,⟨Z593,(R (R Z1900 u97 97) u109 109),Z3918,Z593⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R u107 Z2203 107),Z4163,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨Z1202,(R (R Z2721 u61 61) u181 181),Z1202,Z1202⟩⟩,⟨⟨(R Z351 u79 79),(R u62 Z1513 62),(R u127 Z3161 127),(R Z351 u79 79)⟩,⟨Z612,(R (R Z1983 u47 47) u167 167),Z4019,Z612⟩,⟨Z1037,(R u107 Z2258 107),Z1037,Z1037⟩,⟨Z1251,(R u86 Z2783 86),Z1251,Z1251⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
