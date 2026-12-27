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
private def s1999266 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 13893165191) (lf 1007727) (lf 9518817198302440800262)) (node (lf 792713258540826760) (lf 1080978823225868432) (lf 100067235512366) (lf 792713258540826760)) (node (lf 100617059360903) (lf 106994141370980030466244642) (lf 128658296356966) (lf 100617059360903)) (node (lf 1499191) (lf 1085497268139327664) (lf 1499191) (lf 1499191))) (node (node (lf 13355901063) (lf 1663051) (lf 3260741) (lf 13355901063)) (node (lf 7748434236364146507923) (lf 14295916693) (lf 13087719478) (lf 7748434236364146507923)) (node (lf 15772115115) (lf 127558852821158) (lf 15772115115) (lf 15772115115)) (node (lf 136902151184537) (lf 1099011914909499570) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 13624369291) (lf 14027432077) (lf 1597584) (lf 13624369291)) (node (lf 101715094462601) (lf 14966907031) (lf 133053390143546) (lf 101715094462601)) (node (lf 1062952877965000844) (lf 61030211084363) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 12953559227) (lf 66528440393817) (lf 12953559227) (lf 12953559227))) (node (node (lf 113809185431691) (lf 999912930287337614) (lf 16107372656) (lf 113809185431691)) (node (lf 102265051635858) (lf 1117012018828214424) (lf 15705071722) (lf 102265051635858)) (node (lf 106114751783057) (lf 16175177963) (lf 106114751783057) (lf 106114751783057)) (node (lf 1728707) (lf 8255332459) (lf 1728707) (lf 1728707)))) (node (node (node (lf 1204363) (lf 1646665) (lf 2048222) (lf 1204363)) (node (lf 936845489248256136) (lf 12470512450370236071954) (lf 13087653934) (lf 936845489248256136)) (node (lf 100067236438150) (lf 133056612294850) (lf 15436054630) (lf 100067236438150)) (node (lf 101717107957927) (lf 1990771) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 110511187435657) (lf 129206509478091) (lf 3293523) (lf 110511187435657)) (node (lf 116558702747794) (lf 14832803989) (lf 128655075131446) (lf 116558702747794)) (node (lf 129204361715851) (lf 1908841) (lf 129204361715851) (lf 129204361715851)) (node (lf 136352328261784) (lf 68727597867093) (lf 136352328261784) (lf 136352328261784))) (node (node (lf 112709673787531) (lf 1695823) (lf 15704653930) (lf 112709673787531)) (node (lf 119307280490633) (lf 118761350283414) (lf 13825998926) (lf 119307280490633)) (node (lf 495421800352890894) (lf 130307900334283) (lf 495421800352890894) (lf 495421800352890894)) (node (lf 105565801365660) (lf 136905641238713) (lf 105565801365660) (lf 105565801365660))) (node (node (lf 113811198697611) (lf 7583965263) (lf 12483526714) (lf 113811198697611)) (node (lf 990878240020267148) (lf 549489187821797402) (lf 126457662455886) (lf 990878240020267148)) (node (lf 16174817457) (lf 7584211047) (lf 16174817457) (lf 16174817457)) (node (lf 1679555) (lf 8255266875) (lf 1679555) (lf 1679555)))) (node (node (node (lf 2617434119) (lf 13490512009) (lf 8658034801) (lf 2617434119)) (node (lf 10403094675) (lf 16309182611) (lf 126455514972206) (lf 10403094675)) (node (lf 1035927981531652230) (lf 4353927054535982596166) (lf 15704490090) (lf 1035927981531652230)) (node (lf 101167352135846) (lf 134706483716307) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 2885902347) (lf 927853687049044106) (lf 3285391) (lf 2885902347)) (node (lf 10268893319) (lf 14564352199) (lf 12214829110) (lf 10268893319)) (node (lf 1400973) (lf 132506789404873) (lf 1400973) (lf 1400973)) (node (lf 549472143847800858) (lf 16645005524) (lf 549472143847800858) (lf 549472143847800858))) (node (node (lf 10537279629) (lf 495439944778039310) (lf 1179772) (lf 10537279629)) (node (lf 972878684850667668) (lf 8120901717) (lf 15705047146) (lf 972878684850667668)) (node (lf 96768768688294) (lf 1126029664987136170) (lf 96768768688294) (lf 96768768688294)) (node (lf 12953551024) (lf 136905573990584) (lf 12953551024) (lf 12953551024))) (node (node (lf 927837190414786698) (lf 114912858284177) (lf 1278042) (lf 927837190414786698)) (node (lf 990895282651824268) (lf 14832795804) (lf 136353267253326) (lf 990895282651824268)) (node (lf 63225878470707) (lf 7449960527) (lf 63225878470707) (lf 63225878470707)) (node (lf 1745101) (lf 16846250171) (lf 1745101) (lf 1745101)))) (node (node (node (lf 10134610055) (lf 15638143177) (lf 3309861) (lf 10134610055)) (node (lf 14161207443) (lf 7852433491) (lf 136351119769646) (lf 14161207443)) (node (lf 12550791339) (lf 128108608643239) (lf 16241361010) (lf 12550791339)) (node (lf 1515577) (lf 133605898215603) (lf 1515577) (lf 1515577))) (node (node (lf 10403045515) (lf 14832738507) (lf 11678122030) (lf 10403045515)) (node (lf 819738705199775878) (lf 14564253847) (lf 12482986042) (lf 819738705199775878)) (node (lf 1941681) (lf 131957033582792) (lf 1941681) (lf 1941681)) (node (lf 1126003273486450842) (lf 7986896999) (lf 1126003273486450842) (lf 1126003273486450842))) (node (node (lf 1171471) (lf 999913480378728646) (lf 13825671246) (lf 1171471)) (node (lf 6107389979) (lf 16711885001) (lf 1572988) (lf 6107389979)) (node (lf 1450033) (lf 1941613) (lf 1450033) (lf 1450033)) (node (lf 680003) (lf 8389615731) (lf 680003) (lf 680003))) (node (node (lf 97316510998665) (lf 1080978823360118984) (lf 16644276344) (lf 97316510998665)) (node (lf 811043) (lf 70374918914128) (lf 16107044954) (lf 811043)) (node (lf 133603213598867) (lf 7449731119) (lf 133603213598867) (lf 133603213598867)) (node (lf 13893181639) (lf 4722929499900524331068) (lf 13893181639) (lf 13893181639))))) (node (node (node (node (lf 1138823) (lf 127007486173319) (lf 974959) (lf 1138823)) (node (lf 936828446616682632) (lf 1728595) (lf 102266258800686) (lf 936828446616682632)) (node (lf 127005875364007) (lf 133606435250403) (lf 131956831289446) (lf 127005875364007)) (node (lf 65424633159703) (lf 132506990543024) (lf 65424633159703) (lf 65424633159703))) (node (node (lf 13356032135) (lf 50033081294923) (lf 3293509) (lf 13356032135)) (node (lf 86321931657363) (lf 14832836821) (lf 113261912113206) (lf 86321931657363)) (node (lf 15771984011) (lf 1044962122311188646) (lf 15771984011) (lf 15771984011)) (node (lf 105565532897432) (lf 1126033512673722546) (lf 105565532897432) (lf 105565532897432))) (node (node (lf 13624500363) (lf 15906611405) (lf 13825605710) (lf 13624500363)) (node (lf 119307280507017) (lf 122060287918278) (lf 136351925076026) (lf 119307280507017)) (node (lf 1433647) (lf 61030076604459) (lf 1433647) (lf 1433647)) (node (lf 106115557187741) (lf 4722911483303528562776) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 96216999387271) (lf 1712209) (lf 1245308) (lf 96216999387271)) (node (lf 102265051635850) (lf 549489738181656650) (lf 16107724912) (lf 102265051635850)) (node (lf 132504104607919) (lf 15906726093) (lf 132504104607919) (lf 132504104607919)) (node (lf 1859779) (lf 8255332443) (lf 1859779) (lf 1859779)))) (node (node (node (lf 1597579) (lf 14027399367) (lf 8658067577) (lf 1597579)) (node (lf 936845489248239752) (lf 16309199059) (lf 113261375242286) (lf 936845489248239752)) (node (lf 126456052433063) (lf 827491) (lf 131957099724906) (lf 126456052433063)) (node (lf 101717107957911) (lf 4501537042520553046098) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 109960827576454) (lf 113813212455051) (lf 3318163) (lf 109960827576454)) (node (lf 1237015) (lf 16443416725) (lf 131953610063926) (lf 1237015)) (node (lf 129205167022219) (lf 66528037642343) (lf 129205167022219) (lf 129205167022219)) (node (lf 1531963) (lf 68727597867061) (lf 1531963) (lf 1531963))) (node (node (lf 10537246859) (lf 44535523139655) (lf 16107307120) (lf 10537246859)) (node (lf 119309428007049) (lf 122060287819926) (lf 1572954) (lf 119309428007049)) (node (lf 97318524510351) (lf 138004481728715) (lf 97318524510351) (lf 97318524510351)) (node (lf 106115557171377) (lf 136905641107641) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 113811198697607) (lf 132505178595533) (lf 1573020) (lf 113811198697607)) (node (lf 990895282651873428) (lf 1810525) (lf 128656685744206) (lf 990895282651873428)) (node (lf 16174686353) (lf 7584211023) (lf 16174686353) (lf 16174686353)) (node (lf 1745091) (lf 8255135803) (lf 1745091) (lf 1745091)))) (node (node (node (lf 9597689991) (lf 14564335817) (lf 1056889) (lf 9597689991)) (node (lf 12013707411) (lf 1089987672217763986) (lf 128654538260526) (lf 12013707411)) (node (lf 1400875) (lf 4353927054535982596134) (lf 136355548954736) (lf 1400875)) (node (lf 101167352135830) (lf 134706483716275) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 9597722763) (lf 1053954476615417994) (lf 3187075) (lf 9597722763)) (node (lf 12282175639) (lf 14564352151) (lf 12886425658) (lf 12282175639)) (node (lf 1941675) (lf 136904835915977) (lf 1941675) (lf 1941675)) (node (lf 549471593488007194) (lf 8121147507) (lf 549471593488007194) (lf 549471593488007194))) (node (node (lf 112710479126669) (lf 495439394686681102) (lf 1278104) (lf 112710479126669)) (node (lf 972878684850667656) (lf 8120901705) (lf 16107700336) (lf 972878684850667656)) (node (lf 96768768688270) (lf 1062978719843958954) (lf 96768768688270) (lf 96768768688270)) (node (lf 12953518256) (lf 1121530463204868280) (lf 12953518256) (lf 12953518256))) (node (node (lf 927837190414786694) (lf 132505178595473) (lf 15704752234) (lf 927837190414786694)) (node (lf 221199) (lf 14832730268) (lf 13825441870) (lf 221199)) (node (lf 102816619585683) (lf 7449960495) (lf 102816619585683) (lf 102816619585683)) (node (lf 116561924391106) (lf 4722929499901061333084) (lf 116561924391106) (lf 116561924391106)))) (node (node (node (lf 11208351879) (lf 14564270217) (lf 3326251) (lf 11208351879)) (node (lf 12013756563) (lf 14564368595) (lf 11677958190) (lf 12013756563)) (node (lf 11745452171) (lf 128108608413863) (lf 16644014200) (lf 11745452171)) (node (lf 106115288719513) (lf 1126034063570518226) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 11476787339) (lf 15906480331) (lf 12214992950) (lf 11476787339)) (node (lf 84122774184073) (lf 14967005383) (lf 126456320278586) (lf 84122774184073)) (node (lf 1548429) (lf 136355080093896) (lf 1548429) (lf 1548429)) (node (lf 1126003273486385306) (lf 7986896951) (lf 1126003273486385306) (lf 1126003273486385306))) (node (node (lf 5301723143) (lf 936862535504150670) (lf 1245274) (lf 5301723143)) (node (lf 102814874558611) (lf 14564270233) (lf 13826023502) (lf 102814874558611)) (node (lf 12953460911) (lf 68727060930667) (lf 12953460911) (lf 12953460911)) (node (lf 811075) (lf 8389615723) (lf 811075) (lf 811075))) (node (node (lf 114908697043081) (lf 941365585509941392) (lf 1278076) (lf 114908697043081)) (node (lf 1315106070263562274) (lf 1859683) (lf 16241279066) (lf 1315106070263562274)) (node (lf 102266796662930) (lf 132506789224625) (lf 102266796662930) (lf 102266796662930)) (node (lf 15503794375) (lf 1056887) (lf 15503794375) (lf 15503794375))))) (node (node (node (node (lf 1204359) (lf 15503777927) (lf 70376932425838) (lf 1204359)) (node (lf 7674638247921714299016) (lf 63228026200147) (lf 12886327342) (lf 7674638247921714299016)) (node (lf 127005338427527) (lf 128658297348290) (lf 133056342933606) (lf 127005338427527)) (node (lf 531455546046693414) (lf 132506722107568) (lf 531455546046693414) (lf 531455546046693414))) (node (node (lf 7305658333200028598407) (lf 58829979639883) (lf 3162451) (lf 7305658333200028598407)) (node (lf 117108525703317) (lf 16443449557) (lf 12214550582) (lf 117108525703317)) (node (lf 102816082649227) (lf 127558852591782) (lf 102816082649227) (lf 102816082649227)) (node (lf 136352328261814) (lf 2007157) (lf 136352328261814) (lf 136352328261814))) (node (node (lf 7453250302387237781643) (lf 14832738445) (lf 1179738) (lf 7453250302387237781643)) (node (lf 119309428007063) (lf 999917878626533526) (lf 12483264570) (lf 119309428007063)) (node (lf 495422350444281870) (lf 4501501009324950700106) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 12685107357) (lf 4722911483303528562744) (lf 12685107357) (lf 12685107357))) (node (node (lf 113809185431687) (lf 5436465229) (lf 11678220334) (lf 113809185431687)) (node (lf 102264984453258) (lf 549489738181656602) (lf 1597564) (lf 102264984453258)) (node (lf 132503030849681) (lf 16175177933) (lf 132503030849681) (lf 132503030849681)) (node (lf 11953940565911115726914) (lf 8255332411) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 1597587) (lf 14564270279) (lf 8658067569) (lf 1597587)) (node (lf 1204243) (lf 14295916691) (lf 11677679662) (lf 1204243)) (node (lf 126455515504774) (lf 893029) (lf 133056611369066) (lf 126455515504774)) (node (lf 101717107859607) (lf 4501537041969656250418) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 109961364447366) (lf 129206375243915) (lf 3309923) (lf 109961364447366)) (node (lf 100615582834835) (lf 9003002018649834406036) (lf 133053121708086) (lf 100615582834835)) (node (lf 1450155) (lf 66527500754985) (lf 1450155) (lf 1450155)) (node (lf 33539064422427) (lf 136905641320661) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 112710479093899) (lf 495439944778072134) (lf 16241524850) (lf 112710479093899)) (node (lf 828746454143238280) (lf 122059885166742) (lf 1572965) (lf 828746454143238280)) (node (lf 97318524477583) (lf 138004481532075) (lf 97318524477583) (lf 97318524477583)) (node (lf 106115490054320) (lf 136905574121688) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 783705509597364358) (lf 114912858316945) (lf 1597596) (lf 783705509597364358)) (node (lf 990895282651873420) (lf 8389369947) (lf 131955220676686) (lf 990895282651873420)) (node (lf 132504104607889) (lf 7584210991) (lf 132504104607889) (lf 132504104607889)) (node (lf 1679561) (lf 16846315755) (lf 1679561) (lf 1679561)))) (node (node (node (lf 11208302727) (lf 15638077641) (lf 1056881) (lf 11208302727)) (node (lf 10403111059) (lf 1744981) (lf 131953073193006) (lf 10403111059)) (node (lf 58827831894059) (lf 4353927054535982366758) (lf 16107143280) (lf 58827831894059)) (node (lf 101167352037526) (lf 134706483585203) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 10403029131) (lf 1053955576127045770) (lf 1245328) (lf 10403029131)) (node (lf 12282159251) (lf 14967054535) (lf 13087752250) (lf 12282159251)) (node (lf 1548465) (lf 136905372803273) (lf 1548465) (lf 1548465)) (node (lf 846779546229620890) (lf 8121147495) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 13758505101) (lf 114912858300615) (lf 11678187566) (lf 13758505101)) (node (lf 972878684850651272) (lf 16711885013) (lf 16241918066) (lf 972878684850651272)) (node (lf 96768768655502) (lf 1126029664986939562) (lf 96768768655502) (lf 96768768655502)) (node (lf 106115490054320) (lf 136904768684216) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 927837190347636870) (lf 132505178579089) (lf 16107405424) (lf 927837190347636870)) (node (lf 1745010702) (lf 1827023) (lf 15435874394) (lf 1745010702)) (node (lf 133603213631667) (lf 7449927759) (lf 133603213631667) (lf 133603213631667)) (node (lf 1630279) (lf 4722929499901061333052) (lf 1630279) (lf 1630279)))) (node (node (node (lf 13355835527) (lf 15638012041) (lf 3350935) (lf 13355835527)) (node (lf 14161240211) (lf 14832804051) (lf 102266795671606) (lf 14161240211)) (node (lf 15772016811) (lf 127008828350631) (lf 15772016811) (lf 15772016811)) (node (lf 136902151184567) (lf 1126034063570518194) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 13624270987) (lf 14832771277) (lf 12483428410) (lf 13624270987)) (node (lf 101715094462613) (lf 14967005335) (lf 128655343566906) (lf 101715094462613)) (node (lf 1941693) (lf 136355549880520) (lf 1941693) (lf 1941693)) (node (lf 1126002723126591642) (lf 7986798647) (lf 1126002723126591642) (lf 1126002723126591642))) (node (node (lf 5301985295) (lf 999913480378728590) (lf 15436284006) (lf 5301985295)) (node (lf 102814874558603) (lf 16711884953) (lf 1597530) (lf 102814874558603)) (node (lf 11879702673) (lf 68726792478797) (lf 11879702673) (lf 11879702673)) (node (lf 1630403) (lf 8389615707) (lf 1630403) (lf 1630403))) (node (node (lf 114910844559501) (lf 1080978823360118928) (lf 11677319203) (lf 114910844559501)) (node (lf 1368103) (lf 63229100089443) (lf 16643981402) (lf 1368103)) (node (lf 133053122240658) (lf 132506990739664) (lf 133053122240658) (lf 133053122240658)) (node (lf 13490512007) (lf 1056879) (lf 13490512007) (lf 13490512007))))) (node (node (node (node (lf 1597575) (lf 8486430125394151096454) (lf 2056415) (lf 1597575)) (node (lf 936845489248256140) (lf 63228026183699) (lf 11677491246) (lf 936845489248256140)) (node (lf 127005875298439) (lf 133056343859394) (lf 136354877866086) (lf 127005875298439)) (node (lf 531454995955236886) (lf 1085497268139327664) (lf 531454995955236886) (lf 531454995955236886))) (node (node (lf 84122371432583) (lf 50033081278475) (lf 3277139) (lf 84122371432583)) (node (lf 116558434312338) (lf 16443482325) (lf 126456051843126) (lf 116558434312338)) (node (lf 129205167055019) (lf 127008761233574) (lf 129205167055019) (lf 129205167055019)) (node (lf 136351858475160) (lf 68727597867123) (lf 136351858475160) (lf 136351858475160))) (node (node (lf 86321394720907) (lf 8707854109071898132620) (lf 15436218470) (lf 86321394720907)) (node (lf 101715094446217) (lf 122060287918230) (lf 1597632) (lf 101715094446217)) (node (lf 495422350444249102) (lf 4501501009324950503466) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 12953559197) (lf 136905641238745) (lf 12953559197) (lf 12953559197))) (node (node (lf 113811198713999) (lf 5436465225) (lf 12215091254) (lf 113811198713999)) (node (lf 846763051944411276) (lf 549489738181591066) (lf 13825163342) (lf 846763051944411276)) (node (lf 12953460881) (lf 7584211051) (lf 12953460881) (lf 12953460881)) (node (lf 1646787) (lf 8255266907) (lf 1646787) (lf 1646787)))) (node (node (node (lf 106662426919046) (lf 15638012103) (lf 1056893) (lf 106662426919046)) (node (lf 5570256915) (lf 133604958691475) (lf 11677769774) (lf 5570256915)) (node (lf 126456052375686) (lf 1892455) (lf 136355146301546) (lf 126456052375686)) (node (lf 100617327796375) (lf 138005152948435) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 1138699) (lf 129206509461643) (lf 3342691) (lf 1138699)) (node (lf 10268893331) (lf 14967054547) (lf 136351656640566) (lf 10268893331)) (node (lf 1548459) (lf 136905372803303) (lf 1548459) (lf 1548459)) (node (lf 549472143847866394) (lf 16443654356) (lf 549472143847866394) (lf 549472143847866394))) (node (node (lf 13758472331) (lf 495439944778072078) (lf 16644178040) (lf 13758472331)) (node (lf 972861642219094152) (lf 1777753) (lf 15436611686) (lf 972861642219094152)) (node (lf 96218744414351) (lf 1126029664987136202) (lf 96218744414351) (lf 96218744414351)) (node (lf 12953551032) (lf 136905574121656) (lf 12953551032) (lf 12953551032))) (node (node (lf 927820697673220230) (lf 132505178595529) (lf 13825704014) (lf 927820697673220230)) (node (lf 8117414155484147122316) (lf 14832795852) (lf 133054732320846) (lf 8117414155484147122316)) (node (lf 1466419) (lf 7449960551) (lf 1466419) (lf 1466419)) (node (lf 1745097) (lf 16846315707) (lf 1745097) (lf 1745097)))) (node (node (node (lf 13355786375) (lf 14027399305) (lf 3162371) (lf 13355786375)) (node (lf 12013723795) (lf 6241820755) (lf 133052584837166) (lf 12013723795)) (node (lf 10994520702000933650442) (lf 128108608643271) (lf 136355683172466) (lf 10994520702000933650442)) (node (lf 100617260679318) (lf 138005018599635) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 13624254603) (lf 14027432139) (lf 1278096) (lf 13624254603)) (node (lf 12282159239) (lf 14967054487) (lf 113262180548666) (lf 12282159239)) (node (lf 1450125) (lf 136355549880550) (lf 1450125) (lf 1450125)) (node (lf 1126003273486450858) (lf 8121147447) (lf 1126003273486450858) (lf 1126003273486450858))) (node (node (lf 13758603405) (lf 114912858267791) (lf 1573016) (lf 13758603405)) (node (lf 1269787) (lf 14564368537) (lf 16644571256) (lf 1269787)) (node (lf 96218677297294) (lf 1126029114627145898) (lf 96218677297294) (lf 96218677297294)) (node (lf 614467) (lf 2056315) (lf 614467) (lf 614467))) (node (node (lf 114908697059465) (lf 132505178546321) (lf 16241623154) (lf 114908697059465)) (node (lf 352291) (lf 761937) (lf 15704342618) (lf 352291)) (node (lf 133602945163411) (lf 7449927727) (lf 133602945163411) (lf 133602945163411)) (node (lf 56630151028807) (lf 4722929499901061201980) (lf 56630151028807) (lf 56630151028807)))) (node (node (node (lf 11208417415) (lf 8560262142083443769480) (lf 3178821) (lf 11208417415)) (node (lf 14161436819) (lf 16443416787) (lf 12886392886) (lf 14161436819)) (node (lf 12550758539) (lf 127558852821190) (lf 12550758539) (lf 12550758539)) (node (lf 136901614297241) (lf 1126034063570387122) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 11476885643) (lf 15906513101) (lf 1573008) (lf 11476885643)) (node (lf 119307280507029) (lf 14161600663) (lf 131953878499386) (lf 119307280507029)) (node (lf 1941645) (lf 1925227) (lf 1941645) (lf 1941645)) (node (lf 1548349) (lf 2039929) (lf 1548349) (lf 1548349))) (node (node (lf 96216999387275) (lf 999913480378695822) (lf 15704719466) (lf 96216999387275)) (node (lf 85772310036618) (lf 136903762026649) (lf 15436636262) (lf 85772310036618)) (node (lf 16174686383) (lf 132507057873101) (lf 16174686383) (lf 16174686383)) (node (lf 1663171) (lf 8389615675) (lf 1663171) (lf 1663171))) (node (node (lf 114910844559497) (lf 1080978823360086160) (lf 1572899) (lf 114910844559497)) (node (lf 56628540203047) (lf 106994141352965631956762658) (lf 1015898) (lf 56628540203047)) (node (lf 133053390676114) (lf 132506990739632) (lf 133053390676114) (lf 133053390676114)) (node (lf 15503843527) (lf 1007735) (lf 15503843527) (lf 15503843527))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14761b4836b09d1 0x97228fc21303e5 0xc42290c2610416 0xdb42484523876a) (w 0xddc24a45258a06 0x1b2292c52506d2 0x9b412e45278076 0x14ae181831e8a53)) (q (w 0x1012296c2db03e5 0x6412f452f86d2 0x14ce11b851e8a63 0x9c40f9453584be) (w 0x91c0f9453784da 0x14ee05882ca8a73 0x14f61f383e90971 0x14fe1b3836f0a05))) (q (q (w 0x129a29ac53504c1 0x141a2a0c3b5076e 0x15062a084af077a 0x3a2a1c1150289) (w 0x8ac12c454582f2 0x1526203826b0a8f 0x152e10582130595 0x151a2a6c32b0629)) (q (w 0x40c1904547880e 0x121424f84cf065e 0xf522a7c4d709a6 0x70c262455185ba) (w 0x374007455389b2 0xf74262455581b6 0x137400745578972 0x1566272800e89bb)))) (q (q (q (w 0x3a2adc4c7001d 0x4d40e944b5896a 0x9622afc1cf0abb 0x4e40e8456183fe) (w 0x14b616b852c8ac7 0x386071800901c1 0x38e27883b70945 0x54a250c4a1001d)) (q (w 0x56c0e844f18236 0x159e08181968acb 0xfda2b4c2dd07a1 0xe40ab456b87b2) (w 0x73409681b68adb 0x784166456f8382 0x49c1aa457183ba 0xecc26a457387e2))) (q (q (w 0xedc26b457589ae 0xc0c1a84577893e 0x15ee20984d68af3 0x15f6248832f0929) (w 0x13da2bfc16903a1 0x14f629e84bd07d6 0x13222c0c10302ad 0x6ea2c1c48506f2)) (q (w 0x15b620381250ada 0x3a2c2c489001d 0xd8c1a945878ae2 0xb1a2c4c229023a) (w 0xcea2c5c2d7051a 0x16361c1837f042a 0x163e1b783690a15 0x164620a84130a25))))) (q (q (q (q (w 0x164e05681730325 0x165610982190709 0x165e28583730929 0x165c1b683670925) (w 0x4bc09e83548b2f 0x7bc0f882808b33 0x80e101825e8b37 0xfca2cec171035d)) (q (w 0x5640a2459f86b6 0x168e08a81488b43 0xfe220bc433082d 0x9bc0f943f986b6) (w 0x169e07f81488b4b 0x16a601f804106ad 0x16ae01d803d06ad 0x6122d6c0ff028d))) (q (q (w 0x5c41c6418582e2 0x14b405782c4871b 0x4d40a942c5801a 0x10cc21245af825e) (w 0x7fc1304425883e 0x16c615181f28867 0x152e11e854b058e 0xdf22d9c1f904b1)) (q (w 0xe9c1c545b58676 0x16e61ac83f28b6f 0xb0a2ddc3af0799 0xce41e6425584aa) (w 0x420b841e8b7b 0x71c073400183ca 0x73a025c04b082f 0x5d40cb441f834e)))) (q (q (q (w 0x17060ba81bc8b7f 0x13622e1c135039d 0x7c417945c5881e 0x4840de42f185e2) (w 0x14b429d42f382ea 0x171e153839a8a77 0x172605a80b7001d 0x172e1f781750745)) (q (w 0x10122e6c3b30809 0x89c00045cf881e 0x82c19240018446 0x9a41274227842a) (w 0xd6c1a245d186d6 0xb9a2e9c3db06ce 0x4e41be45d581b2 0x46c00745d7870a))) (q (q (w 0x10222edc1050bb3 0x4c01645dd87de 0xb322efc08b010e 0xb9a2f0c2f503fe) (w 0x9722f1c3dd05da 0x10122f2c0410072 0x149424885e7876a 0x17ae0ba839c8bd3)) (q (w 0xcf22f6c3dd0919 0x17c61d685ef86c2 0xa6c0c483d10bdd 0x7cc2f8839b073a) (w 0x36417445ef87da 0xa0c179848307d6 0xe6a179c48d07da 0xccc17985f38762)))))) (q (q (q (q (q (w 0xc9c08485ef03de 0xc0c1f68489063e 0xbb41ee83f285e7 0xeb424c849b0826) (w 0x7ec1cd81f3074a 0xd6424682f30576 0xd44110822d0082 0xc0c1f6848906ae)) (q (w 0x17be0b7839e85e7 0x17ba2b1c5990ac5 0x158c24245ef874a 0xb54164456387da) (w 0x17de1b085bc8beb 0x126a2fcc40b0935 0x103c24d45fb85da 0x17fe1ee849a8bfb))) (q (q (w 0x17061f6812b0b81 0x1012300c3290621 0x18161da860387ba 0xdd424c849b0bf2) (w 0xbcc1cd8491075a 0x10c1a4848b091a 0xbce1f68563045e 0x115416b80af0591)) (q (w 0xbcc00782f5040e 0xbb41f945638912 0x182609983568c0f 0x81c164460b87da) (w 0x158a306c2f50b92 0x12322b1c60b0606 0x120c2fc83df0c0e 0xeb42a284990936)))) (q (q (q (w 0xd241cd83a3074a 0xfb424482f30ac6 0xb7c22a42f386b2 0x73a16fc3ad0bee) (w 0x17fc20243498386 0x12341ba83b50ac7 0xf7c20245f78916 0x126417a85f68c0f)) (q (w 0xc8216fc49105be 0xe6c2f8831f0046 0xb7a2f8c3ed0606 0xb7e17985f10bfa) (w 0xb7c179c3ed0811 0x17c6095854485bf 0x861618021058d 0xf122fbc26305f1))) (q (q (w 0x6413043c58332 0x8410382c28c17 0x18461d283f28c1f 0x432309c2cf05f1) (w 0x18560c88193003e 0x7ca30bc26905f1 0x122416f861986c6 0x186e06c82e485bf)) (q (w 0x186230ec22105c5 0xb7e16f84890516 0x126a30cc1d10909 0xa2c0f9461f881a) (w 0x188e1e083f28c43 0xf32312c33d063d 0xbb41714627865e 0x18ae06b82e48c53))))) (q (q (q (q (w 0x122400780af08a9 0xe7c1e581928c5b 0x18c606c81b28c5f 0x18bc0b785f10906) (w 0xfb424482070592 0x12041ff848d05ea 0x17c60898491077a 0x16fc31780230591)) (q (w 0x674242463382ea 0x6cc0b781930c6b 0x17c4319848301b2 0x12041ff848d07da) (w 0x17c60898491077a 0xd542f881230b91 0x120416f83ed0912 0x18ba31bc491077a))) (q (q (w 0x1724306800f02ee 0x18cc2ea84828c1b 0x88411685c90c1a 0xfb424482ed0c6e) (w 0xef424083ff091a 0x12342b1849b0922 0x149424481f305e6 0xb822b1c4950c3e)) (q (w 0x172616182cd0166 0x1232211c42303c9 0x10441e1460d85da 0x180a195c32b076a) (w 0xe7a30fc3b50822 0x187c248462f8762 0x149424a849b0932 0xe0a2b1c48d0ac6)))) (q (q (q (w 0x4b41c1461f84ea 0x18de0b584388c67 0x9d421c46398706 0x7cc2b186390c77) (w 0x7922b1c2df0912 0x18041e64425884a 0xd5400182308c03 0x62c2fa85f1040e)) (q (w 0x122430183bd0902 0xb541e881f105be 0xfb42b183ad073e 0xbcc17a848b06ea) (w 0xfac2ea45638922 0x126c20785628bab 0xf742f44563891a 0xab605282ac8bd3))) (q (q (w 0xd441a780430461 0x12441ba86048be3 0x123424c85f90936 0x158c17982f50916) (w 0x10c24482308ac7 0x7fc16145f583e2 0x18f617a84088bf3 0xc0c1a785790bea)) (q (w 0x17d62b183ed05be 0xf2409681cd0909 0x3c0bb81088c7f 0x18fc18f83210046) (w 0x10c097839b0be6 0x12242fa85790746 0xfb416f8303069e 0xcbc1be45638ac6))))))) (q (q (q (q (q (q (w 0x18fe20684048beb 0xc1a320c19d07a1 0x24c054430783c6 0xa4e0f082928153) (w 0x81a118c1df0461 0x77c119420783ba 0x8d60ef82348467 0x1582299c1df0a65)) (q (w 0xfb42bc456185ea 0x190e15383b08af3 0x45a144c1d90511 0x3e417f40f781ee) (w 0x3e607c8300822f 0x152a17fc0af0b15 0xf742e743018ae2 0x60eb80008a97))) (q (q (w 0xbe20ebc3dd05c5 0x106407d458b882a 0x10c421081e481f7 0x1066215842883cb) (w 0x106a210c42b0845 0x76c08b441b883a 0x3e60ed80f8822f 0x3e208bc30b022d)) (q (w 0x78c18240f98616 0xc2e0f1800e83b7 0x3a20ec4df001d 0x11b4007442389c6) (w 0x10ae270800e8853 0x188a218c441001d 0x18842b144418822 0xec2c2446d8912)))) (q (q (q (w 0xdbc20244df84ba 0x188619d838489c3 0x1012311c18b02f5 0x894171464587ce) (w 0x192612183828c8f 0x192e0de812f0371 0xba20d6c1ad068d 0xa742e3464d844a)) (q (w 0xe7414f83a28b8f 0x194611285d28c9f 0x1012322c3710c89 0xdc420246538b2e) (w 0x96401e82328cab 0xeb4313465784be 0x196e0e381d08cb3 0x88411285610915))) (q (q (w 0x197e19785d68cbb 0x198605a80b70b09 0x2331c2050599 0x16e42da4665850e) (w 0xe2a333c3a707c6 0x8940eb438b85f6 0x19a61dd840483af 0x1012335c3e30809)) (q (w 0x6c007466d86d6 0x19c601e85848cdf 0x1012195c3a70655 0xecc336467387c2) (w 0x93233bc4990ceb 0x74233cc371044a 0x19f60b4867b8382 0xdfa33fc66d0929))))) (q (q (q (q (w 0x1954249468186c2 0x1a161f182e28d07 0xa22343c01d0599 0x18741a74425884a) (w 0x1a2e14186468d13 0x1a22346c28305c5 0x1a262b183030506 0xabc204468f8b6a)) (q (w 0x1a4e1d383f28d23 0x1a561ac82df092e 0x189234bc3dd0cfd 0xc0c20486998576) (w 0x158c34b83b50922 0x12642498675092e 0xa4a33ac49507ba 0x1a5e16582c30132))) (q (q (w 0xdfc0ea83290789 0x12120eac637090a 0x6fc0ea43c58afe 0xe9c1f9856b06b2) (w 0x125424c83b30936 0x7ec198831e83ab 0x75633b81d48663 0x7c33bc0b30211)) (q (w 0x7562fd81d48d37 0x17c234ec1fb063d 0xfb4181867503da 0x12441ac835b0926) (w 0x126c33f83b50882 0x125c24c82490912 0xcc2220c49503aa 0x23c14443318606)))) (q (q (q (w 0xdd42a5849a8ceb 0x125c16f83310922 0x7ca33fc6550926 0x158c347828b0c76) (w 0xdfa31dc3ed0912 0x18dc34fc383042a 0x18e231dc63b0c6f 0x18ec24b463984c6)) (q (w 0x110433f86550926 0xcc416f463b83aa 0xa2420c842c8cab 0xfcc24d4289822e) (w 0xc9a33fc3590833 0xa442c28205020e 0xd3c2f88563045a 0x12241f683030662))) (q (q (w 0x178c33a82e2845b 0xd740f284270663 0x894243848f07e6 0x19fc11684930936) (w 0xedc1e084910902 0xb4c124863b076a 0x12640ea849705a2 0xd7630b82d18882)) (q (w 0x92c291832d01f5 0x109c216833101f2 0xea413281e50842 0xdd41f982f90756) (w 0xb7c24d84910412 0x121c247833f0caa 0x3e61ac849708fa 0x3ee1ac82990831)))))) (q (q (q (q (q (w 0x1a3a07cc0f90d05 0x3e41f682f904c6 0x75424b849905a2 0x3e431b835d092a) (w 0x754168835d092a 0x8b207cc6830932 0x3ec21241e58caa 0x123c17382e3011e)) (q (w 0xbe41338265090e 0x794249822505a2 0xed424883b70902 0xd7424a80f90932) (w 0x23e12481d5092e 0x23c07cc63905f1 0x23e168835d092a 0xb2a07dc303069d))) (q (q (w 0x17ec04741d58166 0x18b40588454811f 0x23e047848c83cb 0xc82104c3d70811) (w 0x162a116c327041e 0x8e42f8424b84d2 0xb2a132c30301f6 0x3740dd4299840a)) (q (w 0x1612196c12b05a3 0x1232198c0b1015e 0x1022047c08f0bfe 0x4841ab433f87e2) (w 0x70409081ba86bb 0x7bc0fd86968753 0xf060b681d28757 0xc8418f80230211)))) (q (q (q (w 0xdf40b5827a8833 0xcd40f9442186fe 0xb6416a81f2884f 0x10b6199869c85ab) (w 0x16ea0e9c1a103a5 0xcbc3138441854e 0xa8c11e851e88fb 0x7bc19a85ba890f)) (q (w 0x147e1d783d0891f 0x652291c1a107a9 0x5f22c5c2cb0636 0x17c60db81bb0136) (w 0x10822fdc66b092d 0x16ec1d281f10b72 0x108624d832f0c4e 0x10822dcc173032d))) (q (q (w 0xdac2488495091e 0xb22124c24906ea 0xf440ca829f0636 0x147c0cf80b307aa) (w 0xeec2408455033e 0x126c17682490c06 0x23c24b848d07c6 0x12441dc86028843)) (q (w 0xf8c04782490842 0x123424d82ed092e 0x108611086848493 0x15f2247c2eb0c55) (w 0x199228fc37506d6 0xb7422a4285850a 0x92604782490afb 0x1a4228fc51f0809))))) (q (q (q (q (w 0x23c16c856307da 0xb7c34445ff8492 0xbb41f683ff0666 0x48c33043338936) (w 0x158c10782c88c5b 0x36409084828c6f 0x18b431b828305ca 0x120c2e086608c5b)) (q (w 0xa0c06b80d90c6e 0x18de1ff82e305ce 0x18dc110862d06a9 0xb8a316c3ed07fe) (w 0x4f430c463787fe 0x126c176862d0272 0xccc24883bd0902 0xcce04782490bfe))) (q (q (w 0xef424883030831 0xccc1ea86350902 0x12342ff8249011e 0xb3c1b280f88667) (w 0x92c24a848905aa 0x3e604782cf05da 0xa0c31b424b8936 0x93c07982e68bff)) (q (w 0x3ce176822504d2 0x120c30cc0d90bc5 0x120417685ff0b96 0xcbc1828491077a) (w 0x92424480f3092a 0x8941ff8403011e 0x68424240f38926 0x126c07983d508aa)))) (q (q (q (w 0x3ce199824b011e 0x6e2125c35b0c21 0x3cc246433382ea 0xf7428f808e81e7) (w 0x3e424643ff81e6 0x3cc20240f98936 0x18d420c40f387ba 0x1244249830307aa)) (q (w 0xffc079837506e2 0x126c07c808f0492 0x144040408f891a 0x3e60e081cc81e7) (w 0x10b2124c1750c29 0x4b41a943ff8606 0xc1c292835f0706 0x124224ac2290ac2))) (q (q (w 0x124c1b78597065e 0x165e0ff831e8a3f 0x96413080610b35 0x6341938309045e) (w 0xa7c33083d10c4e 0x17e40ff86970596 0xee41dd84910902 0xf122ffc4970912)) (q (w 0x14942428465038e 0xf16047848b0ac2 0x120c1e282210c31 0xf1628f849b07e2) (w 0x119610085310595 0xf162fd83c50811 0x17e42fd85d70a49 0xf141e685bb053e)))))))) (q (q (q (q (q (q (q (w 0x9821e2c08f0916 0x1a6c193448380c2 0x17ea28fc1ff0596 0x15f4047848b0bfe) (w 0x19403085848a63 0x17ec30e82608bf7 0xa7c14686270b36 0x17e40ff82830d2e)) (q (w 0x149a30ac49707c6 0x88413083530032 0xb0c165828305c6 0x186613984388a4f) (w 0x17fc1e286150a4a 0x14c42be808f0916 0xd840b58382878b 0xf540cf84188a63))) (q (q (w 0xf161e2848c8833 0x1584232867104bd 0x149433545ff83fe 0x187629684548c2b) (w 0x122c24485610452 0x264165462d811e 0x17fe2fc81ff0bfe 0x18d6047848b0c5a)) (q (w 0x982309c2630c25 0x166c14685fb0842 0x17e40ff82830d2e 0x18d4309848d092e) (w 0xecc30a808f0916 0x123424b83c50932 0xb3c2fb862c8843 0x1a541c585268c27)))) (q (q (q (w 0xf8c047848b0766 0xa0c139849b074e 0x184c2fc83ab0bfe 0x1234047848b03fe) (w 0x125430e438b892e 0xecc20285f70912 0x125c1f1808f0916 0x1a5a24ac499059e)) (q (w 0x126a293c1ef03f2 0x186424b84990cce 0x972309c08f0916 0x149c30946158076) (w 0x122c24c838b092a 0xf14210848d011e 0x10861ec86928717 0x125616781e50595))) (q (q (w 0x4240f8868d0b91 0x86401e801b0466 0x17fc2b0825f0cba 0x125c24983e1078a) (w 0xc242cb81ff064e 0x23c24584890716 0x19da309c5f7091a 0x125416584550006)) (q (w 0x7fc1938613059e 0x122c244838b0612 0xe9c2b54495811e 0x184e10a86248ad7) (w 0xb8c0f282830599 0x96412f8221007a 0x1254270849083cb 0xecc1c5849307c2))))) (q (q (q (q (w 0xe2e24b83c50932 0x157a1e2c1f90ac5 0x115424284958342 0x8e42d844978932) (w 0xbe413181e48c33 0x18b6047848b03fe 0xc0c29586130c69 0x14ae047848b03fe)) (q (w 0x123424d83dd0c59 0x184c2f4848c8c27 0x115224bc4970936 0xb3c2fc83970a3e) (w 0x147e204808f0916 0x12140cf85c303a5 0x194c1de848108aa 0x124424c83d707da))) (q (q (w 0x8bc12e451f8a3e 0xa4405a82c68b87 0xa2c1d6839a8bd3 0xf161e282c28c27) (w 0x18b624d854b0919 0xe2c24b851f0811 0x12040ff81d48a3f 0x18d61da83b70922)) (q (w 0x18d42f6852b0ca5 0x1154167808f0916 0x18b2295c49b077e 0x122c16784550c6a) (w 0x147c2958525011e 0x14a222ac38b092e 0xdbc24944978452 0xf5e1eb83ed080a)))) (q (q (q (w 0x8a42b182b104b1 0x14a611482588a3f 0x165a295c26b0b49 0xcbc31385f90722) (w 0xf440c583a08ac7 0x62e14583ad058e 0x7cc13783350bad 0x9740308438866b)) (q (w 0x9ac23285850456 0xbcc182818b066a 0x12241de84810bd2 0x11542be85630922) (w 0x62e047848b0716 0xd54135846509bd 0xfb424482df03e6 0x9ae1e282910516))) (q (q (w 0x138216fc26f0b65 0xbcc19ac49307b6 0xe2c2b184910316 0x126c047848b08aa) (w 0xc9a0c5c4990afa 0xa441cb85850036 0x14d42a483310bc2 0xe5e0f8848903fe)) (q (w 0xe5c24883b507ad 0x11540f681f105c2 0x62c1df808f0916 0xe5e244861d0716) (w 0xcc4246868d0bc1 0xcc62b082210456 0x17cc15881e50919 0x124c1ed8331060a)))))) (q (q (q (q (q (w 0x7b40f8851f05c2 0x23c245838b0912 0x126c1cb818b077e 0xb3c2fb84890c3a) (w 0x17fc145852a83cb 0x11b2158c4890bf2 0x962114c26b0452 0x7e4232825f0ce2)) (q (w 0xf14148822904de 0xac424883b5066a 0x79424d808f0916 0x62e0c584550716) (w 0x62a0f2c32f0831 0x23e047848b05ea 0x23e047860d0935 0x17e20c5c29b0525))) (q (q (w 0x7fc17a82cb0132 0x27404a85e08453 0x9660c683d0812b 0x9ae18f82190c49) (w 0x23a137c5450371 0xa941d7408f8bfa 0xbec18942b1879e 0xcc61818624860b)) (q (w 0xcd600f8099001d 0xd5a1c5c2010595 0xf6c1fc43978606 0x6c0a68108878b) (w 0xa9414d839a87af 0xfe60318154854b 0x54a20cc16502a5 0x1a4130443982be)))) (q (q (q (w 0x11b6087815688ab 0x12060aa812d02ad 0x8c2244c2370465 0x122e1ab83510476) (w 0x3c2246c1670cb5 0x177a048c0ed0122 0x1822248c08b043a 0x6da249c0fb0606)) (q (w 0xe0a24cc1bb0136 0x90c2da449b826a 0x3a409d80ea89bf 0x147e11282e689c3) (w 0x16ea220c4410799 0xca418945498672 0xb0c19a82ca8627 0x15f60af858c8ac7))) (q (q (w 0xb2a13dc23704f5 0x25c00745858316 0x16ce0bd83a28b4b 0x81a244c48904bd) (w 0x17b616682c7041a 0x6522fbc2d507a1 0x4cc1bf45fd8206 0x182608483268bff)) (q (w 0x1822306c1ff064d 0x1614166461d83fe 0xa0611e82808c4f 0x18b600d801d064d) (w 0x4321a5c34b0465 0x8ec1ab46358636 0x1034303423b86a2 0x18de02e84428c0f))))) (q (q (q (q (w 0x10fa31cc36106a1 0xef42a5463b8116 0xbd402082308ca7 0xd4409e84090376) (w 0x5ec090823b06ae 0x19561ce839b013e 0x19761a8813d0375 0x19ba330c05d0991)) (q (w 0x19960a981510072 0x6ec0da83ef02f9 0x6ec24c866482fb 0x1992333c119036b) (w 0x193c1d8466f82be 0x8942654671873a 0x19de0c481a48ceb 0x17b233fc2ed08f5))) (q (q (w 0x4040cb46838522 0x1a2617682e48d0b 0x189a33fc67f08e1 0x4140aa462787de) (w 0x7c0aa462d8c5a 0xc1a2d2c5a50032 0x1a361aa835307da 0xce2347c11d0c71)) (q (w 0x8661e783d10432 0x9f613e81ed04fd 0x33a13fc393060d 0xcbc1bf43cf8052) (w 0x1a4e31b81448d23 0x81a13bc27703e5 0x1a561498697000a 0x146a34dc04101c9)))) (q (q (q (w 0x5fa34ec40f0826 0xb1a350c395013e 0xec0a846a3813a 0x64404b817e8d4b) (w 0x1a940aa46a7832a 0x1aa61f686548d4b 0xaa355c1a10691 0x8fc1aa46ad8422)) (q (w 0x150e1b985428d5f 0xcd2184c1e30611 0x19c2fd433583c2 0x3ee1f680fa8bf7) (w 0x10ca1d4c3f10751 0x77c30c443385ea 0x17e617a85f88c33 0xb7a196c3f10659))) (q (q (w 0x102c2b542df85ea 0xf1620683c48ad7 0x1a12358c11d0871 0xbd42324685816e) (w 0x149e17a852688cb 0x14ea313c4070c4d 0x764212453b800e 0xd761f8835c83b3)) (q (w 0x1732212c3ed0925 0x10341f944938816 0x19b620a866c8b9b 0x18fa132c3ed04c9) (w 0xc039463f86ce 0x10c118407180e2 0x149a039c34f06a2 0xf6424942d985b2))))))) (q (q (q (q (q (q (w 0x18fe1ed863e8927 0x542343c0190d0d 0x342ad46b38266 0x8dc11846b58016) (w 0x1ae610382ca8d6f 0x176235dc09d0745 0x19922ecc6b502ee 0x8b419e46bd807e)) (q (w 0x404007422d8642 0x1b0608e81508d7f 0x64a361c21d0059 0xfbc0db46c58166) (w 0x1b260ba86708d8f 0x37a365c1030459 0x37e24c81bb0082 0xd722a4c2a70a91))) (q (q (w 0xf12366c1e303be 0x7140dd46cf85da 0x1b1e0ba86c68da3 0x16c2369c3f106a1) (w 0xb1c1668571041a 0x76c1028324841b 0x1b5609a86a48ae3 0xf4236bc13906a1)) (q (w 0x46424c46d98346 0x1b6e17a84e68933 0x1b761bb83730a01 0x11c22cec3e50b39) (w 0x8942ea46df81b2 0x1b8e35284b48dc3 0x1b961f283e10979 0x612373c3bd0a09)))) (q (q (q (w 0x2c400746e98776 0x14c17746eb815e 0xaa376c0eb01ce 0x13aa03bc21700ee) (w 0x5ea10bc37906e6 0x5840e846ef8012 0x7840f585f28de3 0x5d41cf46f383c6)) (q (w 0x1bde0b381d08deb 0x101237cc2eb01d9 0x19410146fb86ce 0x1bf609481528407) (w 0x174237fc06902a5 0x3f40a847018442 0x1c1600d810e8e07 0x9720c2c7030309))) (q (q (w 0x101212ec5210502 0x512140c3bd06ee 0x90c0f9452180ba 0xe5a2cac3830b2a) (w 0xb4c17c439787da 0x1c1e04f817a8e07 0xd522cac2a30b29 0x109a384c12d0272)) (q (w 0xd961c1838506ca 0xd9413ac27504ed 0xe16028808684ef 0x17f40c886a50b49) (w 0x163c28041918206 0xf7427b44278a7e 0xf6427d453f87b6 0xb4609282d08b1f))))) (q (q (q (q (w 0x37436845a5880e 0x1c36203864a8e17 0x1c3e09e81330375 0x1c4617683dd07ed) (w 0xd52389c3030475 0xf742c7436386c6 0x4f409a86908b1f 0x9de0b582768e2b)) (q (w 0x1c5e28c83e309fd 0x132a1b1c12106c5 0x1ac0ab471987ba 0xdc41b384ec80d7) (w 0x129c19784aa86cf 0x1c7610e802a8e37 0x9a622182690895 0x13a22c7c58f0e2d))) (q (q (w 0x54a38bc37906ee 0x143238fc11902ba 0x16b2390c3e307ce 0xdb427645ad86ee) (w 0x194c274472386f2 0x1b6e36d84f30946 0x2a2392c22504a5 0x101c38747278556)) (q (w 0x1ca610382c88e1f 0xb22395c5770a95 0x19c2396c31b0526 0x1cbe20381750606) (w 0x1012398c3df09fd 0xedc23c47338a7a 0xf74228447988ce 0x77418f4735888a)))) (q (q (q (w 0x5ac1c2473783c6 0x13dc1f084fa870b 0x47c36844f78e42 0x4c407346d1880e) (w 0x1c8620381c50376 0x9ee34f827b0705 0x1ce6001800501c9 0x3a239dc2730709)) (q (w 0x24434d473d80a6 0xfac398473f848e 0x1b4606e86d08e63 0x5d4155872d0219) (w 0xf4406980d1002a 0x6540c985930aa2 0x18d41644593833e 0x65406986a1002a))) (q (q (w 0x67c2a886c507a2 0x155a31ac0b305ba 0x11c04145578e62 0x1cb639f80ec8d43) (w 0x17c2245c4070915 0xd6c2e64731880e 0x99e13387028e7f 0xa16173828505c9)) (q (w 0xb9605982dd0b25 0x14422c9c35f0c3d 0x14fe29f84ff07ce 0x101230fc2170809) (w 0x9fc10c47038e46 0x9fe09e837e8433 0x1d06203812f06a1 0x101c1cd87070739)))))) (q (q (q (q (q (w 0x1d0e2c184048e0f 0x13623a2c54b09b1 0x1744269474787ba 0x127c14084ce8e93) (w 0x1c6638c84d88503 0xa062e284850502 0x35c259870f0be9 0x178c2ea84d304c6)) (q (w 0xbb411285d1049e 0x15dc20245f586e6 0x13241b985f50e1f 0x136426583db0cc2) (w 0xbd424284d10502 0xd6438080fa8beb 0x13641d282ed0b9a 0x1d0c1dd84d50caa))) (q (q (w 0x1d1c264849f080e 0xa0416e81e509a6 0x132c24286610bea 0xc0c33484d48cab) (w 0x127c2fa82810caa 0xf8c26547018b06 0x195418184d50e02 0x1d0a140c5f50502)) (q (w 0xbd414087190aee 0x79616e81e48503 0x179a140c5c50501 0x19ac26545f586ee) (w 0xa0417286348cab 0x12142fa84ce85cb 0xb9426b84cb0e8e 0x18c608a86308beb)))) (q (q (q (w 0x18c22fac5c50be9 0x1352318c4b302de 0x19c231ac4d70926 0xf6c20386c90c62) (w 0x9fc0db463189b2 0x5240a3811302b2 0xc643a48373080e 0x12cc0ba85bf01fa)) (q (w 0xbb431a86310baa 0x2cc33084cb044a 0xdcc17285f50502 0x134426c84c9090a) (w 0x15ec32a41b785ea 0xb942ba84d50b06 0x160e0bb800e84ff 0x178e1cb82210bc5))) (q (q (w 0x3642f181130365 0x19c41ee84b302de 0xc0c26584d90e5e 0x17d4140840704fe) (w 0x156a0b7c1b705ca 0xbd40b741b781ba 0xeec1dc84a682df 0x9fc37384ac84ff)) (q (w 0xb9630f808e8503 0xfa428645e38502 0x10141f4c6e50982 0x148a2fac281042e) (w 0xf8428842b18562 0x1cc22f1c5e307b2 0x18c60e181d1025a 0x17d42f1863588ee))))) (q (q (q (q (w 0xac22f1c08f02de 0x144407f82fd0626 0x103c25885090a32 0x1a740d08281042e) (w 0xa06047816f0bc6 0x1c6a158c3e905c9 0xbb4172c3a50e7e 0x12c40d085690aa2)) (q (w 0xecc1dd84af0952 0xa04187816f0562 0xeec252431387d2 0x1cc2189c3130562) (w 0x7440ac81450226 0x85c27581c100ba 0x85c18986730bc7 0x15422fac16f011e))) (q (q (w 0x12c40d0856905ca 0x17d41d983bb095e 0x178c1f0830f0cfe 0xa041898631011e) (w 0x16840e642e582de 0x17406c81b1037e 0xedc28b84fb0342 0xfa426081150562)) (q (w 0x12b4047821702de 0x18d4172850d09de 0x14520d8c16f05ca 0x103c20a869d03ca) (w 0x6c60d882810612 0x10120f2c2170e65 0xedc25242818a82 0x5a40e942b189fa)))) (q (q (q (w 0xaf415780d085cb 0xf862af816e8627 0x71c0f2c47903c9 0x5bc172816903a2) (w 0xb9434e43e9811e 0x91a172c16f07d2 0x5ba03cc07f00f2 0x103c28a407f892a)) (q (w 0x71c0e743e9882a 0x3d40c1843a882b 0x3b406b8183828e 0xcf40f681ef05de) (w 0x5ec1cf4495842e 0x29405182bb0762 0x35c07e80e7064a 0x15042038183028e))) (q (q (w 0x4dc31b861f092a 0x56420a81cb02ce 0x14f41f482170cb6 0x23c0b7807f03ca) (w 0x1fe17283e90362 0x10120d8c67d02dd 0xedc28d41cb8a7e 0x6c403f41e58962)) (q (w 0x112437d844a8363 0x85c29f818307d2 0x4b40dd80d70c6e 0x19ec0ac81c102ce) (w 0x1fc047816f080e 0x17425b407f8362 0x1fc0cd855e8307 0x5642a1407f82de))))))))) (q (q (q (q (q (q (q (q (w 0xd8413d85988363 0x174127427b880e 0x1664131822108de 0x744203865b0a62) (w 0xf7c28c424f82da 0xf6426042e587ca 0x742172c2e5098a 0x1fc047824f04f6)) (q (w 0x93e0b7816902de 0x5a40e881c708dd 0x5bc047824f06f2 0x8dc0148278849f) (w 0x22a13dc0870102 0xf403a80130d6e 0x74409d859904f6 0x5bc127807f080e))) (q (q (w 0xf660e3843684f7 0x5bc13d83e583a2 0x1056381808e84f7 0x175424e83b70985) (w 0x10540f282b105da 0x1c2411085910aae 0x5bc1f0824f0342 0x93e03f840704f6)) (q (w 0x163213dc1c303a1 0xd8439880df072e 0x68420381c10242 0x1fc0b4827b01f2) (w 0x1c2207cc24f02de 0x7040e6812101be 0x5bc03f84070692 0x93436d4349849e)))) (q (q (q (w 0x940fa872304d2 0x8e405880f1018e 0x77c118800f0216 0x1cc42bc80710442) (w 0x4e40b3870901b6 0x9ec1d48121026e 0xd240e08407065a 0x1fc047824f01f2)) (q (w 0x1c240e8407182de 0x1c4203812101be 0x93c0b7807f0382 0x1c40cd855c80e3) (w 0x1c40cd81cf02de 0x70437b407182de 0x1c617a807080ff 0x31e25583b70a25))) (q (q (w 0x147a06fc1670869 0x37c0e840f987ce 0x114a0b7c14300e2 0x50c038824f838e) (w 0x1c422b416f82de 0x5be0b7814304d3 0x71c0e6813701dd 0xea611c80448693)) (q (w 0xf8626280d909fd 0x130a1f3c23d05dd 0xc2a20ac4bb076a 0x141224ac0b5016e) (w 0x145a252c3b3076a 0x8bc24144c18772 0x9ac1d586248907 0x1304283426b83fe))))) (q (q (q (q (w 0x129620283ab894a 0x1732260c54b08b5 0xb2a277c35b05da 0x77c29a44fb83fe) (w 0xb94202450584c2 0x143624684348a0f 0x66c229855f0336 0xeac283419b8abe)) (q (w 0x14660e3857e8a0f 0x1bd203bc01300ed 0xfbc2f5451f87de 0xd8e1f883628a63) (w 0x115a133c41304cd 0xfc432e40df81be 0x5161bc81448827 0xa1229ac3730b45))) (q (q (w 0xbd4135428587c6 0xc0c1f6839a84d7 0x150e207871087c7 0x1576343801d0b09) (w 0x11222bfc1e10735 0x5cc0074585822a 0x140c1ba84ec8b43 0x168e202851d8a3a)) (q (w 0xfc409386cd0369 0x178e17984268b9b 0x12922f5c1c70ac9 0x76c33844a589ee) (w 0x7740f585c88beb 0x129621384a48c3f 0x17ca318c15b0399 0x4bc0e846358b8e)))) (q (q (q (w 0x6be36f81ae8c6f 0x2dc05a818d0dc5 0x79c0f0861e8cab 0x187e02f86fc83cf) (w 0x196e22e836908c1 0x134c26c832b09a9 0x17042fa432b899e 0x10122e0c17507de)) (q (w 0xcfc25245e38bc6 0x4e4346433f8bba 0x4a4117806902a6 0x118c32d84c0894b) (w 0xed426744c18756 0x82610485e30bbb 0x16e2260c4c10336 0x11aa086c0ad021a))) (q (q (w 0x16e62ad85c101ba 0xb941d585250809 0x66c19542e5867e 0xbfc2c481f28657) (w 0x147425281f90b0e 0x79c1838507084e 0x130405982cf0596 0x824172833f0656)) (q (w 0x36c0db41e78336 0x16840dc41b788d6 0xb9603085c28413 0x132a195c0a30199) (w 0x5cc0de433f87d6 0xcfc25941bd824e 0x132c32684c8867f 0xa4041442789a2)))))) (q (q (q (q (q (w 0x7cc2f48526894b 0x130617f800d0a5a 0x79e0cd81e709ad 0xa4c0f7829b0d71) (w 0x133c1b784d08537 0x149602186148a0f 0x3a293c05f0831 0x6f4093835703be)) (q (w 0xa6c2f641bd87e2 0xa6e1b0857c83bf 0xd5e25d8375096d 0x132a2bec09b0d75) (w 0x23c26783770e8a 0x16e21d5c3ab0336 0x1012086c457021a 0xddc2c3c3b5067e))) (q (q (w 0xb922c4c19b099e 0x4342c445a184e6 0x4361d5819b011e 0x149a1d5c5c705dd) (w 0x149e0cd843f0236 0x134426c82fd0b6d 0xa0c27b83b509aa 0x133c0de81730142)) (q (w 0x115c2ad80a3015a 0x161a0b9c30708d6 0x125c26041bd8336 0x141c1ba84c900ce) (w 0x115c2ad843f037a 0x434267852702e6 0xe020b9c19b03ce 0xbbc0f6823d0676)))) (q (q (q (w 0x1bb4028813d01d2 0x5cc0bb80a1051e 0x149c2ad80ad0146 0x115c21f846b02ca) (w 0x2b60f3810d0336 0x47426480670831 0xcfc2f3850706ea 0x2b421f84cf036e)) (q (w 0x2b60f3810d0336 0x2b6056819b09ad 0x1572086c11902ad 0xf412f4173800a) (w 0x6f60ad84f0836f 0x5dc0f3c2910745 0x7840ee82c2851f 0x83e10782068677))) (q (q (w 0x8a42b1830b0c19 0x15242de422983fe 0xe060d183d4867f 0x16ca092c12508d9) (w 0x10660f181e1001a 0x13fa24bc3b70951 0x130628884f301f2 0x13c61b3836b0a15)) (q (w 0xb2a0a2c1150289 0x13fa283c01d0032 0x149e28884f30dc2 0x144e205840d0a25) (w 0x186a2a4c3b70c89 0xef4322455d8506 0x134437084ca8b0f 0xfb42c4c2eb0992))))) (q (q (q (q (w 0x16e637084d08b6f 0x1112221c48d0885 0x1122222c6e1091a 0xbac2218445091a) (w 0x110e2db82f107da 0x111622183ef0965 0xbc4222848d0879 0x1012221c3ef0886)) (q (w 0x125c28744458562 0x143e37084f8892f 0x6b611281ad01f1 0x7a60f581e905dd) (w 0xbba2dbc4430811 0x14222e0c1ed03de 0x15722e1c4f30b0e 0xdc4268455d85d6))) (q (q (w 0x18c2c145e38992 0xbac2dc4583832e 0x34c00b82068b73 0x90c1d545e98596) (w 0x1ac2132c2650606 0xe7c0bb800f00c6 0x187c177829d054e 0x17a21d5c1650b26)) (q (w 0xeac0cf80b300e2 0x2340fb81d88bd3 0xbec194817b0622 0xa9c2e383cd073e) (w 0xeac2c982ef052a 0xa0c307807102ca 0xbac2ea861b0446 0x17040d585570712)))) (q (q (q (w 0x127a0ecc44304ca 0x135c0ec83bd0bd2 0x133c21f84570c0a 0x17142e084cd0992) (w 0x766221858904ca 0x132a0fbc23d0c91 0xdd426741d983b2 0x162413281d90992)) (q (w 0xbec31a41d98886 0x197c32c83e68447 0x76428c82f08623 0xeae11e84de83b3) (w 0xf9e00280970e51 0x5b41c381d30921 0x74e1228243047a 0xe7c248c3e702f5))) (q (q (w 0xeac177829d054e 0x76426c44df8336 0x130617584c08b27 0x110c260826509bd) (w 0x76427f80d90b82 0x124226fc1ab0b26 0xa74153839f0c82 0xbbc0e984508923)) (q (w 0x137c26082650922 0x76427f80d90b26 0x7660d584430b82 0xd9e1b384f109d5) (w 0x13aa248c6e1092d 0x143a260c4ed0c7e 0x19b428544df8c0e 0x6ac2ab84c109be))))))) (q (q (q (q (q (q (w 0x66c07144c186ce 0x6b61ad81ac89bf 0x130426f819b0921 0x12462c481d905d6) (w 0x13e4336819b0561 0x162424884c189ce 0x12460ec81ab0aae 0x6ac2ab85dd0b45)) (q (w 0x110c13284d70a26 0x180a26fc49103b2 0x9942d144ed8a3a 0x76428984430922) (w 0x23a278c1ab0aae 0x66c2a044ff8bd6 0x110c26f826509e2 0xd9c30144918922))) (q (q (w 0x13b4221826503b2 0x6b426844df83b2 0x143a0d6c4c909a6 0x6b426484d1078a) (w 0x155c22182eb04ca 0x137c20181d90356 0x13a41de84a2835b 0x14041de84a88947)) (q (w 0x13a604b86228953 0xb22276c19f0d89 0x1a140948207092a 0xd541a7808f0726) (w 0x8e42ae860f02de 0x110c15382ef0486 0x16f42e081ab0aae 0x133c1de849f0b72)))) (q (q (q (w 0x137c0d685c10992 0x134a0d6c49103b2 0x7640d68393881a 0x17ac0388434835b) (w 0xbc42db81d9891a 0xef425541ad835a 0x6b426544958a06 0x73c0d080de835b)) (q (w 0x12440d681c703a2 0x6b626c80df85e2 0x6b4178848d08a1 0x16d428e40df81be) (w 0x171430284ce835b 0x185c24a449189ae 0x19b423044ab881e 0x6b424884ca88c3))) (q (q (w 0x1c42f5858904ca 0x110c24382f105c2 0x16dc17782430b82 0xe6a0d6c0df0546) (w 0x197c1be81db078e 0x185c370850a86fb 0x90c1be845908b6 0xabc24382a305de)) (q (w 0x6b416e82eb059e 0x103c22180df0b6e 0x6b416e845686fb 0x1c5c349449181be) (w 0x16540ac8163011e 0x8640c941d383a6 0x12ac230419d833a 0x12440e9819d08b2))))) (q (q (q (q (w 0x9941a783550226 0x90c0d682dd06fa 0x170417784870c32 0x110c17585b7056e) (w 0xa8c16781ab0aae 0x16d428a419d81be 0x99428483b50cda 0x110c175851b0a4e)) (q (w 0x121c27981ab0aae 0xa8c17782430b82 0x118a0d6c19d01be 0x37c0ce81ad05ba) (w 0x6760fe853a81bf 0xb1c2d980970745 0x28c05780ce835b 0x7f61f5861a83a7))) (q (q (w 0x116a10cc05f0ab5 0x1a2c1cd42b780e2 0xdf60ed84a90946 0x14c206fc1e901bd) (w 0x147414043eb8762 0x14442e184b08923 0x133c2d3849e8957 0x197c17044df8cc2)) (q (w 0x9ba278c5c10546 0x19542c1426f85a2 0x40c0c881550d4a 0x7dc16a419182ca) (w 0x12742a484c30622 0x171421e81650322 0x64606f84b7097a 0x3a1fcc10507f1)))) (q (q (q (w 0x714137450181b6 0x5941fc850b8aaa 0x110c1788191087e 0x2dc2df41918996) (w 0xfc2804107820e 0x41c0e286c70666 0xbbc11e84f08667 0xc4618882a305ba)) (q (w 0x171404782170e1d 0x12cc19981910a7e 0xc4406f82f10886 0x17041d582ee8323) (w 0x6440ed84430b8e 0xbbc0af81f68623 0x110c0c881db0b8e 0xeae06f84b28667))) (q (q (w 0x127a251c4a30809 0x132426784d10b0e 0x175a278c1910b8a 0x13c429882490792) (w 0xccc1d582ef047a 0x6440ed85c70622 0xbc428c84cb0886 0x92620784f28323)) (q (w 0x75c14182230ca1 0x12dc25e84c5097e 0x18ac0dc422385d6 0x41419e85708623) (w 0x9bc06d830a8667 0x71419984f185a2 0x1a642f942238446 0x88e20482230b8e)))))) (q (q (q (q (q (w 0x16da199c2bd0b7d 0x1704111826984d2 0x110c06f82f10322 0x3dc01880f88447) (w 0xd1c08b842f0836 0x12fc112835b0ba6 0xd9c25b84bd098a 0x432018c143061e)) (q (w 0x81408282c90032 0x4340e284f0821b 0xe640e28310821b 0x436175810d0506) (w 0x504188c15d087d 0x90c12281c50232 0xe24018810d05aa 0x414193410d85d6))) (q (q (w 0x140413744f1840a 0x13c4285426f85a2 0xe241758031021a 0x88c0c8853f01be) (w 0x117a018c44305e2 0xc413440f981f2 0x6ec08f85448063 0x192a086c5550372)) (q (w 0xc42654223891e 0x130c2a4849c8063 0x9a62c884b7097a 0x3da086c1c30219) (w 0xa4420d84b5005e 0x171c2f984f1085e 0x174c1a382fb022e 0x131425f822506b6)))) (q (q (q (w 0xd9c1c484b7097a 0xc92017c143061e 0x9bc1028105067a 0x9a2017c02f0386) (w 0x64408680f78336 0xbc4018844301be 0xa8c05882e0821b 0x18aa08bc021059a)) (q (w 0x45c14182eb0a7e 0x18920a1c5c1040a 0x70c0a181b90732 0x45c22180df01ee) (w 0xc417885c1040a 0x107a08bc10d0322 0x41c08b814380e2 0xbc07b81c3021a))) (q (q (w 0xbc406f84430b82 0x130401881910a7e 0xbe01881910a7e 0xf140df86f10879) (w 0x12dc0c185d081ef 0x12fc11280f7011e 0x3de25b84bd098a 0x6ea086c6ab08b1)) (q (w 0x74407c80d7025a 0x1aac0e182eb021a 0x3de17580f701f3 0x12e4086c6ab08b5) (w 0x110c018802f01ee 0xbe0c882f101be 0xc625e81d70989 0xa0207bc2eb096e))))) (q (q (q (q (w 0x14fc06f80f707d6 0xa0c0c8859106ce 0x76c22185c70be6 0xed433640f7805e) (w 0x139c27c84fd09ea 0xbc0c8853f01ee 0x10342c3849c81ef 0x12fc25d84b30336)) (q (w 0x45e25b84bd098a 0x128a0c1c39309b1 0xdf20dcc18306ce 0x12541ad86110a7e) (w 0x75e0c1853f0c8a 0x19b2134c4a908c1 0x142428a84b1077a 0x14fc16e826903ae))) (q (q (w 0xb46254854a83af 0x183c25582830c8e 0x60c2e0836703ae 0xbc07b84430372) (w 0x75e175853f0322 0xb44322859f0929 0xb462de83a506ce 0x19141cd824b0929)) (q (w 0xb4416e82af04d2 0x60c2e081d709b2 0x3dc22181db0372 0xbac29f8191005e) (w 0x172c14182228307 0x64408b818302ea 0xbc0ed80df0a7e 0x37c08b80f90886)))) (q (q (q (w 0x110c017819105e2 0x434265402f81ee 0x37c07b802f0972 0x1054202402f85e2) (w 0xbc221826506ae 0x1314261840b0aae 0x8e42b940f781be 0x15ec24840f98486)) (q (w 0x70c0da410d8e8e 0x147c14d810d02b6 0x3e4177829d054e 0xbc4221812704ca) (w 0x183a086c0f7005e 0xa0208bc29d0546 0x43404787170e8e 0x110c01782650d3a))) (q (q (w 0x70c0a182f28307 0x43407b82f10306 0x8e41b1410d805e 0x147a0c1c2ef0287) (w 0x60e0c1829d054e 0x3de07b810d005e 0xd5c25d86530939 0x19bc390410d898a)) (q (w 0xaa4153839f02f2 0x49c07c82ef053a 0x6e615386d88323 0x44c0fb81590a41) (w 0xbbc121823906aa 0x6e638b84c90372 0x6e430c836305a9 0xbc40c88071011e)))))))) (q (q (q (q (q (q (q (w 0x9942db810d0b82 0x37c01780f70886 0xb5415385bc8323 0x137a0dcc5c105de) (w 0x3e4346808f0226 0x14740dc82430472 0x3dc06f810d0322 0x3e6221802f04ca)) (q (w 0x12ec24e83bd0b9d 0x37c262855706ae 0x37e221802f04ca 0x37c28c81430371) (w 0x99407b82f101f2 0xeaa06fc443005e 0x66c06f802f0306 0x3de26580df81be))) (q (q (w 0x3dc17985eb056d 0x7a406f802f05e2 0x183c08b8694805f 0xeec28b40df805e) (w 0xecc25740f7876e 0x144207bc0f7095a 0x3a07cc4f306e2 0x2d60cb8685016a)) (q (w 0x15fa086c6d50ad9 0x5a41b2411383c6 0x5443828152822f 0x5ce00c81728287) (w 0x60e17a85070451 0xa4a0c8c04701d1 0x2dc1c54197853e 0x17412840b785ea)))) (q (q (q (w 0x75e17a825e8373 0x7a61f382f5058d 0x13ea111c13d01d9 0x121c06a424b85ea) (w 0x36407a426581d2 0x33c243808a84d3 0x113424684768547 0x1f407842a989aa)) (q (w 0xade02e80f480fb 0x1af2168c0610d41 0x32404542e18012 0x1c7a178c05301d2) (w 0x1224130432580be 0xd5e0818326868f 0xd8e0af85ff0871 0x127a1b2c32f0e6d))) (q (q (w 0x34218437d8b3a 0x8dc039438b8016 0x57c333434f869e 0xe6620387128727) (w 0x2221d5c2730705 0x6ea1e2c063004e 0x56c0da41bb8386 0xe4a0dac1190382)) (q (w 0x4e42e643938e2a 0xf5c12f43e7827a 0xfae1b9840487af 0x5260a485850879) (w 0x122a206c12d03a1 0x86c2d844158606 0x39a10dc0cd01a2 0x17c21f441b81b6))))) (q (q (q (q (w 0x110e20784e4885f 0x18e2226c2370d5d 0x66c235445f87e2 0x11de040843e88c3) (w 0x1834219822f0611 0x4ac2d484128867 0x49c369412b880e 0x101c31e802e8827)) (q (w 0x123e1da852e8913 0x97a248c36509c5 0x117a24ac261046e 0xde40dc445f8242) (w 0xb8600582e08373 0x153224ec33b0ac5 0xfbc13744a386d2 0x6760f6819c84df))) (q (q (w 0xe4a1f3c3e70825 0xcec307436586ca 0x8a617a82288727 0x7a2209c3770b4d) (w 0x10442f341e9813e 0x37e19d80de8953 0x1a341bf831906a5 0x5441b08439007a)) (q (w 0x128a21cc15f023a 0x104424744a3876a 0x7a604b81e88823 0x12a2205c40b0841) (w 0x141c007442186da 0x35c37c448f8076 0x6f2171c2e905c6 0x5bc04744a980be)))) (q (q (q (w 0x7cc08e823a8957 0x101c24883ff0606 0x1b5c0a943ff875a 0x12b609484918b56) (w 0xc0c14884f1001e 0xf8e203811307c6 0x23c17a829b0a39 0x101c347429b86f2)) (q (w 0x10543778670895f 0x101c365811d07ce 0xa6c257c303095e 0xa6e1bc808f05ea) (w 0xd521f1c3ff07c5 0x10e40af83830d6e 0x14741aac361023a 0xbd4203829b07c6))) (q (q (w 0xa6e1bc808f06d6 0xf8e26885eb08e5 0xa6c1b88379011e 0x6cc2f783f28537) (w 0x175414183430682 0xff420380d903fa 0x11ba0d9c2ed0802 0x57c26d8667038a)) (q (w 0xd040d984b68683 0x85c275808f01f2 0xa6c273840706ce 0x101c1aa40f985ea) (w 0x10520d9c0f905ea 0xbd40d9851d023a 0xc0c20384ad01f2 0x3e417a81b30a3a)))))) (q (q (q (q (q (w 0xd7c1a7863281f3 0x1c422c41b38476 0x3e617a829b01f2 0x114a10bc36100e5) (w 0x16a425780ef00e2 0x109409f8231027a 0xe6c15586130912 0xbd420380730516)) (q (w 0xb431d423183e2 0x54c0bd80710336 0x122c00185ab0256 0x9e409f81390266) (w 0x7a40f882f500e6 0xa940f7864f0462 0x3ac23541e9880e 0x1cc1b081e88463))) (q (q (w 0x7a620381f105ea 0x184c34e80f90501 0xa0620381e90a7e 0x81c00e80230901) (w 0x115c03880b30592 0x7bc17a82810336 0xa06203828b054a 0x3c352815f0459)) (q (w 0x184c0f5828f0206 0xa0403884f1080e 0x25c0d280d082bf 0x193c152815f0b66) (w 0xa2c1cd82ab0c26 0x3c20afc457080e 0x38607280e1006a 0xa6e21a848d08a5)))) (q (q (q (w 0x12240d3834908a5 0x15f41cd82ab0c26 0xa2c0af819b0b66 0xfdc23d41a7880e) (w 0x14fc34e86f1037e 0x17ac33f8071086e 0x184c0af81a700e2 0x101c145839b074a)) (q (w 0x154c137415f83d2 0x69e0d5854b08f6 0x150c0df826f08f1 0x5d407c81a703ca) (w 0x7ac07c84f1088a 0xe6c1d286130d3a 0xa040f4853f0516 0x101c327815f02ea))) (q (q (w 0x114c0e1841e834f 0x1c40d5c17508ae 0x193c309815f034e 0xedc202415f880e) (w 0x7a61e382c8834f 0x7840ee87370226 0x7a41cd41eb880e 0x1514368845283d3)) (q (w 0x5d405c81ab03d6 0xac067417582f2 0x1b4439383250357 0x1cdc18f85450582) (w 0x7ae16e842d00e2 0xc94393802b01a9 0x108a06ac0710da2 0x10ac26e855909de))))) (q (q (q (q (w 0x14fc0f583c901aa 0x10b40bc839b074a 0x1c41b283e705ba 0x6aa06ac40702ea) (w 0x151436883250152 0xb7406a81e1057a 0x5d4038815f085a 0x19dc18985f281ab)) (q (w 0x1b4408681b50152 0x1c40af84070016 0x2a437985448153 0x2a606a8175080e) (w 0x71407880510869 0x57c053848908a6 0x2a4278807102f2 0x139c34484f28153))) (q (q (w 0xf242b7842681ab 0xc7c38680d7073a 0x101c1d182830576 0x1052086c53f05ea) (w 0x43420385a90242 0x2a41ce870d0762 0x2a60af82f5080e 0x57409c827d048d)) (q (w 0x182408d80350cca 0x43639c869b01ca 0x6f40bac31102a5 0x36425b4179807a) (w 0x73421f41ab89ce 0x17c13e8247027a 0x18240bc8045029a 0x13e1938003009e)))) (q (q (q (w 0x1540a6c0e908a5 0x155c06a805d0292 0x364176803080ab 0xc602a83e108b6) (w 0x13c42ed804f001d 0xe741e48193021a 0x57c21681f3057a 0xaec193831f065e)) (q (w 0x101c1d181e10522 0x13e17a84890152 0x29c02a80310355 0x3e40278071011e) (w 0x64c08680fd0506 0x7cc15e839d0792 0xc7c197815f085a 0x78414882bb064e))) (q (q (w 0x122405484070746 0x73422b403185ea 0x474096812f00e2 0xe741e480310732) (w 0xc7c0af842d03e6 0x101c1d181e10576 0x8c2018c4070ce2 0x40c255404f827a)) (q (w 0xaec148817b064e 0x65202ac0a90062 0xc8419383c90582 0xad418d83d481ab) (w 0x4360f4831e81fb 0x3540c7818901fa 0x57c1d884070736 0x101c02a839b0062))))))) (q (q (q (q (q (q (w 0x436203810c81ab 0x68c0ad824f03a1 0x138423541098212 0x3f424481090a46) (w 0x8c207ec2b50636 0x5740a8812f081a 0xbd4244848100de 0x114c02b80e88213)) (q (w 0x3f4244810900e2 0x17cc21681f3021a 0x242be8093012e 0x35420c85b3000a) (w 0x101c054803100aa 0x16ac23b403182be 0x4cc09f81cd0916 0x874039813d0272))) (q (q (w 0xbd4203833903da 0x15635483c90062 0x1b5a04bc11d0285 0xc404b8407025a) (w 0x1ce4053814c8153 0x1c40af8489000a 0xb4042843481ab 0x1cc0f680d500ea)) (q (w 0x48c0988133069e 0x1c42038121025a 0x7441c0402d85ea 0x1b5c00582d5027a) (w 0xb4245823b06a2 0xbd402a80a900e2 0x484245402d880e 0xb41d887070256)))) (q (q (q (w 0x10fa016c15f05ea 0xd3c03981ed0bbe 0x66c09681310266 0xbd4016840700e2) (w 0xd442d4804e80ab 0x1c405380550916 0xa3c0af848905ea 0xb6016819b080e)) (q (w 0xb408e84910915 0x85a016c2f5080e 0xbd4203802d0366 0x13e0708230805b) (w 0x3a02ac3330b95 0x23c3528155003a 0xf2c16481dd02de 0xa3c0af839b0be6))) (q (q (w 0x1182039c195080e 0x122435280e509c2 0x57c0cf80a70956 0x1540ca8407051e) (w 0x2a610f8538810b 0x4c400980d584fa 0x1acc11a800f00c6 0x1c4352815502a2)) (q (w 0xaec04281a9066e 0xbd403981e1055e 0xb4018815f0912 0x654203828f0336) (w 0x163435980708027 0x3bc22940738352 0x544072812f0262 0x67c05384ab0d4a))))) (q (q (q (q (w 0x57c244801300e6 0x66c203828f0062 0x13a009c19500aa 0x4d40cd8489014e) (w 0x21601c80e480e7 0x1cc07ec31100e1 0xa3c0cd815f0026 0x13a009c055080e)) (q (w 0x544255404f8336 0x12240278135025e 0x57c14780a700aa 0x4e00980b3080e) (w 0x101c0c782bd0745 0x46c2178174809f 0x101c1478113001e 0x4c03881010336))) (q (q (w 0xe5410782c880ab 0x67c27682dd0aa2 0x1c408080550762 0x13c018815f05ea) (w 0x4e0cd84570026 0x101c0da871f087d 0x4e40ae80d4809f 0x20413e4055826e)) (q (w 0x50c09981310152 0x122417a836300aa 0x50c098847680ab 0x1542d783c90c62) (w 0x1420385b3055e 0x8d402787070762 0x6c01182f50006 0x42c0878007002a)))) (q (q (q (w 0x57c018802d0026 0x1541e486310622 0x1420385b3055e 0x8d402787070762) (w 0x5401182f50006 0x16bc0af802d000e 0x4c085810f0036 0x15f404240158062)) (q (w 0x54409781cc8047 0xb603881a102b6 0xec400a846b08a6 0x13e0af80130e0e) (w 0x1c1c1d8802d0a1a 0xb600a815f0026 0xa4407780930745 0x18c0a88219025e))) (q (q (w 0x8c244815d00a2 0x54240843f080e 0x79a00ac02d009e 0x10fa02ac0a70126) (w 0x8540414073805a 0xabc1c086c30672 0x1ce42be80230b66 0x54038802d0062)) (q (w 0x57c38383b104ee 0x14420380130832 0x154270804f00e6 0x101c027801500e2) (w 0x10d200ac15f0912 0x54011c45700fe 0x171433e83e8805b 0x1560ad8310809f)))))) (q (q (q (q (q (w 0xb403881190286 0x4e0098031002a 0x125a00ac0ed08d5 0xac40f280e30ca2) (w 0x6d4188402d818e 0x101c00981e30cce 0xc403880228063 0xb601684048047)) (q (w 0x8c0e081c508d5 0xabc16b862e8047 0xc0c04b4031880e 0x11c4367847480e7) (w 0x54418c837f07c6 0x114c03880730286 0x7440df812f027a 0x76421b847b02ce))) (q (q (w 0xc2a049c19b0026 0x14404880ed05c2 0x122421f846b07f2 0x24c038831103b6) (w 0x171401640978026 0x1994270402d8a7a 0xe4416480af017a 0x122416e8551079a)) (q (w 0xb4038801303c6 0x54418c831d06fe 0x25c097813d0392 0x3e417a81db0622) (w 0x24c011801305f6 0xc44039402d80e2 0x24c0098071005a 0x52016c09308ae)))) (q (q (q (w 0xc440a88131025e 0x159c2408177010a 0x2cc03884890206 0xc40f7872880e7) (w 0x5dc1cf84ed0762 0x2cc17a84070522 0x24c016845700e6 0x57430f40318046)) (q (w 0x29e049843e812f 0x57404b86bf02a1 0x4740f18177014e 0x115c038807303b6) (w 0x8c009802d0126 0xc2c04b80a68153 0x1c405486850062 0xb422b807303b6))) (q (q (w 0x4e00980230126 0x74a011c0af0655 0x2bc050402d8a5a 0x1ce07080ea8063) (w 0x24e23483df08f5 0x7e429581b705bd 0x286051841a812f 0x3ca053c3a50e7d)) (q (w 0x162a054c063004e 0x11a2063c0b3033e 0x35636f84b901b2 0x8a2070c03d048d) (w 0x11942b0825f007a 0x14009868281c7 0xfbc009840881df 0xc0c1f6857c81e7))))) (q (q (w 0xa2c16b82c681f3 0x4c17941018026 0x42e009858e8213 0x102a086c22f08a9) (w 0x3cc2c7410f85da 0x103c28840f38aae 0xc03481248227 0x12429280448233)) (w 0x12603085e50456 0x4760bd8643073d 0x165c306837b07ad 0x12383fe)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2028466290842674116885172300431366),(9,1990879),(10,990897483755503756),(16,122060287918215),(17,828748653367812232),(22,7527145366723138576520),(23,16309264590),(24,7748434236364347834515),(36,8191291231262745960587),(37,869281050081263755),(39,1532033),(42,1450159),(53,932341341542989959),(56,14966702233),(57,8117414171427267051666),(59,14026924169),(60,71334740848004539675189385),(62,66498631664601462463430801),(63,12953542801),(66,102264984453263),(71,1425454),(72,990895282651816076),(73,12483526779),(74,127007485812883),(75,72845971941027068763455627),(80,6936818031167041331340),(83,9039467613148895076444),(84,6494042130202483630215),(86,9150621010532305518720),(90,7158160957199395111050),(91,118761148833927),(99,75264229494202588986794137),(106,12483526683),(111,8486502194534202065096),(112,71334740861516985543000203),(113,69823657410005444494672066),(119,1094501167113879699),(121,123),(123,136355683680375),(124,1094503917570711699),(125,1094504467595583690),(126,122608432849049),(128,133604958216342),(131,1094501715594895495),(132,1990891),(133,1826939),(134,8670969627573507973259),(135,563016481593196635),(137,15704531050),(139,9187564032779745771713),(140,8486434621845811880075),(142,619044982009619275260089516178),(145,72846304045479037058334897),(161,1035927981665935530),(162,3947959048583220944910),(183,1826863),(185,133055806300295),(190,6936818044912077586578),(193,8523368653385798639754),(194,435807790605486469834040868919),(197,133055471313042),(200,8117274542246028517515),(203,134706416476306),(205,1581239),(206,122059280818311),(211,576527830633791543),(214,619043470225159965367269277878),(215,702628616106106930),(216,797195961876471822),(220,43985767284783),(221,9224241334398605303962),(229,128651451351150),(233,972863841443668104),(234,999917877821104281),(235,114363102445710),(237,15705358563),(239,73148498588871348504903814),(251,132505983885488),(254,50583642456123),(257,8523395675534191108231),(259,1035941177416278150),(260,619028659481759492425294889094),(262,999920627405652118),(268,7084337934513338441862),(269,66800678679089828448092308),(273,1067474068503216268),(275,127007620407462),(278,1117024664487215270),(281,128656552321162),(282,128656686538890),(292,13825482830),(293,127008090218646),(298,8191327261709301309643),(300,9187577545775973195927),(302,72543740526655808182812814),(306,4239503983514822519702188402507912),(307,66526628143177),(308,50031738667022),(309,9150675063626660593871),(314,1085484072456175761),(315,1121528812595069073),(317,106115422879901),(319,126456051982451),(322,2332724720236450689190755142156294),(324,4206317070399232958482),(329,133055135768722),(332,1040453574210011271),(333,1581208),(337,4482892896340643333590559902236808),(340,1982578),(342,73752592536779443454320793),(347,43433863626774),(354,8191300236812263563411),(360,7674777866107433869448),(362,136903761952962),(364,136905439699145),(368,96768768565387),(369,56825306430097740159139914),(370,8670969628123867521163),(376,4462667441652123926058495919726737),(383,122060086124691),(384,999920627405693078),(386,8375353294700285845542),(387,16242229475),(388,16242262243),(392,12886352047),(402,102816082436235),(406,1058449279075721355),(408,74962367014719950362837190),(410,116009685147786),(413,14899937475),(415,75264561576132710787383496),(419,8634076139426088599690),(421,1130528314731618442),(426,1126032413766041775),(427,1040455772025577647),(430,129207784521915),(446,7084369442662594863130),(450,1085481869942857870),(453,13087408262),(454,36876591447815424003498039),(457,8486502191785020342472),(459,1094503917571096746),(468,66800715464475091397607563),(469,1085497266461343889),(480,132504104665233),(482,7674638264415126954119),(487,7969898747490334834833),(492,12953559184),(498,12953452688),(500,1966209),(501,576527830432440367),(508,1040428282691068039),(517,563016481593196636),(518,12953551019),(520,67078330392679),(521,463901001343385614),(523,869281050081263756),(526,1035908187906162790),(528,549505682576826415),(531,8634004073580612698138),(532,85771705991302),(533,1053922586415644778),(536,80274013634694),(537,8929264576999940276363),(544,1121529363693281496),(545,1597569),(550,1126029113486319786),(559,132506923581627),(566,8486322025257252274310),(571,864787895008985224),(572,136351656935543),(574,9187568552323835470040),(576,11745411214),(577,8670969627573507727499),(579,121510599205058),(582,12953297041),(583,8191327252910657650831),(585,68727597850734),(586,999912930488664206),(588,1126003273486426259),(589,132506990543037),(590,999917877820973194),(592,819735405792378934),(593,544997684231585830),(594,7674750842310646415500),(596,106114617319563),(602,837749804301860922),(628,102266997989527),(635,16242262139),(639,12953296942),(642,8191331766408306016398),(643,122060287369351),(652,16174817437),(657,1121523865061171353),(660,8670969628123868012742),(662,119310703411353),(665,119311240405195),(666,481917598876090382),(667,954878033860771985),(671,1917051),(674,8965991420966902775942),(675,9261202387537900388491),(677,68727396483163),(679,68311392898444387619881006),(683,1523835),(685,105562915291270),(687,1581240),(688,127007553347786),(690,12953551023),(691,1040432131183337622),(692,136905573728409),(693,563016481593065532),(698,136355683762295),(699,136352328237175),(700,1094504467595583658),(704,1040432130981970062),(711,1982587),(716,137454725710013),(717,131955691233424),(718,517946946456313882),(720,8892389111500119351435),(722,8228094636420488208523),(726,463901001410535438),(727,12685009038),(733,1121529363693240532),(734,9187577558973267247304),(738,1572993),(740,74961592125354319019557047),(748,73449327915570176676159622),(752,127007687565462),(753,128656686448751),(754,999913480378343563),(757,12953444509),(758,8486502188486216564870),(760,9224462011331243327658),(763,1121530461325639864),(764,127008090243279),(765,932325396946477102),(766,1040432681274695830),(768,616567892008640794358029500486),(771,563014832191553595),(773,8191286724913869807751),(774,127008761307302),(780,121510599155912),(782,8523413689381267292294),(783,1058442681200550027),(784,9150670554527931367600),(787,1130512370671730834),(788,563017029738184778),(790,1040455770549117063),(795,12953452715),(799,68727396507755),(802,576525630670856271),(811,8634076139976448901318),(817,1040453573807358087),(820,576527830231138359),(822,67078129066063),(826,105560297562187),(828,481935193277063238),(829,12953542832),(830,16174817467),(832,132506923630768),(835,122059884716167),(838,1062978720112394410),(840,1121528814205984944),(842,599232500440079157037668876488),(843,1089993170111594694),(845,111612913737874),(846,2031745),(847,132506990485680),(849,999917874935152787),(850,96768768655499),(851,1089973376754573478),(852,1099011915513610422),(853,1121502422637977753),(854,109411071762566),(857,130303940485286),(858,13087801478),(864,129204428857510),(878,128658296397871),(884,517946396499173414),(885,106662896787594),(891,12953550993),(893,576527830432489579),(895,932341891634380939),(901,1126002722589614219),(906,136905372786877),(910,128102769434758),(913,131955220668463),(914,4058765631409311236110),(917,9150449851752340373595),(918,584374197137547170310356443276),(922,1179771),(924,12483518599),(925,1085481320187043982),(926,8117490716677812420753),(928,1062978719844131005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1999266,get4 s1999266 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1999266 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x7f2092c49503e5 0x7fc092412b85da 0x4c2fc828b024b 0x4ce38a81428263) (w 0xd1a09fc3f10be1 0x5420a1c2610086 0x49c08181498622 0x9a426541278336)) (q (w 0x16405581270966 0x5360cd85670b02 0x131c0a681290169 0x1762094c19b0206) (w 0x40c0cd81510c5a 0x4b409c8578829b 0x5360948303029a 0x2404f85e100dd))) (q (q (w 0x1a9c0bf84e9000a 0x4a4081858102ba 0x1b040968127029a 0x1be0cd84850206) (w 0x8b41ab82570705 0x178c20241278206 0xc2427b85c5024e 0x49e0cd848500de)) (q (w 0x1344264867504a5 0x12141ab81f500de 0x1bec2a741298336 0x17140c08127077e) (w 0xc2427b84d1061e 0x4a2093c19b00de 0x1acc09384030c1a 0xc2408180590296)))) (q (q (q (w 0x12040cd848500de 0x5240cd84850206 0x1be0cd84850206 0x1212093c19b087d) (w 0x4a6093819b02ba 0xfe42ad81770169 0x1bc09381290d4a 0x66c26384850206)) (q (w 0x25e0f7809680df 0x40e12682f705cd 0xaa2094c40f08c5 0x103c284414987de) (w 0x53620784508297 0x17140cd840f0961 0xfa40b485c482a3 0x1a740d0812882ab))) (q (q (w 0x4a60aa85c5039a 0x5340b6813d0755 0x4a42e2805d0492 0x3fc38a814a80bb) (w 0x5360a8869d0a6a 0x5340aac40f0989 0x44c094805d009e 0x9541c9404f87d2)) (q (w 0xc1c09787410d1a 0xf241d6829f039a 0x1a441c1837f03e6 0xb540b483610d3e) (w 0x1762e28443009e 0x44e2e281690d01 0x8dc1f685990399 0x44c08b83af0792))))) (q (q (q (q (w 0x1740f885c502d2 0xaa202ec443009e 0x110c2fb41098212 0x4bc346823700ba) (w 0xd841c18691039a 0x45e2e28169009e 0x4a61fe83fb0609 0x1aa40aa86e90551)) (q (w 0x45c0cc812908be 0x1a44194814b01fe 0x1740b483610226 0x13c2e2819b02a2) (w 0x6ba027c69d07d2 0x4cc0e8405d82e2 0x17140b1869d0336 0x18dc1f4804f011e))) (q (q (w 0x13c04785c502c6 0x44e202804f87d2 0xaa208bc04f0c89 0x1bc26740ef81de) (w 0x13c0e5412982de 0x52e02786688267 0xaa20a6c04f034d 0xfb415441518742)) (q (w 0x57e18182a882ab 0xc220b1c5450551 0xe24149416f8712 0x5de02783c282eb) (w 0xaa20bcc28b0551 0xe3c154417f8522 0x62602783f48303 0xaa20c7c04f05f1)))) (q (q (q (w 0xe242ba4193875a 0x68e1c485ba832b 0x11f20d3c3890d2d 0x3ec15441a98712) (w 0x6ae19882a881f7 0x11020d7c38905b1 0xe5c15441b38712 0x6de1c4826a836b)) (q (w 0x77a0b9c38902e5 0x13c05641bd8712 0x3de1c480f6815b 0xaa2017c02f0551) (w 0x6b41544107820e 0x7261c4833e835b 0x1a520e5c3890be1 0xe242c741cd8712))) (q (q (w 0x62e1c4818a83b3 0x65a0eec3890865 0x13c1f541978712 0x4e00982a8809f) (w 0xaa207cc0f90551 0xe2409f411d823a 0x4c609882a8827f 0x68a080c1010551)) (q (w 0x44a0d1c2c7051a 0xdcc04741df83b2 0x24407280ec83c7 0x16e02d80f48123) (w 0x20a072c2670509 0x123424f40c98192 0x119a0f2c43b08ce 0x3dc01741e78bd6)))))) (q (q (q (q (q (w 0x7a636e811281ef 0xb20f5c0070d69 0xdb40a5402d801a 0x2c0068428841f) (w 0x1842ad4215800e 0x77210ec43f042f 0x96a10fc5bd04b2 0x982114c0610a6e)) (q (w 0x66c04c821705ea 0x85e09382b3016e 0xddc36e822f0839 0x7741138130845b) (w 0x2dc0f0800e8263 0x2b20eec0990566 0x9c4098829f0b7a 0x78412f853704e6))) (q (q (w 0x63415980b705ea 0x4c60ee812700c2 0x2b619c83d30159 0xbd4056821f036d) (w 0x5bc14f82b3016e 0x14dc139827102f2 0x4c417a81e104be 0x85c117812700c2)) (q (w 0x78415980b7001e 0x3a2056c2bf0132 0x8bc13080390066 0x10d405884370862) (w 0x69c14e82a10132 0xbd415982bf0212 0x2de0f086ea8067 0x5c425c86290989)))) (q (q (q (w 0x23c22e80ff030e 0xd2c1a6806b0c1a 0x8841dd81d907e2 0x2e400c82610812) (w 0x2b40f28099016e 0xafc0d381f1066a 0xa0c08482f50566 0xbd401984830156)) (q (w 0x89c0924033857e 0xacc07183350306 0x1ae17a81e1057e 0x48c03481430dfd) (w 0x2de0b782f50c3a 0x444034814308d9 0x2de17a849d016e 0x1bfa071c61d0221))) (q (q (w 0x644071846b02c2 0x18413080430082 0x7c32b80b70b36 0xcc0b780ad093a) (w 0x69c14e82a103e2 0x7e17a82b3057e 0x2de034814302ad 0x2dc071c1e9011d)) (q (w 0x9fc17a82bf0a7e 0xcc0b7801f0c1a 0xbf41c640b7815a 0x446215841d096a) (w 0x1282091c2f50c15 0x2dc11981230222 0x7c404c853f0506 0xbd415982bf034e))))) (q (q (q (q (w 0x5bc00f860d04fe 0x74205bc0ad0066 0x114c22b81c300fa 0x64058825b086a) (w 0x2640f08233001e 0x69c14e82a103e2 0xcc17a82b3057e 0x464071407d816e)) (q (w 0x183413f80b700fa 0x14fc056816f003e 0x13c224401f8066 0x50c0ad86fe809f) (w 0x13c047407d80d2 0x14dc027c43f00fa 0x5e4019853f05ea 0x1f60f082bf003e))) (q (q (w 0x8ac01b84a503e5 0x13c05bc0610452 0xcc29f82f500fa 0x78415f801f02f2) (w 0x2b404c80030172 0x1f629b80b6809f 0x6841e881810811 0x10fc02783b7089e)) (q (w 0xc05c81e500fa 0xbd4056809903c2 0x7c0bc82bf0566 0x10c40588434809f) (w 0x75a05bc04f0132 0x78405b8537057e 0x6ea071c01f02f2 0x45406b84b50292)))) (q (q (q (w 0x1074214841301ea 0x64247821d0856 0x2ac04780e300b2 0xacc17a809903c2) (w 0x5e4027806b0066 0x6605681e5003e 0x2dc00c8067068d 0xafc17a8033009e)) (q (w 0x70c206817c8033 0x17e408d846c803f 0x1a400c80030336 0xae416b85048067) (w 0x1a4019804f85ea 0x61c0b8843c8067 0x9fc22381e501fe 0x129c107850280cf))) (q (q (w 0x128c261406983b2 0xca40b88523097e 0x79407f8315030e 0x1a60cd827f00d2) (w 0x3c40b4803904b9 0x2f409b816701ce 0x542035c1cf03a2 0x5ec034815503b6)) (q (w 0x71c03540698336 0x66c00180b905ea 0xa9c05280e880d7 0x7d40fc806903e6) (w 0xbd40cd801f0586 0x1234033401f8bf2 0x2ac00f81bb035a 0x8ac020800b05ea))))))) (q (q (q (q (q (q (w 0x23c1168043006e 0x8bc0ed80b90066 0xc00c85f900d6 0x29420b401f8336) (w 0xdc00f809703e6 0x2c03580410456 0x66c00182f50172 0x151c033811c803f)) (q (w 0x3a413281c30ac2 0x23c005819b01ce 0x13a01bc04d0456 0x8ac11480370072) (w 0xb74061852d05ae 0x7c15c80bf018a 0x2c05580190066 0x7e0cd80030172))) (q (q (w 0x3b2019c175005d 0x157a01bc04d0752 0xc05c804b017a 0x77c01740418336) (w 0x71c0e780bd00e6 0x2e400f804101ba 0x54a021c19b0006 0x10c391808f02b6)) (q (w 0x7c0208039007e 0x68407b80728073 0x1040e380dd017a 0x66c00180b9003e) (w 0x14640e381cf0072 0x2c419d800e803f 0xe60f88032801f 0x662fc80190495)))) (q (q (q (w 0x158201fc3bb0025 0x822020c019090e 0x57c1ae4043865a 0x127c1dc81288097) (w 0x3ba01fc03f0026 0x1360bf82cd03f2 0x13e177829d0419 0x4fa021c3f10085)) (q (w 0x22a033c1c50242 0xc2034c26302b2 0x2400f403182fe 0x1ae1b88344803f) (w 0x44a04bc37d0965 0x123426c409986f2 0x44a056c45108f6 0x26404740b786ea))) (q (q (w 0x112c1b684fe8133 0x10fc05cc4370a32 0x9cc101855a817b 0x2c401240c58b42) (w 0x4342ad8027020a 0xdb4047845703fe 0x17ec05e80c509a6 0x2f406284d306da)) (q (w 0x18e0318218804b 0x134c0b2861f0ab5 0xde404780bd06d6 0x5941fc80250992) (w 0xde41b5808f09a6 0x9605e80250992 0x12cc17f803f0c0d 0x2f626c836b08ae))))) (q (q (q (q (w 0x156a062c14b03c9 0x115c04383c5008e 0x18e21f806308d6 0x7940cd81eb0169) (w 0x38e1d98112816b 0x36626580d90965 0x3be03884070931 0x10fc2ad815d0151)) (q (w 0x72a054c07108d6 0x101c054819b081a 0x10da077c0ef0026 0x3bc2d2846b00fe) (w 0xfc089407f80e2 0x42c0b284d306d6 0x159421f82f50992 0x19b4269403f80e2))) (q (q (w 0x10fc028846a81df 0x69207bc0710aca 0x81c26985670352 0xbbc10d82c9017a) (w 0xbd426480130a5a 0x39c04d809d000a 0xfc05782a30052 0x3dc048843f0146)) (q (w 0x11ac054800d00fe 0x2d205ec0710aca 0x134c0a7836b0296 0x8f40fb8141010e) (w 0x24404d80bd0486 0x2a405180f701ce 0xbd4264810b0026 0x1c42b2843f08d6)))) (q (q (q (w 0x7ca03fc03f00fe 0x5411e8029014a 0xb84031847701ce 0x2c004804700be) (w 0x11ac21f803f00fe 0x54a005c0710aca 0x10fc02f800b025e 0x1c421f815d00e2)) (q (w 0x18e2ce81e4807f 0xfc0e384a9086d 0x11a201fc00b00e2 0x6fc33d81c700ba) (w 0x1c402a819b03ce 0x42c00580fd00bb 0x126c077407f8026 0x16bc09e83b300ee))) (q (q (w 0x8c06882dd09ae 0x1c405480af0146 0x17423584c9007e 0xbd4009810b0016) (w 0x134c1aa84d08047 0x38c264836b06e2 0x4c085800b00ba 0xfe20382f500e2)) (q (w 0xeec259812f0309 0x135c0cf81e5038a 0x1fc0118199007e 0x1c4005805d08d6) (w 0x115a005c10b0026 0x77a005c00b0536 0xe940c440138776 0x4e00981e48047)))))) (q (q (q (q (q (w 0x6fc23480d50b39 0x12340e0819b03ca 0x8c2b4403f8dee 0x18fc0cd84790342) (w 0x24c084847306b6 0x11d40df829b08f6 0x70401f86f7091a 0x35407a40238dee)) (q (w 0x2ac060808100b2 0xf0424d82750202 0x19f40b6803f042a 0x4f409d829b0046) (w 0xe2a011c48d0dee 0x7c218403f800e 0x8c21b829b015e 0x1ce409b827a80bb))) (q (q (w 0xb435682c480e3 0x1c4218809d00ae 0x2c07580f1006a 0x71c01184370536) (w 0xb2a01ac023086e 0xac00582db0422 0xae02e80230536 0x15e12e85e500d9)) (q (w 0x15a036c02307c9 0x19b427940578016 0x15c01781d90926 0x5a405c85650896) (w 0x9141db80e700da 0x14b42438619089e 0x33c0d083d905b6 0x79402e802b019a)))) (q (q (q (w 0xfc21b829b0336 0x1122015c0350046 0x10dc01780670c7e 0x4ca02bc1e5076e) (w 0x121c00582010a52 0x2c10082cb0a5a 0xdb41db80570162 0x1ce4355844b089e)) (q (w 0x56c0b480e7011e 0x71c0cd81e5026e 0x10dc01f8035015a 0x74414d802b0046) (w 0xae0118437038e 0x34c16580170e39 0x7c00740178016 0xb740d08523002e))) (q (q (w 0xa6c01580a30016 0x44a007c023086e 0x79422783b70e6a 0x8c05c800f0336) (w 0x2241208080801f 0x9c2838082802f 0x115c007843f0016 0x14421f401f801e)) (q (w 0x3c235800f003e 0x8d409c8246803f 0x1a1c0b980390212 0x22c00280030016) (w 0x14c013808300ca 0x10fc23580070a5a 0x3c22b801f001e 0x8e007843e803f))))) (q (q (q (q (w 0x3c011802708ad 0x5d40a48090804f 0x135c0cf81e48057 0xf6c31f8421077a) (w 0x1134268403588ae 0xc01580ad006a 0x8414c84cf000a 0x23c09a812d0482)) (q (w 0x7cc00b80d300aa 0x9d42698507033a 0x9c05880cf014a 0x7c003846b08ae) (w 0xe4007843f0016 0x2c0ce802103e6 0x33c0528537000a 0x11ac22b80270162))) (q (q (w 0x7c003800f087e 0x7409a80168043 0x115c010852d004e 0x760078007087e) (w 0x3c22b80b10599 0x155c208402b8016 0x9d426982dd09ae 0x10fc22b802105ae)) (q (w 0xd6007801f000e 0xc8c17d867500d5 0x4d400b801b067a 0x5d408484d106b6) (w 0x132416e8213004e 0xb5c13a84d30a6e 0x133c07980ad087e 0xac002801f006a)))) (q (q (q (w 0x1c010852d003a 0x18fa00bc00f08ae 0x41c26881e5076e 0x135c20884cf0096) (w 0x10fc13a84d305ba 0x8416b8533000e 0x5c22b80ad003e 0x62c3314017801e)) (q (w 0xf742088017099e 0x2c400280ad0996 0x9d426982dd09ae 0x10fc22b802105ae) (w 0x2c007801f000e 0x134411282e2802f 0xb3414181750096 0xf7420884cf040a))) (q (q (w 0x2c400280ad0996 0x134c29982dd09ae 0x14dc264800b04ea 0x90400b843f05ae) (w 0x11ac00f80070a5a 0x24400784570042 0x121c2968241002e 0x7c22b846b0042)) (q (w 0xe0078003000e 0x16023813501d9 0xde41288069028d 0x5e33c84d0800f) (w 0x115c16e814d09ad 0x2c0ea401b801e 0x8f435180e8803b 0x74c1e7807b03e6)))))))) (q (q (q (q (q (q (q (w 0x7e05180af0016 0x8604b81b900dd 0x81c01080f9002d 0x132c131800303ea) (w 0x3a416d80d90992 0x90424380f1037e 0x115c05181eb0a5a 0x274166800f08d6)) (q (w 0x14b4243824101d2 0x2c05780a3003e 0x7ac21f846b08ae 0x654336401f801e) (w 0x3c22b82dd0043 0xae0d58426804f 0xd626b8411099d 0xa0c2e485770cd9))) (q (q (w 0x2c01380350056 0x132413a84d301b2 0x115c16e82db087e 0x5a013c00f03d6) (w 0x1324265801781f6 0x9c0fa82070042 0xb74299852d047e 0x132422b826305b6)) (q (w 0x7ac21f827509a6 0x312010c00f0006 0x2c0ba82c70166 0x5c00784d306d6) (w 0x81c0f98237047e 0x115c13181f50416 0x10fc13a84c90996 0x3c001801f03d6)))) (q (q (q (w 0x4ac26c40178042 0xa0c00784cb0966 0x5c00580210586 0x2406f8072802f) (w 0x7e007846b0016 0x7c2ad828d0589 0x81c00e8097037e 0x7bc06c80030016)) (q (w 0x115c05282d703e2 0x200ec00f08d6 0x2ac14382d300b6 0x7f4173818f09ae) (w 0x2c17581a9009e 0x25a000c00f0996 0x7f414182c70166 0x3c25984570016))) (q (q (w 0x7c17684d8803f 0x3642658073037e 0x12cc000800f08d6 0x3c06c84cd08fe) (w 0x7e01285e28003 0x2c00e82ff0001 0xb5c14a81f10992 0x3c2358457014a)) (q (w 0x7c0c9872a8003 0x136415683930166 0xbc0bc810105fe 0x7c416b82790002) (w 0x11ac265801703de 0x98c007800b08ae 0x5e1b4854a8003 0xee40f280b30201))))) (q (q (q (q (w 0x5c26c401d877a 0x133c00e84cb09a6 0x14b400784570032 0x7ac13682730a6e) (w 0x40078457087e 0x23c0b286208003 0x44c1b4837709a6 0x135c1da80010046)) (q (w 0xb1a00bc00f099e 0xb42ad401d82fe 0x5c0f6802905a2 0x8c001800f08d6) (w 0x5e00784570002 0x133c26b83b5016d 0x3c00b84c9001e 0x1642d6808e802f))) (q (q (w 0x22c041815902ba 0x134a010c0470176 0x1cec26c85bd014e 0xb9416884d10052) (w 0x10fc235845700c2 0x2bc00e402385d6 0x2c01780230ab6 0x3c22b82dd0006)) (q (w 0x2c17f8276803b 0x94011855a804b 0xc00581af0392 0x115c16e81eb087e) (w 0x4a011c01d001e 0xb4009c1bd0166 0x37c1ba81ed0052 0x2c00e80230992)))) (q (q (q (w 0x133c21f846b0006 0x76007845705ba 0x4e001800b0025 0xbfc2f683cf0399) (w 0xdd400980af0146 0x11ac001800b0992 0x115c16e84cf087e 0x27439e4013801e)) (q (w 0x28c17f82c703e6 0x1802011c00b015e 0xb1c165819703ea 0x1ca012c3b90016) (w 0xbf401280bb026a 0xb4404384d106de 0x156c10e804705ca 0x2c00981af0046))) (q (q (w 0x7ac21f846b0006 0x7422b82dd099e 0x4e0008017001e 0x4e4052807903e5) (w 0x4d400280f10d36 0x11c16880870052 0x11ac22b855b043a 0x8a012c1eb087e)) (q (w 0x9e00580af009a 0xae09a8085010d 0xb602380730322 0x86059802103c9) (w 0x22c04180850009 0x8416582070422 0x156c0128047005a 0x2c00e8013004e)))))) (q (q (q (q (q (w 0x7ac21f846b0006 0x422b82dd099e 0x68a009c017001e 0x45c2688353062e) (w 0x159c0f281a50776 0x4d4097808700ea 0x34404e809f01ce 0xc00582c70596)) (q (w 0x2bc00480130002 0x3c26484cb0146 0x1d40b284d2802f 0x44c045808306d6) (w 0x5da00ec4c90196 0xecc16783870652 0x6e1b5801a8043 0x6c26981650041))) (q (q (w 0x10426485fd03ca 0x3c26b84d9074e 0x23c1bc84928037 0x135c1d9801d0036) (w 0x1324017801705ba 0x14c12182390082 0xc00781f309b2 0x2bc004800d0002)) (q (w 0x5e005801305fe 0xa2200ec2db079d 0xb9c1748345052e 0xdc4112824706b2) (w 0xc3c07c84d1046a 0x132c06b808d0012 0x43c26c40218992 0x40a012c00f06b2)))) (q (q (q (w 0x159c031402786f2 0x91c1108027011e 0x13240fa8021004a 0x12cc26584d7059a) (w 0x27404d8095037e 0x3a407882dd01ae 0x7cc00b80530046 0x34000800f003a)) (q (w 0x2c00982ff015e 0x11ac007843f0146 0x654089400d801e 0x31c0624017801e) (w 0xbc00f80170366 0x64007800b001a 0x19b426440178026 0xeec0098019001e))) (q (q (w 0x294016401d83ca 0x2c05982c702ea 0x156c21f846b0002 0x5c0078003001a) (w 0x3c00e84d2803f 0x214111401d803e 0x740b583850706 0x342ad80470002)) (q (w 0x3c21f846b0006 0x4d4043401d802e 0x3a40158072803f 0x342ad80470002) (w 0x3c21f846b0006 0x5142684021802e 0xf401d808f036a 0x20c0ac815d00b2))))) (q (q (q (q (w 0x12cc00080bb0116 0x11c00980190992 0x10fc001800d0ab6 0x3c2358021003a) (w 0x4f407080868033 0xb2c0fd81f3026a 0x2c19d80010032 0x342ad80470026)) (q (w 0x29400b843f0006 0x66007846b0042 0xa40f981390e59 0x540428083010e) (w 0x5c01080a50032 0x11ac21f855b008e 0xc007800b0676 0x32200bc00d0002))) (q (q (w 0x11ac00a80f1010a 0x6c04c4019887e 0x90c21f80c30196 0x10426482d703e6) (w 0xecc0f582db0c32 0x6e00782dd09ae 0xadc0728011000d 0xc340fa847f01b2)) (q (w 0x39c05f840b059a 0x16402f8085011e 0xbc019801b0106 0x186402084d90992) (w 0x4005801905d6 0x132c16d82d70026 0x11c16e84d703d6 0x11ac001800d0ab6)))) (q (q (q (w 0x1e0078017087e 0x46175856b09b1 0x11ac008800505e1 0x6c42684005887e) (w 0x1401781b505e2 0xec02f8085011e 0x402c821d007a 0xb6c0f984b30026)) (q (w 0xb7426b81eb05ae 0x11ac001800d0ab6 0x6fc0078017087e 0x11c003801f000e) (w 0x34235843f0ab6 0x115c0008003001e 0xc2000c557001e 0x156c0b180db0146))) (q (q (w 0x11ac22b80010006 0x52002c00f03d6 0x11410e802f038a 0x406e80090006) (w 0x10fc2358005008e 0x47c0024007801e 0x7e40f940098002 0xdc01780a500fa)) (q (w 0xf40e280ed01ce 0x3740238009000e 0x11ac22b8001000a 0x1600781eb087e) (w 0x78c26480590e49 0xc04024803703ea 0xbbc31384d1064a 0x2cc02184cb02ea))))))) (q (q (w 0x39c052817d0e16 0x156c06e811f01da 0x2c02881c50142 0x11ac22b80010006) (w 0x1400781eb087e 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h48 h79 h84 h86 h95 h107 h109 h112 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u80 := (R u16 Z777 16)
  have u14 := (R u48 (R u16 (R u15 Z781 15) 16) 48)
  have u12 := (R u48 (R u16 (R u15 Z784 15) 16) 48)
  have u8 := (R u48 (R u16 (R u15 Z786 15) 16) 48)
  have u32 := (R u48 (R u16 (R u15 Z787 15) 16) 48)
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
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s1999266 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u107 Z1790 107),(R u63 Z3238 63),(R (R u1 Z18 1) u2 2)⟩,⟨(R Z400 u80 80),(R Z2063 u112 112),Z4017,(R Z400 u80 80)⟩,⟨Z960,Z2513,Z4153,Z960⟩,⟨Z1341,(R Z2908 u119 119),Z1341,Z1341⟩⟩,⟨⟨(R u65 Z129 65),Z1852,Z3637,(R u65 Z129 65)⟩,⟨Z455,(R u98 Z2152 98),Z4037,Z455⟩,⟨(R u86 Z1058 86),(R (R Z2642 u119 119) u123 123),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1439,(R Z2962 u123 123),Z1439,Z1439⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1944 98),(R Z3905 u8 8),(R u65 Z238 65)⟩,⟨Z599,(R u107 Z2214 107),Z4062,Z599⟩,⟨(R u86 Z1126 86),Z2703,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u86 Z1528 86),Z3074,(R u86 Z1528 86),(R u86 Z1528 86)⟩⟩,⟨⟨Z330,(R Z2010 u119 119),(R Z3936 u12 12),Z330⟩,⟨(R (R Z667 u79 79) u109 109),(R Z2275 u112 112),Z4094,(R (R Z667 u79 79) u109 109)⟩,⟨Z1216,(R u86 Z2783 86),Z1216,Z1216⟩,⟨(R u98 (R u65 Z1694 65) 98),(R u63 Z3135 63),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1799,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u65 Z28 65)⟩,⟨(R Z404 u80 80),(R Z2088 u43 43),Z4021,(R Z404 u80 80)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2539 u81 81) u114 114),(R Z4157 u126 126),(R (R Z964 u81 81) u84 84)⟩,⟨Z1369,Z2912,Z1369,Z1369⟩⟩,⟨⟨Z185,Z1881,Z3704,Z185⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z2161 98),Z4045,(R (R Z510 u66 66) u90 90)⟩,⟨Z1065,Z2647,Z1065,Z1065⟩,⟨(R (R Z1446 u84 84) u90 90),Z2977,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩⟩,⟨⟨Z277,Z1958,(R Z3913 u8 8),Z277⟩,⟨Z606,(R (R u107 Z2220 107) u123 123),(R Z4067 u32 32),Z606⟩,⟨(R (R Z1155 u31 31) u151 151),Z2732,(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩,⟨(R (R Z1549 u90 90) u126 126),Z3112,(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩⟩,⟨⟨Z342,(R u48 Z2019 48),(R Z3945 u14 14),Z342⟩,⟨(R Z719 u80 80),(R (R Z2302 u47 47) u173 173),Z4108,(R Z719 u80 80)⟩,⟨(R u86 Z1223 86),(R u63 Z2811 63),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R u98 Z1731 98),(R u63 Z3139 63),(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u98 Z1829 98),(R u63 Z3269 63),(R u1 Z102 1)⟩,⟨(R u65 Z437 65),(R u107 Z2106 107),Z4028,(R u65 Z437 65)⟩,⟨(R Z969 u81 81),(R Z2615 u179 179),(R Z4161 u126 126),(R Z969 u81 81)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2946,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1900 u109 109),Z3823,(R u1 Z211 1)⟩,⟨(R u107 Z547 107),(R u107 Z2198 107),(R Z4049 u126 126),(R u107 Z547 107)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2679,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R (R Z1471 u31 31) u157 157),(R (R (R Z3017 u90 90) u114 114) u126 126),(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1983 u47 47) u167 167),(R (R Z3917 u8 8) u126 126),(R u86 Z287 86)⟩,⟨(R Z614 u80 80),(R u48 Z2235 48),(R Z4074 u32 32),(R Z614 u80 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2748 u119 119),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z3120 u123 123) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R Z350 u79 79),Z2044,(R (R Z3951 u14 14) u109 109),(R Z350 u79 79)⟩,⟨(R Z723 u80 80),(R (R (R Z2378 u109 109) u112 112) u126 126),Z4112,(R Z723 u80 80)⟩,⟨Z1248,(R u63 Z2820 63),Z1248,Z1248⟩,⟨(R u98 Z1739 98),(R u127 Z3165 127),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1839 98),Z3495,(R u65 Z125 65)⟩,⟨(R u65 Z447 65),(R u34 Z2125 34),Z4032,(R u65 Z447 65)⟩,⟨(R u86 Z1051 86),Z2624,(R Z4166 u126 126),(R u86 Z1051 86)⟩,⟨Z1394,Z2958,Z1394,Z1394⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1936 98),(R Z3900 u8 8),(R u65 Z231 65)⟩,⟨(R Z559 u79 79),(R u107 Z2205 107),(R Z4055 u109 109),(R Z559 u79 79)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R Z2696 u84 84) u114 114),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨(R Z1496 u95 95),(R u63 Z3029 63),(R Z1496 u95 95),(R Z1496 u95 95)⟩⟩,⟨⟨Z300,(R Z2005 u119 119),(R Z3928 u12 12),Z300⟩,⟨(R u15 Z634 15),(R u107 Z2257 107),(R (R Z4078 u32 32) u126 126),(R u15 Z634 15)⟩,⟨Z1182,Z2753,Z1182,Z1182⟩,⟨(R u34 (R u1 Z1668 1) 34),(R u63 Z3125 63),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z391,(R Z2058 u112 112),(R Z3959 u14 14),Z391⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R u48 (R Z2456 u47 47) 48) u176 176),(R Z4129 u109 109),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1280,(R u63 Z2826 63),Z1280,Z1280⟩,⟨(R u107 Z1777 107),(R Z3201 u190 190),(R u107 Z1777 107),(R u107 Z1777 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1791,(R u63 Z3241 63),(R u65 Z24 65)⟩,⟨(R Z401 u80 80),Z2064,Z4018,(R Z401 u80 80)⟩,⟨Z961,Z2525,Z4154,Z961⟩,⟨Z1361,(R (R Z2909 u119 119) u128 128),Z1361,Z1361⟩⟩,⟨⟨(R u65 Z130 65),Z1854,Z3639,(R u65 Z130 65)⟩,⟨Z486,(R u98 Z2154 98),Z4038,Z486⟩,⟨(R u86 Z1059 86),(R Z2644 u123 123),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z2964 u123 123),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1948 98),(R Z3906 u8 8),(R u65 Z239 65)⟩,⟨Z600,(R (R u107 Z2217 107) u123 123),Z4063,Z600⟩,⟨Z1129,Z2716,Z1129,Z1129⟩,⟨Z1529,(R Z3092 u188 188),Z1529,Z1529⟩⟩,⟨⟨Z332,Z2011,(R (R Z3939 u12 12) u126 126),Z332⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z2297 u47 47) u173 173),Z4096,(R (R Z668 u79 79) u109 109)⟩,⟨Z1217,(R u86 Z2789 86),Z1217,Z1217⟩,⟨(R u98 (R u65 Z1695 65) 98),(R u63 Z3136 63),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1826 98),(R u63 Z3265 63),(R u65 Z30 65)⟩,⟨(R Z405 u80 80),(R u107 Z2093 107),Z4022,(R Z405 u80 80)⟩,⟨(R (R Z965 u81 81) u84 84),(R u34 (R u18 Z2551 18) 34),Z4158,(R (R Z965 u81 81) u84 84)⟩,⟨Z1370,(R Z2933 u185 185),Z1370,Z1370⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1882,Z3756,(R (R Z190 u66 66) u84 84)⟩,⟨Z512,(R u98 Z2163 98),Z4046,Z512⟩,⟨Z1069,Z2652,Z1069,Z1069⟩,⟨Z1447,Z2978,Z1447,Z1447⟩⟩,⟨⟨(R u86 Z281 86),Z1959,(R Z3914 u8 8),(R u86 Z281 86)⟩,⟨Z611,(R (R u107 Z2221 107) u123 123),(R (R Z4069 u32 32) u109 109),Z611⟩,⟨Z1158,Z2743,Z1158,Z1158⟩,⟨Z1643,Z3113,Z1643,Z1643⟩⟩,⟨⟨Z345,Z2040,(R (R Z3946 u14 14) u32 32),Z345⟩,⟨(R Z720 u80 80),Z2329,Z4109,(R Z720 u80 80)⟩,⟨(R u86 Z1224 86),(R u63 Z2814 63),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u98 Z1732 98),(R u63 Z3140 63),(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1836 98),(R u63 (R u48 Z3270 48) 63),(R u65 Z115 65)⟩,⟨(R u65 Z440 65),(R Z2115 u109 109),Z4029,(R u65 Z440 65)⟩,⟨Z1023,(R Z2616 u179 179),Z4163,Z1023⟩,⟨(R (R Z1390 u95 95) u123 123),Z2947,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1903 u109 109),Z3866,(R u65 Z221 65)⟩,⟨(R u107 Z548 107),(R u107 Z2200 107),(R Z4050 u32 32),(R u107 Z548 107)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2681,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R (R Z1473 u31 31) u157 157),(R u63 Z3019 63),(R (R Z1473 u31 31) u157 157),(R (R Z1473 u31 31) u157 157)⟩⟩,⟨⟨Z288,(R (R Z1984 u47 47) u167 167),(R (R Z3918 u12 12) u14 14),Z288⟩,⟨(R Z616 u80 80),(R u48 Z2240 48),(R Z4075 u32 32),(R Z616 u80 80)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2749 u119 119),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z3121 u123 123),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R Z351 u79 79),Z2047,(R Z3956 u14 14),(R Z351 u79 79)⟩,⟨(R u16 (R u15 Z726 15) 16),(R (R (R Z2379 u109 109) u112 112) u126 126),(R Z4113 u126 126),(R u16 (R u15 Z726 15) 16)⟩,⟨Z1273,(R u63 Z2821 63),Z1273,Z1273⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z3198 u190 190),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1840 98),Z3525,(R u65 Z126 65)⟩,⟨(R u65 Z449 65),(R u98 Z2145 98),(R Z4033 u126 126),(R u65 Z449 65)⟩,⟨(R u86 Z1052 86),Z2630,(R Z4167 u126 126),(R u86 Z1052 86)⟩,⟨Z1426,(R Z2959 u123 123),Z1426,Z1426⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1937 98),(R Z3901 u8 8),(R u65 Z232 65)⟩,⟨Z593,(R u107 Z2207 107),Z4059,Z593⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z2697 u84 84) u114 114),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R Z1497 u95 95),(R u63 Z3031 63),(R Z1497 u95 95),(R Z1497 u95 95)⟩⟩,⟨⟨(R u15 Z318 15),(R Z2007 u119 119),(R (R Z3930 u12 12) u109 109),(R u15 Z318 15)⟩,⟨Z650,(R u107 Z2258 107),Z4080,Z650⟩,⟨(R u86 Z1210 86),Z2755,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R u63 Z3126 63),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z392,(R Z2059 u112 112),(R (R Z3960 u14 14) u126 126),Z392⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2488,(R Z4130 u109 109),(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2904,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u107 Z1780 107),(R u63 Z3233 63),(R u107 Z1780 107),(R u107 Z1780 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u107 Z1792 107),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),(R u65 Z25 65)⟩,⟨Z402,Z2070,(R Z4019 u32 32),Z402⟩,⟨Z962,(R (R Z2537 u81 81) u114 114),Z4155,Z962⟩,⟨(R (R Z1363 u31 31) u155 155),(R (R Z2910 u119 119) u128 128),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩⟩,⟨⟨Z139,Z1866,Z3697,Z139⟩,⟨Z498,(R u98 Z2157 98),(R Z4040 u109 109),Z498⟩,⟨Z1063,(R (R Z2645 u119 119) u123 123),Z1063,Z1063⟩,⟨(R (R Z1442 u84 84) u90 90),Z2965,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨Z244,(R u98 Z1949 98),(R (R Z3908 u8 8) u109 109),Z244⟩,⟨Z601,(R u107 Z2218 107),(R Z4064 u126 126),Z601⟩,⟨(R (R Z1153 u31 31) u151 151),(R Z2721 u181 181),(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨(R u86 Z1534 86),(R Z3093 u188 188),(R u86 Z1534 86),(R u86 Z1534 86)⟩⟩,⟨⟨Z333,(R u48 Z2013 48),(R Z3943 u14 14),Z333⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z2299 u47 47) u173 173),(R Z4102 u126 126),(R (R Z670 u79 79) u109 109)⟩,⟨Z1218,(R u86 Z2795 86),Z1218,Z1218⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u63 Z3137 63),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1827 98),(R u63 Z3266 63),(R u65 Z32 65)⟩,⟨Z406,(R u107 Z2094 107),(R Z4024 u109 109),Z406⟩,⟨(R (R Z966 u81 81) u84 84),(R u34 (R u18 Z2560 18) 34),Z4159,(R (R Z966 u81 81) u84 84)⟩,⟨Z1375,(R Z2938 u185 185),Z1375,Z1375⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1888,Z3773,(R (R Z191 u66 66) u84 84)⟩,⟨Z541,Z2166,Z4047,Z541⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2656,(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1455,Z2994,Z1455,Z1455⟩⟩,⟨⟨Z282,(R (R Z1979 u47 47) u167 167),(R Z3915 u8 8),Z282⟩,⟨(R Z612 u80 80),(R (R u107 Z2222 107) u123 123),(R Z4071 u32 32),(R Z612 u80 80)⟩,⟨Z1161,Z2746,Z1161,Z1161⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R Z3118 u123 123) u128 128),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R Z347 u79 79),Z2041,(R Z3948 u14 14),(R Z347 u79 79)⟩,⟨(R Z721 u80 80),(R u48 Z2332 48),Z4110,(R Z721 u80 80)⟩,⟨Z1228,(R u63 Z2815 63),Z1228,Z1228⟩,⟨(R u98 Z1735 98),(R u127 Z3161 127),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1837 98),(R u63 (R u48 Z3272 48) 63),(R u65 Z117 65)⟩,⟨(R u65 Z443 65),Z2117,Z4030,(R u65 Z443 65)⟩,⟨Z1038,(R Z2619 u179 179),(R Z4164 u126 126),Z1038⟩,⟨(R (R Z1392 u95 95) u123 123),Z2948,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1904 u109 109),(R (R Z3895 u8 8) u12 12),(R u65 Z225 65)⟩,⟨(R u107 Z554 107),(R u107 Z2201 107),Z4052,(R u107 Z554 107)⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2690,(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨(R Z1494 u95 95),(R u63 Z3023 63),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u86 Z289 86),Z1985,(R Z3922 u12 12),(R u86 Z289 86)⟩,⟨(R Z617 u80 80),(R u107 Z2252 107),(R Z4076 u32 32),(R Z617 u80 80)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2750 u119 119),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z3122 u123 123) u128 128),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩⟩,⟨⟨(R Z352 u79 79),Z2053,(R Z3957 u14 14),(R Z352 u79 79)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u127 (R u107 Z2425 107) 127),(R Z4127 u109 109),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1274,(R u63 Z2823 63),Z1274,Z1274⟩,⟨Z1746,(R Z3199 u190 190),Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1841 98),Z3613,(R u65 Z127 65)⟩,⟨(R u65 Z450 65),(R u98 Z2148 98),Z4034,(R u65 Z450 65)⟩,⟨(R u86 Z1053 86),Z2636,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1427,(R Z2960 u123 123),Z1427,Z1427⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1942 98),(R Z3902 u8 8),(R u65 Z233 65)⟩,⟨Z594,(R u107 Z2209 107),Z4060,Z594⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z2699 u84 84) u114 114),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R Z1499 u95 95),(R u63 Z3036 63),(R Z1499 u95 95),(R Z1499 u95 95)⟩⟩,⟨⟨(R u15 Z320 15),(R Z2008 u119 119),(R Z3934 u12 12),(R u15 Z320 15)⟩,⟨Z652,(R u107 Z2259 107),(R Z4084 u109 109),Z652⟩,⟨(R u86 Z1211 86),Z2761,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R u63 Z3127 63),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z395,(R Z2061 u112 112),Z3981,Z395⟩,⟨Z917,Z2499,(R Z4131 u109 109),Z917⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z2906 u119 119) u128 128),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u107 Z1781 107),(R u63 Z3234 63),(R u107 Z1781 107),(R u107 Z1781 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1795,(R u127 Z3255 127),(R u65 Z27 65)⟩,⟨(R Z403 u80 80),Z2083,Z4020,(R Z403 u80 80)⟩,⟨Z963,(R (R Z2538 u81 81) u114 114),Z4156,Z963⟩,⟨(R (R Z1367 u31 31) u155 155),(R Z2911 u128 128),(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩⟩,⟨⟨Z172,Z1867,Z3703,Z172⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z2160 98),Z4044,(R (R Z509 u66 66) u90 90)⟩,⟨Z1064,(R (R Z2646 u119 119) u123 123),Z1064,Z1064⟩,⟨(R (R Z1444 u84 84) u90 90),Z2966,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨Z275,Z1955,(R Z3912 u8 8),Z275⟩,⟨Z605,(R (R u107 Z2219 107) u123 123),(R Z4066 u32 32),Z605⟩,⟨(R (R Z1154 u31 31) u151 151),(R Z2724 u181 181),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨(R u86 Z1540 86),Z3111,(R u86 Z1540 86),(R u86 Z1540 86)⟩⟩,⟨⟨Z336,(R u48 Z2016 48),(R Z3944 u14 14),Z336⟩,⟨(R Z718 u80 80),(R (R Z2300 u47 47) u173 173),(R Z4104 u109 109),(R Z718 u80 80)⟩,⟨(R u86 Z1222 86),(R u63 Z2808 63),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u98 Z1730 98),(R u63 Z3138 63),(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u98 Z1828 98),(R u63 (R u48 Z3267 48) 63),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u1 Z424 1),Z2100,Z4026,(R u1 Z424 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z2594,Z4160,(R (R Z967 u81 81) u84 84)⟩,⟨Z1381,Z2944,Z1381,Z1381⟩⟩,⟨⟨Z194,Z1894,Z3774,Z194⟩,⟨(R u107 Z542 107),(R u107 Z2197 107),Z4048,(R u107 Z542 107)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2678,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R (R Z1470 u31 31) u157 157),(R (R (R Z3016 u90 90) u114 114) u126 126),(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z1982 u47 47) u167 167),(R Z3916 u8 8),(R u86 Z283 86)⟩,⟨(R Z613 u80 80),Z2223,(R Z4073 u32 32),(R Z613 u80 80)⟩,⟨Z1167,(R Z2747 u119 119),Z1167,Z1167⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z3119 u123 123) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R Z348 u79 79),Z2043,(R Z3949 u14 14),(R Z348 u79 79)⟩,⟨Z722,(R (R (R Z2376 u109 109) u112 112) u126 126),Z4111,Z722⟩,⟨Z1235,(R u63 Z2817 63),Z1235,Z1235⟩,⟨(R u98 Z1736 98),(R u127 Z3163 127),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1838 98),Z3317,(R u65 Z118 65)⟩,⟨(R u65 Z446 65),(R u34 Z2122 34),Z4031,(R u65 Z446 65)⟩,⟨(R Z1044 u22 22),Z2623,Z4165,(R Z1044 u22 22)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2955,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1932 98),(R (R Z3896 u8 8) u14 14),(R u65 Z227 65)⟩,⟨(R u107 Z558 107),(R u107 Z2203 107),Z4053,(R u107 Z558 107)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R (R Z2695 u84 84) u114 114),(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨(R Z1495 u95 95),(R u63 Z3025 63),(R Z1495 u95 95),(R Z1495 u95 95)⟩⟩,⟨⟨(R u86 Z293 86),Z1991,(R (R Z3925 u12 12) u32 32),(R u86 Z293 86)⟩,⟨Z618,(R u107 Z2253 107),(R Z4077 u32 32),Z618⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2752 u119 119),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3124,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z386,Z2056,(R Z3958 u14 14),Z386⟩,⟨(R u18 (R u1 Z836 1) 18),(R u48 (R u16 Z2450 16) 48),(R Z4128 u109 109),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1277,(R u63 Z2824 63),Z1277,Z1277⟩,⟨Z1752,(R Z3200 u190 190),Z1752,Z1752⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1850,Z3632,(R u65 Z128 65)⟩,⟨(R u65 Z452 65),(R u98 Z2151 98),(R Z4035 u32 32),(R u65 Z452 65)⟩,⟨(R u86 Z1057 86),(R (R Z2641 u119 119) u123 123),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1430,(R Z2961 u123 123),Z1430,Z1430⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1943 98),(R (R Z3903 u8 8) u32 32),(R u65 Z237 65)⟩,⟨Z595,(R u107 Z2211 107),Z4061,Z595⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2700,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z1500,Z3071,Z1500,Z1500⟩⟩,⟨⟨Z329,(R Z2009 u119 119),(R Z3935 u12 12),Z329⟩,⟨(R (R Z666 u79 79) u109 109),Z2265,Z4092,(R (R Z666 u79 79) u109 109)⟩,⟨(R u86 Z1212 86),Z2782,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R u63 Z3128 63),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨Z398,(R Z2062 u112 112),(R Z3987 u32 32),Z398⟩,⟨Z935,Z2512,(R (R Z4132 u109 109) u126 126),Z935⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z2907 u119 119) u128 128),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u107 Z1789 107),(R u63 Z3237 63),(R u107 Z1789 107),(R u107 Z1789 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
