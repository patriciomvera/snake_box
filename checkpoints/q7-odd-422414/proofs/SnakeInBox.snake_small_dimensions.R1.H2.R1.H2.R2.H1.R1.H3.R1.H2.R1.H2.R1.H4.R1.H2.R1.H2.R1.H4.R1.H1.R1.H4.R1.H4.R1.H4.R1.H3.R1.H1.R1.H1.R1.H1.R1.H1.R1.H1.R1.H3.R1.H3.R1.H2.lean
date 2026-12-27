import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2076580 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62126769446929) (lf 47834326425623) (lf 3342675)) (node (lf 14027202705) (lf 16711606453) (lf 958565) (lf 10469531676)) (node (lf 1812127759) (lf 7084401006900703232156) (lf 68727060930605) (lf 15369420854)) (node (lf 1908905) (lf 7315529805) (lf 139104933028021) (lf 1876058))) (node (node (lf 2617434119) (lf 8855301943827363070096) (lf 136903762026649) (lf 3187075)) (node (lf 1677910035) (lf 1116992775226982552) (lf 127558852821190) (lf 12482723875)) (node (lf 417827) (lf 1663171) (lf 9298240007367613317292) (lf 128655343566906)) (node (lf 129205167055019) (lf 1663175) (lf 68727329366109) (lf 15436914790))) (node (node (lf 1812062219) (lf 133603213631667) (lf 53332555816989) (lf 15369109520)) (node (lf 100065692762246) (lf 103366643826858) (lf 136905372803303) (lf 16107044899)) (node (lf 1026919682631073954) (lf 56630687883271) (lf 132506722107568) (lf 136352327729216)) (node (lf 15906250925) (lf 132505178546321) (lf 3260675) (lf 131957099724906))) (node (node (lf 918828892453707914) (lf 16443154611) (lf 53332488683600) (lf 10201284632)) (node (lf 3959644171) (lf 68723570745373) (lf 59380809351242) (lf 11677769774)) (node (lf 127005875364007) (lf 14564335817) (lf 68727597867123) (lf 16643981379)) (node (lf 96218744414351) (lf 7852433491) (lf 3309875) (lf 96218744414351)))) (node (node (node (lf 1597575) (lf 106114751783081) (lf 47834259308566) (lf 3260771)) (node (lf 3422740499) (lf 12282306713) (lf 2007269) (lf 10469769244)) (node (lf 180238) (lf 532540) (lf 139104396091627) (lf 133053121708086)) (node (lf 58827831894059) (lf 14832771277) (lf 9298276040562678857908) (lf 16241279066))) (node (node (lf 13355786375) (lf 32439284424723) (lf 136354006106264) (lf 9663963152)) (node (lf 47832447000599) (lf 33539064487963) (lf 127008761233574) (lf 1597603)) (node (lf 1466531) (lf 1646787) (lf 62129722499121) (lf 138550948364346)) (node (lf 8633859947400709554314) (lf 1712209) (lf 68726725247036) (lf 16108003440))) (node (node (lf 5033385995) (lf 8929061901273753084066) (lf 53332555767837) (lf 136349106503696)) (node (lf 1253527) (lf 1548349) (lf 136904835915945) (lf 16643981347)) (node (lf 56628540153895) (lf 15503777927) (lf 63779392733266) (lf 737347)) (node (lf 1433647) (lf 63227757764691) (lf 3244303) (lf 133057014022256))) (node (node (lf 3154255887) (lf 1499191) (lf 1859683) (lf 126454038577176)) (node (lf 50031738707979) (lf 106115557187741) (lf 130307900334283) (lf 131953073193006)) (node (lf 8486322021408760414342) (lf 1663051) (lf 68727597867093) (lf 737366)) (node (lf 96768768655502) (lf 6241820693) (lf 3195205) (lf 96768768655502)))) (node (node (node (lf 1335443) (lf 132504104607919) (lf 66526963769431) (lf 3342697)) (node (lf 12013707411) (lf 16711688373) (lf 57181517660230) (lf 131951865233436)) (node (lf 12953297041) (lf 1581245) (lf 139104127639725) (lf 12482797626)) (node (lf 90068884532266470469812234) (lf 14832738445) (lf 8121122920) (lf 1876064))) (node (node (lf 11208417415) (lf 92487031319405306755432466) (lf 50583642456138) (lf 102264245534736)) (node (lf 5838659591) (lf 32989308665882) (lf 62129454243881) (lf 1335386)) (node (lf 1417379) (lf 1745097) (lf 62129655382064) (lf 12885639232)) (node (lf 4094042157) (lf 62128917192777) (lf 139104597409980) (lf 16644874360))) (node (node (lf 13624254603) (lf 1482805) (lf 105180088500219139439820828) (lf 10939990040)) (node (lf 1269787) (lf 68723839311931) (lf 9150666052579048063144) (lf 100067235512366)) (node (lf 88858040197222780681601030) (lf 7047028807) (lf 134706483716307) (lf 1876163)) (node (lf 25841409253391) (lf 63227757748243) (lf 3326245) (lf 138554706460786))) (node (node (lf 9731956875) (lf 3691298838) (lf 106994141370980030466244642) (lf 136349643374616)) (node (lf 102264984453258) (lf 103916399599773) (lf 129758144512170) (lf 102266795671606)) (node (lf 3288670217) (lf 15772262603) (lf 112434676557187076642734132) (lf 15435874390)) (node (lf 26941189365777) (lf 14295916693) (lf 3162439) (lf 26941189365777)))) (node (node (node (lf 1006706695) (lf 132504104607913) (lf 53332287332377) (lf 3285391)) (node (lf 12013756563) (lf 16711688345) (lf 128108608643271) (lf 11677319203)) (node (lf 12886179984) (lf 614467) (lf 132507057627309) (lf 12483035194)) (node (lf 102815948431499) (lf 14027415695) (lf 16712114409) (lf 16241279072))) (node (node (lf 84122371432583) (lf 102816485367955) (lf 1810525) (lf 9664380944)) (node (lf 100615582834823) (lf 103916399648923) (lf 66528037642313) (lf 15435874339)) (node (lf 1876137) (lf 1876181) (lf 132506789224625) (lf 126456722931776)) (node (lf 12684992683) (lf 16174948557) (lf 3162371) (lf 131956831289446))) (node (node (lf 13624369291) (lf 7852236853) (lf 138553297895580) (lf 105563317338136)) (node (lf 6107144219) (lf 35738221977629) (lf 1925227) (lf 13087653934)) (node (lf 127005338443943) (lf 7047159881) (lf 134156727894194) (lf 16107044931)) (node (lf 25841342136334) (lf 133055068520594) (lf 3162411) (lf 25841342136334))) (node (node (lf 11745222795) (lf 12282290327) (lf 8929278099347788546210) (lf 95667980976156)) (node (lf 14832345243) (lf 139101174472877) (lf 68727060930667) (lf 12214517814)) (node (lf 15637749927) (lf 5436448843) (lf 139104664576213) (lf 16643981398)) (node (lf 62125695688721) (lf 16443416725) (lf 3342667) (lf 62125695688721))))) (node (node (node (node (lf 1138823) (lf 106114751783085) (lf 48384350765126) (lf 3244381)) (node (lf 7674638247921714299016) (lf 12953510057) (lf 1876195) (lf 13087506460)) (node (lf 1745010702) (lf 9298023808193998979228) (lf 110016382146554406048989228) (lf 126456051843126)) (node (lf 1400875) (lf 7315628109) (lf 139104664330421) (lf 15435874394))) (node (node (lf 4764917767) (lf 1466419) (lf 136903761928345) (lf 3219847)) (node (lf 3691192343) (lf 1116998272785121432) (lf 127558852821158) (lf 12483584058)) (node (lf 811043) (lf 1728707) (lf 1974385) (lf 131953878499386)) (node (lf 129204361715851) (lf 1663119) (lf 68727262249052) (lf 15704342629))) (node (node (lf 2885804043) (lf 133602945163411) (lf 68725718605901) (lf 128652524994576)) (node (lf 1253401) (lf 103366643826842) (lf 132506789404873) (lf 16107462768)) (node (lf 1368103) (lf 12027664485213765386246) (lf 1085497268139327664) (lf 138551351017536)) (node (lf 15906349229) (lf 1080978823225868432) (lf 3293443) (lf 133056611369066))) (node (node (lf 1171471) (lf 1548469) (lf 6510313560) (lf 10201333784)) (node (lf 6107127819) (lf 95509714816837451367415836) (lf 59380809351210) (lf 15369355310)) (node (lf 127005338427527) (lf 15638077641) (lf 66528306159701) (lf 16644595832)) (node (lf 792729753094504590) (lf 6241853525) (lf 3277117) (lf 792729753094504590)))) (node (node (node (lf 1204363) (lf 97318524493969) (lf 1777753) (lf 3309923)) (node (lf 5570224147) (lf 16711606441) (lf 1892455) (lf 10469810204)) (node (lf 1745010702) (lf 4362567728) (lf 132507057873101) (lf 136351656640566)) (node (lf 58827831861259) (lf 15906513101) (lf 2039929) (lf 16643981402))) (node (node (lf 10134610055) (lf 63225878470707) (lf 51133398278219) (lf 10939924496)) (node (lf 3691175955) (lf 33539064422427) (lf 1908841) (lf 704547)) (node (lf 1859747) (lf 1679555) (lf 62129454063665) (lf 12885450816)) (node (lf 8633913990596238000266) (lf 62128917192781) (lf 139104664527037) (lf 16241279077))) (node (node (lf 5033517067) (lf 8929043885775664726162) (lf 68725987057741) (lf 138548129792016)) (node (lf 1253525) (lf 35738222026805) (lf 136905372803273) (lf 16644333688)) (node (lf 30239724199943) (lf 1035937878814244998) (lf 63779392733234) (lf 1597530)) (node (lf 26941189349415) (lf 63228026200147) (lf 3178789) (lf 136355548954736))) (node (node (lf 3154239499) (lf 30239992635415) (lf 63229100089443) (lf 128653061865496)) (node (lf 102814874558611) (lf 139101174472891) (lf 130307900334251) (lf 133052584837166)) (node (lf 1384489) (lf 58829979623499) (lf 68727597867061) (lf 786518)) (node (lf 96218677297294) (lf 14564368595) (lf 3227973) (lf 96218677297294)))) (node (node (node (lf 1597587) (lf 132503030849681) (lf 53332287348761) (lf 3244397)) (node (lf 10403111059) (lf 16711590041) (lf 57181517660198) (lf 133051376877596)) (node (lf 12953264273) (lf 12953559217) (lf 130307900154029) (lf 13087752250)) (node (lf 102816082665643) (lf 15906480269) (lf 8121122904) (lf 15435874400))) (node (node (lf 13355901063) (lf 102816619602099) (lf 50583642456090) (lf 105562780467216)) (node (lf 5838921751) (lf 32989308600346) (lf 66527500755017) (lf 786467)) (node (lf 1482915) (lf 1876169) (lf 62129386946608) (lf 12885688384)) (node (lf 7315267629) (lf 53331750363153) (lf 139104597278908) (lf 16912449637))) (node (node (lf 10403045515) (lf 4094074931) (lf 139103053717661) (lf 95667712540696)) (node (lf 1946378259) (lf 68723570860085) (lf 8855486620552901755048) (lf 102266258800686)) (node (lf 88859811084653856798556166) (lf 5973352521) (lf 134706483716275) (lf 15436636262)) (node (lf 26391433527334) (lf 63228026183699) (lf 3162407) (lf 138555109113976))) (node (node (lf 96216999387271) (lf 30239925518358) (lf 133606435250403) (lf 138548666662936)) (node (lf 1286173) (lf 139100906021037) (lf 129758144315562) (lf 105565330604086)) (node (lf 7046832169) (lf 15772246155) (lf 139104933028083) (lf 15704342614)) (node (lf 35737416622121) (lf 14832836821) (lf 3211591) (lf 35737416622121)))) (node (node (node (lf 1543626759) (lf 132503030800529) (lf 66526963769417) (lf 3309941)) (node (lf 14161240211) (lf 16711491737) (lf 128108608643239) (lf 11678277678)) (node (lf 12886147216) (lf 680003) (lf 139104127393965) (lf 12483076154)) (node (lf 129205167038635) (lf 1712327) (lf 16712114393) (lf 16643981408))) (node (node (lf 756688309946753158) (lf 133603213615283) (lf 53332555817045) (lf 9664413712)) (node (lf 83573018345606) (lf 103916399583387) (lf 66528037642281) (lf 15436374118)) (node (lf 1482925) (lf 1026937276964864194) (lf 132506990739664) (lf 128655746220096)) (node (lf 11611234445) (lf 16174948553) (lf 3187075) (lf 133056342933606))) (node (node (lf 13624500363) (lf 1482931) (lf 138553297830044) (lf 10201096216)) (node (lf 50031738724379) (lf 68723839311925) (lf 59930565173323) (lf 11677646894)) (node (lf 127005875314855) (lf 14027399367) (lf 134156727763122) (lf 16107724912)) (node (lf 97318524510375) (lf 1744981) (lf 3326251) (lf 97318524510375))) (node (node (lf 11745222791) (lf 100617260679318) (lf 827491) (lf 100066027552796)) (node (lf 121506572230797) (lf 139101174472861) (lf 62129722712109) (lf 12214550582)) (node (lf 1450153) (lf 6241755211) (lf 139104664576181) (lf 16912449622)) (node (lf 62126769446957) (lf 48934106587207) (lf 3211601) (lf 62126769446957))))) (node (node (node (node (lf 1204359) (lf 97318524526737) (lf 48384350765078) (lf 3318163)) (node (lf 1812111379) (lf 12953510041) (lf 1908965) (lf 10469687324)) (node (lf 213014) (lf 1581121) (lf 110016824868412175078228012) (lf 128655075131446)) (node (lf 32438747504683) (lf 14832738507) (lf 9298276040563618513076) (lf 15704342618))) (node (node (lf 4765048839) (lf 32439284441139) (lf 119311240331416) (lf 83572547584016)) (node (lf 5838675991) (lf 1531963) (lf 1044962122311188646) (lf 12885426211)) (node (lf 1368227) (lf 1859779) (lf 62129722695761) (lf 133053390143546)) (node (lf 129205167022219) (lf 1630351) (lf 68727262249020) (lf 15705350250))) (node (node (lf 5033287691) (lf 133603213598867) (lf 68725718605853) (lf 131951059927056)) (node (lf 48380189523988) (lf 103366643761306) (lf 132506789404841) (lf 16241279011)) (node (lf 30239724216359) (lf 12027736542807803314182) (lf 1990771) (lf 704579)) (node (lf 15906218125) (lf 1728595) (lf 3326211) (lf 136355146301546))) (node (node (lf 1140973579) (lf 2007221) (lf 6510313552) (lf 10201374744)) (node (lf 6107389979) (lf 106115557187765) (lf 59380809154602) (lf 126455514972206)) (node (lf 127005875298439) (lf 15638143177) (lf 66528306159669) (lf 16912449603)) (node (lf 96768768688294) (lf 7852466261) (lf 3350935) (lf 96768768688294)))) (node (node (node (lf 1335435) (lf 132503030849705) (lf 53332287348821) (lf 3342691)) (node (lf 3422773267) (lf 16711606425) (lf 57731273482279) (lf 126454307012636)) (node (lf 10537345169) (lf 532528) (lf 132507057873069) (lf 138550679928886)) (node (lf 90067113590792198824411146) (lf 14027432077) (lf 66528306077785) (lf 16912449626))) (node (node (lf 11208351879) (lf 92484965266054652776169490) (lf 51133398278171) (lf 95667175669776)) (node (lf 5838659603) (lf 32439015923739) (lf 66528037642343) (lf 1335382)) (node (lf 10773348927599370633250) (lf 1745091) (lf 62129655578704) (lf 13087801408)) (node (lf 1417261) (lf 53331750395921) (lf 139104664395965) (lf 16242221170))) (node (node (lf 10403029131) (lf 8929061900174174208146) (lf 53332555702301) (lf 85772107743256)) (node (lf 1253513) (lf 35738222026797) (lf 136905372803241) (lf 16912449571)) (node (lf 56628540203047) (lf 5436416071) (lf 63779392602162) (lf 786499)) (node (lf 26941189349391) (lf 63228026216531) (lf 3260709) (lf 138554572243056))) (node (node (lf 3154239495) (lf 3691397158) (lf 106993846205060452603936802) (lf 131951596797976)) (node (lf 102814874558603) (lf 103916399665309) (lf 129207851638955) (lf 136351119769646)) (node (lf 3288670247) (lf 58829979607051) (lf 112434528969722038816768052) (lf 827478)) (node (lf 1450033) (lf 14832804051) (lf 3293509) (lf 1450033)))) (node (node (node (lf 873787397950750854) (lf 132504104607917) (lf 66526426882073) (lf 3309933)) (node (lf 12013723795) (lf 12953395353) (lf 57181517430822) (lf 136349911810076)) (node (lf 10470228112) (lf 1581233) (lf 139104396091597) (lf 12482953274)) (node (lf 96218878664843) (lf 14027415751) (lf 8121024600) (lf 15704342624))) (node (node (lf 13356032135) (lf 100617462112403) (lf 50583642390554) (lf 9664225296)) (node (lf 47832446984199) (lf 32438948806682) (lf 66527500754985) (lf 1335392)) (node (lf 1417385) (lf 1745101) (lf 132507057856721) (lf 12885729344)) (node (lf 7315365933) (lf 62128917192721) (lf 139104060407996) (lf 16913309820))) (node (node (lf 11476787339) (lf 7852171315) (lf 139103053652125) (lf 100065759117336)) (node (lf 1946378251) (lf 68723570860077) (lf 9150634525732254580904) (lf 105564793733166)) (node (lf 100617059377319) (lf 7047094345) (lf 134706483585203) (lf 15704342595)) (node (lf 26391433527310) (lf 102157552558725185994768402) (lf 3309863) (lf 26391433527310))) (node (node (lf 9731956871) (lf 12282388647) (lf 8634112179769926238370) (lf 10469269532)) (node (lf 51131384569883) (lf 139100906021021) (lf 129207784521898) (lf 12214362166)) (node (lf 11879653543) (lf 1053954476615417994) (lf 136905641320661) (lf 16107044950)) (node (lf 35737416622097) (lf 16443449557) (lf 3342663) (lf 35737416622097)))) (node (node (node (lf 2617368583) (lf 132504104607889) (lf 53332287234073) (lf 3342709)) (node (lf 14161436819) (lf 864791196094234776) (lf 128108608413863) (lf 12214255651)) (node (lf 319523) (lf 811075) (lf 8855504637150434525356) (lf 15369453626)) (node (lf 129204227498123) (lf 14027382927) (lf 136905574121688) (lf 16912449632))) (node (node (lf 900812294652502150) (lf 133602810945683) (lf 53332555817037) (lf 9664462864)) (node (lf 100065759912082) (lf 102816351084699) (lf 108807751456828358694338600) (lf 15704342563)) (node (lf 1876141) (lf 1630279) (lf 132506990739632) (lf 131954281152576)) (node (lf 15906218155) (lf 16174948497) (lf 3195139) (lf 136354877866086))) (node (node (lf 95118293082253) (lf 12685058227) (lf 53332555800657) (lf 13087473688)) (node (lf 3959644179) (lf 68723839311917) (lf 59930565173291) (lf 11677679662)) (node (lf 127004935774343) (lf 14564270279) (lf 133605831098546) (lf 16241279043)) (node (lf 97318524510351) (lf 5973385299) (lf 3162419) (lf 97318524510351))) (node (node (lf 1187857) (lf 12953510069) (lf 860261) (lf 102265050841116)) (node (lf 14832607389) (lf 139100905971869) (lf 68726792478797) (lf 12214599734)) (node (lf 15637815465) (lf 7315497035) (lf 134706483601589) (lf 786522)) (node (lf 35737416572945) (lf 48934106587159) (lf 3244369) (lf 35737416572945))))) (node (node (node (node (lf 1335431) (lf 132503030849709) (lf 48384350666774) (lf 3162467)) (node (lf 1812127763) (lf 16711688375) (lf 1941733) (lf 10469720092)) (node (lf 213006) (lf 4362567728) (lf 110016824881924623227781164) (lf 131953610063926)) (node (lf 32438747488267) (lf 15906480331) (lf 9150688575524852891828) (lf 16107044954))) (node (node (lf 11208302727) (lf 63225610018867) (lf 136354006204568) (lf 85771570872336)) (node (lf 47830433718279) (lf 33539064487979) (lf 127558852591782) (lf 12886237248)) (node (lf 1400995) (lf 11953940565911115726914) (lf 62129722695729) (lf 136351925076026)) (node (lf 6862972516324592599178) (lf 114362766901390) (lf 68727262117948) (lf 16107044965))) (node (node (lf 2885902347) (lf 6863008549520194945170) (lf 68725987057749) (lf 133050571571216)) (node (lf 48380189523976) (lf 102816283967642) (lf 136904835915977) (lf 16241680498)) (node (lf 56628003282983) (lf 15503794375) (lf 64329148424243) (lf 1597526)) (node (lf 8707709976289488486540) (lf 50033618231379) (lf 3350935) (lf 138554169589866))) (node (node (lf 1140973575) (lf 16443220149) (lf 6510280784) (lf 15369175064)) (node (lf 50031738707987) (lf 106115557187757) (lf 58830449360938) (lf 128654538260526)) (node (lf 6715398561535624495238) (lf 8560262142083443769480) (lf 68727329415221) (lf 16913031292)) (node (lf 96768768688270) (lf 7852499029) (lf 3178821) (lf 96768768688270)))) (node (node (node (lf 1597579) (lf 106114751783057) (lf 53332287348809) (lf 3309929)) (node (lf 5570256915) (lf 12953493657) (lf 56631493189671) (lf 128653330300956)) (node (lf 12953297049) (lf 12953559217) (lf 139104127639757) (lf 105565599039546)) (node (lf 90068884478223274941366282) (lf 15906611405) (lf 66528238960728) (lf 827488))) (node (node (lf 13355835527) (lf 92487031301390908245950482) (lf 51133398212635) (lf 100065222246416)) (node (lf 3691175943) (lf 32989308665898) (lf 62129454243913) (lf 737315)) (node (lf 1384611) (lf 1679561) (lf 62129655578672) (lf 12885606464)) (node (lf 7315234859) (lf 62127843418129) (lf 139104597410012) (lf 16643981413))) (node (node (lf 11476770955) (lf 8929061901273685835922) (lf 68725987057693) (lf 10200834072)) (node (lf 1777817) (lf 35738222026781) (lf 132506789159081) (lf 16912769148)) (node (lf 56628540137479) (lf 5973286983) (lf 63228495937586) (lf 1597536)) (node (lf 26941189316623) (lf 50033618214931) (lf 3309861) (lf 136355683172466))) (node (node (lf 9961448974183116652550) (lf 3691397142) (lf 106994141352965631956762658) (lf 133051108442136)) (node (lf 85772310036618) (lf 139100906021045) (lf 129758144512202) (lf 138550143057966)) (node (lf 7046766631) (lf 12175328511995280900106) (lf 112434676543674628493180980) (lf 1876054)) (node (lf 35737416622125) (lf 16443416787) (lf 3342661) (lf 35737416622125)))) (node (node (node (lf 1105927) (lf 132503030833297) (lf 66526963769429) (lf 3342701)) (node (lf 14161207443) (lf 16711688361) (lf 56631426072614) (lf 138548935098396)) (node (lf 12886179992) (lf 581699) (lf 139104396091565) (lf 12482986042)) (node (lf 129204361732267) (lf 1712331) (lf 136905641238745) (lf 16107044960))) (node (node (lf 7305658333200028598407) (lf 133602945179827) (lf 50033282596890) (lf 13087408144)) (node (lf 100615582834835) (lf 103916399648939) (lf 57731273269289) (lf 1876131)) (node (lf 1482921) (lf 1876173) (lf 132507057856689) (lf 15369502784)) (node (lf 11879686315) (lf 12396716465226405969936) (lf 1139544861982818492) (lf 128658296356966))) (node (node (lf 11476885643) (lf 4094074901) (lf 121510263619740) (lf 102264782405656)) (node (lf 3959660571) (lf 68723570860061) (lf 9150666052578913616040) (lf 11677491246)) (node (lf 96218610196615) (lf 5436416009) (lf 134156727894226) (lf 15705071722)) (node (lf 26391433494542) (lf 116562394103954) (lf 3326247) (lf 26391433494542))) (node (node (lf 11745239183) (lf 12282388631) (lf 8929260084949279064226) (lf 10940022812)) (node (lf 12684861595) (lf 139101174472885) (lf 1941613) (lf 13087719478)) (node (lf 1384615) (lf 1679437) (lf 136905641320629) (lf 16241279062)) (node (lf 62126769446959) (lf 16443482325) (lf 3162443) (lf 62126769446959)))) (node (node (node (lf 4764852231) (lf 7084346957107568115856) (lf 66526963769369) (lf 3252619)) (node (lf 1237015) (lf 1116998272919437480) (lf 127008828350631) (lf 12215148598)) (node (lf 352291) (lf 1630403) (lf 9298226494919463764140) (lf 126456320278586)) (node (lf 102816082649227) (lf 1712271) (lf 2072701) (lf 15435874405))) (node (node (lf 1138699) (lf 102816619585683) (lf 68725987057755) (lf 9664503824)) (node (lf 100065759912070) (lf 846779546229620890) (lf 108807751488355205353373736) (lf 15704809578)) (node (lf 1876149) (lf 56630687899719) (lf 132506990543024) (lf 133053792796736)) (node (lf 12685025453) (lf 132505178579089) (lf 3227907) (lf 138553901154406))) (node (node (lf 918828891648401546) (lf 12148170901) (lf 53332488683600) (lf 10201251864)) (node (lf 6107127827) (lf 68723839311901) (lf 59930564976683) (lf 11677728814)) (node (lf 100617059360903) (lf 15638012103) (lf 2007157) (lf 16241942642)) (node (lf 97318524477583) (lf 6241820755) (lf 3277107) (lf 97318524477583))) (node (node (lf 44533509398543) (lf 12282405017) (lf 893029) (lf 105563585773596)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 68727060930637) (lf 12214640694)) (node (lf 1384585) (lf 6241787981) (lf 139104933028053) (lf 827482)) (node (lf 62126769446953) (lf 48934106488855) (lf 3293523) (lf 62126769446953))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f560fc82010da9 0x1f5431681f70c65 0x1f5e1b0833a8fab 0x1f663c984ad0f35) (w 0x1c9c3edc0e50209 0x34416147dd8f16 0x1f8607287188fbf 0x163a3f1c4730941)) (q (w 0x18142e747e5895a 0x1f9e193812d0bda 0x1fa6190832509dd 0x41a3f5c17909ad) (w 0x187c30947ed81ca 0x141619385050bd6 0x74a309c1a103d5 0x90416047ef829a))) (q (q (w 0x1fce0fb830c8fe3 0x1fd63c384410d21 0x119a3fbc0b30fb5 0x6240ea47f9876a) (w 0x4a412280148ff7 0x172c31085dc8ffb 0x1352117c12d045e 0x162224ec35f093a)) (q (w 0xb4c2d245dd84ca 0xb243ef47ff8ad6 0x200605181088fbf 0x16c2401c25b048d) (w 0x14ea402c1b9037a 0x187c2f548078a12 0x114622883270c06 0x156a301c1610945)))) (q (q (q (w 0x142427748098ae6 0x203614781409017 0x52407c2f50585 0x52408c7470d5a) (w 0x3b4358c74b0d62 0x52409c71701d6 0x523b3c6cf0ece 0x52353c72d0d4e)) (q (w 0x5235ac6b50e9e 0x2032351c7130d46 0x5840f2480d852a 0xcec35b8014902b) (w 0x205e11182b08d6f 0x206624384890b5d 0x1a7e37b869f0029 0x1c2a40dc16104f5))) (q (q (w 0x207637e86f90822 0x1b6c17282090281 0x6fc38a876f0d5a 0x1ed4367880c903f) (w 0x502410c2e705d6 0xc9a356c76f0d5a 0x4a416048238bce 0x12242d84825824e)) (q (w 0x20944068827890e 0x1ed43678140901b 0xa3c14a880d0d9f 0x4b42e385d0904b) (w 0x174602981ea8b8f 0xb0404c8275002a 0x1562414c193058a 0xbac161482b8912))))) (q (q (q (q (w 0x20be02b82c0905b 0x6840f248318586 0x20d60d084f29067 0xb0a41bc5730ab1) (w 0x11cc27848398446 0x20f6239855c9077 0x1dc241fc5730b39 0x129a420c7750982)) (q (w 0x129a421c159098a 0x5840f5484582c2 0x21261e68782908f 0xc94254484b8f76) (w 0x1744162484d863e 0x1b6400a45d1833e 0x11ac3ca484f8d36 0x1a2406c877c90a3))) (q (q (w 0x120c244855690a7 0x1e40cf81e690ab 0x14f41b184d490af 0xd942a048598a7e) (w 0x1044376485b86c2 0x11143be485d8db6 0xd9a42fc6890f3a 0x13ca430c3bb0986)) (q (w 0x1482431c1b90386 0xf0a432c4870716 0xa82433c331066a 0xc32434c1350276) (w 0x60442c486b83ea 0x14f41c5851e90db 0x21be09c81810a82 0x147a438c17b043d)))) (q (q (q (w 0x98c161451f890e 0x6e40d4487384b6 0x16e243ac2c3058e 0x42e588778c42) (w 0x12ac2c84879825a 0x21f620f859290f7 0x16e62dd85b90001 0x6aa2ddc55f0b49)) (q (w 0xeec19d487f836e 0x4ac24184769103 0x8ac163871888ef 0x16427a48838446) (w 0x1424278488580ae 0x157c16485b2910f 0x222e28485ae9113 0x16ca446c22b0a9d))) (q (q (w 0x157c2d9488f84c2 0x16d413385ae9123 0x6e40df81e69127 0x225e0ba81e6912b) (w 0x16d244cc22b0561 0x130c29d489b89ee 0x227e1fb85b4913b 0x17da450c55f0b25)) (q (w 0x49c43a45f78c42 0xbac2d94875858e 0x1ba40fa86449147 0x22960e481f70c8b) (w 0x16a2322c7d50c89 0x13e429848a789f2 0x14fc0be84d49153 0x4d415148ab8a76)))))) (q (q (q (q (q (w 0x22be20a8592915b 0x134e2ce818109a5 0x52458c55f0b21 0x179a328c65d0ca2) (w 0x179e193800110ee 0x21de112822910f1 0x16b62d682670b11 0x1562097c12f0029)) (q (w 0x90413d48b388d2 0x22de12082c6916b 0x16ba45cc2e70589 0x5343b848bb87ea) (w 0x1da406d8684917b 0x11d62418474917f 0x116622c833508b5 0x118a22dc3f70aad))) (q (q (w 0x6042ce48c18826 0x1b44034862e9187 0x231e2d986ee918b 0xe461c483910105) (w 0x1572464c0a50209 0x15842c948cb8482 0x233e21f8430919b 0x23461b1835b094d)) (q (w 0x16bc13181c30281 0xb7c18448d39186 0x139c156854e91ab 0x236610c853c91af) (w 0x150246dc4f909c1 0x39421a48dd8982 0xf3c1e385e691bf 0x23862558540879f)))) (q (q (q (w 0x238e186859503da 0x239613082670581 0x10d2473c0d70209 0x225c0f548e9887e) (w 0x17142f285f8912f 0x15622fcc00106de 0xec429648eb8482 0x143426b44af895e)) (q (w 0x23b62be85750282 0x23be239837309e9 0x15740d2857d048d 0x1a6c23988ef0aae) (w 0xb0c36948f18016 0x23d606c810491e7 0x50247bc5090ddd 0x134c12d88f98a1a))) (q (q (w 0x23dc37448fb9186 0x23f620386da91ef 0xe9c47fc3a908cd 0x23da480c6df00e2) (w 0x18b423187f9087e 0x156c47d840b1202 0x1b74371869b0aea 0xf3c20248f78dbe)) (q (w 0x24043168467075a 0x1b5c47e833f0682 0x1b9401f86e10d32 0x1b6c05986df0dba) (w 0xd2c36f88f710ba 0x23c647886d10db2 0x41247bc40b08cd 0x110423148fd8166))))) (q (q (q (q (w 0x24160d288b69207 0x56c483c4c50945 0x15f42bc81410a42 0x11cc4778557033a) (w 0x67619a86e30d36 0x23ec21088c90ca5 0x1b8c34d85750ab6 0xc9c1d9846691df)) (q (w 0x17942f78463087a 0x2c405680010b8a 0x41437086990dae 0x1b7c01f89010c5a) (w 0x23bc42e86dd01ca 0xf6c36e86df01ca 0xd2c48286d30db6 0xece478819d0db2))) (q (q (w 0x23ba1edc43908c5 0x119c36f48ef81a2 0x1b7c477885d0752 0xecc02986db074e) (w 0x23c40ce86d90696 0xb2407f8678833b 0x1bbc2d185a5088a 0x157c2bc83f907ee)) (q (w 0x16427486dd0aae 0x14627b819d00a2 0xe9c0cec0630211 0x157427582c68767) (w 0x1fdc36e43f98ffa 0xfe436988ef8db6 0x10fc2d143f98db2 0x240636e86df11e3)))) (q (q (q (w 0x113c231490589ee 0x15e448286ee9213 0xfe404c855b0abe 0x1a6c36c8051002a) (w 0x15e448086ee87f3 0x1b44121855b0abe 0x14400a84f707f2 0x1b4a028c69b0db2)) (q (w 0xbd433c43f98fb6 0x10fc22086ef1203 0x231e21f88c7120b 0x1b7405283f908c6) (w 0x10841f986df0ca6 0x156c36d88fb0816 0x23ee371869b0aea 0x3bc17483090da9))) (q (q (w 0x13ac16082c70592 0x1400188cb0482 0x15e447886ee9217 0x10fc231490d8abe) (w 0x1444488c6ef121f 0x29432982890282 0x8dc371869b07f2 0x13dc485890d0ab6)) (q (w 0x10e446343f98dba 0x1b4c4868463118f 0x21741fc86d111de 0x13dc36d86dd0dbe) (w 0x17be2f7832687f3 0xfe2477c0d10209 0x241a1fcc05111f6 0x5760a0852102ba))))))) (q (q (q (q (q (q (w 0x23b425080350945 0x15f42bc815d026a 0xfe419a84730aae 0x146371869b00a2) (w 0xfe646188f909a5 0x4222bec5350b39 0x10fc23248ed8166 0x23ee059840691f3)) (q (w 0x69a0d2c1a50ff9 0x9ba483c2470016 0x102c231490b8152 0x244e2af85a2921b) (w 0x134a48ac6ef0aae 0x1652486c6e3121a 0x1bb442e8917895a 0x1b94374890d1233))) (q (q (w 0x1bbc21f89150aa6 0x1541a583a6922b 0x24521a5c1a70006 0xcec287850b09ee) (w 0x245637186d900a2 0x10fc48a89130ab5 0xcec28786ef09ee 0x245637186d900a2)) (q (w 0x246e02a81a5034d 0x245636e89150dbd 0xd40ad81a5120d 0x162426484a10946) (w 0x157427a82610282 0x144c48a84730aae 0x14419d83870a1e 0x14636c86e30d36)))) (q (q (q (w 0x117a289c3b508c9 0x157c26949078816 0x118c2d1840b10ba 0x13dc37186dd087e) (w 0x246248ac50f0dde 0xcec1f583ef09a6 0x14436c86e3122a 0x124248ac6e90dca)) (q (w 0x245436f4919895a 0x23064608652922b 0xfac34d83f90526 0x1bbc21f86db07de) (w 0x142c19d86dd0a12 0x14437186d9122a 0x247642e846287f3 0x1bbc36e843f07f2))) (q (q (w 0xfe636f89150a12 0x132448ac1770945 0x24860ad84a2923f 0x234c2d949238992) (w 0x15cc19d83eb07da 0x17ac19348d38a1e 0x13dc2af88f08bd7 0x1b6402888d30dde)) (q (w 0x10c2478c69b0dc6 0x14840de84f506d2 0x156404e83d7066a 0xfe423983c511e2) (w 0x14446986ef087e 0x234e34d86e30db2 0x1b7a478c0b304dd 0x12a2469c6dd11a6))))) (q (q (q (q (w 0x1fac25449258692 0x217420147eb8942 0xcf402883c50db6 0xfe423988d30fd6) (w 0x16723f5c6df0dc6 0x10fc48e48d38982 0x1b7446986df124f 0x1bbc19d83eb07de)) (q (w 0x1b8c3f585090a16 0x1461fc80510db2 0x156a1fcc5730b5d 0x134a3f5c577046e) (w 0x124420585251226 0xcf41d9491391f6 0x2cc47c83a91226 0x10fc37286e90dc6))) (q (q (w 0x134c14684248767 0x244e29285a30abe 0x9ec494c09f0211 0x1d403880150486) (w 0xcf40a183a700c6 0x18b448984910926 0x1a6c47c83a9076a 0x1b4421f86e50dd2)) (q (w 0x1b6436d86df0766 0xdc427784690dc6 0x14437186d90676 0xadc1a543b38dba) (w 0xe141c4886309e6 0x15cc1fc85b10ab6 0x14434d83b30dde 0xd2e37186d90676)))) (q (q (q (w 0x155a1d9c5ed064d 0x1f94248855f08d2 0x9842c445ed895a 0x1412489c5570aba) (w 0x1d448d41b38366 0xe9c316855b100a 0x1f941d483b50abe 0x1a6c2f6833d08ce)) (q (w 0x1bbc1b884f30db2 0x1ba4372885d121e 0xcec1a586df0dda 0x1b7402886e30db2) (w 0x125c0b784be8697 0x8f4401416f8922 0x1fac2ad823d8476 0x13340db81410aee))) (q (q (w 0xee4279853b0a7e 0x1b6419d834b06e2 0x141634d86e300a2 0x39406c89010da5) (w 0x14141dc88aa8bdb 0x1b8c36c833b00a2 0xc2c36a434b8696 0x10fc2ba890c8a0b)) (q (w 0x5043f5823c9203 0x14ec29f84cd036e 0x1b8c34d88f90752 0xea4483423d8ab6) (w 0x1244255853b0b3a 0x10fc467846307f6 0x240411e84f306d2 0x15d42ab846900a2)))))) (q (q (q (q (q (w 0x1b7c37286db0696 0xda406d8434847b 0x50417988630da6 0x114c12e88c30cf2) (w 0xfe42d8843907e6 0x1b8c34d823d0dde 0xd2c2ba855b00a2 0x1f94374423d8dba)) (q (w 0x118c36f469b8dca 0x10fc2d786ee8fcb 0xf6c2d747eb8872 0x1b7c42e890f0dde) (w 0x2406028823d0dba 0x1a6c45583a908bd 0x1b7c42e86dd087e 0x24042af85790dde))) (q (q (w 0xd2c11e86ed0dc6 0x10e4232423d80a2 0x1a6e17482c28697 0x164a480c3710675) (w 0x1bb42ab855f10ba 0x8f423985570aea 0x1b8c36c89010dbe 0x8f4028847309de)) (q (w 0x2406260853a847b 0x11da07bc0f701dd 0x4ac23a4477864a 0x936094824c88eb) (w 0xf5a0b3c12502cd 0x12242c343d78646 0x11e609584788b0f 0x69a125c1290495)))) (q (q (q (w 0x49c0d541a7824e 0x6a609381a88357 0x5a21ecc32307b1 0x4a41274169824a) (w 0x1276242849c849f 0x9222c2c4890b09 0x4a412342498252 0x177624485dc848f)) (q (w 0xdd22c4c4890b11 0x121c28e43758642 0x134624284d08a3b 0x148226bc48509ad) (w 0x121426a4521890e 0x200e094880289ab 0x21fa322c3050c89 0xfdc2d6487f824e))) (q (q (w 0x63e08f818e8b5b 0xdba2b7c4810add 0x47c0c8436f8632 0x12f623e84bc8323) (w 0x15c225fc47d097d 0x12042b645718902 0x8c609082308adb 0x542116c1210459)) (q (w 0x11fc2834151823a 0x11fe23f85028a0f 0x6321eac31b07a9 0x4740a9418d823e) (w 0x54e18b8344823b 0x11ba1a1c3170685 0x48c23643458246 0x11be091847088db))))) (q (q (q (q (w 0x2092238c34710c1 0x48411745039042 0xc6618c85f8845f 0x20a21e7c31b079d) (w 0x1c0ae45f98262 0x170e2e1800082bb 0x22e2c5c50001 0x16fc00045bd8b7a)) (q (w 0x62e080008b7f 0x4b22e0c5cb0259 0x173c09645cb8b9a 0xc9e2f48326825b) (w 0x17c22e6c6210c0d 0x18842e945cf8c42 0x176631085d88ba7 0xc9a2dec6230b79))) (q (q (w 0x187c2df43278c46 0x17a630f85ea8b7f 0x22f5c6190c11 0x18642e540018c32) (w 0x17c630285fe8b97 0xeca2e1c6050b85 0x17942eb43b38c0a 0x176e2f285da8baf)) (q (w 0x522e2c5e50b89 0x4cc00a4125824a 0x4ae09580148267 0x52093c1270029) (w 0x4c400a41298252 0x179635d80148263 0x522ffc6c70029 0x19dc00a46058d86)))) (q (q (q (w 0x182636580148c0f 0x5230cc6bf0029 0x1c0a040158c56 0x360068140800f) (w 0x502008c0110281 0xc741a241418d52 0x11b618e846c868b 0xd12237c31d08dd)) (q (w 0x11ec236434588f6 0x11be23d846e88db 0x11e230fc32508e9 0x5e424e44798906) (w 0x16b624485ac893b 0x502095c3250255 0x1d4c2f241418ea2 0x17fe3af85fe8bcb))) (q (q (w 0x181a302c75b0c09 0x1d8c30446078d06 0x18663ab86188c13 0x203200ac6370029) (w 0x121c0ae462185d6 0x34003812882bb 0x18ae07288c88c47 0x156231bc2cf0611)) (q (w 0x14fa33bc3d7013a 0x12d43f34683871e 0x15c0d444b38966 0x2c04d88748d53) (w 0x169c3ef84328d77 0x17862e185e08d7f 0x23f2361c0d70561 0xfb422d46c781b2)))))))) (q (q (q (q (q (q (q (w 0x15641f7855c88b7 0x15040e0851e8d97 0x70c28e47518a76 0x2b42e247e78b66) (w 0x171a406c1090162 0x1714306482185ba 0x7b41854825868a 0x21860f6830c9053)) (q (w 0x1c42748758a7e 0x156a483c00d0022 0x88c459490d878a 0x1b9c45386e89167) (w 0x130441485409237 0xa4414b89069257 0x88c2a6492d8dc6 0x27c08246bf8d7e))) (q (q (w 0x24c6164830a925f 0x492499c2f50b65 0xb241844935805a 0x24e62af8548926f) (w 0x24ee20a80a50809 0x14b249ec0d9020d 0x294084493f89f2 0x17142fa81529283)) (q (w 0x15fc3f385ae8beb 0x250e06888fc8fcf 0xc2a4a2c50d0a79 0x99c2da494785a2) (w 0x252e13385869293 0x16d241cc0d11071 0x14f24a5c5af1296 0x1b8c483494d9052)))) (q (q (q (w 0x241c262894c920f 0xb2417d82ff0daa 0x14543f585b50af6 0x1fae22086790872) (w 0x241621c89050b69 0x253622984550675 0x22ea4a7c5c70c2d 0x235c21b48bb87e6)) (q (w 0x254627c85a291af 0x168c2d381b508fd 0x254e13082c288ff 0x14ea4aac4690a95) (w 0x14f24abc35f06b6 0x1b524acc53f06c6 0x11cc277495b861a 0x257e086865292bb))) (q (q (w 0x6ca4b0c33d0941 0x6ce29685330706 0x185423f4963895a 0xcbc290447f8766) (w 0x257427a8051037a 0xd7c251461588e6 0xbac162435f8952 0xd841b2880692cb)) (q (w 0x15ec11d855886c3 0x25a607682c492cf 0x153421982a90b4d 0x149e293859092d7) (w 0x148235dc09d0d75 0xf3435f496d8336 0x25b427746bf8ac2 0x66c162496d89ea))))) (q (q (q (q (w 0x252e28a894a92df 0x22262c988890611 0x119225ec1730979 0x24ae49589718752) (w 0x128c250803502cd 0x9ec12d824c92e7 0x25de14c86d492eb 0xcea4bcc50b09dd)) (q (w 0x131c250497b8996 0x25fe47e86d092fb 0x108621184210675 0x108e1f983890fad) (w 0x241a3ebc17b120d 0x12ac2ce85810536 0x104c20786530366 0x1b84232846707c6))) (q (q (w 0xc220d9c59f0dae 0xbcc2da498185a2 0xbbc2d949838a22 0x92a4c3c581130b) (w 0x262616082c50132 0x6362e085d90319 0x16d24c5c23f04f5 0x14f24c6c51105fe)) (q (w 0x14244c7c4cd02f6 0x264e2c089069323 0x265617e82ff120d 0x235c0c583d30b89) (w 0x10ec48285ef0da6 0x1a6436b86e1087a 0x62e27084f709ce 0x19e2270c40b121d)))) (q (q (q (w 0x235e21c8441131a 0x265e120819b0581 0x19e24ccc91f12e5 0x10e422085b3132a) (w 0x26760e185b29337 0x4124cfc519120d 0x104c23349a18146 0x269614686531347)) (q (w 0x156a4d3c2410585 0xc224d4c5770476 0x14343eb49ab85b6 0x16c23ebc53b0a82) (w 0x19dc2ab49ad8a2e 0x26be04385c28cef 0x134a4d8c1bd034d 0x213a4d9c3310afe))) (q (q (w 0xdba427c07500e2 0x1ba24dac8230bee 0x24fe25584c1127e 0x24fe49f89a51331) (w 0x16e425583410921 0x153c2af808d0b3a 0x15c24d2c46b0a92 0x26de2a4854f04aa)) (q (w 0x256a4dcc9a51045 0x7f42e3495b8532 0x1b54184830d05ba 0x159c2fd83b70532) (w 0x1b8423f85ef064e 0x14fa23fc6990dae 0x26624ddc50d042e 0x7fc4bb4999851a)))))) (q (q (q (q (q (w 0x17bc0d885670b8e 0x13e41d5852f0b46 0x12ac26086e91236 0x103420986531332) (w 0x1a6436b86e1081e 0xcea2b3c6e7127e 0xb2428247e78fce 0x11942d882990a52)) (q (w 0x54a282c8c109ee 0x230620284030046 0x115a48dc37112f1 0x7fc2e3493f8662) (w 0x524249497783f6 0xbac16044b5896a 0xecc30d856c92f3 0x8f41e288ce8adb))) (q (q (w 0xf942b649bd898e 0x168c1d589bf84b2 0x26fc2d149c18b52 0x2d408e49bf8b52) (w 0x1754129826f04da 0xc241d985ef0b8e 0x119429783ab03fe 0x1a6436b86e10a0a)) (q (w 0x1034207859d0956 0xa3436882990daa 0x194c1498907035a 0x2d620588c30826) (w 0x1f5a1dcc3b91101 0x267a282c59d0aee 0x15043a8857702f6 0x1d4626088d30a76)))) (q (q (q (w 0x14241b088bb0675 0x1f5e0bd854086c3 0x2362440c25d048d 0x7f411748bb898a) (w 0x236607189b4845f 0x10341d5899f8866 0x118c47c88cf081e 0x1b7c36b86e1079a)) (q (w 0x1b6c37586ef0dba 0x1b4a4dac4d90dd2 0x1bb42b086bf12d6 0x1b9235fc6db079a) (w 0x159c2198823134a 0x103c20683ab06da 0x118c47c88cf0816 0x1b644da86e708f2))) (q (q (w 0xf3434c86d70dc2 0x1bac37486bf0db6 0x159e36f86dd0dde 0x11fa116c5df0459) (w 0x194c47c88cf06f2 0x243c207840d0826 0xf3437786df09b2 0x148c36d86dd0dd6)) (q (w 0x13044cc447f8ace 0xdb44dc84328d7f 0x1afc37288cf06d6 0x103c20684130ca6) (w 0x1b9c23c890f0816 0x1b5c37086d908fe 0xf3437786df0d32 0x159c36d86dd0dd6))))) (q (q (q (q (w 0x1b7437786df124e 0x159e48886dc88ff 0x18544cc83691379 0x10c230ac6ef08e6) (w 0x11bc24883fb133e 0x26fc1d985250c16 0x185437288f90756 0x103c20684130ca6)) (q (w 0x1b5c37084d90ace 0x151436e86ef0db6 0x23e21fdc58b0dd2 0x13e4231840f1382) (w 0x1b842c583fb0dce 0x1b7437786db0dae 0xfee48e86e90a8a 0x10c4219837911b1))) (q (q (w 0x14fc0f6895a8a4b 0x141426580510acf 0x104c32984650752 0xf3a028c4630816) (w 0x168c13984fd029e 0x232c2af82230da2 0x39436985570aba 0xff408481050082)) (q (w 0x13f634c86e1078a 0x183c2e2834102dd 0x26fc1d985ef09b6 0x10cc1b5836d01be) (w 0x1b9423a84fd0862 0x103447c83a90ea2 0x1b9c3f2840b081e 0x1b8436c858b00a2)))) (q (q (q (w 0x1bbc36d86990dae 0xfec29185450dba 0x1b7c48e86df08fe 0x1034292846480a3) (w 0x1b8426c8463081e 0x10220b7c3cd0dae 0x20342e28101003e 0xeac1b680df0bde)) (q (w 0x103423284310866 0x1b843738463081e 0x1ba41e686990dae 0x159a0b7c6db02de) (w 0x217428484650752 0x1b6c23184130ca6 0xdac1d9861a87f7 0x1b942358431136e))) (q (q (w 0x103420986530d7e 0x118c208885d081e 0x5bc1fd86e708f2 0x1b8436c86eb079a) (w 0x167c36e86db0dae 0xdc44d9845682df 0xfe4279883b132a 0x241c28888050b62)) (q (w 0x15cc32988c30526 0x118c205885d0826 0x1440b786db0dc6 0x88c2ac447f8dbe) (w 0x122c059826f08ea 0x194c14680b50da2 0x118c42e84130ae6 0x1b6c36c86e908fe))))))) (q (q (q (q (q (q (w 0x2d636f805102de 0x2d436f83fb00a1 0x11fe11188f087f7 0x11d414685590da2) (w 0x102c20988d30ca6 0x13f636c857308c6 0x3442f680e511e5 0xfec27e891c8a0b)) (q (w 0x1b6c36f816f016a 0xd24253405180a2 0x10fc36e40b582ca 0x5be02886df0dde) (w 0x1b4c368823f0a09 0xfee08387ed1002 0x257a27ec175094d 0x69a1fdc06307f6))) (q (q (w 0x141627784f106e6 0x149628488d7120a 0x159e41185cf1181 0x119a1fdc3fb109d) (w 0xec42b346158762 0x1b8437486bf88ce 0x10ec21e86d18dae 0x1b6c1e686df00a2)) (q (w 0x1bbe24586dd0dd6 0x149444584691271 0x1b7c02884390dde 0x1b7437586db079a) (w 0x38c2e246ef82de 0xe9c1b48437010e 0x8c19e85ef07f6 0x100c1d483b10c5a)))) (q (q (q (w 0x1ba423387f9080a 0x1b8437784770a4a 0x10f40b786990dae 0x14422086790876) (w 0x1bac36d83cd0dbe 0xcf420146ef8dba 0x252a3a8c4c10942 0x145c48347e5866a)) (q (w 0x266c19d85b50b06 0x1b6426284c3132a 0x110433c84390dc6 0x266c2c18906909f) (w 0xd1c0ba81c10676 0x12842a0853b0946 0x1d4447f87e5109e 0x10e4371848b0da2))) (q (q (w 0x14421d843d02de 0x1bac36d83cd0dbe 0x1b6437784790dba 0x62c1b685c48ea3) (w 0x8c19f80890bde 0x11ac20284030a9e 0x1bbc37387510dca 0x5bc34c86d70dc2)) (q (w 0x1b7c028843b087a 0x1b7437586db079a 0x235c4c9899a8317 0x10dc07286d28ddf) (w 0x26dc27b84db120a 0x10ec2cf86e90a5a 0x12ac37386df00a2 0x1bbc23c89990982))))) (q (q (q (q (w 0x14437586d90536 0x6cc37444db8dbe 0x5bc26c88d70a4a 0x26da0d9c0510dbe) (w 0x11dc0d986e708d6 0x194c30d84db0dca 0x217420784130766 0x62c205845d0822)) (q (w 0x10f421d86db079a 0x1b7c36b86e10dba 0x1bac0b7859f00a2 0x6ce1a3897c8317) (w 0x9842508179120d 0x15742ab834706be 0x201a26dc473047a 0x265411e84cf0776))) (q (q (w 0x142444585b50aa2 0x110433c84390a4a 0x136c1e286be847b 0x10f436b86e10916) (w 0x8f437488d70876 0x1b7c028816f0316 0x125c258815089b7 0x41420080b10922)) (q (w 0x10da258c42d11fa 0xe9c2e2836901c6 0x101419e8341015a 0x173423784b10806) (w 0x17bc41183fb0bae 0x1fe41d483b10c5a 0x1a6436b86e108ce 0x10f40b7818b0a8a)))) (q (q (q (w 0x14422086790876 0x1b6c26d86e50dbe 0x1b7411e86e909b2 0x1b7c028816f0316) (w 0xfee03285b8847b 0x10c2e6834509cd 0x2c41d883cf1046 0x10b4082810708ce)) (q (w 0x1b8437486d10856 0x62c2a286990dae 0x1b7c028843b087a 0x266a215c6db0dce) (w 0xd1c27e44b182f6 0x15e42bd833b120e 0x14ec2a085170962 0x12c642786e30db2))) (q (q (w 0x266c2f6815b12fd 0xcec25385790b66 0x1b6425883bb0736 0x213c36d84390dc6) (w 0x62c245842b0fd6 0x10ae36f805102de 0xb242f688170da5 0x10e42d988c70ab2)) (q (w 0x15cc2c986ec8963 0x10ac23a84b10abe 0x1440c5816f0db2 0x8f636e823d0dbe) (w 0x21742b988c31335 0x5bc0c586dd0816 0x14636f823d00a2 0xc320b7c3350a39)))))) (q (q (q (q (q (w 0x62e23385950a56 0x100a11ec3cd0809 0x1ff4161442b879a 0x12c6052823c88eb) (w 0x24b226dc5810b65 0x108c2ce4525842a 0x28c137452b8b5e 0x175e2bd85b28aa3)) (q (w 0x17b619d838f0a75 0x145429d85970b5d 0x194e0e085b08c5b 0x10ca33cc18309c5) (w 0x67c162469981b6 0x1b46167830a8d7f 0x13d2369c1a1058d 0x60c0f346d788e6))) (q (q (w 0x1b7620f84628db3 0x1b860f781f30b81 0x1b8e06f80e30b85 0x4b2372c2cb0611) (w 0xb1a373c1ef03e6 0x1a7a374c2c504ba 0x1c3808011001a 0xfd41f585568dd7)) (q (w 0x1ce03981e887eb 0xfd2376c1a10589 0x81c0f346ef88e6 0xfae1f583d68ea3) (w 0x1f9644b816903d5 0x7aa18cc0450631 0x16ca3f5c1e910fe 0x564251484f85fa)))) (q (q (q (w 0x231e11d82c090ff 0x109e21383310851 0xb0a214c7010dd5 0x5e40b446eb848a) (w 0x8ec2bb855891af 0x23ce0ac81e491b3 0x241616280990581 0x152a488c1bf0a7d)) (q (w 0x81c42c491d8456 0x2540944927826a 0x155c1308246812b 0x4940f5494b8aba) (w 0x6f429e495b824e 0x12a40bc816692bf 0xef431d41678942 0x25ae0fb81f50f0e))) (q (q (w 0x25f627a89b109dd 0x15324bfc365094d 0x8ac13649938456 0xc7423d8878932b) (w 0xb401784a8863b 0x26661da87c8805f 0x1e4a4cdc61f0ab1 0x1304251499f829a)) (q (w 0x23861d488e0934b 0x26c611282d3055d 0x16d21a3c34712fd 0x11ac271451b8a36) (w 0x11ac2a5497f8312 0x26de265853a936b 0xfd44dcc5730ced 0x144417985b0937b))))) (q (q (q (q (w 0x96c24286231387 0x26f4461859d1006 0x15642ab8323013a 0xe1c27a49bd8ae6) (w 0xfd433b49c589e2 0x27260a681d6938f 0x1bf24e5c90f0e61 0x2cc202499f933e)) (q (w 0x273e16f8688939b 0xc324e8c50d09e1 0x233c39846458c8a 0x191632287330e86) (w 0x233c33088c90ed1 0x1dec464867293a7 0x2a408249d393a6 0x1bf44eac6630ed6))) (q (q (w 0x191414c89d313af 0x79c25480270106 0x4a401783970692 0x26f416280d100b2) (w 0x70c27a8369078a 0x134c27881c1038a 0x96c311819b13a2 0x156404e88031186)) (q (w 0x271c2ce84850646 0xcc433b40278aae 0x83c39f4027804e 0x1c2ff44d38c8e) (w 0x1a322c7ad001a 0x1a8a4e3c2090406 0x274e38e800d000e 0x1c093812503c9)))) (q (q (q (w 0x24d24ecc141001a 0x24d60f381e500a6 0x274a4edc3cd0865 0x50409349d38022) (w 0x277e482893493bb 0xb124ecc01113b1 0x27860c989df93be 0x278e2d883f70b0d)) (q (w 0x4435349e58b6a 0x64c0cf800713cf 0x344f349e98e6e 0x9ea4f3c737000e) (w 0x17724f5c15f0172 0x147a2eec5590d96 0x27b629e85410716 0x27be16381b90585))) (q (q (w 0x5dc12d8275053d 0x27c61a48036853f 0x12a24f9c1c30581 0x11cc25149f588e6) (w 0x27e613182c093ef 0x7924fdc09b0ab5 0x27fe0bd89fd82ee 0xbcc28889e31305)) (q (w 0x278e19e84a89307 0xf5a500c2f31311 0x227c2c34a0387da 0x281640281bd113f) (w 0x1faa4cec99d0b5d 0x249a503c1eb032e 0x14442784a098a2e 0xb12506c1971417))))))))) (q (q (q (q (q (q (q (q (w 0x27e2507c193112a 0x227c2c249f984b6 0x10fc22086968b0b 0x2846092827a913f) (w 0x284e38c84410cf9 0x1c3250ac5090a79 0x6641624a17887e 0x1a1c227878c9433)) (q (w 0x15cc2d8489f913e 0x287623587029437 0x68450fc38f0a39 0xafa510c5b30b62) (w 0x82400882e50472 0x13d2511c1dd0406 0x157c4864a258342 0x217e44f885e921b))) (q (q (w 0x1baa513c1a113fd 0x287c2d949fb93f6 0x107c3fc4a1f8b62 0x28ae0b181e89453) (w 0x55c039402f805e 0xac01881e8945b 0x25341c48456945f 0x65c4e84a3187ee)) (q (w 0x6f40e081e49467 0x7a402a81aa946b 0x5dc09a89ff146f 0x12b42974a3982f6) (w 0x28f62a984769477 0x222a51fc6cb0675 0x16d24a4c5091292 0x14f2518c5b11462)))) (q (q (q (w 0xbbc2d84a418982 0x1aa44394a438b02 0x291e28485b0948b 0x3ba524c5810b5d) (w 0xb04161805713f6 0xf061e0833a9497 0x1f8a526c18909c5 0x128a1b2c36506ba)) (q (w 0xbfc2db4a4f8992 0x11ac24b4a51929a 0x217642e86de94a7 0x198a1b1c36309ad) (w 0x1e6a52ac411082a 0x295e52a86710826 0x29663b5841f0cbd 0x9842aa809d0499))) (q (q (w 0x295c52c87788aab 0x1e54209866a94af 0x19bc209879894b7 0x7a402a81e494bb) (w 0x29861c9805e94bf 0x298e0be817903d1 0x14c2532c4cd13d9 0x8e41614a678402)) (q (w 0x187c0ac89d88473 0x10942ce4a698906 0x1224535c339090a 0x67c04a4a6d8666) (w 0x2392537c2c3058a 0x226c2984a718342 0x1ac2e2489b8872 0xcd42124a738bde))))) (q (q (q (q (w 0xc9423c4a75865e 0x295652a8a5888f3 0x26da311c0110c45 0x4f450449b78776) (w 0xc76091831c9413 0x244a4c1c13b1305 0xce44d9485590aa 0x15b6240856c9227)) (q (w 0x29924d9c13d14a1 0x11f42594a51826a 0x2f400280be8967 0x2fe0a08622817b) (w 0x249a311c24513f5 0x8442924927827a 0x16fc2e4806e8a4b 0x16fe38e89d280df))) (q (q (w 0x162636585890ab1 0x169a2e4c15f12e9 0x11ac24949d385be 0x70c4ec890693f7) (w 0x29662a0853f090a 0x6aa012c02502a1 0x5460f28a5f037a 0x147a532c27d13b1)) (q (w 0x4c353451f865e 0x18342374a77801e 0xa0c13e890694f3 0x1214243853c94f7) (w 0x5840aa885894fb 0x135628f84d494ff 0x90c4f381950261 0x135a28fca77046e)))) (q (q (q (w 0x211253bc4a306be 0x1f4a540c4ab067a 0x19da3dfc7bf095a 0x6dc0d34a8388b6) (w 0x257641d895d00b6 0x148627889c50a41 0x1eee3dd84ad0f9d 0x344e2c01112b5)) (q (w 0x80c1048141138e 0x340088608938f 0x2a1e3d88a85800e 0x1e643be823d0ed5) (w 0x1ddc2b0877a9513 0x2a3604980ee9517 0x182547c3bd0229 0x1dc04140618726))) (q (q (w 0x2a4613a82c08727 0x2a4e17382e513b1 0x14f254ac6a90585 0x6640774a9789d6) (w 0x156c16182c10d76 0x145c2da41998482 0x2a661e685488d77 0x161628b85851359)) (q (w 0x1ed254dc1bd0581 0x1ed63d887ad0ac2 0x18243b385610c89 0x1ed4003800d0022) (w 0x34008812a8f6b 0x2fa54ec483000e 0x440924a9f8466 0x1f342b087c89543)))))) (q (q (q (q (q (w 0x172e2e585e29547 0x2414162805901dd 0x2a9625685908bc7 0x25b2553c1a113bd) (w 0x25b619283210656 0x1712554c09b0ab9 0xb12069c0d501a6 0x2aae1638a9f05e2)) (q (w 0x161a556c9770bdd 0x99450f89e502de 0x161e0af81ea82df 0x13c2557c1bf14bd) (w 0x27b2558c5210382 0x24342d344d589aa 0x824479490d8866 0xe661cc84f49567))) (q (q (w 0x2aca55ac41108c5 0x2a41384ab38342 0x2ae6115826e956f 0x2aee4fc89ff1539) (w 0x2af614b82911539 0x2afe140828b1539 0x1942560c2ef0585 0x1c333800d0022)) (q (w 0x1c30c46518cce 0x1e963d28011001a 0x49a561c1931209 0x14fa562c011000e) (w 0x35c3434ac79462 0x2b2e26089729593 0x2b22566c189055d 0x293452c4ac981ca)))) (q (q (q (w 0x14dc27b82eb0b7e 0x13042f2846b0a6a 0x3400880070bfe 0x2a7424380bf106e) (w 0xa4428485170f4a 0x29344964a59852e 0x296416085bf13b2 0x14dc26085e508d6)) (q (w 0x1e940a0812709ee 0x4400385ff0a12 0x121c05f8837001a 0xa4414b8517153a) (w 0x241c29281e4925b 0x340038127024a 0x121c28b80110282 0x16fa092c2970522))) (q (q (w 0x25cc2f2897f12f2 0x49c49681250392 0x1c3d288370bfe 0x50400680bf0022) (w 0x13dc2848517153a 0xa5c1438291090e 0x14960a68994824b 0x20dc32289790b7e)) (q (w 0x10a409481270bca 0xa5c0a08a9d050e 0x1494322492d8522 0xa94292c803106e) (w 0xa5c54e82870852 0xbac2d84a598522 0x1e8452c871d159f 0xa4449680070912))))) (q (q (q (q (w 0x16fa38ec125052e 0x12243d08acf0a4a 0x10a4092871d001a 0xa4414b8a9d050e) (w 0xa641998a6a8a4b 0xa5c29280110912 0xa1c0e48acb0522 0xcce1488297153a)) (q (w 0x241c1088a7d13b1 0xcce14b82910666 0x14f2292c5991359 0x85417c85b10b32) (w 0x197a092c1250666 0x19ba199c0b30146 0x1ac236ec7990dba 0x1c7630386b50882))) (q (q (w 0x24b60068011000e 0x3400880070d69 0xb40d581e694b3 0x36433e4a6b8006) (w 0x195c052871495a3 0x195405286f895a7 0x3400a43338666 0x29663c88a58802b)) (q (w 0x3400880070bc9 0x443224ad58f42 0x2b5e03481088c8b 0x18ec56cc0690ff5) (w 0x1fb256dc7850e2e 0x2b643234add80d2 0xef42a04ad98f86 0x2b86059827095bf)))) (q (q (q (w 0x9b4249855f1165 0x66c50548b38b22 0x2b8e0c181d29417 0x9ca572c1f70615) (w 0x1df2573c0870452 0x1ac2e14ae98fb6 0x264e1e6899295d7 0x12362c8848d1329)) (q (w 0x2bb624484850b39 0x1f5645287d50e79 0xb04452c27503c9 0xc8c196885495df) (w 0x9042ad432d864a 0x22b609d88ac90ab 0x10e4578c8a10b65 0xb443bd8af388c6))) (q (q (w 0x29543b583090592 0x2bde199810495eb 0x7a257cc1611469 0xb6c410415782ae) (w 0xeac4b184649043 0x258e20b841b0bde 0x277a57dc10f14ad 0x25dc30e4afd8386)) (q (w 0x105c12c856f15ff 0x2c0618485950b22 0x17ba581c44b0965 0x18e2223c44b088e) (w 0x3ac11c4b05821a 0x86010811c8473 0x204208eca8b0b21 0x2a2c48e4b0781d6))))))) (q (q (q (q (q (q (w 0x3941ea491d8eee 0x246401284929613 0x15ac2d24025895a 0x2c2e03c81e69233) (w 0xba4453844f0d09 0x1ec3f54b0d8592 0x2c4607085b8961f 0x11cc527c159149d)) (q (w 0x10fc072890c9627 0x29040de89ec962b 0x2c6627c84e2962f 0x2c6e10682070d59) (w 0xda43b480e511d1 0x2c764c0872e91d3 0x142e285837109e5 0x169258fc90f0ed1))) (q (q (w 0x1c52590c7791516 0x3941584b23963a 0x1b2c1eb4b258ed2 0x137c21a4b278aba) (w 0x43c19944df8b52 0x1daa595c7db1653 0x2cac3424b15962a 0x2c563b48b1505ae)) (q (w 0x41c15980630db1 0x2cae14a86ac8db3 0x18e2596c06303d1 0x28dc4794b2f8222) (w 0x2cce08986389663 0x2c5438a4b358666 0x176c0c74b159646 0x112c1ac85010bde)))) (q (q (q (w 0x14cc29882af07c6 0x38423384651152 0x1d143b582b1076a 0x83c3ba86390eda) (w 0x8ac0e481ed0422 0x63e38a87770df2 0x78e031814303c5 0x197c199880104e6)) (q (w 0x1a14157810f0306 0x1ddc11582b101ae 0x63e38a818f0df2 0x43c280c33304dd) (w 0x8ac0c782d70d0a 0x2c5438a86f90eee 0x295c2c9418f9646 0x2c561da88f88bb7))) (q (q (w 0x1dac1da844f08c9 0x2ce652b8462966f 0x1b0a59dc0af0b71 0x9bc37c46c385ae) (w 0x1b0c342810f0666 0x2c8c38a818f0446 0xbf417f86ac831f 0x2cf6184872e9647)) (q (w 0x253259fc4c51429 0x2d0628b85b512b2 0x2d0e0f483a50951 0x21ea5a2c8610e5d) (w 0xb2459e4b478abe 0x133c1dc85409693 0x145419d86ad1697 0x16cc2da85790af6))))) (q (q (q (q (w 0x63c3bd87470ede 0x5a40668470969b 0x28e43564471826e 0x14240a88a6b08e2) (w 0x2d344a6885b12b2 0x1dec3a3876f1682 0x11c65a28b49031e 0x11c43ba82010619)) (q (w 0x11c6397810d0c72 0x1cba535c3ab1559 0x1c5423886850da2 0x35c36c46d183da) (w 0x1cbc34282cf0db3 0x235e01688d6955b 0x1b4438a84711559 0x1b463ed876888e3))) (q (q (w 0x9ba556c3330e2a 0x11c45564b4d8552 0x2ab60b9859088e3 0x1cba5a7c4410d31) (w 0x2d4e0f68b518616 0x17021f0c3e10ae1 0x10c2dc45718ba6 0x1fb415a80ab015e)) (q (w 0x2c922e9c0e50fb6 0x2d5e3bb8b558456 0x223a5acc5170d59 0x434530488f84ba) (w 0x4ec13080ff0b6e 0x92400580990122 0x7145304249849e 0x26404880ff021a)))) (q (q (q (w 0x154c2aa894b0016 0x24612485b30b6a 0x1c5411584710eed 0x7f458242498df2) (w 0x1db43a285d30b82 0x1a143b4830d0d56 0x2c9416682cf0596 0x1b42127c72f0df2)) (q (w 0x92412784718666 0x3a415a42498e2a 0x15562b985b2849f 0x1dd40878a570ff1) (w 0x1dac10786390422 0x1b4613285b28ba7 0x29860c08a151471 0xbec08788910bb5))) (q (q (w 0x9243bc818f0ef6 0x1b4617b86d0960b 0x2d6236cc6d90e29 0xfec4114b2594c2) (w 0x2ac057844d020e 0x414232841b082e 0x44c31c83b508ce 0x1aac3b687450542)) (q (w 0x35c3bc876b0df2 0xa544d0865e815f 0x16d45928775015e 0x1a1406b86d10df2) (w 0x1c540c7877b160a 0x10e459c43fb8492 0x2b1a5acc76b0da3 0x2d6e28b8ac792b2)))))) (q (q (q (q (q (w 0x1dd25aec7470ede 0x2be3568b5d015e 0x1a143b4844108c9 0x1dac1da85d316bb) (w 0x8443ba820f0c72 0x1a1416486d88ba7 0x174c58283fb0db3 0xed41a543fb8492)) (q (w 0x8443ba876b0ba7 0x1b62582c20f0c72 0xa5405746d9821e 0x43c34286d9051e) (w 0x9241fd8b0516b2 0x2be38a818f0ef6 0x11c20c7c2f90d59 0x92405787150532))) (q (q (w 0x92658e877a815f 0x20ec01384f70b75 0x926124871487f7 0x124c24b8351097d) (w 0x8a457382b086a3 0x216c1c7833a88e3 0x11cc1fd44bf8a7e 0x16ee10e8ade87f7)) (q (w 0xacc36cc0e50ed1 0x124c2b48b0290b7 0x5342d285a90ffe 0x13d43b884f708d2) (w 0x60c0c286d709e6 0x1aac3a288e910b6 0x1dac3bc86db0df2 0x1a459747ff8ef6)))) (q (q (q (w 0x534581c1d915cf 0x2bc36d86f90ee2 0xfc422d80fe960b 0x15c027894b07ae) (w 0x11cc36b897d0016 0xa9c13643f1815e 0xfc43b88b05029a 0x2bc36d86f911d2)) (q (w 0xb5c34282c90492 0x9b2582c7150ef6 0x2c143ff4b1d828a 0x1ffe38a876b015e) (w 0x216e3b9818910b5 0x1a14400810f0cbd 0x8a415a4b0585ae 0x2b9c5824b2f81ba))) (q (q (w 0x1ffc42d82d70d0a 0x92405786db0df2 0x9ca3ffc7150ef6 0xc72582c1d90202) (w 0xb54582814b028a 0x2cbc15a82af01c2 0x13dc278431d9362 0x5144ca4b598b4a)) (q (w 0x1234236860d0b8e 0x1db426c8b5905a6 0x6140c184690d56 0x1dca169c22b063a) (w 0x8ac18e82d30312 0x1ffc3bb8a8b123a 0x2bc36d86f90ef2 0x124a169c77b0e2a))))) (q (q (q (q (w 0x18342e0846f02e6 0x1ac03685c50b72 0xc760a681d303b2 0xfc638a88e907e1) (w 0x1dc2246c26b0215 0xb54342831d07e2 0x1b6415982c905ae 0x1aac3b6874509b2)) (q (w 0x2cbc2a280af0db6 0x1c543bd86f91362 0x1ac24682b4863b 0x5142e085b901c2) (w 0xb543428b030296 0x26c418e885b05ae 0x1aac3b68745165e 0x1c5405786db0df2))) (q (q (w 0x2c4218ec77b0492 0xab408343f181ba 0xd0a246c14d04da 0x11bc2498497096e) (w 0xac430585f310ee 0x1b436c85c30b7a 0x1dc40a68471091a 0x1aac3b6874507f6)) (q (w 0x61c0c185450df2 0xd0e0c48773030a 0xa9c08381d104d9 0x1dec37c83430556) (w 0x1b6c38a876b063a 0xfc42e0431d815e 0x2c1416a814b028a 0xb5615a82af1362)))) (q (q (q (w 0xaac3428ae7020d 0x8ac16a8b5505ae 0x1d14169831d0eee 0x1b6c37c86ab0eda) (w 0x92438a877b015e 0xb560558b3a85a7 0x61c0a5814510ed 0x10fc2d3431d830a)) (q (w 0x171453c84b48687 0x2b321fdc22910ee 0x1dd2238c7730446 0x15fc1dc448d942a) (w 0x152c1f0854e892f 0x173430e846d07c3 0x26f225ac5c10b8e 0x1ac43b44b788e6))) (q (q (w 0x7640e9801b03e6 0x1ffe1368271054e 0x1ffa42dc2cd029a 0xb34355876d0e8a) (w 0x15645a384a28fff 0x7dc3fd48e988e6 0x138c1be80450a0e 0x21dc474877309ce)) (q (w 0x185c3a28223054e 0x1aac166876d0b8e 0x24452b491d8596 0xd7c255894d0b2a) (w 0x1dbc23988e90946 0xb3c34282c90e8e 0x1de43978715167a 0x1244d7409185a6)))))))) (q (q (q (q (q (q (q (w 0x1dcc0c484e7056a 0xd1448e826f0122 0x51409685c10b9a 0x15143ff81430296) (w 0x216c3b882cb059a 0x167c3978b3d0ef2 0x1be405786db05a6 0x1d143b686ab0e2a)) (q (w 0x170c0c3824e8123 0x153c2b1808b07aa 0xad2127c5f10a96 0x93c236818907e2) (w 0x52c09685c10b9a 0x8ac1378995163a 0x1d1442d80910eee 0x1b6c37c86ab0eda))) (q (q (w 0x2cf416582cd015e 0x2463bc872f0e2a 0x14241afc7f30ee9 0x155422986770c3e) (w 0xf5624585731436 0xf542b1c9950eed 0xb3c34282c9029a 0x11cc526877287ab)) (q (w 0x13dc229867708d2 0x1dc42b98a1b0aaa 0x19de07487688be3 0x19dc2e180e70ed1) (w 0xf842368189056a 0x17042e385cd0c3a 0x26540a58145025a 0xf542f887770456)))) (q (q (q (w 0x167c355876d0e8a 0x1a1416582cd0592 0x2cf4048858b059e 0x1b6c37c87150e5e) (w 0x9c2048c2d3015e 0xf5615981d90202 0x12b424647ff829a 0x75c24a81ed0956)) (q (w 0xfec138801b0046 0x1dcc3ff8187030a 0x534355876d0e8a 0xfee0c483d48047) (w 0x8a246c14d04d9 0x5341fd848d0456 0x63e17b818e8047 0x1b5c1b484370ed1))) (q (q (w 0xf141ea8183055a 0x1dcc23982230aba 0x9b4011877107f6 0x2534468889c855b) (w 0x13dc27d85b50eea 0x21dc3058345149a 0x22fc17d86770b86 0xc7447482b30ee6)) (q (w 0x1db43a282230452 0x15143a386ab0ede 0x5140a581430ee2 0x12ac2978774863b) (w 0x20ec251888709ee 0x60c0e583d588e6 0xc7456682af0ee6 0x8c3b882ad0286))))) (q (q (q (q (w 0x11b42b2854a855b 0x170a18ec60b025a 0x26540a5831d01ba 0xabc58e8187030a) (w 0x1ddc1158899159a 0x1db43a28023055a 0x1b6c37c87150d56 0x1de404882d3015e)) (q (w 0x1ac00d88768047 0x1aac3b6874504e2 0x20dc288861e81bb 0x63c35682231436) (w 0x122c148829704da 0x1be45ab86f9029a 0xab617c8abc831f 0xab450d84f71499))) (q (q (w 0x1dcc41b82ad88d2 0xb4c25b8470855f 0xabc05786db0e2a 0x2440c78771096e) (w 0x1c5405786db05a6 0x1be438a8b570046 0x63e0368aea8047 0xfee0d8818503a5)) (q (w 0x165430d84170add 0x1ac0b985c30b22 0x74c138801b01ba 0x89411482a703b2) (w 0x15142cf86ab0e8a 0x5341fd876b0ef2 0x1ab206ec14d04da 0x11c62888291052e)))) (q (q (q (w 0x4ec24ac09d048d 0x13ee28e88370aae 0x15541c784710c3e 0x37409285731436) (w 0xb2404882d30e2a 0x1b6c37c848b0046 0x1c540a68563015e 0x37605786db0df2)) (q (w 0x69c02a8499074d 0x1da4022843680ab 0xf142c8817310ee 0x11cc2ac855d0abe) (w 0x88c355876d0e8a 0x1be4138801b03a6 0x1c5405786db03b2 0x21dc2af8aac88e3))) (q (q (w 0x139c27b80450b62 0x63c3054499949a 0x11c43b98499068a 0x7640e982710036) (w 0x1d1411482a9054e 0xfec16486ab0eda 0x1dc44ca87770ef2 0x2bc36d802301ba)) (q (w 0x9b416987150df2 0x11441243fb8df2 0x6d43fd84e5149a 0x157c29344718362) (w 0x1142d885070ff6 0x293427384f706fa 0x171c2e68617068a 0x1dcc23888770b82)))))) (q (q (q (q (q (w 0x89411482a711d2 0x1aac3b687450446 0x50c3b882c90b3e 0x8962a281450296) (w 0xad2114c5790b65 0xf543b943458db2 0xd140c181890396 0x8960a18771044a)) (q (w 0x6c418e80e10b85 0x1d14080808703aa 0x8ac15a86ab0eda 0x8ac15a84d9169a) (w 0x153420b8b08868b 0x18042e082590b26 0x1fec2e285b90362 0x1d1455c8101010e))) (q (q (w 0x19dc11586ab0eda 0x8ac15a83450ee6 0x15942e340878eee 0x22c236854d0c1a) (w 0x170c085831d049e 0x61415581d1063a 0x8ac0438189030e 0x52c0a282250eee)) (q (w 0x1db43a2877907f6 0x1b6c37c87150d56 0x8c3b582d3015e 0x12dc157408781ba) (w 0x1be4111822b0eee 0xe3c15684fa8217 0x15cc50d85550ee6 0x2bc36d8715096e)))) (q (q (q (w 0xb4c09280230592 0x3743b880870122 0x7540fc8b3483a3 0x1be415a8b4d0202) (w 0x1dc408581250eea 0x17140458ab8844b 0x152c2a6846d0c1a 0x61c0c284b504b2)) (q (w 0x52c0a282250312 0x42c0e8877704da 0x1c54355876d0e8a 0x1dc4011859f0df2) (w 0x2bc36d80dd0b16 0x8e04882d3010e 0x12fa043c5090a7d 0xa2c356409187e6))) (q (q (w 0x133435640af8502 0x42e0cb84f281bb 0x5160db81c109e5 0x14fc2a0851912f5) (w 0x6161df83c08297 0x85c35641878296 0xe7c0f441d18436 0x93e13185b0844b)) (q (w 0x93a155c20d14c1 0x23fc471424f84ca 0xab63b5877914ae 0x256425588b11365) (w 0x9fc3568b250a7a 0xc3434281ed055a 0x1d1c1558309059e 0xaae3bc80230e2a))))) (q (q (q (q (w 0x1dd2157c46b0a9d 0xaae124872f0556 0x16644d986370d09 0x2c6c592853d12b2) (w 0x1c543a38281015e 0x11043b442d38046 0xaac1698774863b 0x16ca155c2490e5e)) (q (w 0x994131827f0da2 0xc32169c76b0046 0x171c4b143459602 0x16540ff81fb0596) (w 0x1dc4256830d0612 0x1c54355876d0e8a 0x1de426c859f0ed6 0x1ab41448af4877f))) (q (q (w 0x5840f2819705a6 0x1de44308715077e 0x2dc40842d38046 0x154c13d89eb077f) (w 0x11e445681b90b62 0x7940a88a770356 0x8c51c816114be 0xb2c2b880248783)) (q (w 0xc2423581ff03f6 0x1dc42568345061a 0x8c13486ab0eda 0xf02012c7150ef2) (w 0xb4c3b9802510c2 0x9242cf876b0e5e 0x9636d82ab0a46 0x286c169c3a31129)))) (q (q (q (w 0xd16288819709e6 0xd1423b83a3108d 0x14440cb84f109e6 0x22921a2c023015e) (w 0xf062b98837100a 0x13dc294834b0b69 0x18741f082a709c6 0xc2437289770592)) (q (w 0xf043bb846b061a 0x162c2cf86ab0eda 0x1c5401180af10c2 0xa9e3b987710c3e) (w 0x16dc03b85d30c71 0x286c23c86030b32 0x7a40f281510372 0x2bc153816110c2))) (q (q (w 0xaac01283450046 0x924397876b0db6 0x21844368a14804b 0x1612153c5090ede) (w 0x5ec4ae86ad037e 0x28c2155c509049e 0xaac0438959126e 0x1d1c3b78509054e)) (q (w 0x60449042a78392 0x94153835e8557 0x1a12153c72f0492 0x15ba1a2c2cf021a) (w 0xd2e2c8859507ca 0x141a1e0c0690c71 0xdf428343d5929e 0x2b7a1f0ca4d09ce))))))) (q (q (q (q (q (q (w 0x22fc38a43e5898a 0x1c540c482b3021a 0x7d431c82ad068a 0xd7c38a8773061a) (w 0xa9e012872f054e 0xab628489311435 0x69c34281b71681 0xc2c02d82c9059e)) (q (w 0xab423b888709de 0x142438a87470ede 0x28c45918b5c834f 0x28544ac83a9099a) (w 0x14240d381ed010e 0x69e0e487470ede 0x2be2b989ad015d 0x74c1be814707a9))) (q (q (w 0x1ddc2358a4d09ce 0xb2416682cb015e 0x8c355876d0616 0x1c540c485230b3e) (w 0x1ddc23583e0828f 0xb2c2e380af0c2e 0x7cc0f783090592 0x69c3b98189028e)) (q (w 0x1c54355876d0ee2 0x2be291859f0046 0x15fc3b787470771 0x1dbc28488070a56) (w 0x51e05784c10e8e 0x18e428b83e50d59 0xc2c0f681f51482 0x26ca0d3c0230502)))) (q (q (q (w 0x145c4808957092e 0x11e449184a10d5a 0xb2416786850be2 0x13041408147034e) (w 0x1d1c3b780af0916 0xd7c011876b0e2a 0x943978249054e 0x2be2c08a1e804b)) (q (w 0xd420a3c46b09cd 0x1d0a0d3c5c70c22 0x243c37d42499396 0xab62f08230854f) (w 0x1c321a2cae10df5 0xd161a2843f15c2 0xd463e9843f0f15 0x7a40a1834508c5))) (q (q (w 0xd7e1118272868b 0x1bea1bec8ef0585 0x118c21f83d591da 0xbc421443e180c6) (w 0x64c4f643fb85da 0xf84476870c88db 0x1a447643e180c6 0x1c32153c2a708e3)) (q (w 0x1532153c2a708e2 0xc344e54497879a 0xc343a1449983da 0x25a224cc1ed0932) (w 0x24dc16144b5833e 0x9bc0688223097f 0x18bc273c0b311fa 0x243c31d44fb8c66))))) (q (q (q (q (w 0x141e32586490822 0x1441a2c3e10689 0x2b82153c499054e 0x1a442e81e90286) (w 0x2074476806310c2 0xd1436a42a7854e 0x1bcc20884710932 0xa9e27d82a70e82)) (q (w 0x7a40c9807b13b9 0xd1642b898b03ca 0xf861a28275097d 0x57c0c9814112b5) (w 0x41c031834503ce 0xf8406880ed01d6 0x21ac028434590c2 0xd1608c834507c3))) (q (q (w 0x44003800d1421 0x7aa24cca9f0282 0x17e40af84fb80f6 0x3fa28cc2f10326) (w 0x1a9a28ecaab0376 0x2b0c25a85190012 0xbc428e452785e2 0x14a606881068a3b)) (q (w 0x149c02880690a3a 0x4641a2873713ce 0x1476208890e868b 0xa2406580c90689) (w 0xa9e28382a704fe 0xb0c16381b90605 0x41406c878c868b 0x141e38686970166)))) (q (q (q (w 0x1a5438586c70f15 0x104442f84628a4f 0x154e41481e68a57 0x70c2b1c1bd0589) (w 0x1f4c46a86948ae3 0x434295c52b0e82 0x88c13742a7854e 0x174e03d81e88b9b)) (q (w 0x139c37e45e183da 0x21ac36f44e78e66 0x9fc2f8ca590a32 0x1d3c39984e70512) (w 0x17e608c82a70c7a 0x1e7439988d50d11 0x182e42981048c03 0x1802306c90d0f31))) (q (q (w 0xa9e15385f9021a 0x17e618b831b0811 0x50c0e781e900a1 0xab2308c1ed00c6) (w 0x18ea156c121011a 0x13342a0461780d2 0x19de03d8a2a8c37 0x1a5e1da84f914cd)) (q (w 0x101a368c33d074d 0x7d40ea46d7867a 0x64c02888c503ab 0x7f60fe830c8db3) (w 0x18bc37d807f11f1 0x414059830d020e 0xcdc02f407f81a2 0x3fc0dd804f017e)))))) (q (q (q (q (w 0x12fc027c937058a 0xa4c14d80cb00fe 0xb8a03fc10d054e 0x250c38641bb8b96) (w 0x1b3c17882c285c7 0xa4c14d80cb009e 0x434153807f05c6 0x1fe03c8896809f)) (q (w 0x13e153828d009d 0x23f4065c8d50cf5 0x172e47e867a897f 0xfaa25fc0d1097d) (w 0x13c25f46df8136 0x11fc06542e385c6 0x13c1538293068a 0x6fc52040cb85c6))) (q (q (w 0x32c28342e38386 0x13e153828d009e 0x32e11188f10de5 0xbb4178829b13cd) (w 0x2cc47780cb0586 0xd1608c80cb8de6 0x12fe33f86c70e61 0x13c15386f30196)) (q (w 0x32e14682a6809f 0x23c437e404f809e 0x13e02784e6854f 0x13a283c0b30c15) (w 0x2cc37d404f8196 0xf5630b83d48197 0x1e2a305c81d08c5 0x2ad434a47fb956a)))) (q (q (q (w 0x217c3fdc7fb0d8e 0x43c42f860b021e 0x185c08447ff8532 0x1fee3fd860a904b) (w 0x1ffe02782850ffd 0x1ffc414c5070df9 0x13c142804f021e 0x75603481d4809f)) (q (w 0x60c0ea47ff80a2 0x132626484a683ab 0x1d0242dc61111d9 0x8f4398485d956a) (w 0x2296208878a90db 0xb0a45fc10d08b1 0x1164468c0fd01f2 0x18bc36c842891d3))) (q (w 0x3e4162818308fe 0x13c08c834501fa 0x13c45f829b0526 0x182a1a2c04f11d2) (w 0x88c027843911e2 0xd1602788e9068a 0x60b851a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,564555065922452710034360025104),(16,10847144907794660253719),(17,12483739734),(18,12886425686),(19,9187577560622870315190),(23,1040455770549117063),(39,1135028064927031383),(40,1425454),(42,4726373434563204072960972771655851),(48,1067447680156934282),(55,163421989087055435124835434502),(57,792729752825897095),(63,96218677321867),(67,1139543212648169648),(72,72846193342493847952310448),(74,873796744135131270),(87,76473745650166568704188588),(90,127558852468871),(94,12215058583),(95,1026919683100868776),(101,100061598638103),(105,15089733908563463725062),(110,9187564044322738634838),(123,103914251894922),(133,1062978718233125037),(142,1135040155125350486),(146,139104932995265),(147,873792345753075846),(148,873796743799586950),(149,124804368777350),(150,14905419600110310195234),(151,873791246241448070),(152,873793445264703622),(153,873797843311214726),(160,107214464712872),(162,129206173704365),(163,517972787932512298),(165,616566985757421333402327842989),(168,8744810635517526139046),(169,1468229558448218118),(171,792729753027199111),(174,623993417178057513059625566343),(179,8523413684433464967302),(180,1035927981128999046),(183,626472622319213125292392939692),(194,8892357580805304238225),(195,616566985757421325704538464401),(197,544997683829080129),(198,2028384577127457100133599765872650),(199,14942159963120948363279),(200,10994736881380184383498),(204,4949509652879197543757999110463644),(206,1171478),(210,73450914385104509913620614),(211,19940691821695221934719340174572306466),(212,1053937981860438154),(213,1053944578930204810),(217,136904701657289),(221,2515266397298923014271456770277404),(232,1085466478122246230),(234,94012606636049),(241,792729753093464079),(254,4362412049),(274,114910777696422),(276,1139544311153205436),(278,14757656497436332810258),(279,18943527341843943880276972752645275665),(280,11289920815357093109778),(284,846779546430840979),(286,517963990832963606),(291,837769598330101906),(292,1135012665723912256),(293,1089971177462849682),(294,1089973376486105234),(295,16980476085),(335,136352328212647),(339,100062001291314),(341,127008761110697),(342,282270278373146871828672757766),(343,517972787932577842),(361,111613115228333),(362,14351864157160289263626),(369,1121528813870096557),(396,32039338462675541940101126),(398,53332555776029),(403,14499591248083033849922),(406,138555110088899),(409,12215058455),(417,563013731606028348),(418,76169411027719138619170903),(419,127008157278374),(421,13724936103721805086772),(424,1135043453593067613),(431,98409981984790),(432,76473450479740094625972418),(433,1117024664621293736),(434,1094503917571219657),(439,1486246156249423882),(442,128656552321162),(446,103366643826710),(456,8154384215269987958920),(457,7674638264414590042248),(460,1058470171273150607),(473,14942313105852063088706),(476,1085492868750647490),(479,6752197464743073595478),(480,79170608947215),(487,2028466291749516060052333485178886),(490,819734303059140655),(491,14228807826),(492,16242073746),(493,14831853656),(496,11677474833),(498,1085494515601842321),(501,14564352146),(504,14351864159359312551942),(506,133605831155925),(508,1139547611231781084),(509,6973711533059362496566),(528,9187505488733100589209),(529,1026942225639678146),(531,16644776088),(532,819754099772031030),(533,517963990832963654),(547,123315045737123898500644930),(552,2028478672963555933725056765018140),(556,16913244316),(557,133605831188693),(566,623994626214584604382704558251),(567,194621209395299),(568,47832447180817),(570,73449401725068866288173190),(571,16242229475),(572,16242262243),(575,12013199415),(582,56628540227631),(586,950361788171845811),(587,522480784801194034),(588,68915671624575129729958038),(590,136355079839911),(599,508966138433773641),(600,517963990832963609),(601,2454431560583041301546289728946210),(602,846779546028187787),(603,9335174031210683621558),(606,13282196222757367775281),(607,864776896201097271),(612,1121523314097201318),(616,1117024664621465768),(617,8929021365024385925136),(618,5111781311226231937892171847663784),(619,1117024664621220008),(621,1139547609687883957),(623,37782879880570133077647386),(624,119305401016411),(627,864793945006932055),(637,96218677297287),(638,1044962120431968425),(640,100065759125554),(641,869297543963680892),(642,8707921672960638042284),(643,85768350130231),(645,132506923409578),(649,62128917282833),(652,7158178974346683719837),(653,1139531665762648237),(654,563016480385097815),(655,4929100957977402469016370397888576),(656,9298240006267967209642),(658,9335174030111037423789),(659,1116992773615976535),(660,1269774),(661,9298276011420787941463),(680,3691397145),(681,788223402808188988),(682,1139547611231649980),(689,1067456478330593434),(691,2069053394179905602635720538259522),(694,297140974714950986839901093940),(695,13724936101522781667380),(696,130304678666394),(702,9187577559523492823249),(706,76473708765689468830515373),(707,824254950485901447),(708,9298276039463032750258),(726,136355885326525),(732,14351864145614343323654),(733,132506721984657),(734,14499438098204019736582),(735,837768498281513018),(736,14315123789751604543522),(737,14942159955973048975366),(738,15089733908562725388294),(739,15089887040847405711394),(740,73146875099735434166681735),(741,819740899927097370),(742,12012937238),(743,3187015),(744,846779546028261515),(745,96768768655495),(747,1139544311153000629),(748,3186987),(749,136349643382900),(750,1135043461848514738),(752,96218408607793),(753,914334090999971996),(754,1035908187906162790),(755,2028448957264014187361744988487686),(756,14647165200672710262850),(757,3285347),(758,596757225045801650684908077250),(759,15052993570294320398402),(760,3935250507998114626395454707343377),(762,252561531298705554139634548742),(763,3187019),(764,5839020054),(767,1089951383434608754),(768,138551351279712),(769,1044962122311065775),(770,1080944184179867760),(771,702641815480746012),(772,1116972981198831736),(773,76171513979064288423977047),(774,440744437123748379979445403674),(776,3288653839),(777,1058448728514674830),(778,62128917250121),(779,79170877382671),(780,1053922586415644778),(781,1121528812326486185),(783,15705358563),(784,1139516821147582617),(785,1099011912359174291),(789,50033618018329),(790,76473745654662473696542925),(795,4362559517),(802,8929251051358054056050),(808,810742502202212376),(809,1139544858761240749),(827,127005405601927),(828,94015492808802),(833,1085489020191482032),(843,4612194984015662948369),(844,414381199000559645),(845,869297544366366874),(847,819735405792378934),(849,837749804301860922),(851,864771402066083904),(852,1053937981860438171),(854,98967590600790),(856,80273610948698),(858,80273610948704),(859,64080595611984007657504902),(861,1139543211641372845),(863,846779546028163211),(865,68723436568605),(867,50033617985565),(869,133605831123122),(871,1135006073687965820),(872,114362766442567),(873,1058448728716075162),(875,109407313256470),(878,1089954680828477532),(879,14564352155),(880,117269494144196338226946082),(881,14942272563556993163270),(882,4362559541),(883,122105197422654854925770786),(884,102816485294234),(885,1094478076094660755),(886,1058449279075868826),(887,1094503917571219669),(910,702641815480746077),(936,1085463729074946190),(947,1134987379708313724),(978,1053941280395296874),(986,76171477310752275358351477),(989,9150675058121249792105),(991,9298276032309361516649),(1002,8855301942176215605295),(1003,132506722107561),(1004,1117019159009239136),(1005,6107389974),(1006,136351925075990),(1007,102816283074587),(1008,102261024579611),(1009,1094503917638443206),(1010,8486322025257252274310),(1011,5132066196407620016681475903127746),(1012,15839617219),(1013,8633913992245169733770),(1014,6107389966),(1015,463901001410535466),(1016,1094478076094898346),(1017,7583834159),(1018,1080949679992873053),(1019,50033618018359),(1020,62128917250065),(1021,9150404801460536311895),(1022,8965991420966902775942),(1023,95661874036753),(1024,3691192334),(1025,102266796662930),(1026,139104596893867),(1027,1139543212648366288),(1028,1139547611231568050),(1029,1139543212648317130),(1030,15089828501748159987722),(1031,1139513522008596634),(1032,80273610948694),(1033,707150362641645626),(1034,1040432131049119914),(1035,98410317701146),(1036,16980418780),(1037,1040432131183337622),(1038,136351656386614),(1039,7121294490094010843182),(1040,123617277192009961460531234),(1041,14315123807345938333762),(1042,79170877382678),(1043,16980418748),(1044,100066027896919),(1045,133606032556210),(1046,1139516821147631770),(1047,846779546229497995),(1048,103366643826827),(1049,1058448728581857446),(1050,1062978718233223343),(1051,1139547611231699122),(1052,103366642786331),(1053,1094504467595583658),(1054,1094503917571162290),(1055,1139547611231748312),(1056,1121524407836917846),(1057,1085494517078286505),(1058,1044962120432017583),(1059,1040432130981970062),(1060,1035891143059628115),(1061,1089997560506671187),(1062,15503745190),(1063,1139544860908757149),(1064,1053905541636317280),(1065,10469769243),(1066,1099011913835569335),(1067,102816149790859),(1068,74962293209726508034556072),(1069,47832447197223),(1070,9150449805020881412160),(1071,16912711773),(1072,1450049),(1073,129206173802669),(1074,1135039063399211180),(1075,131955691233424),(1076,136351657074840),(1077,4362461201),(1078,7084067686645966045206),(1079,9298244509314483323049),(1080,864788446912544912),(1081,12550840474),(1082,132506990542913),(1083,16616688732438838669006218255830958086),(1084,2028404384168011861222355525255174),(1085,15637356660),(1086,66528238903321),(1087,1044962122311000233),(1088,851282596369686674),(1089,6272586602632224104499),(1090,129207784136843),(1091,1139543212648317098),(1092,1139531660124684353),(1093,1139544862318485724),(1094,517967838720778295),(1095,139102986346675),(1096,139102986403957),(1097,139104060407989),(1098,103915594293390),(1099,96218677321870),(1100,517946946456313882),(1101,9334899240155627520048),(1102,1085497268072218825),(1103,138548934877277),(1104,16442663000),(1105,1139544860908855483),(1106,1116946039942357079),(1107,563012083009683516),(1108,563012083009585200),(1109,74962293209726508034818248),(1110,136352328163480),(1111,66528238821401),(1112,16442663016),(1113,8965662612559271223334),(1114,1094477526070509718),(1115,1094477526070542490),(1116,869297544030929050),(1117,1085497268072095913),(1118,1035875196986581031),(1120,12027736551604970209352),(1121,136905573990569),(1122,819750799357165583),(1123,1094478076094881962),(1124,5838684185),(1125,1094498968359362743),(1126,68727597850712),(1127,563003285842837578),(1128,121508585685149),(1129,1121530463808970968),(1130,8389140509),(1131,1049465169229701263),(1132,1121529913046163637),(1133,563012083009732682),(1134,1121528813870252208),(1135,50583642390587),(1136,132502963167313),(1137,1085481867526471745),(1138,134702725243050),(1139,3959660566),(1140,138553297690802),(1141,1099011914909311159),(1142,5838921742),(1143,1269782),(1144,5838921778),(1145,1040428282691272873),(1146,6107144214),(1147,14563418192),(1148,68725987041360),(1149,48384350666807),(1150,5838921754),(1152,1121528814205984976),(1153,53332421574685),(1154,103366643761299),(1155,810743601982406702),(1156,68725987016733),(1157,47832447205401),(1158,73448811145479500027363354),(1159,68725987041368),(1160,1085497266528559277),(1161,9335174029561080512725),(1162,127558852821161),(1163,66528037625944),(1164,563016481123041333),(1165,132506923581645),(1167,136904701657257),(1170,127008760971399),(1171,9150670557827942441133),(1172,1237006),(1173,75264524642039040540418108),(1174,8412526040113757782109),(1175,1237018),(1176,12684107824),(1177,1139544860908806301),(1178,7158129430352400441490),(1179,1548353),(1180,134697892724818),(1181,66526292623385),(1182,6107144206),(1183,121509726724252),(1184,5838675982),(1185,10402586679),(1186,1085496718383251629),(1187,68723839295536),(1188,1139543212648267957),(1189,8966135548799832473746),(1190,9335079443521531822237),(1192,563013732679901276),(1193,1103485275349622938),(1194,124802355322930),(1196,132506990485680),(1199,1085495065357689003),(1200,127558852821063),(1202,1139516821147566234),(1203,1139544311555645621),(1205,941301804506161199),(1206,1135039063264878779),(1207,1058449279075852442),(1208,14026547292),(1209,8560329705972183711912),(1210,8929061901822569136274),(1212,1139516821147631786),(1214,8670987639222433071242),(1215,4243237584543737667631),(1216,8389140539),(1217,9335169527061300076717),(1218,1139544860908806325),(1219,1139547609687875765),(1220,8929070911221921120426),(1221,842273746773524627),(1222,1139539913106366621),(1223,136905372827817),(1224,1139547611097555113),(1225,4280162589091381600311),(1227,8966176069101918019757),(1228,8929305058264664907793),(1229,1099011915446534322),(1230,139104597278893),(1231,1035927976296177703),(1232,3691200537),(1233,53332153073689),(1234,1121528813870399654),(1235,1094478076094898330),(1236,1121529911972421813),(1237,8389140533),(1238,1139544862318100653),(1242,522480785875066930),(1243,136905372827849),(1244,1139547611231699156),(1245,1085496716772614289),(1246,9335174031210683580598),(1247,20771621605574722358532351492748804162),(1248,1393959929388077116453983849704481997908934722),(1249,1139544861915439277),(1250,4624869764775942602002249773301894),(1251,8412584591307564245134),(1252,463901001410535438),(1254,48384350765111),(1255,702630267789516861),(1256,1085496717980573866),(1257,563013731270271005),(1258,83569326612506),(1259,100065759461402),(1260,8412526042313250930856),(1261,517964540790104090),(1263,7158183480145401471146),(1264,7158183480145401471149),(1265,127008760971335),(1266,9335169527061367193780),(1267,864790096045736000),(1268,58035339234529919429312576),(1269,824256600088977543),(1270,9298244509318241452204),(1271,102816283992218),(1272,8523143442064859005063),(1273,1067455927970799786),(1274,1094503917571063974),(1275,1094503917638443174),(1276,12550840490),(1277,517972787999858726),(1278,96768768688297),(1279,11745444009),(1280,76473487157030168680571050),(1281,14832787602),(1282,76473708765660331235451051),(1283,6862977020473640075402),(1284,9335169526511208620205),(1285,1139539913509134509),(1286,1139539913509036205),(1287,842269349196808334),(1289,837755298839748666),(1290,1139543212648366256),(1291,9297978721614351261750),(1292,846779545893945483),(1293,1139547611231781052),(1294,8486321992267675230262),(1295,9335151511563211866284),(1296,626471413208682846405227020459),(1297,564558995484809328130700501135),(1298,1058470170803527855),(1299,129205167055017),(1300,544997683828563985),(1302,792729753027223687),(1303,96768768532615),(1304,76473265980763713637466300),(1305,1085496717980590253),(1306,130303873360038),(1307,70729023428980979902275750),(1308,128655344132265),(1309,544997684567400496),(1310,134705611301043),(1311,73450656274812013314064562),(1312,1121528814205984944),(1313,1139547610761617589),(1314,8633918499143869104299),(1315,1139544862318485692),(1316,1139547610761887925),(1317,9003105586046356045980),(1318,486447590205251631),(1319,1121523315976298665),(1320,9298280541963685331113),(1321,517972787932479526),(1322,10201538649),(1323,16644243545),(1324,98967590600800),(1325,1053925882802675799),(1326,1089954680358510679),(1329,128104850071694),(1330,68915892985501815422681256),(1332,70730536080009972552138919),(1333,153824247165813226898073070772647151149090),(1334,16711983256),(1335,58639839069350577686372486),(1336,1103511113872875695),(1337,16617053857906804222925970537476907014),(1338,14564303000),(1339,9150666051479267508390),(1341,869295345074798638),(1342,16175112368),(1343,614091105974070521880817033383),(1344,1040432130981437511),(1345,134156727894237),(1346,9150611980242568675448),(1347,1116991675178483832),(1348,133047350132758),(1349,1135040155125456982),(1350,85772310077578),(1351,132505178177688),(1352,846779546565165223),(1353,68915893012529460567990440),(1354,70729097265498520043225259),(1355,8892389116999019921579),(1356,522480785270988887),(1357,1067456478330634413),(1358,124806650757288),(1359,8412557571359201657000),(1360,564559297457987292910505246854),(1361,9298249016208954138736),(1362,66528239034471),(1363,8670843516337842946223),(1364,1094498966211616915),(1367,851276548451647627),(1368,9298240006267967250602),(1369,8671010152272834715817),(1370,66526963794007),(1371,47832447107097),(1373,1022419931495760042),(1375,136904432869548),(1376,1139513522210095258),(1377,846779546028318867),(1378,68915929865476964667949194),(1379,76473450484243692709707952),(1380,10469466139),(1381,75264524642109965081100456),(1383,1139544861982597307),(1384,837755298705260571),(1385,102264782405655),(1386,1035926881885814886),(1387,3154296849),(1388,73148645811492583603830831),(1389,8633913975197638459439),(1390,50031738871825),(1391,132506721845393),(1392,5838921766),(1393,94011465785382),(1394,62126769537071),(1396,6442934294),(1398,16711983320),(1399,6936818045462236225706),(1400,1139531664621248600),(1401,1139514067938713688),(1403,12215058458),(1404,1067480117562171565),(1405,136352395141209),(1406,71636012991137276994363562),(1407,112736502093620529255030818),(1411,6899789433930282745942),(1413,96768768688267),(1414,477901983808778872989948846166),(1415,8633913992245169700999),(1417,9187573052624927580329),(1418,563012082338586641),(1419,623997044324487282614945054891),(1420,563012083009732650),(1421,1085466478122491990),(1423,68725987016790),(1424,76171477310722034492948540),(1427,133605830836370),(1428,106115087179799),(1429,869293695672983638),(1430,96768768655375),(1432,579425760714622238660811366566),(1433,106113140441104),(1434,869294789412184080),(1435,563012081599881233),(1436,136349643186268),(1438,12885606460),(1439,9335137998015349260457),(1441,1040455770549117094),(1442,12886351958),(1444,12886450262),(1445,72846193301952654273282217),(1446,274752016553828374),(1447,436899197137412125),(1448,105558888120368),(1449,105564995239996),(1453,76473450448196203590320301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076580,get4 s2076580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x192454385190ffd 0x2ad40c182330ec6 0x3f4162810d0872 0x182c144804f01f2) (w 0x13c21c885d068a 0x23a4305852b0c16 0x43c22c4345809e 0xd16027834508b3)) (q (w 0xa242f844e789ce 0x1ccc3a7810d0c7a 0xd1427382330c02 0x13c22c804f11d2) (w 0xd162098658809f 0xef4266821b0a81 0x64c10281e688b3 0x1466487866089cf))) (q (q (w 0x7a2295c19b13a1 0x7a22f8c20b02aa 0x2b12300c15502f6 0x92a305c141001a) (w 0x3ac07c89870aaa 0xf5402846d985ea 0x1a424b86468fff 0x20142af85730212)) (q (w 0xa6c05f485d80a2 0x2176111885d117f 0x704474c9710105 0x230c21c80cd017e) (w 0x155450d8071009a 0x92c08c80ef0ae6 0xae404c86d9104e 0x18ba026c04f0526)))) (q (q (q (w 0x14442e80b303aa 0x209c16287ff0526 0x34a038c2f5021a 0x41408485ef00da) (w 0x15fc2da845706ee 0x1dfc0288805037a 0x2cc34387490d5e 0xf3c2a640d38df6)) (q (w 0x1b434586750d26 0x41408480d901c6 0xff42a6870883ab 0x14406981d50166) (w 0x115c1bb85730abe 0x20142bf81bd0b6a 0x88c41382c5017e 0x92e238863283ab))) (q (q (w 0x1b6403882b98de6 0x752038c051021a 0xa6c05f82f3009a 0xa4c206840f00e2) (w 0x1362058aed009e 0x1bec038c9030cf5 0x13c06886d911fa 0x6f41ed85b483ab)) (q (w 0x1b6614988be87b7 0x13c162882707b6 0x33c57686d88fff 0x75402787ff05e6) (w 0x434125404d809a 0x754363867e83ab 0x18f20eac6f30e62 0x92e37e810d08e2))))) (q (q (q (q (w 0x92c238c6c70d11 0x144026877d0dfa 0x92e14d860a809b 0x209c4c385b5037a) (w 0x1b6617a88d10582 0x10e43ffc3fd0865 0x34c0de85b5020a 0xb04068829b0c16)) (q (w 0x102c57682930586 0x3ba069c40d081e 0x1c1a42ec011001a 0xc2c08281f70166) (w 0x144068885d08b2 0xbcc1648aed0526 0x116412582c688b3 0xa4c06982f30497))) (q (q (w 0x1bca069c40b15da 0x34e41480d3097e 0xf6c22cc8fd0df9 0xb04149829b0c16) (w 0xf6e16180d1104e 0xbbc1798aed0495 0x34c1ed805103aa 0x13c02686d90232)) (q (w 0x34e23886fc809b 0x13ca026c0cf0099 0x33e0cd85110bc6 0x16d2026c28d0099) (w 0x7564a6833b0a2a 0x92e08683e10c71 0x208a1edc8d50d09 0xf741bc806b05aa)))) (q (q (q (w 0xd4c2198435127a 0x1104082846508c6 0x1db43a2847181b2 0x1da43b584bf8d56) (w 0x29ca45fc6f90d0a 0xf4c1ee837900da 0xd4c2198435127a 0x364220846508c6)) (q (w 0x22fc120877711ff 0x1d14028824b0d0a 0x1cbc3b486ab0eda 0xb0a125c04d0ed6) (w 0x1dc449582c90a52 0x1a458a89c90eea 0x10fc086863903ea 0x1cbc3b583db0ed2))) (q (q (w 0x14a414686f88a53 0x92c02680510ef6 0x1be425f80508a53 0x1dac36c86850ed2) (w 0x1341258529051a 0x92e47886fa809b 0x144478886b0c5d 0x43402882b90446)) (q (w 0x85c10d80be8573 0x11fc40e8070897f 0x19fc36386f28a53 0x92c15c85288db3) (w 0x18ea125c223009a 0x192215cc05110d6 0x1044579452990d6 0xbd40288529117f)))))) (q (q (q (q (q (w 0x10e4448854c923b 0x1cfc20883cd08c6 0xbd448e87310e82 0x17ec1db4891821a) (w 0x163c1aa83270fe6 0x112422685b30abe 0xc9e23184670872 0x1e2c20887490efe)) (q (w 0x24761448a9e8bf7 0x1e0403e85fb05e6 0x2a722fdc68700a2 0x1f3a490c4f10512) (w 0x1ebc364869511fe 0x1af447f49238ec2 0x1f0c34787a30eaa 0x9044c1891c8d7b))) (q (q (w 0x11ac2b34755890e 0xf34215854f069a 0x10ec340868b0d26 0x118c2338441087a) (w 0xadc49045678d7a 0x159c4c1875513ca 0x1442fd89230822 0x9041198223009e)) (q (w 0x19fc47f873e8acf 0x1cd4352872b0e62 0x224408c80510ace 0x13c111824b0482) (w 0x10443fc424b809a 0xc343a086330e7a 0x6f40d485090faa 0xbd42da82c11062)))) (q (q (q (w 0x159e028810d11a2 0x1cc4570885b0619 0x11c434a45fb8df6 0x1d843d786c90e16) (w 0x9540dd468180a2 0xc2447881f303de 0x1a2c2cf830d0b26 0x1c420886c70cea)) (q (w 0x14415286810822 0x1342b385fb0db2 0xae2038c24b009e 0x9fc24c42b9821a) (w 0xbcc54d45fb8512 0x14449b83268ceb 0x1f434387490efe 0x33e17980ce864f))) (q (q (w 0x104415c83270231 0x13c026878b0e62 0xc9e20885928573 0x1a0623187ff0209) (w 0x1a9606c868b8882 0x36434046bd8d2a 0x41421684048db3 0x27c208872b88c6)) (q (w 0x1cd624386750bf6 0x24dc3aac8a10b61 0x1af635e87350822 0x17ec17986750ea9) (w 0x19fc20888f5013e 0x159c35e87370e82 0x13412580710572 0x21ac31e404d809e))))) (q (q (q (q (w 0x1b9a038c051021a 0x63c186830905b2 0x92e08280ad127a 0x1df4038868910a6) (w 0x1e3c359874d0e66 0x1a12026c051009a 0x21ac31c810d08e2 0x1aac3b687450df2)) (q (w 0x4341ed40718e5e 0x1cbc3bd886b0c72 0xf6e43586388573 0x1c63b580710ed1) (w 0x1cba2b3c051009a 0x1af6028804d07b6 0x43434280d9125d 0x18c0ec47358ed2))) (q (q (w 0x6dc22b83910eab 0x16d43f885790306 0x33c0cc80cd0286 0x17ec45a82f30cea) (w 0x23fc3bb82410e6a 0x159c35e810d0d0a 0x1aac3b587690572 0x1343a2876d0ede)) (q (w 0x2a54160404d80a2 0x6663d68644819b 0xae654e860b09e1 0x158a2b3c2f312dd) (w 0xbcc35d456385e6 0x9042b189e48c8b 0x158e41382c3017e 0xcdc19c84571031)))) (q (q (q (w 0x192c21f863a866f 0x19d602980ee8673 0xb1a35ec2ed12a5 0x64239ac0bf0c16) (w 0x21741634047808e 0x11242f741918c16 0xb642e34449889a 0x1a1c46a878c889b)) (q (w 0x1a0607286808f47 0x1a405987db0c61 0x1bc23eac051118a 0xf543ea87ed11da) (w 0xf56026802500a2 0x1c6c38b84710cf9 0x1f5637886a10e22 0x1a1c3ffc0b311cd))) (q (q (w 0x11042e5485b8df6 0x1f5442d868101ca 0x1fdc38c45cb80a2 0x172c42dc6fd0efa) (w 0x1341ea810d004a 0x172e3fb877c87ab 0xf52345c0e50d15 0x1b6433e43d5851a)) (q (w 0x1a0242eca130db3 0x1a430b88918672 0x2246448863a8c2f 0x18c235dc2ff0d75) (w 0x2172462c05110d6 0x9438b88c5021a 0x1fb43c6485d809a 0x185c0fa830b05a2))))))) (q (q (q (q (q (q (w 0x1a043d148c59122 0x1e8e462810d113e 0x1e2c20882c915e5 0x2b7432448c58616) (w 0xb242d9855f064e 0x231418586810872 0xacc16586e6918b 0x2b43f681cd031e)) (q (w 0x18fc31d80e5020a 0x23140fa86350c52 0x1e140c482b2839b 0xb3c06b853f0a12) (w 0x7b4343896b0f0e 0x12ac2ca463583ee 0x1a54348841115be 0x7dc31a86810882))) (q (q (w 0x734086830d03da 0x94028885d0f46 0x1a220e6c3d5009a 0x2b7431e810d0496) (w 0x1d3438c877d01ca 0x1440e6878f0d66 0x14f20e6c04d004a 0x2b74319424b82ea)) (q (w 0x1a2c33f43d58e62 0x14439883d5021a 0x7343878733004a 0x32c3b4404d809a) (w 0xc9418f84a08197 0xf5611d80cc839b 0xf3c2e280ad0809 0x157c2c783550bde)))) (q (q (q (w 0x10e421e843b0b66 0x38c31ac46308ce 0x1a2e08480b1020e 0x10f423283790869) (w 0x1d40b289f08f47 0x2c1a42ec0390172 0x1407748c581da 0x2fc0c8491d8006)) (q (w 0x24861788a188323 0x5600380110029 0x1cd617782f30e69 0x146a491c0e50de1) (w 0xeda28dc2ff08aa 0x1c9a1dbc5e90bfa 0x17a639487170a3a 0x1f4c2fec43f0d01))) (q (q (w 0x2340c7492b8f16 0x144417f8a1a811b 0x86e10d83e48a23 0xf9607680eb0d69) (w 0xb0a48ac1811229 0xbb4356494f8476 0x1c008860692a7 0x443024607801a)) (q (w 0x153a4abc00d000e 0x2576115895b879a 0x1f1e3e3843f0f09 0x258e27881b90a09) (w 0x155c2ac809d1005 0x155c24a8558813b 0x3c190897c892b 0x3a42e14803864a))))) (q (q (q (q (w 0x50c4f140e781ce 0xf261e485e681d3 0x10da2e1c4410cfd 0x182a4b4c0e306da) (w 0x5344fd496b836e 0x25c617c858492df 0xb0c16382e70c15 0x1c8456e864292ef)) (q (w 0xbe417b8a9c92f7 0x260e0ba84a292fb 0x15624cac0bf164d 0x1ca212ec25d04ce) (w 0x226430649af8fda 0x26c6087804c8c1b 0x1324d9cb370c71 0x39415949cb8622))) (q (q (w 0xcdc3ff860693a3 0xbdc17d84290b7e 0x11c43c3460785f2 0x1b043d387590d22) (w 0x224431847ff8e0e 0x1ffc0898465076a 0x1ffe087885f0c63 0x29f4542876316b5)) (q (w 0x2246092828f117e 0x2b64220897f0d19 0x2b6c4b9897b1426 0x13dc29b857b08f2) (w 0x10e449685b50b66 0x144293841108c6 0x43c19b81ed0046 0x8c448821d042a)))) (q (q (q (w 0x216c02681251396 0x1044495421d8046 0x8c14c85e908c6 0x1a0406581088bd3) (w 0x17a230bc7d50c2e 0xaca2f4c10f10be 0x394087868905ae 0x1c643be879d0312)) (q (w 0x14410e85e90f2a 0x22fc2934189809a 0x43c026821d8532 0x216c4e58023009a) (w 0x1ffc01145278046 0x1440c4852710b6 0x258a0c4c023009a 0x154285452792fa))) (q (q (w 0x15ec22b847706e2 0x85428282b9021e 0x12241dc8087100e 0x149c2da85b107ee) (w 0x185a02ac8030a12 0x8c028810f10be 0x1340c480550226 0x1bf4087850680ab)) (q (w 0x156026802300aa 0x1e743be88170c19 0x214c34482d70dfa 0x1320c4c7190f3a) (w 0x8a1b8c0230c0e 0x1341b889b1043a 0xdc64d880231052 0x1c5c34380cb11cd)))))) (q (q (q (q (q (w 0x217c31880228a0b 0xdc44d8885f0312 0x156026805100aa 0x15408782eb0439) (w 0x11c43b44189809a 0x1be435587450eda 0x43c02881890d0a 0x20a43b54189809a)) (q (w 0x626026810f0312 0x87609d857b143d 0x1da431c80691279 0x624028804f0d0a) (w 0x43c02680550226 0x13e0268295009a 0x13a02ac6810db1 0x195a026c04d050a))) (q (q (w 0x1caa027c6610fb6 0x1cbc0c4c413014a 0x72402687310cb2 0x11c656b863886e3) (w 0x141e0088a9d1329 0x1ac2285c0a51049 0x149e008800d000e 0x142e0c481110a15)) (q (w 0x142c2f4caf30ef1 0x7240268a5705f6 0x1ac03686348a17 0x196c33086710d16) (w 0x142c332864f0cbe 0x724026828714ae 0x239c38b450b85f6 0x13e02781890d0e)))) (q (q (q (w 0x1934330844100a9 0x1da2027c04f014a 0x295c02786851206 0x1564778562809f) (w 0x17a22b1caf30ce1 0xa0c02a8563014a 0x295c02782eb04fa 0x142c0e4804d050e)) (q (w 0x1563d48956809f 0x149a027c04f06e1 0x3e42da43718f02 0x149e30589788a17) (w 0x18ea00ac6410029 0x29456b45638222 0x158e33085630ed2 0x17a633984130ef5))) (q (q (w 0x295c231856310bd 0x1dea2b1c1c9009a 0x158c21f86730312 0x1341438a5708c6) (w 0x104c33445638392 0x1836209890e8c0f 0x158c32c81890e61 0x1cbc0e4804d009e)) (q (w 0x20da027c04f0ac6 0x4ec4b84563817e 0x18c64d7878c8c2f 0x18d639480e50f19) (w 0x1772320c305009d 0x1b0c34a45dd8c3e 0x2c7a345c7270fa6 0x23343e446c394ae))))) (q (q (q (q (w 0x10642f746d98f9a 0x1f2a395c3ab0762 0x1c55046d98db2 0x287a3eac00d0282) (w 0x284c38b46538ca6 0x19f406c87168fff 0x239c3ed86868cfb 0x200e0be84a28d0f)) (q (w 0x104c3ba481782b6 0x296c3b948258cda 0x195c20987149053 0x193420986849123) (w 0x239e2098660917f 0x179430489170c09 0x1860e280608bcb 0x248211cc2ed0471))) (q (q (w 0x49430b490381da 0x216653e88588c2f 0x6322c2c13b0b09 0x48443b411f823e) (w 0x52e09e814a831b 0x2420c3c13d030d 0x85c0c3409194fa 0x18ec2208626830f)) (q (w 0x21de0de860a8c4f 0x1e52293c0bf0a4d 0xc8c2ab492189f2 0x165446687be9257) (w 0xb9c1728a868f7f 0x255e0e18520925b 0x258e34680db0f05 0x4a2419c1551065)))) (q (q (q (w 0x104438c4971847e 0x25b44ef47158e2a 0x4116496d8342 0x16543df87ba8003) (w 0x135626a8858845b 0x1a12116c22d0db1 0x10443bd46d99366 0x12c08f47bf8f3a)) (q (w 0x47e1da83388097 0x29624bdca3703c9 0x25f63568a870822 0x1e5a1ffc3ff0921) (w 0x12463e587750822 0x1e2a4bfc7150e4d 0x159425949958882 0x15960a189fa8967))) (q (q (w 0x182a4d7c09314dd 0xea436849b18326 0xb0c11f81268da3 0x2bfc1a549b3858a) (w 0x170e2e187308697 0x3fa4e5c2f51365 0x48c2a740ff84be 0xf3415741238242)) (q (w 0xabe35f89b284bf 0xf2235fc0991551 0x59449243c987a2 0x24960af8b0e87a3) (w 0x7a40f5817b1361 0x6a60d489f89367 0x277624284870a75 0x1dd43bd82df114d)))))))) (q (q (q (q (q (q (q (w 0x1f92453c6850ee6 0x4c4a549e3833e 0x1cc24a5c3250646 0x39421949f181ca) (w 0x284e2bb88d29423 0x1a0a50cc14d03b1 0xe161c281450712 0x7a2341c9210f2d)) (q (w 0x14244ac42138426 0x24fe197893e9243 0x2fa515c0d91341 0x11d251bc23b0326) (w 0x28dc1614475896a 0x11d45168a37858a 0x1ce0b1807294bf 0x269c02b80eb024d))) (q (q (w 0x3ac09540578fe2 0x13260ac84c894c3 0x1ff407581270581 0x298223ac4b508ea) (w 0x1a0c3ce4a6181da 0x240e481800c8d07 0x49a533c10f0541 0xb244ef4a73833e)) (q (w 0x1bf253cc30903da 0x2b8a542c70d121e 0x5343834a9583da 0x29e41864a9b8f72) (w 0x8444f0862094f3 0x82405f4aa185d6 0x6844bc89df0476 0x158a554c2eb104e)))) (q (q (q (w 0x7b40f14563953a 0x78e186810904e2 0x27fc24cc9f90931 0x161e01585869557) (w 0x24aa2e8caaf0ba1 0xb40b4492b864a 0xa5c14889d882d3 0x79446b81e6955b)) (q (w 0x4143ed8ad091af 0xbac1488988955f 0xa4441389b09573 0x26c617582971572) (w 0x2ae60d085e309e9 0x45a55ec193038d 0x14c202ec08300ba 0x20e1d584650706))) (q (q (w 0x2ea1c1c0d7020d 0x45a562c0030016 0x23c2f34acd929a 0x2142f343df87be) (w 0x208418443e987d2 0x145c4884ad1888e 0x2b5e2bf88d29223 0x237256cc44f13a5)) (q (w 0x41256dc9010382 0x21605080c5010a 0x662050c41108bd 0x66222fc295051e) (w 0x243c3c44add84fe 0x1ddc0c4866e95c7 0x1f3a573c799009a 0x1e6452e84110526))))) (q (q (q (q (w 0xc240b6882095d7 0x57c309416d861a 0x13ec03c812895eb 0x2c060b084a895ff) (w 0x1022027c04f0e65 0x1f5a074c27301d2 0xf3421b47d7899a 0x2c1613185b29607)) (q (w 0x261c3564b078b02 0x1c4e24b09804a 0x65c3a849c5801a 0x257c3a84b11938a) (w 0xa4c305495f840e 0x27e44c44b1d8536 0x2c8e1158722963f 0xaca592c4c10399))) (q (q (w 0x1d5a0d7c1b5035e 0x264423c41b58fd2 0x2646266883f123e 0x1c28a81b30d6d) (w 0x240454e8011001a 0x12242c083b915b6 0x2b5c26081cd1322 0xc344f341b391a6)) (q (w 0x145c3eb85810d6f 0x150429d859d03da 0x138c0e5830c95af 0x11ac4ec89070926) (w 0x279c56a88370332 0x14dc54e80bf0f4a 0x277427b85170a12 0x72e56b84cd0956)))) (q (q (q (w 0x7b456b84cd0d6d 0x14920e5c1cb0a7e 0x72e56b81cb1222 0x132c4ee8acd160d) (w 0x6cc0e5829315ae 0x1974146869e8397 0x2408481890166 0x1d1c3a58013001e)) (q (w 0xc841d380630e9e 0x1c720e5c1cb063e 0x50423284390d76 0x241d4824f131e) (w 0x14963a78013001e 0x1d2c35bc55f1531 0x1d7c235857d0e8e 0x142429a8757107e))) (q (q (w 0x142292c7530a4a 0x18cc44a893d00d2 0x24dc4f387310cfe 0x16bc4a6839f077a) (w 0x230c2be824f1462 0xeec57683b90afe 0xeee232873280d3 0x1c642bec6370d11)) (q (w 0x2abc38b457f8e66 0x149403446878d0e 0x28c2034c1cb0366 0x27820d9c5090fd2) (w 0x6e42da41cb840e 0xe1628b8887070a 0x2432292c1970c15 0x271c0f4471d888a)))))) (q (q (q (q (q (w 0xc243ef88c88f4b 0x241e1de853e8fbf 0x1ab24c7c3c1020d 0x794479849b128a) (w 0x1dc24a2c1a11636 0xbc44a949c79392 0x2abe262854092a7 0x13e43bd82f31435)) (q (w 0x290c3564acd89ee 0x13dc27c8acd0ef6 0xb9c10189de959b 0xe943d24ad58326) (w 0x2b5435681590992 0x1ab256bc76f0e8e 0x72a597c2e505ce 0x19e41604b3b85c6))) (q (q (w 0x1dcc56684690476 0x8c09b88d908e6 0x23543bd467984c6 0x1ab44a982f30d0a) (w 0x138c0c188f2959b 0x2d0627c830b03da 0x56426483a51365 0x2b5c397876f159a)) (q (w 0x1cba264c6790046 0x2b3609a82e7159a 0x169256bcae50e5d 0xa5c56b45a589f2) (w 0x132436d8acd0d5a 0x132633c80230592 0x2b363bd8573143d 0xb7446d804b09c5)))) (q (q (q (w 0x5ac27c8b4105b6 0x1dcc2348acd00a2 0x1fcc0288b13149e 0x4d429182a50eda) (w 0x12e26480230e5e 0x12a16dc3b50ed5 0x28ac32f404b852e 0x44434281130ed2)) (q (w 0x22a43b583b50c72 0x20040e7827085bb 0xb7414c865f0666 0x1be246dc6db0df2) (w 0xa64068865f1342 0x1dec2b98805058a 0x1324011877311b6 0x236e33c804b0d5a))) (q (q (w 0x11cc013859912e5 0x1cba46dc04b11b6 0x1b6c46d8acd8fe6 0x1dec16d88a891b7) (w 0x18e441d8a1b0ee6 0x24d40f682050382 0x236c51b8ac30326 0x19e4264804b0d5a)) (q (w 0x12e011876f0e8e 0x10fc487858d12a1 0x1dac27c852f0ed2 0x1cc23a42db8ee6) (w 0x235402886390d0a 0x1d1c39781f70402 0x1a12039c1ed0046 0x1dac59b87f915f6))))) (q (q (q (q (w 0x295c48486848993 0x132431c81130222 0x1ce3b5804b00e6 0x1cc1648b0d1679) (w 0x1de401182db0ed6 0x1ce3bd87730096 0x188416dc3330211 0x1ab40ac87a500c6)) (q (w 0x1dbc3a38ad5043a 0x332264c02305d6 0x197c2a8822310d2 0x13401182eb0df2) (w 0x148c039804b0992 0x6440ac81e88993 0x8740c98077021a 0x8041648a790c72))) (q (q (w 0x134186830903da 0x1cc011876f0e8e 0x1ce264872f0a46 0x62a10ec61104e1) (w 0x1cbc3bc876b14ae 0x1ce039804b0992 0x282c4b389150d59 0x26c1eb44c988e6)) (q (w 0xb0c2ae86cb0b1b 0x1b0a12ec23b04ba 0x13243bd876b009a 0x12e01180730096) (w 0x70c50581c112d9 0x56440188f28993 0x20ec26486ad0cf3 0x11cc12e804b0342)))) (q (q (q (w 0x12e291802300e6 0x14845548a790e5d 0x148c01187470342 0x1486186872e80e7) (w 0x11920abc07b02ad 0x12bc56884631382 0x1aac3b6858b0ed6 0x13e40b585450e8a)) (q (w 0x297c31c44af8e5e 0xaf410082b70d0a 0x16241868a7911aa 0x1dbc3a3872f095e) (w 0x1402257c77b0046 0x1daa361c6f9052a 0x88c3614803961a 0x1b0c14b85888d87))) (q (q (w 0x1dcc0bd8771095e 0x8c12e813500e6 0x157c55244af8096 0xbac14b8a1f0ef2) (w 0x1b0e09a85230046 0x20dc50f82b713fd 0x287a41bc1350ae6 0xc242c882c90abe)) (q (w 0x1cbc41b8779095a 0x4d403984af0d86 0x8c02587710a46 0x12b60c98a7880e7) (w 0x1cc3568ad50e5e 0x1ce011874704ba 0x5a60f3816903c9 0x270c3bd8b150ed5))))))) (q (q (q (q (q (q (w 0xb0431c8a3d0ed2 0x187c0d081bf040a 0xb945a844af8046 0x68411d82c10592) (w 0x12bc35646c38046 0x6840f686c313fe 0x8c02580730c3e 0x12bc4fe8168895f)) (q (w 0x8c039861f0342 0xccc47a40738096 0x12be08881130d0a 0x1da2361c72b08c9) (w 0x1fcc36d472b895e 0x20dc257872e906f 0x11c623886da895f 0x271a46dca05163d))) (q (q (w 0xa3c28188db0096 0x7e423883330532 0x1be425786390782 0x1cbc175859f0db6) (w 0x11c63b48023106e 0x74c0fc8b3504e1 0x2caa0e9c6db0df2 0x44c36c41f9851e)) (q (w 0x12be238877b021e 0x1ddc2578a551199 0x11c43bd87710096 0x12bc0e782da8db3) (w 0xb743b941cf8db6 0xa5c148860b0336 0x73c58f86d90ef2 0x1be40a687710096)))) (q (q (q (w 0x11c43bd86db0ede 0x74e0e981cf8046 0xb0416dc22304d9 0x60c0e780230df2) (w 0x1b6c566831103a6 0x74e0d08a78839f 0x73c039c0730eed 0x43418e868485bb)) (q (w 0x1dac23187f90c72 0x94c13644718816 0xc340d881ff0376 0x1aac3b680f30612) (w 0xeca079c59f054a 0x119421983b10796 0x1da43b584410f46 0x9b411182c301a2))) (q (q (w 0x6c416c81ff025a 0x1db4184830d0592 0x3cc34287450d56 0x8c37c872f05ba) (w 0xb760b184fa81e7 0x18e4138810d0665 0xc3446a82010d0a 0x1be439780f30ef6)) (q (w 0xf2e59b8b3281e7 0x1dec4bc81930c41 0x2ca434283330796 0x8c13682710446) (w 0x3ce07981cf0df2 0x20421e5c867074d 0x1bb4482805309f6 0x68430981e5103e))))) (q (q (q (q (w 0x8c0e781c9054a 0x144a257c0f30286 0x1dac0898639063a 0x414199810f0d0a) (w 0x7e4280431d81a2 0x64c16182230df2 0x8c0e7831d058a 0xbac401877a863b)) (q (w 0x8c18e84af0ee6 0x1dec22788a6863b 0xc745a444af8d0a 0x64c14d86ac8db3) (w 0x200e01181cf1312 0x200c057c13b015d 0xf5a401c52309b2 0x187c2ab89130c46))) (q (q (w 0x11c4401804b0ae6 0x12e01184d90a46 0xecc22483ab08c9 0x106c16c812d0b8e) (w 0xc240ff81fb082e 0x1db43bc830d0316 0xc7439787450d56 0x106e3618462882f)) (q (w 0x11c61d8841d08cd 0xb642e3841b0892 0xc3418481ff03f6 0x1db420b804b0cbe) (w 0xc7439787450d56 0x94c280404b8db2 0xc240ff81fb0376 0x12c342810d061a)))) (q (q (q (w 0xa9437c86ab0eda 0x167c18e872f0046 0xed444d85128097 0x12c31c81bb8402) (w 0x12e36c831d0e5e 0x7fc20d847115a1 0x43432f830d02da 0x1dec25786970c72)) (q (w 0x1d14355876d0096 0xc7439780f30a46 0x792025c76b09b2 0x1dcc0a181a110c2) (w 0x3cc18e872f0096 0x1292025c023039e 0x5640f48541073a 0x3ce3568b1b098a))) (q (q (w 0x5b617788e50b61 0x27920e7c1a1110d 0x23842ca41fb849e 0x2a843b58a5508ce) (w 0x1cbc0ffc2110e8e 0x8c0258775061a 0x12c0ff87748403 0xe6c2a041ff8046)) (q (w 0xaec39a424f893a 0x14d41cf8a3103ce 0xbbc0f089de8577 0x145c1ba80f3074e) (w 0x130c15d853f0a2a 0x2d0c0ac824f0942 0x215c0e7876f0e8e 0x162c011804b0eea)))))) (q (q (q (q (q (w 0x2b1a127c20103da 0xb240c184e309ee 0x1dc4235830914f2 0x7b40ff872f049e) (w 0x1ddc3b787470402 0x12c3ba81cf0ee6 0x37429e41ff8046 0x64c27184f71486)) (q (w 0x8c3a38a790306 0x12c3ba81250e5e 0x1dcc3b8846b10c2 0x12c3ba81250e5e) (w 0xd741f9842481bb 0x1ab42c088d30526 0x130459d84a11612 0x1de409280dd149e))) (q (q (w 0x1ddc3a381cf03fe 0x37602587750046 0x4ec1488b4513d9 0x64c1ce81e6839f) (w 0x128458d80f311ba 0x13040e787790982 0x1dd406e80230ef2 0x27e435640f38096)) (q (w 0x293c0798a330342 0x8c02587750ef2 0x13d41d084a081e7 0x14820e7c0230342) (w 0x1dd40f681ff8422 0x21ec0e742018096 0x14f457e89ec839f 0x1d1c100887b049f)))) (q (q (q (w 0x73c02587750046 0xb6646a872e8577 0x80418ec87b13d9 0x2a2c0e782bb0326) (w 0x12c3ba802301e6 0x64c18e40f381ba 0xaee10881cf8342 0x4d42a0839913d9)) (q (w 0x8440b488d703ce 0x12c3ba80230576 0x1dd40e780228577 0x74c4f641cf8096) (w 0x73c0b488d7026a 0x12c3ba80230e8e 0xaec39788610e5e 0x15020e7c0f301ba))) (q (q (w 0x235c0f38a510732 0x12c3ba82bb82d2 0x18441358108863b 0x11ac25584930a96) (w 0x64c3b989ed061a 0x1cbc430831d0342 0x1dd401187770df2 0x3cc3b880dd0096)) (q (w 0x2ab2135c1cf0ef2 0x8443b783998326 0x9ac15dc2110576 0x1dd401181cf0ef2) (w 0x73e07980dd0096 0x12c3ba82bb0045 0xea4232876a84d7 0x138c27b85a10a7e))))) (q (q (q (q (w 0x60c0d0877308d6 0x12c3ba8023063a 0x1dec2b087790ee2 0x1de4135872f10c2) (w 0x1dec07981cf0ac2 0x251206ec77701ba 0x12c3ba847713f2 0x8c06e84790342)) (q (w 0x22ec1648b5281bb 0x28043568989167e 0x1424011847702da 0x3ce025877508f2) (w 0x28c40c2821f1241 0x1cbc3b7874710ea 0x14242d885b507ee 0x26420b6c04b0eea))) (q (q (w 0x14242da89e50846 0x11dc2628807026e 0x1dbc3a3893108f2 0x5b20e7c1ed0e5e) (w 0x5b601186ad05de 0x3740b681cf167d 0x66c23b804b0eea 0x3ce23c802301e6)) (q (w 0x3cc09282eb03f5 0x1dd423c80230a12 0x1342ed40f38096 0x37448087791516) (w 0x3cc23b804b0eea 0x11e42758b1e839f 0x43c2ed421f8046 0x162c3b5844f0d0a)))) (q (q (q (w 0xaee068898e84d7 0x2a2c3b5826b08c9 0x1de2135c3a90ef6 0x87c0e7826b0522) (w 0x22ec35641cf81e6 0x73c4c4819b09d6 0x11e423b804b0eea 0x13dc59041cf8046)) (q (w 0xb2459788bb052e 0x12c3ba8023039e 0x73e079877b08ee 0x164c52a810d07b5) (w 0x73c39780dd0db6 0x2b6434280f31516 0x73c397877b0ed6 0x8a079c0f31516))) (q (q (w 0x21c4520421f9312 0x11e410f819b09d6 0x8c06e81cf1692 0x1dd423b80f30ef2) (w 0x13ac4c4421f8096 0x11dc10f81d11482 0x1dd40e78b4908f2 0x3cc3bc80230096)) (q (w 0x3ce079877883a3 0x234a0e7c1cf0a41 0xea4132876b11ee 0x13040e781ed0a82) (w 0x1dd423b81d101e6 0x188452b40f38096 0x21ac39781250c2e 0xef431c843f0ef6))))))))) (q (q (q (q (q (q (q (q (w 0x119423387690ed6 0xea406e86db0046 0x73e02587750ed6 0x1ab4148811d0ef1) (w 0xa820e8c4ab0302 0x188458f8181148a 0xbac30b81250a82 0x1dd45a28540843f)) (q (w 0xcca135c1cf0096 0x1b6c1e08109009a 0x1dd413585bb01ba 0xf044e4426b8096) (w 0x1dac47f8684863b 0x160c3b485b3129a 0x1db428b86ad05de 0x1dbc3a287470d56))) (q (q (w 0x21d408e86db0eee 0x73c06e80230e5e 0x1de426184c50956 0x12c3ba826b0982) (w 0x1de4255811c8743 0x1dd413584178982 0x142410f441b8096 0x1dd4011853f0836)) (q (w 0x87e0e780dd0096 0x1de220dc583159d 0x106c20b44498b22 0x14dc26282150d5a) (w 0x1dd413583a1043e 0x2a2a1d0c0230096 0x14dc224855f159e 0x1de42558023043e)))) (q (q (q (w 0x12c3ba826b0982 0x21d428a811c843f 0xe8419d821f0e5e 0x1d1c26184c10ef2) (w 0x73c02587750ede 0x1dca10fc26b0956 0x221a1d0c77712de 0x41a20bc087152a)) (q (w 0x412023ca19008e 0x1b40c786e30156 0x1b9c37085d9008e 0x14fc28686ad04a2) (w 0x133418681ed03de 0x1db4397811d0ef2 0x8c15287450d56 0xe8420b876909b2))) (q (q (w 0x1be40a6826b0956 0x3cc0e7821f0ee2 0x12c3ba80dd0db6 0x1b628681d0808f) (w 0x1b429f8a9509e1 0x5341d08417008e 0x9ac255821f0ee2 0x12c3ba86f9039e)) (q (w 0x11e07980dd0db6 0xa543b58a5715e5 0x1de401182eb0d5a 0x1b60258775024a) (w 0x1d1c0e5804d10d1 0x1dd4092802305d6 0x188c50140ab8096 0x15ec06ec8a30ab6))))) (q (q (q (q (w 0xbac055806d0476 0x156a036c023008e 0x2ae311823b1406 0x277c0cf81571021) (w 0x188c05586ad1636 0xcea079c7470b66 0x15e43b785151696 0x2b1c3a3857b1636)) (q (w 0x3cc2bd86ad1636 0x8c023876f0e8e 0x2d22079c04b0eea 0xf6a079c0f300da) (w 0x1dbc3a38875030a 0x7b40c28540823b 0x133c435830d0c72 0x47428a81858676))) (q (q (w 0x1dd43b787470af2 0x1b439780470096 0x6120c7c0f30db6 0x16cc1c7876f0e8e) (w 0x22f20c2c6db0b62 0xea40f6826d155e 0x156c1118465061a 0x10e40c283ed0ed6)) (q (w 0x11c49b86db0b66 0x1cbc37c804b0eea 0x3cc356818f00da 0x2b0435482c0830b) (w 0x4dc11d82ef02da 0x1b40118047030a 0x47436d40f381e6 0x145c4d681cb0af2)))) (q (q (q (w 0x1dd43a380f305e6 0x1cbc01180470096 0xfb42c6406d80da 0x11bc2f585de81e7) (w 0x9c424980890462 0x16442b5814d04da 0x1dac52b8908823b 0x47437c416d8226)) (q (w 0x1dec0238545054a 0x13343bc84ab00da 0x1dd426287710046 0x24642e0411d8096) (w 0x42416a81f109ba 0xf0406a81d703b2 0x5b4249898f0c72 0x1de43b8814d023a))) (q (q (w 0x5ac26684c50d0a 0x1db45a48b2f05d2 0x1dec37c87450d56 0x8c025877500da) (w 0x266a06ac2c90956 0x131446b81a1056e 0x11c152881f165e 0x354028804b0eea)) (q (w 0x1a1208ecb490046 0x1314597895305b2 0x12c3ba80230ee2 0x16220b6c06d0ef6) (w 0xadc356861f099a 0x2c6c46b81930342 0x1b402380d500a2 0x99c011804b0eea)))))) (q (q (q (q (q (w 0x3560b6848b023a 0x1d1c0fc81cb0099 0x8c06a804b0eea 0x5b64778872823b) (w 0x8c08e83330542 0x424046826e823b 0x26ac18686e7020a 0x1d14355876d0666)) (q (w 0x1cbc036877b0df2 0x18c083407180e2 0x97424d81e9011b 0x68435680d109aa) (w 0x1440e589df146e 0x1dbc3a3811d00e2 0x12c3ba806d008e 0x4760c080d50046))) (q (q (w 0x14340a5838d038d 0x15d4356833b0336 0x52e3b787470aee 0x52c01384690925) (w 0x3542558023008e 0x5343ba84cb099a 0x12c08e88410df2 0x1be416d8558804f)) (q (w 0x9c30f8599008e 0x1dd426086f9029a 0x9e025811d1082 0x2a9c356861f11b1) (w 0x130401380510396 0x1dd43a3811d099a 0x35401180470096 0xb040d0861e804f)))) (q (q (q (w 0x1dc4239825c823b 0xb0406681830fde 0x1c410a86ad0476 0x1dd402386f90392) (w 0x7b406a80230096 0x142038c02702fa 0x9c0f6807103fe 0x1ab2013c04b0eea)) (q (w 0x86410a8b2f07aa 0x12c3ba88610e5e 0x1c61008023008e 0x3563b8847312e5) (w 0x8ec16081830fde 0x86410a8b2f0d5a 0x12c3ba80470df2 0x1b6c0f680270046))) (q (q (w 0x11a0a5c0710402 0x1c4100802701aa 0xb040c187ee81ab 0x11cc4c1418583da) (w 0x9c023877101aa 0x24c40c2407180e2 0x52c011872f03da 0x80436d86f900e2)) (q (w 0x8ec25f831c81ab 0x80436d807101aa 0x11c3b786f903da 0x1c6011804b0eea) (w 0x356111848d0df1 0x9c0258adf0ee9 0xf040eb414b80e2 0x5340a5863903ea))))) (q (q (q (q (w 0x1a6a0a5c72f0df2 0x119422786850576 0x52c39585410752 0x12c3ba806d0ef6) (w 0x1dac03880270046 0x11cc4f640d581aa 0x52e09b813b12e6 0x1f8c239835b147d)) (q (w 0x63e0de89f2830b 0x1dbc3a3818513da 0x6162a0853d0716 0x6f40e182bb0589) (w 0x12c3ba853d0046 0x71e03e8071004e 0x5741ca81a509e9 0x71c4f687e308e6))) (q (q (w 0xe2c0118747030a 0x1dc40a585410a7a 0x9c03881c901aa 0x12c3ba804700da) (w 0x11c56f8638808f 0x1c4013804b0eea 0x356236824e808f 0x6840f3839f0a81)) (q (w 0x1d1c036802701aa 0x1b6c038804b0eea 0x2762011c023008e 0x179a013c2f105da) (w 0x237c04583dd008a 0x41c00d87a30d32 0x118c1a980d7020a 0x103c2f7404788ca)))) (q (q (q (w 0x8f437d404b881a 0x1c60c182b280db 0x640d8825710f1 0xc3404280c502e2) (w 0x168a042c109018e 0xf3c201408b8ac2 0x157c32989de81ab 0x13d43e0846b0a96)) (q (w 0x88c3e4847700b2 0x241416087f10c0a 0x1d6c15781610f72 0x64c2fd405982be) (w 0x1dd20a5c7a900b2 0x2bc2af87cb115e 0x64c305866d143e 0x1ea402c814b0342))) (q (q (w 0xbcc02a405982aa 0x1660aa805905de 0x52e0aa826300a9 0x52c17389370e79) (w 0x57c3ad82ae8297 0x3b4302415d8296 0x64c548417181d6 0x2a8c4e941858296)) (q (w 0xa0439e86230f96 0x1a443e6827d04ca 0x20bc3028787088a 0x1ea40c28a9f00aa) (w 0x52c02c87cd02aa 0x57c0ae81710d22 0x27fc0df805480b3 0x1640a5c26303ca))))))) (q (q (q (q (q (q (w 0x14c157415d833e 0x574001875b03d6 0x26ca029c059033e 0x1ea4119805900f6) (w 0x14e029823f0c0a 0x57613f828900a9 0x14e02c805304f5 0x10402cc0850611)) (q (w 0x1b043ac8109020a 0x1dd2042c73d0f4e 0x27c042c085082a 0x19b43e5828300a6) (w 0x2120c2c15d00aa 0x27c3e5818504fa 0x2160ae866d00a6 0x214140828b00a9))) (q (q (w 0x64c0a582c0810b 0x14c13c8277010a 0x21647782c480a7 0x52e21580cb080d) (w 0xad20aecae500a1 0xb9c57741858456 0x1a20d2c2030326 0x2cc3bb41c786c2)) (q (w 0xdcc0d184f4839f 0x75e05187da83a3 0x766043817d100d 0x6840f381750c25) (w 0x7c605c83be82eb 0xdc204cc0990ce9 0x2420fac28904fe 0x18c49440918846)))) (q (q (q (w 0x7fe10380be83f3 0x18f2100c5f10235 0x1e4a10cc6250312 0x2b9c3c4421f90a2) (w 0x1ddc52e8ae28463 0x95e0c48672849f 0x1cfc133c86d0e5d 0x1e244da878484d7)) (q (w 0x9e64da868e84ef 0x9da15dc8250f2d 0x1cca13bc54d079a 0x3b442f42d5939e) (w 0xa2c481811681db 0x8cc0268a6d050e 0x1e413a81ea822f 0x29b208bc117033e))) (q (q (w 0x12c43be42d9851a 0x19043cc86630ed6 0x6940268a5700a2 0x1e7216dc2870482) (w 0x19043cd8799119a 0x2fa174c04d14ae 0x8cc17588270506 0x684278431d85b6)) (q (w 0x1ed443e865086b7 0xa141418a59150e 0xc7416d82330482 0x84453e42db850e) (w 0xc7448b87a8863b 0x107c53d86030f42 0x1ec43c886670c82 0xa1c241813d090a))))) (q (q (q (q (w 0xc3c160431d850a 0x9f40d28a650c16 0x190453d41a58506 0xdce141827d14b2) (w 0xc740d2854505d1 0x138a174c28705b6 0xba43cc858908d2 0x19043ca81830d06)) (q (w 0xb9c160819b04fa 0xb6c18e81a506e6 0x50c3aa42e9850e 0x247401e88b50722) (w 0x24fc22b8a8d022a 0x27942da857911a2 0x6f40c188310b62 0x9f44bb8285036e))) (q (q (w 0xdcc17382c10506 0xa1c16d831d034a 0x126c49788b48717 0x15842c8438d8b12) (w 0x12ac1c687990723 0x1e74174853d10b2 0x6f406886410716 0xdcc17382c1036e)) (q (w 0xc744bb8287034a 0xba614182db04fa 0xa1c17486410f35 0xb6c18e81a500a2) (w 0xa1452b88a0834b 0xc3c4ec42db8b62 0xbdc141833705d3 0xb6e16d82f905f6)))) (q (q (q (w 0xbe417b828305d1 0x28a432842e9890e 0x83c1428055002a 0xa0c13e89d90422) (w 0x2c2a00ac2db090e 0x2bc202ac203037a 0xd9c2f28013129a 0xe7c1d2842714ae)) (q (w 0x121c01d811500aa 0x6f40f3851709a2 0x57c0f380770406 0x28d457c81bd050a) (w 0xba414180150406 0x6243bc401585b6 0xa14338803b8f16 0x18ac3c54015802a))) (q (q (w 0x1c9c08786710ef2 0x1ebc0234055834a 0x1a5421f86c90ec2 0x543e9878b00aa) (w 0x1a1202ac1a50e4e 0x1d14355876d008e 0xb6e02a810f156a 0xb6c02a8a5508c5)) (q (w 0x2943bd42db80a2 0x43c33980e5020a 0x5416d843f10be 0x243c39442db80a2) (w 0x694028801505b6 0xb6e0d282db12fe 0x58413a81970bb9 0x4f409d87a503ce)))))) (q (q (q (q (q (w 0xa1459c42758406 0x11a458c878685d3 0x2d0c3c687c70a7e 0x4f43d28af9073e) (w 0x7940cb81830276 0x198217dc1610406 0x29fa187c7691282 0xc763d281e7037a)) (q (w 0x72416d8285061d 0x29fc1164337850e 0x1e940f38275037a 0xa1452b833700c6) (w 0x15416d82e905f6 0x4ec0e48287002a 0xe0a00ac203027a 0x16cc3ce405580c6))) (q (q (w 0x1f6452a8594845b 0x1fb43be42758f36 0x9d40b087a500c6 0x4f409d8797050a) (w 0xa1c0d280150e32 0x4f409d831c84eb 0x1fb438c42858406 0x1df41428063034a)) (q (w 0x5600a828704ea 0x54141827d14b1 0xb6c141837084eb 0x9f413a80150392) (w 0x18ac3b54015850e 0x13433187190efa 0x21cc30542758c82 0xe640f3427d82ee)))) (q (q (q (w 0x223c07c85e28507 0xa16175897912ca 0x2bc317881d0ff1 0x1c040f487a5041e) (w 0x15cc32940af8dfa 0xb6e1978374850f 0x69400a827500a1 0xd401988b4802b)) (q (w 0x9d620a8594834b 0x6e413e8a9d1055 0x98c0bb8241116e 0x4ac19188ca85d3) (w 0xba44d342fb824e 0x1dd2174c24104f6 0x1cc218ec66d1192 0x1ce4397873f04be))) (q (q (w 0x26d439f432f8e76 0x280219bc73b0e72 0x121c43b43678276 0xe0e092806886e7) (w 0x2cea1adc4c906b5 0x29f4048438b964a 0xe364ee88aa8123 0x27121cac8271461)) (q (w 0x4940e341418282 0xe8618d83de838f 0x1c1a1dfc31b0791 0x14ac1ad40af815e) (w 0xa54147800686b7 0x37617580dc8783 0xf2617982ef1539 0x7b459643cf8b66))))) (q (q (q (q (w 0xf6e23e849287ab 0x149a1eec2f70bad 0x124a1efc2eb104e 0x105e3c98799043e) (w 0x212a20dc39f0a7d 0x198213bc54d04ee 0x119420985e9087e 0x1544331442788ce)) (q (w 0x92c25144458dfa 0xbd423a424b898a 0x198c0eb87188893 0x5a2227c77d0dfa) (w 0x6540f5446d832e 0x54151446f8fd6 0x11e220804688e3 0xfe223ec30d0e79))) (q (q (w 0x22221fcc5550386 0x82c5164487883e 0x124e0bd8832891b 0x127629f817d0a75) (w 0x4d430f8a691661 0x8ec1728a4a8943 0x13262bd884e895f 0x7aa0ffc20d03fd)) (q (w 0xdcc27a44cb95fe 0x88c40d44cd89de 0x151423484770a9e 0x13460598702899f) (w 0x13561f984230bd9 0x9601280150045 0x186a07ec0fd0601 0x137c4e84301841a)))) (q (q (q (w 0xc3439d44dd81ca 0x1ce4552874089bf 0xb02277c30d0e7a 0x19f2280c2c50132) (w 0x15cc46145159592 0x149e184873e8a43 0x1a7a29ac9230df5 0x1d1c465855d08fe)) (q (w 0x24191800f0026 0x604253400f864a 0x23b433d415b82b6 0x2cc3854537927a) (w 0x1f0412f87b88aaf 0x15d63ba87c90f0e 0xf344ed88390a99 0x160e1328b048a9b))) (q (q (w 0x163644a827f0281 0x684192832109e9 0x158a0e9c1d30643 0x15542908aed04c6) (w 0x8a622982288ac7 0x114e390846b0e3d 0x119a2d0ca1d0e09 0x5a402645b38822)) (q (w 0xd5e1ab83e88b77 0x279a1f4c1890cb1 0x1ff436945d784fe 0x158e1fc85628bb3) (w 0x231a2edc2e5129d 0xa5c05f45dd85ca 0x177e2b980dd0bba 0xd9637783650675)))))))) (q (q (q (q (q (q (q (w 0x2822f2c1b3100d 0x9fc1f440a1887e 0x13ec0f485f112d6 0x1ccc398805102be) (w 0x1d400a8737009e 0x179e00a86a70e5e 0x13a2f5c7ed0e61 0x9fc4b545ed802a)) (q (w 0x1cdc46486590512 0x13ec03d81e9002a 0x17c600a86a702be 0x1c3c2f8801513e1) (w 0x17b402845f1802a 0x2bd22f8c5f10bdb 0x17c435385ed00f6 0x46a302c0150e5e))) (q (q (w 0x54111811b93d6 0x54120811a8c37 0x11e41e8832e8237 0x17b400a861b0236) (w 0x1a9c2f385f10c0a 0xa8a08dc0150e5e 0x9ec01c817f0466 0x119a01bc015006e)) (q (w 0x19ba01cc7970922 0x1db20bfc7771192 0x11ec3bf87ab1532 0x104420142338902) (w 0xda40688b028547 0x2a22197c4f5058a 0x86431d440388ce 0x86602683e10c72)))) (q (q (q (w 0x56c45681a908e1 0x13400180150692 0x1410c811a8353 0x21840f442198006) (w 0x1ec238c15f07c3 0xc002811b0432 0x9ec0c08a9e8433 0x3dc3f8447b890a)) (q (w 0xc1d384ed116e 0x3de0d28075000a 0x119c0d2c7f30f2d 0x187c07b83a9077a) (w 0x9040268b2714ae 0x86400180050236 0x1fcc01c40f780a2 0x1408d83a9077a))) (q (q (w 0xe602882190006 0x1b040d883e70965 0xc342c987c90eb2 0xdfc2ca87f30612) (w 0x46c01d846708c6 0x19b201dc003000a 0x69401d86710316 0x295c00180050236)) (q (w 0x1ee40c587928077 0x46c52b803b0f7a 0x19c201dc003000a 0x1de43e7878b0962) (w 0x3dc01d8050834b 0xdfc21d83b68077 0x10ac2338463067e 0x196c3378a570cc6))))) (q (q (q (q (w 0x198432f86650cd2 0xede291821900fa 0x1408d8a5711c5 0x6243cd44918006) (w 0xedc24887790f16 0x13407b80390076 0xef40ad83628073 0x86401c8349016a)) (q (w 0x1dd411e87868077 0xb2404240f78f92 0x27e4003408595ca 0x21407b821b1376) (w 0x6a42768a5713ea 0x121404f803b074e 0x2d442e83d1006e 0x14401c81650692))) (q (q (w 0x1d400180050236 0xc3408d40378432 0x7a40f68003000a 0x86403a803702be) (w 0xcba01cc28d006f 0x1dd43c382c90336 0x1fcc18485750f92 0x14412084770446)) (q (w 0x17401483a68077 0x14ac25f833506ea 0x11dc01d83bd030e 0x46c00480150482) (w 0xe403a8003000a 0xa2c14080070432 0x63c4834029806e 0x7dc18e403b842e)))) (q (q (q (w 0x46c4f780d1061a 0xec01c8003000a 0xa0400380290432 0xa601b80510516) (w 0x1dd43c381890f2d 0x2d426087f30cda 0xc002811b0052 0xa60288039006e)) (q (w 0x664576840b0961 0x1dbc3c0866711d6 0x4fc2418489027a 0xe401b828b0052) (w 0x46c10c807508e2 0x1a014c003000a 0xc0148a0705b2 0x54100807b02be))) (q (q (w 0xde146828100f6 0x13201cc0e50569 0xfc4464403b806e 0x170203ac6e100bb) (w 0x1b0439186e500ba 0x17633687590f4e 0x1b34339876500e9 0x1d64c082cb0f66)) (q (w 0x2b4c084806b00b1 0x1c4435087191122 0x16da035c71b0cae 0x1a428b859b0122) (w 0x29b4003806b00ea 0x7b40f981ef00ba 0xc2418687f30592 0x5c00482810516)))))) (q (q (q (q (q (w 0x9400180050236 0x5401b80510076 0x142e440378052 0x17600189248077) (w 0x2c9c04d809705d1 0x278a035c2411196 0x79203ac00300f2 0x2160af8193040e)) (q (w 0x29da048c0490559 0x62a05ac4a30302 0x104448b40f78822 0x164c1f185a282b7) (w 0xc1c41085ef0ad2 0xea0b2c52f0972 0x255c27841878172 0x1f5454e89a4831f))) (q (q (w 0x91c44080fe8353 0x7be303879281ff 0x5a20fbc3131525 0x80609a81930716) (w 0x804434810f0a01 0x27b40c982e70ea2 0xa3c4ec4201802a 0x14043a8421994fa)) (q (w 0x86e087819305ce 0x298c03185370045 0x54087821b0432 0x2bda10dc59f0402) (w 0xa8412d869b01a2 0x8040c080150436 0x107c48742478b3e 0x86c123811485b3)))) (q (q (q (w 0x13041cc81688437 0x29f400a821b14a2 0x268210dc59f0402 0x91e37e866310a6) (w 0xb6616c83910cdd 0x19c43858a2b0d29 0x994257824705b2 0x29f400a8aad13b2)) (q (w 0x86c08981110956 0x4462cf82010302 0x64c43484c111ad 0x86c08980150222) (w 0x198a088c59f0402 0xfc2089c6fd156e 0x806084810500ce 0x25b210dc0790c11))) (q (q (w 0x63e0d0818f1562 0xab2123c1bb0f31 0x10412c80190552 0x21f408280c704de) (w 0x107c3ae80a31002 0x289414289888033 0xd2a142c0150342 0x412154c7ab0d8a)) (q (w 0x442156c0a3169a 0xac30941118422 0x1c40f342d98062 0x1a4c06b82d70462) (w 0x1cfa038c7250fa2 0x1c40f68947062a 0x1a4c02a87250fa2 0xb4415940558e4a))))) (q (q (q (q (w 0x43c4d0866e80e3 0xa9402a80150e12 0x1c439f40558b3e 0x24840d9405580aa) (w 0x6ce186873e80e3 0xba611881ed0422 0x2564183c3950a7d 0x1ba18ec75f0627)) (q (w 0x2b4058836d045e 0x1e2408287ed11fa 0x1eac3ae86c50eee 0x1f0c27282310392) (w 0xb3418e84f70a12 0xacc164825305d2 0xc3402a87d1056a 0x117c156866e845f))) (q (q (w 0x1cfc00a87090c2e 0x1543e882b3045e 0x4d40bc897a845f 0x6ee0dd873e82f3) (w 0x4b2129c1ed0365 0x29241d987cf0976 0x14c41ac84f7035e 0x20c21c83e30a66)) (q (w 0x1e641da846708ca 0x1f443d5875d0d8a 0x7b411787c900aa 0x664128830509a6) (w 0x8c412982090406 0xa3c50281e6835f 0xb24046829908be 0x1f4411881af0566)))) (q (q (q (w 0xab4159408d80aa 0x54384808d0cde 0x30e061817e811b 0xa3438488fd0eed) (w 0x1eec154830c82ff 0x30c337817f0f9e 0x1f2402a82b30596 0x156046873f045e)) (q (w 0x1e642318aeb0eed 0x7a40b08054811b 0x41c47e80630e12 0x1ddc39281af0462) (w 0x19bc2fd870880ab 0x27c3bb80a50166 0x60c02a8193020a 0x144a061c2310f5a))) (q (q (w 0x191c2ff824701da 0x283c56187c902be 0x1d440f5873f09ce 0x541448aab0b1a) (w 0x41c337870900c6 0x41404f80a50166 0x30c3cc82310f5a 0x1aec3e440ed8eee)) (q (w 0x542c681bb15ba 0x1f44384889700de 0x10e403180430cde 0x2cc05680b10d26) (w 0x1a043f681890bfa 0x1ddc3c48105008e 0x30c076872500aa 0x1eb43d5875d0d8a))))))) (w 0x10e3cc82310392 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(6,1026919682631073931),(7,16309051579),(8,1026919682631073939),(10,1581239),(12,73144476712214590709489689),(16,10847144907794660253719),(17,1491030),(18,1523798),(19,68915745429563624255717533),(20,12550856839),(23,1040455770549117063),(27,16711606407),(28,50031738896426),(29,8929061901823173116039),(33,16241279002),(35,30226724568579882954801181),(37,123314123386405015691821122),(38,1425561),(39,105565397712943),(40,1425454),(41,1080966727188471920),(43,73449401725068868234485894),(44,247614606660370547220483850250),(46,1053944579668435079),(48,130302598029450),(52,1139547611097399488),(53,133605830910135),(54,6715132805171774930966),(55,163421989087055435124835434502),(56,76473450479740094088970416),(57,819751347100196950),(58,1035930730847658123),(63,96218677321867),(65,62128917159984),(66,8892172917275381571719),(67,1139543212648169648),(69,563016481593196636),(70,133053054599260),(72,282272998751415932072799461382),(74,873796744135131270),(76,98416760938639),(78,1099011914909302966),(80,4612231007314721300560),(85,9003105604188365086901),(87,42041703724417116874634543197525753910),(90,1117024664487215270),(94,12215058583),(95,1026919683100868776),(101,12214550551),(102,8633923006042299809964),(103,1139539910891774108),(105,819740900531593303),(106,16617195864489124568339110882378334214),(110,9335151513209727836338),(115,122407096840672632358789126),(116,69823804402924402805981206),(121,14832787611),(123,544997683829071937),(126,8154325675624409497772),(127,544749839051600474697813344396),(133,1062978718233125037),(136,72846414577305448010981467),(137,819738701508304934),(139,1121499123834839179),(141,100615112966208),(142,8486524694388450672815),(143,9297807593624872656977),(145,7718191139),(146,139104932995265),(147,873792345753075846),(148,873796743799586950),(149,124804368777350),(150,14905419600110310195234),(151,873791246241448070),(152,873793445264703622),(153,873797843311214726),(160,8412526041763293757582),(162,129206173704365),(163,517972787932512298),(165,819718360006320198),(168,8744810635517526139046),(169,1468229558448218118),(171,96768768680071),(173,544997684231807063),(174,95665095450684),(178,170161290326085189071339066581334427500578),(179,8523413684433464967302),(180,8486322025807343861928),(182,12550840342),(183,626472622319213125292392939692),(184,8855279414832968810608),(186,1058448728514699406),(188,8634125667475641458857),(194,517946396431958042),(195,8929061901823173140615),(196,53332421566489),(197,544997683829080129),(198,2028404386284037923462673126735878),(199,9298240006267967332527),(200,8412557569709464420508),(204,1089970077414260850),(206,1171478),(210,1117025758696374360),(211,19940691821695221934719340174572306466),(212,75264524642111064458494120),(213,1053944578930204810),(217,133053792796720),(218,15839289450),(227,76473745654670720771915970),(229,8892204445222357557421),(230,15571148995),(231,133048557821975),(232,129207784300683),(233,129205167054913),(234,626470506071704371203474423965),(235,50031738937369),(236,1139543212648169641),(241,788223397640724502),(247,1035911484024758359),(248,824242854582894678),(250,100616857919578),(251,8412584596256037658792),(252,1237135),(253,1139547061408858300),(254,4362412049),(255,8892357563211104788655),(256,14351864159359312510993),(265,1085463728604979342),(268,72844901867723612891709593),(269,9150373270768673931384),(270,30239858278415),(271,1053968764360220768),(274,114910777696422),(276,1139544310683238557),(278,1098999267974938720),(280,16241770610),(281,1982565),(284,102816485187731),(286,517963990832963606),(291,76473487161496380415418385),(292,1135012665723912256),(293,1085497268072366249),(294,1089973376486105234),(295,1089954681096912993),(299,9297843628469205557335),(302,133605830910133),(303,4243233078744281964594),(307,864754356279836694),(309,1089976668846030870),(314,66527433515033),(315,73148646198803254827737138),(316,70727916354087589706612764),(318,8412557565311350792346),(321,75264044855605821913292942),(322,626470808561476738438791651503),(323,76473745663680669208248497),(335,136352328212647),(337,544988887064920134),(339,100062001291314),(341,127008761110697),(343,58639839069354977142194310),(348,8707921674059747000488),(349,131951596798041),(361,111613115228333),(362,864776898751496253),(364,1058448728514551943),(365,128656485195914),(366,127005338452103),(369,1121528813870096557),(381,73449143448125039587704966),(384,1121528812326477993),(387,76473450484228299546919088),(391,10201284622),(393,9335137998562622144688),(396,32039338462675541940101126),(400,129205704024239),(403,66528238903383),(406,138555110088899),(409,12215058455),(411,73148646198845036336513074),(412,1134986277444886544),(417,563013731606028348),(418,7084234324780115484736),(419,127008157278374),(424,1135043453593067613),(427,136128400686889749762659555718424179056646),(429,1058470169796796589),(431,98409981984790),(432,76473450479740094625972418),(433,1117024664621293736),(434,73450914551760238665105602),(435,9335142475223409205418),(439,1486246156249423882),(440,98967590600794),(441,130304208887976),(442,128656552321162),(446,103366643826710),(449,139104932995288),(450,9335137998015013953709),(454,9150670557827942711496),(457,7674638264414590042248),(464,2028471242300489109506482273075206),(473,14942313105852063088706),(476,1085492868750647490),(477,105559290937408),(479,2332724718724998253256490438705158),(480,1026926829456531591),(484,1139535512979595432),(485,8855396533165177831566),(487,9335151504415446753448),(490,96218407903247),(491,14228807826),(492,16242073746),(493,56631627628582),(494,1139544311153041589),(495,9334921798841533825192),(496,96218408665153),(498,842259452384034912),(500,7084234324780249702464),(501,14564352146),(506,133605831155925),(508,1139547611231649965),(509,6973711533059362496566),(511,3837386691975249059863),(513,133046813196310),(523,8929278100439044980774),(525,132506990280847),(528,9187505488733100589209),(529,1026942225639678146),(531,1134990675491348560),(532,819754099772031030),(533,517963990832963654),(546,100065759461426),(547,123315045737123898500644930),(548,76473524082046261934661766),(550,1012665177679282903948303024157),(551,102266796441696),(552,2028478672963555933725056765018140),(553,8634112156672665083962),(556,100062001291290),(557,133605831188693),(566,71032878224385271357874344),(567,8633913992245639692430),(570,73449401725068867697614982),(571,16242229475),(572,16242262243),(573,8597025012095827361942),(574,131954281152560),(575,12013199415),(579,9335043359742018199577),(582,96218610016391),(585,1058448729051619497),(586,9003105606937009897652),(587,522480784801194034),(588,68915671624570731549229206),(590,132506990543017),(592,70730536107033769406750889),(598,873801143792541761),(599,9003105588795135139996),(602,846779546028187787),(603,9335174031210683621558),(606,13282196222757367775281),(612,1139544311152943261),(613,7158142941151282643090),(614,1058470170803470504),(615,8375646064413279936594),(616,1035927976699158551),(617,8929021365024385925136),(618,72846340947973834647601346),(619,1117024664621220008),(621,1139547609687883957),(622,4612167954171158822971),(623,128655746220080),(624,119305401016411),(627,842269349196734606),(631,9150666050927229567024),(637,96218677297287),(638,1044962120431968425),(640,846779545692635279),(641,869297543963680892),(642,102266796474458),(643,1094500065857601704),(645,1139540460714565787),(648,9335174031210683146397),(649,62128917282833),(650,12483526683),(652,684615869347332120),(653,139101979648157),(654,563016480385097815),(655,4929100957977402469016370397888576),(656,1139547611231617193),(658,8670996634326321684648),(659,133053792796732),(660,1116971880478679087),(666,102266795638811),(667,819740900196016142),(678,56826413126651923451830359),(680,3691397145),(681,788223402808188988),(682,1139547611231649980),(683,1116992771199787031),(689,1139547611231650008),(690,752164366870970471),(691,1139539910891774106),(694,297140974714950986839901093940),(695,13724936101522781667380),(696,130304678666394),(698,8929305124244288307250),(702,85768349950011),(703,105565599793248),(705,16980345013),(706,9335169527061702738093),(707,824254950485975175),(708,9298276039463032750258),(720,8634112154473641828406),(722,563013732679901244),(726,136355885326525),(729,66526963753040),(732,14351864145614343323654),(733,8486322025807008301209),(734,14499438098204019736582),(735,837768498281513018),(736,14315123789751604543522),(737,864776896872423488),(738,15089733908562725388294),(739,15089887040847405711394),(741,52782397087799),(742,12012937238),(743,3187015),(744,842269349196906635),(745,96768768655495),(747,7084373977605552152640),(748,601709890642776143012215996550),(749,1094480824873951386),(750,1094480824873951402),(751,626472924476817976418387722410),(752,96218408607793),(753,914334090999971996),(754,76473450479742294387392700),(756,1134990677303369817),(757,105557411717134),(759,15052993570294320398402),(762,252561531298705554139634548742),(763,3187019),(764,5839020054),(765,8412557571358731739286),(766,563003285842878523),(768,100617059377294),(769,1044962122311065775),(772,1116972981198831736),(773,1026919682631098536),(774,563003285842878489),(776,3288653839),(778,62128917250121),(779,1139543762806513837),(780,1053922586415644778),(783,15705358563),(784,1139516821147582617),(785,1099011912359174291),(787,702640713217318928),(789,50033618018329),(790,76473745654662473696542925),(792,138550948364302),(794,138550948364315),(795,4362559517),(802,1139543211641364653),(808,810742502202212376),(809,9335151511563211866289),(827,127005405601927),(828,1040455770481967273),(832,436899747497435195),(833,1135039063197065312),(835,12483526678),(837,9298276008122253246514),(847,819735405792378934),(849,837749804301860922),(850,53332421566493),(851,864771402066083904),(854,98967590600790),(856,80273610948698),(858,80273610948704),(859,1103445137201782871),(861,1139543211641249949),(862,1103484725190959258),(863,133605830647955),(867,50033617985565),(869,133605831123122),(871,1135006073687965820),(872,111060204527687),(873,1058448728716075162),(875,109407313256470),(878,1089954680828477532),(879,14564352155),(882,4362559541),(884,102816485294234),(885,1094478076094660755),(886,1058449279075868826),(906,102262702284858),(910,73448811145478948190920730),(922,9335079425928473149594),(936,1085463729074946190),(947,1134987379708313724),(977,53332421484570),(978,8412584591307429953678),(991,138546787590233),(995,1135035756072149085),(1002,1026919682631073959),(1003,136905372598441),(1004,1117019159009239136),(1005,6107389974),(1006,136351925075990),(1007,842270992692158489),(1008,102261024579611),(1010,8486322025257252274310),(1011,5132066196407620016681475903127746),(1012,15839617219),(1013,8633913992245169733770),(1014,6107389966),(1016,1094478076094898346),(1017,7583834159),(1018,1080949679992873053),(1019,50033618018359),(1020,62128917250065),(1021,9150404801460536311895),(1022,8965991420966902775942),(1023,102265051127866),(1024,3691192334),(1026,139104596893867),(1028,1139547611231568050),(1029,1139543212648317130),(1030,15089828501748159987722),(1031,1139513522008596634),(1033,707150362641645626),(1034,1040432131049119914),(1035,1040455771018895529),(1036,16980418780),(1037,1040432131183337622),(1038,136351656386614),(1040,123617277192009961460531234),(1041,14315123807345938333762),(1043,16980418748),(1044,128653061865561),(1046,1139516821147631770),(1050,1062978718233223343),(1053,1094504467595583658),(1054,1094503917571162290),(1055,1139547611231748312),(1057,1085494517078286505),(1058,1044962120432017583),(1059,1040432130981970062),(1060,1035891143059628115),(1062,15503745190),(1066,1099011913835569335),(1067,102816149790859),(1068,9150670557827942449320),(1069,102266795982935),(1071,16912711773),(1072,1450049),(1073,129206173802669),(1074,1135039063399211180),(1076,136351657074840),(1079,9298244509314483323049),(1081,12550840474),(1082,132506990542913),(1087,1044962122311000233),(1089,6272586602632224104499),(1090,129207784136843),(1091,1139543212648317098),(1092,1139531660124684353),(1093,1139544862318485724),(1094,517967838720778295),(1095,139102986346675),(1096,837753100084912186),(1097,139104060407989),(1098,103915594293390),(1099,96218677321870),(1100,517946946456313882),(1102,1085497268072218825),(1103,138548934877277),(1105,1139544860908855483),(1106,1116946039942357079),(1108,563012083009585200),(1112,16442663016),(1113,8965662612559271223334),(1114,1094477526070509718),(1116,869297544030929050),(1119,702645111263797276),(1120,12027736551604970209352),(1121,136905573990569),(1122,842259452384034902),(1124,5838684185),(1126,68727597850712),(1127,563003285842837578),(1130,8389140509),(1135,50583642390587),(1138,134702725243050),(1139,684600475714789463),(1140,53198086258413181485195356),(1142,5838921742),(1143,1269782),(1144,5838921778),(1145,1040428282691272873),(1148,68725987041360),(1149,48384350666807),(1150,5838921754),(1153,8412557569709195894923),(1154,103366643761299),(1155,132506990280849),(1157,47832447205401),(1158,73448811145479500027363354),(1159,68725987041368),(1160,1139543210836074669),(1161,9335174029561080512725),(1163,66528037625944),(1165,132506923581645),(1166,10470252679),(1167,136904701657257),(1171,9150670557827942441133),(1172,1237006),(1173,16376553667),(1174,9150454359204419666040),(1176,12684107824),(1177,1139544860908806301),(1178,7158129430352400441490),(1179,1548353),(1180,134697892724818),(1181,66526292623385),(1182,6107144206),(1183,14832705692),(1184,5838675982),(1185,10402586679),(1187,68723839295536),(1188,1139543212648267957),(1189,133603750527158),(1190,9335079443521531822237),(1192,563013732679901276),(1194,124802355322930),(1196,132506990485680),(1197,517967839324987442),(1198,4243192539750297198647),(1199,1085495065290580110),(1200,127558852821063),(1201,1035913683047768091),(1203,1139544311555645621),(1204,58829979664395),(1205,1026919682966642856),(1207,4243233079294842822703),(1208,7158178974346951868550),(1209,8560329705972183711912),(1210,8929061901822569136274),(1213,8633913992795529773222),(1214,1116991675178483801),(1215,136351924822074),(1216,8389140539),(1218,1139544860908806325),(1219,1139547609687875765),(1221,842273746773524627),(1222,1139539913106366621),(1225,4280162589091381600311),(1226,1116958684795871261),(1227,8966176069101918019757),(1228,8929305058264664907793),(1230,139104597278893),(1231,1035927976296177703),(1233,53332153073689),(1236,1121529911972421813),(1238,1139544862318100653),(1239,58639839069350577485013126),(1240,76473745659151227903459503),(1241,8412557569709665730702),(1243,136905372827849),(1244,1139547611231699156),(1246,9335174031210683580598),(1247,20771621605574722358532351492748804162),(1248,1393959929388077116453983849704481997908934722),(1253,626456299680560257235109888134),(1254,48384350765111),(1258,83569326612506),(1259,100065759461402),(1260,8412526042313250930856),(1261,517964540790104090),(1263,7158183480145401471146),(1264,7158183480145401471149),(1266,9335169527061367193780),(1267,864790096045736000),(1268,58035339234529919429312576),(1270,9298244509318241452204),(1271,102816283992218),(1275,1094503917638443174),(1276,12550840490),(1277,517972787999858726),(1279,11745444009),(1281,14832787602),(1283,6862977020473640075402),(1284,9335169526511208620205),(1285,1139539913509134509),(1286,1139539913509036205),(1287,842269349196808334),(1288,50583642456123),(1289,9187573055923462799541),(1290,1139543212648366256),(1291,9297978721614351261750),(1293,1139547611231781052),(1295,9335151511563211866284),(1296,626471413208682846405227020459),(1297,564558995484809328130700501135),(1298,1058470170803527855),(1299,129205167055017),(1303,96768768532615),(1305,1085496717980590253),(1306,130303873360038),(1307,73450656103665879947215002),(1308,128655344132265),(1309,544997684567400496),(1312,1121528814205984944),(1315,1139544862318485692),(1318,486447590205251631),(1319,1121523315976298665),(1321,517972787932479526),(1322,10201538649),(1323,16644243545),(1324,98967590600800),(1325,1053925882802675799),(1328,1022419930287661190),(1329,128104850071694),(1331,9150454355355659206813),(1333,153824247165813226898073070772647151149090),(1335,58639839069350577686372486),(1336,1103511113872875695),(1337,7158178969948368552070),(1338,14564303000),(1339,9150666051479267508390),(1344,1040432130981437511),(1345,134156727894237),(1346,1135007167763120182),(1347,1116991675178483832),(1348,133047350132758),(1351,132505178177688),(1353,68915893012529460567990440),(1355,8892389116999019921579),(1357,8855473083357954695207),(1358,124806650757288),(1359,8412557571359201657000),(1362,66528239034471),(1363,8670843516337842946223),(1366,9187505475537081852076),(1368,9298240006267967250602),(1369,8671010152272834715817),(1370,66526963794007),(1372,8670987631525918793884),(1373,1022419931495760042),(1374,71333560175304735186067596),(1375,136904432869548),(1377,846779546028318867),(1378,10201784459),(1380,10469466139),(1381,75264524642109965081100456),(1383,1139544861982597307),(1386,873804443132747949),(1389,1121528813870252205),(1390,8929048384976507314290),(1392,5838921766),(1396,6442934294),(1398,16711983320),(1403,12215058458),(1404,1067480117562171565),(1408,1040455772025577647),(1409,517963990765748250),(1411,139104932823221),(1413,96768768688267),(1415,8633913992245169700999),(1416,596758131740044746872449204366),(1419,623997044324487282614945054891),(1422,1121521663084945561),(1423,1089974476467519658),(1425,8855274888140710928435),(1427,133605830836370),(1441,1040455770549117094),(1446,274752016553828374),(1447,436899197137412125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c202ac28915b9 0x18c0f480c38286 0x3b60e782310212 0x15607680550e11) (w 0x3b639280e50f11 0x1dda0bfc2990365 0x7b40bf87cf0822 0x5fe02a879908ce)) (q (w 0x12c40680670b89 0x1e243bb80df01c6 0x1d743628647075a 0x6be3cc80430f56) (w 0x6bc03e830d09a5 0x5fc02a81ed0462 0x134c108899880fb 0x24ca0d9c2310e7e))) (q (q (w 0x66439287d10d7a 0x1e2410680e5087e 0x43432383b50f92 0x6cc18580f50d26) (w 0x5fc03e84630872 0x344118805503da 0x118a02ac7990086 0x1f63cc8465035e)) (q (w 0x3d626d84870f9d 0x19bc07a84390119 0x2363cc82c900aa 0xa4438480190f9d) (w 0x1e64046873f002a 0x1e2200cc0550cde 0x1e6403e808d887e 0x6412787d080fb)))) (q (q (q (w 0x15b200cc0550f32 0x16a41a984190702 0x119423186dd0b4e 0x2343cc866f0eba) (w 0x1543e8808d8f32 0x149a07ac01904a2 0x10e436e87cf0522 0x15400c80f50b06)) (q (w 0x200403187a48033 0x1eb400a870902ee 0x10e444440f58462 0x1e6436e841f02ff) (w 0x87418641af8cde 0xa2c38480a31002 0x3d439f81af0f9e 0x640cc80550cde))) (q (q (w 0x15407a866e835f 0x1c2207ac0190332 0xb0c15782230aa2 0x2320d9c2310ebe) (w 0x6cc39282d10dca 0x344118807d091a 0x66402a866f0086 0x1cfc0d787d10032)) (q (w 0x3d439f893701ea 0x1a4c01387248033 0x8c43d680d901ca 0x4d402181bf0f12) (w 0x278407640278032 0x1d7c01382310032 0x91c3e840558086 0xb143238725128e))))) (q (q (q (q (w 0x6dc10287c90e7e 0x1540f682070406 0x10c0688019004e 0xe8c27a40198462) (w 0x96c40d402783ce 0x1562608b168087 0x21a03ec1611315 0x5f427e407180e2)) (q (w 0x3b60df8aba811b 0x3d60828b4d0611 0xb020ccc2eb0509 0x3b60b081e501da) (w 0x584396823f0995 0x1a9a0d7c0150342 0x3b40498587110a 0x6840d7881b0da6))) (q (q (w 0x9fc56241af802a 0x211c03185ea8367 0x6ee00a81af0e1e 0x1cbc0e7c4130e65) (w 0x20f4135421d802a 0x196404b809f043a 0x6ec0d186a7016e 0x1d020d1c0151036)) (q (w 0x1cbc2558abf04ea 0x281c25384a90cb2 0xc019802b0172 0x58400a881b0346) (w 0x29413541a3835e 0x1cbc0e780150e5e 0x256c39841bb802a 0x7fc14680b508d2)))) (q (q (q (w 0x88c0b08737046a 0x5436a80190346 0x73c13f824c839f 0x6ec32c872f0346) (w 0x6be00a86d5035e 0x79412d82890a49 0x1cdc0dd8659035e 0x5436a81a302c2)) (q (w 0xbc0c0851e835f 0xbe0b0801503ca 0x25ac4f381c11075 0x11cc11b802f02fa) (w 0x58400a873713ee 0x5436a81af0346 0x2c041ce853e805f 0xbc23c8161016a))) (q (q (w 0x1cba0bec0150daa 0x68e14686591282 0x54400a806302fa 0x1b54017816103ba) (w 0x1f6c398417d802a 0x2c4ba81af813e 0x584387817d0fd6 0x5f600a86d5005e)) (q (w 0x11ec5378817145d 0x64c15b82bd153e 0x58439b872d02fa 0x1b5401784790c06) (w 0x98c4d7417d802a 0x1cb40cf89e90266 0x6bc3874133802a 0x206c01982ab0266)))))) (q (q (q (q (q (w 0xbc23c8b0102fa 0x211a099c0150daa 0x5436a813303f2 0x7fc0d180b482fb) (w 0x18c0be881b04b6 0x11e4099884703ca 0xbc36a81610e6e 0x24a440d40b5802a)) (q (w 0x1ec03c86a70486 0x4ce00a86d5016a 0x8820beca81080d 0x7a442381b702f6) (w 0x5436a81610266 0x8dc0d9881a8347 0x6dc0d1820d13ce 0x58409981e9108e))) (q (q (w 0x6be00a86d5016a 0x215439783c51275 0x1d0432c81af0fd6 0x279c140826504fe) (w 0x7a40db81a3041a 0x1b540b08133108e 0x4ce00a80b5005e 0x26cc43980930235)) (q (w 0x5439b87eb116a 0x5ec2eb409380c6 0x6dc05d811b802a 0x24c005800303d2) (w 0x18c4238161016a 0x5401786d50266 0x206c0bd851e8017 0x5840f48847016a)))) (q (q (q (w 0xc00580150daa 0x18c05a802f0126 0x5436a81610266 0x10540be85948017) (w 0xa0432c87410e5e 0x8dc40d809f0236 0x1b54102820b13ce 0xbe00580b5002a)) (q (w 0xbc0b0807703d1 0x2e00a86d50016 0x1502017c5610b49 0xdcc162409382f2) (w 0x10ec21e8822816b 0x4ce0b78a1e8237 0x40a0b7c03d0725 0xccc068810380c6))) (q (q (w 0x174c3fe4179802a 0x67c0f08179105a 0x3720bcc2eb13be 0x5dc15e83df0af6) (w 0x376175882704fa 0x277c06e817903d1 0x140c0bcc2eb15aa 0x7a20bec59f15aa)) (q (w 0x197405480dd0206 0x1bdc011859f0a06 0x376068801502fa 0xb044ff85dd017d) (w 0x20b411185508207 0x140c32e810301ba 0x1bdc17588270b3e 0x28da06ec17d002a))))) (q (q (q (q (w 0x5437b81351286 0x54011817d01ba 0x288206ec2eb104e 0x80c1ef85dd0af6) (w 0xbac06e82110412 0xe9c49f83c281bb 0x68426581df093e 0x66427484770642)) (q (w 0x68407c82c1120a 0x228c50f850f0dda 0x83c06e82eb159e 0x23f405741038422) (w 0xb0c0ee81db01a2 0x40c1308a7111ca 0xbac108820907be 0x1502057c0150046))) (q (q (w 0x40e0c08177044a 0x45448e8a8f02dd 0x160c07c893f00c2 0x140c08183df10e6) (w 0x4cc0cf81fb0b3e 0x544d88b1f0342 0x18617580dd015e 0x374030819306cd)) (q (w 0x9dc00c4061802a 0x11e44b980150046 0x20142cc855f0336 0x88c09d81bd13ca) (w 0x541758367105a 0x2bda057c13500c2 0xa6405780d1002a 0xd9c09d81bd13ca)))) (q (q (q (w 0x21a2057c2eb002a 0x37600a88050ae6 0x23a2081c0610099 0x24fc48e8099007a) (w 0x286c0e28439062a 0xa842aa80f9022a 0xb0445c81350276 0xbac057810301ba)) (q (w 0x22e40688459002a 0x8c057810301ba 0x13ac2ef403d802a 0x15cc50d8a1f137a) (w 0xf41758827002a 0xa5c1ef4099824a 0x44a057c03d0522 0x62437d40dd933e))) (q (q (w 0x88c13781038caa 0x184028833301ba 0xccc1be80150046 0x1c1a06ec01505d6) (w 0x8a08ac66d0152 0x5437e80150206 0x3362e680cc8207 0x7ec27586d70949)) (q (w 0x60406689f7163e 0x33600a82eb02ee 0xccc066816d07bd 0x2bc06e810314ae) (w 0x540118061007a 0x198c0548a88807b 0x184026803c815f 0x3362ae8018807b))))))) (q (q (q (q (q (q (w 0x5409d813514cd 0x15144f240dd824a 0x5b614380188207 0x10120b7c1cd0ea5) (w 0x202400c417d878a 0x35e06b86948333 0x620cdc4950031 0x156400c41a38b12)) (q (w 0x5240a7818c835f 0x27604e80188293 0xb2400a83090e81 0x1b1c385418d920a) (w 0x3ac34a8779031a 0x6742a940eb8f16 0x636164892d0e82 0x543a0886103cd))) (q (q (w 0x3ac11f82be8367 0x6cc03c807b0c12 0x63416241b3831a 0x6341af82c08377) (w 0x6360a181b30e16 0x63427d821b03d5 0x24120c6c1bb01d6 0x288c3a081ed1262)) (q (w 0x18243d880eb03ca 0x6ce44b807f00f6 0x88c13980b30ef1 0x18240758143058e) (w 0x1c2c03f889700f6 0x6320aac1b302aa 0x1c2c0d9c7790166 0x55407582c7047e)))) (q (q (q (w 0x2c2c03d813081d7 0xb1454381bf112a 0x3ac0aa87630dd2 0x12642ab87788377) (w 0x1ec40df818d013e 0x1d8c075893502aa 0x1c2c0aa81b2831b 0xb040aa87b1153e)) (q (w 0xa7a0aac1bb031a 0xb04265815515aa 0x1d8c07581bb031a 0x2cc4c5870a81d7) (w 0x7843bc819d013e 0x1e403d860901d6 0x2b6c50981a882ab 0x19fc3528730831b))) (q (q (w 0xa720d4c7330e5e 0x16c40e089e1009a 0x2641928a9d0792 0x1de03b804c8133) (w 0x6ce10582050281 0x6ee012806b0045 0x71622184ff0b45 0x620e6c2ed1539)) (q (w 0x8ec00c41cf846e 0x77e2bb801883bb 0x620f0c57b0031 0x11cc00c41f98ab6) (w 0x86e3fe801883f7 0x6210ec54508f1 0x15e400c42218ae6 0x8be2a283d8844b))))) (q (q (q (q (w 0x62118c2410031 0x90c00c4235848a 0x8ee2a28476846f 0x6211fc8b50031) (w 0x1b2c00c424188b6 0x9161fa80188487 0x62123c6eb0031 0x15142c2424d8c46)) (q (w 0x94e3f88018849f 0x6212dca1b0031 0x215400c4261865a 0x9964d4801884c7) (w 0x62135c90d0031 0x259c00c4275932e 0x9f62aa801884ef 0x62142cb270031))) (q (q (w 0x151430b4287896e 0xa7e35f8018853b 0x62150c4750031 0x28dc00c405780ae) (w 0xaae28880188553 0x62156c8b30031 0x141c00c42af9296 0xad62a28b1e8567)) (q (w 0x6215ec9b90031 0x20fc00c42bf9256 0x97612e80188583 0x62161c9f70031) (w 0x2a0c00c40ab8156 0xba62a28336858f 0x62175c71d0031 0x151420b42fb85f6)))) (q (q (q (w 0xc762a28574860b 0x62196c3f90031 0xf7400c432f8892 0xd2e2648018866f) (w 0x621afc4af0031 0x148400c400f801e 0x8a6114801886cf 0x621bec5db0031)) (q (w 0xd9400c43818bba 0x8ce2a2823286cb 0xea0d2c5450349 0x15140c3403b8a8a) (w 0xe2e2b18018830f 0x621c8c5d90031 0x1514201406b80d6 0x4ce2a281328727))) (q (q (w 0x2ba0bcc1790031 0x63400c40af8a8a 0x26604c8018831b 0x5d200cc1bb0031) (w 0xc3439941bb82aa 0xe664ca879a872b 0x1df21cec13510dd 0x206c06543ad914a)) (q (w 0xec453543b7813e 0x119c23182cb0876 0xba21dec30d0612 0x1bca174c6f30456) (w 0x1ffc23143c392de 0xf0c39d43d18e32 0x18b41b043c38e72 0xf760228b0287b3)))))) (q (q (q (q (q (w 0x46c2dc80e3020e 0x2c42338463069a 0x7e21efc23d015a 0xfec37643f18446) (w 0xfe60fd818e87eb 0xfee38c87ff08c9 0xea41fd8ac90561 0x1aec32282c91222)) (q (w 0x8541ca42b18b6a 0x8842d6831303da 0x7f422643958e9e 0x1d04324804b0616) (w 0x1d843d786c90d2a 0xddc185c4630822 0x22741fdc33b129a 0x8c0f68217042a))) (q (q (w 0x89424483130772 0x8842d68439035a 0x3ec1544403872a 0x59c22b81ff157a) (w 0x2418f832b055e 0x130c1fd4009817e 0x85c10a820712e6 0x24189802303da)) (q (w 0x10e40d68225072a 0x92c05f82b10b5a 0x884111848903c2 0xc9c38c4009819a) (w 0xbfc12740fb8e4e 0x4ec179810282cf 0x145c3a783128207 0x29041038aca83ff)))) (q (q (q (w 0x11943a7424b826a 0xac621c83a90846 0x2ba18fc4630e9d 0xc7c210802308c6) (w 0x10e422a83830816 0x4f4134825b0d76 0x59c057c2ff0a2e 0x1ccc55a802282cf)) (q (w 0xbfc28b85b50872 0x11940ff431f84d2 0x218425585430752 0x16d421c831f0b22) (w 0x145c17f85b10abe 0x14a410b890683ff 0x282402881ff0e82 0xeea057c517015e))) (q (q (w 0x25641d481ed061a 0xc8c00441ff913a 0x59c2d88269064a 0x752004c51705fe) (w 0x4f4057800903fe 0x59c2da84390452 0x2606e851705fe 0xc1a057c32b08ad)) (q (w 0x16c41fb80af127e 0xbe410a85170b6a 0xc2c39940af8012 0x1c541e840dd861a) (w 0xe6434a41678e4e 0x2c2a0eac4650b66 0xb241894195832a 0x145c38988610612))))) (q (q (q (q (w 0x5340f981a683ff 0x4d40c98168834f 0x5341ed81a683e7 0xc3443081f300a2) (w 0x89c0d682690a46 0x16c42af854b0242 0x53628b81ff05e6 0x13641c281b5038d)) (q (w 0x13520d3c517027a 0x6d61c18597136e 0x16c43ab8517027a 0x11ac22982f30b6a) (w 0x69c2c58517029a 0x108c29d414d8476 0x1441e184ab0706 0x1c3c17985b50396))) (q (q (w 0x9a40d3814d0e5a 0x2bc11d8517027a 0x7fe184870e829b 0x145c12781030592) (w 0x16d40da85b0842b 0x53438f875305e6 0x2bc28b813d042a 0x1ce41678898829b)) (q (w 0x5320dac9630d1a 0x157c17442158c6e 0x60c16488870b62 0x1cc406d81851132) (w 0x2bc28b8269042a 0x9e206dc14d0476 0x16c4127855f034e 0x36c33f89370a2e)))) (q (q (q (w 0x8ec0a6822b036a 0x92a06dc0af0012 0x16c4127855f12aa 0x11942bf414d8a2e) (w 0x22c44ce41858872 0xea425580d7030a 0x6fc48888990a7a 0x8ac0a682c905c6)) (q (w 0x2428b8269054a 0x16d206bc0af01b6 0xb8c10e85e5127e 0x145c09e824b0982) (w 0xb2406b81fe829b 0x36c0a6824f0206 0x2bc004851704d2 0x119418485c281af))) (q (q (w 0x14fc1d480af0012 0x16443cd40db8a2e 0x145c29e84ab01b6 0x145c488825a81b7) (w 0x40c15883828207 0x35c09e80db065a 0xe24201838c81b7 0xcac06b893f04b6)) (q (w 0x16d42d883f708ae 0x2428b80db037e 0xea40c240db84d2 0x240df82f30a7e) (w 0x157c4d685170b5e 0x8a06dc0af01b6 0x85c21c826901ba 0xddc1c4853f03da)))))))) (q (q (q (q (q (q (q (w 0x16c412d83f708ae 0x35c06d82c90b6a 0x6b428b8009015e 0x2be1d584608013) (w 0x86137802104d9 0x18c35887ed0d45 0x1bc43f686fa81af 0x13403b821281b7)) (q (w 0x40e26382c081bb 0x23020a6c55f07e1 0x298c0a04185879a 0x6d60cb821c834f) (w 0x5be19484d702dd 0x1e6a005c04f0015 0xc84553404f86a2 0x84e21c868083ff))) (q (q (w 0x2064367843f0f01 0x4f409c84390f22 0x2bb44be4215827e 0x4f409c813f0816) (w 0x4e610a879108c6 0xa40128a570809 0xf1404f80bb006e 0x25414240bb812e)) (q (w 0x8bc05d80b90256 0x2b1204ac0970646 0x1f4a04ac0950192 0x104420240b98f7e) (w 0x90c07f86868177 0x6dc27680f100be 0x13451784fb05b2 0x2f404f83cb06ea)))) (q (q (q (w 0xac01980310006 0x8bc50180950182 0x17e04b83d7066a 0xac1d384ed0139) (w 0x2ec3ee40c98066 0x1e744a387188177 0x14e42ce80bb0e66 0x13ec0f682110192)) (q (w 0xb64018809f145e 0x2f401183c5009a 0xfbc02f888b07d6 0x3041178a0307ae) (w 0x97205dc095012e 0x25ac25380c98c3e 0x13ec587820d0a72 0xdd41d3804d145e))) (q (q (w 0xac01980310006 0x2f402f80bb0272 0xcd411780950182 0x37202fc09707ae) (w 0x32458740bb8062 0x2ad434540c98006 0x88c447810d10be 0xe9a06ec2930486)) (q (w 0x6cc06e84ed0102 0x1c62040c139009a 0xb6404080dd95d2 0xa4c26b84a70192) (w 0x28bc24684fb0366 0xcc402f80bb009a 0xac50183d7045e 0x8c05e80310066))))) (q (q (q (q (w 0x25404b809f0182 0x804411402b8272 0x1d24357877f0e2e 0xce431a843f0896) (w 0x1194082846707c6 0xce19a83d68063 0x4202fc1390675 0x4e400640118272)) (q (w 0x1e09c8006801b 0xd82040c1390fcd 0x4e421040958272 0x2ee09c894c812f) (w 0xee205ec139017d 0x4e44ec40bf8272 0x32609c8a928183 0x1cd2078c1390571))) (q (q (w 0x4e42fd40ff8272 0x4fe09c8190827b 0xaa20c8c1390c15 0x4e448142018272) (w 0x85e09c8b10842b 0x502114c1391639 0x4e415941418272 0x92e09c8aac845f)) (q (w 0x71a127c13912d5 0x4e414141c78272 0x9e609c87d484db 0xd92141c1390781) (w 0x4e40fb42a98272 0x6ce09c81b283ef 0x632038c13900e1 0x4e41ec418d8272)))) (q (q (q (w 0x4e609c81a68563 0x29da0a4c14904e1 0x60c0ed84e308d2 0x28ec52c87930702) (w 0x1e5c0f682090406 0x3840a441a78f36 0x7cc38c826f020a 0x1bf43c7874d0f26)) (q (w 0x6743a840e1835a 0x198c05180e100aa 0x5437e824b0532 0x1df202ac1250422) (w 0x28c57440e18222 0x28e452c828f0cc6 0x5437e80090e32 0x3843ce400980c2))) (q (q (w 0x44c01140a38012 0x29644bd828f0286 0x844004839d002a 0x217c26e40e18146) (w 0x43c34482d70efa 0x28c38c80e110d2 0x1543ca80090f3a 0x4cc0bc4009802a)) (q (w 0x275a02ac24b0c42 0x5c14184450122 0x277c0c18a7309ca 0x157c2b58561049a) (w 0x1543ce8683154a 0x1d343a7824b0f36 0xa943ca80090f2e 0xc4418a80150f26)))))) (q (q (q (q (q (w 0x5e00a831503e6 0x1144087842f15ed 0x89c09682e10d12 0xdec1d985d50042) (w 0x7243c7874d0d66 0x8600a86fd0916 0x8427281830569 0x16441ac83e30976)) (q (w 0x1584045802f119a 0x2002010c797002a 0xa64136866300c6 0x5437e80210f36) (w 0xbc527879a8043 0x87401082c903ee 0x1e7400b87970f2a 0x2962010c0090d06))) (q (q (w 0x18c1be81e902b2 0x8c47e88ed01a2 0x5c3a7802115aa 0x69a010c0150dfa) (w 0x80c1048a590522 0xefc4b08408805f 0x23f4476804100ce 0xbc10e80230166)) (q (w 0x18f42558355075e 0x7b4107852f1152 0x1bf43c786b30042 0x5c3ca8797002a) (w 0x18400486830f3a 0x1bf42e580228013 0x260048719002a 0x88c20283c50331)))) (q (q (q (w 0x14200bc0a904de 0x5c37e8845149a 0x17c331846906ba 0xfcc04b876b057a) (w 0x8843a7859d0816 0x96c1c784f70f2a 0xb3c0ae401784fa 0x1c6400a873302a2)) (q (w 0x66411182a70d12 0x1dac12083ed0936 0x1e5c0b680bb00be 0x1d3c00b84c1098e) (w 0x9f412d838f0e32 0x8630f809c802f 0xdfc0628357018d 0x13d424f81ea805f))) (q (q (w 0x1d14059840880ab 0x23cc54b887e80bf 0x3240ff4061898a 0xc6c18b82a280cf) (w 0xc6c18b805e8117 0x19e413c8a7680bf 0x68414382771416 0x42a048c1fb07f2)) (q (w 0x8340f4409d8a1a 0x22c14687608147 0x1d142fc80a50cb6 0x17e02f86f50e9a) (w 0x22e18683d50211 0x28a062c29f01dd 0x73410040a382b2 0x14e0298722818f))))) (q (q (q (q (w 0x5d450786e90281 0x118c06e40c98342 0x38609a846c81bb 0xc6233840f0061) (w 0x142085c3a10809 0x1cc406587f30116 0x44614b828b02ee 0x134089c8e708cd)) (q (w 0x1da43eb83a90efa 0x44a092c1110f0e 0xc041d4877d0536 0x1da40888787024a) (w 0x1e7415082d48223 0x1f32089c2c90e9e 0x119c4878463023e 0x2041cd87d6824b))) (q (q (w 0x129c1a3842507e6 0x88415f836714ea 0x20614d81770302 0x187a099c2450579) (w 0x2061b381330102 0x2a6c383811504e1 0x1cca08ac0230fe6 0x456011811507d2)) (q (w 0x13ac2d880fd0b5d 0x45402889ff144e 0x20404a82a90516 0x88453a82bf0266) (w 0x44409a813706ce 0x198a028c2970536 0x102c54240819216 0x3f62708110812b)))) (q (q (q (w 0x113c08ac2230fbd 0x1ccc33180a904de 0x14414b809501fa 0x25601181110536) (w 0x8c04a82570f39 0x256028829b0222 0x19cc3ce81890221 0x3f6028877b0536)) (q (w 0xef204ac28b0129 0x17c3a187b30d9a 0x1e7439487cd0bd2 0x1ccc4c087188293) (w 0x5760a4890f02a3 0x104c32c82d10685 0x5740a880231122 0x23e40a841498292))) (q (q (w 0x1e742f4846682a3 0x5243eb83a902a2 0x8a0a4c8c30abe 0x71402541518c1a) (w 0x19b423183431042 0x544332864f0cb2 0x8c461855f02d6 0x109a0a8c05f087e)) (q (w 0x8c0a887d70752 0xa5c02880950516 0x3f608880fd0536 0x1bf439981150101) (w 0x8c0a480fd0cc6 0xa5c02880950516 0x1d0a028c1110536 0x2063ce80b90316))))))) (q (q (q (q (q (q (w 0x74c39984110491 0x1f3204ac1bb0046 0x8c208890f0102 0x50c2f081128103) (w 0x1f641568309061a 0x1bf439987970f26 0x270207ec0510102 0x23e448784f906a6)) (q (w 0x1e6c02787c50f96 0x25407e87af0fa6 0xf8204ac05f00a2 0x20207ec74102aa) (w 0x11a45a1408180a2 0x564479818309c6 0x18f2089c7950d06 0x82c2988165075e))) (q (q (w 0x1e5c341811303da 0x1acc3c7879d0e66 0x2e2089c05f02d6 0xed43fc84df1152) (w 0x59420880ae822b 0xce431f862909f2 0x454321864b0c92 0xed405040af80be)) (q (w 0x1d0439887430c66 0x5d2039c073015e 0x28941ad822f0746 0x7c2fa40a184ba) (w 0x1024207804101be 0xf3411e8109020a 0xb244f040af80be 0x260418481ed0e2e)))) (q (q (q (w 0x4563c6874b061a 0xb1c402849b03d5 0xb041c5822100c6 0xaf20a4c1150212) (w 0x45430f80691226 0x218407041158e62 0x32c1b88149022a 0x13414987310222)) (q (w 0xbc411740e18816 0x26fa02bc05705da 0x13e41d589510902 0xd4c028818d0576) (w 0x20a452a8a570752 0x10fc23184650816 0x260432c411180be 0x1ac00c88910826))) (q (q (w 0x9aa00cc0150c3e 0x9d44f782c901a2 0x10fc4c088910462 0x295c1408051045e) (w 0x5260f78770822b 0x6408a83450e5d 0xe8c3a84019802a 0x1c1a04ec197013a)) (q (w 0x17c2e2415191fa 0x59602f880c82bb 0x208a0b6c05f0765 0x17c2f7417780be) (w 0x60602f85b882f3 0x111a0c6c05f0b79 0x17c073419980be 0x16602f805881cf))))) (q (q (q (q (w 0x11a025c05f0095 0x17c037404780be 0x602f800080df 0xf7a08dc05f0235) (w 0x17c017419d80be 0x164c0a6826e805f 0xd401683a680bf 0xd61528024805b)) (q (w 0x2a0a6c8c50049 0x4dc250400b802a 0x9bc2a38404834f 0x6ee05481ad8b26) (w 0x7c1a6837f0741 0x23f44d184630082 0x71605484051002 0xec13d81cf0281))) (q (q (w 0xc0af8a070c02 0x57e0c085c08077 0x88c00780390d45 0x4ac0c180cd0d62) (w 0x276a01cc1270646 0x38c0ae4127887e 0x10f402580b1015a 0x11942338109020e)) (q (w 0x73659187068257 0x6de0db81bf0589 0xf4c0bc836d02b9 0x10cc3d184350036) (w 0x5e606c893d020a 0x7a20e7c0d113dd 0x39438741b38366 0x5ec12741d38e62)))) (q (q (q (w 0x1720edc1e903d6 0xd3423341e98052 0x112c0cc804b080e 0x7be00f815c8333) (w 0x4120e2c1c511f5 0x7c52941f781be 0x8ac139401d803a 0x80e140802283ff)) (q (w 0x276c4488223039d 0x11743308681092e 0x198a105c6630cbe 0x82c21c820f88ca) (w 0x89e2af8a570442 0x11ac29884bd0a59 0x296c2da84f70a92 0x5b44c682ff0c1e))) (q (q (w 0x83c220843d0c9a 0x199452a8661079a 0x197c331840f081a 0x157c52b82210416) (w 0x5b633185e9044e 0xaec205838314ad 0x5b633185e902da 0x125c2a6822b0cad)) (q (w 0x82e32a86610cbe 0x83e33089930cbd 0xbd408280d9117d 0x83c448820b0666) (w 0x295c14586550cc6 0x1040f740d98cc2 0x4ac0fb81050812 0x10f422e804b0666)))))) (q (q (q (q (q (w 0x199433083cd01b2 0xa2c32f86630c9e 0x16040b6865114ae 0x17a452b855f0442) (w 0xf3450840d98cc6 0x2d42d8412b8cbe 0x4ac44880ff10e6 0x198c2f489db01a2)) (q (w 0x102c52b80d91186 0x194205ac65f0cc2 0x3fe4618b07133a 0x36407f84390169) (w 0x102c52b86630bd2 0x10e4340865e816b 0x198c2f480d901fe 0x4ae32b8a570816))) (q (q (w 0x5b6140837304a5 0x26443980f304c9 0xb1c1e485b102da 0x3cc095866081e7) (w 0x102c46180ff016a 0x295c33185e901b2 0x2bc00e836e816b 0x37c0b2815d0202)) (q (w 0x1984331865f0c9e 0x12c0bb85f70092 0x103433288f906f2 0x276c1e688cf081e) (w 0x2d43308663087e 0x45c4b840498cbe 0x454088801881b3 0x27ba00cc0150cb2)))) (q (q (q (w 0x344439822f08fe 0x6432a8333020a 0x198432f85fd1122 0x12402880b50cc6) (w 0x235445f401994ae 0x159c0a680ce8093 0x8544e540b5804a 0x1d1c0128023029a)) (q (w 0x22fc2208178819f 0xdc05a8829019e 0x1aac0118419083a 0x80c35687690eda) (w 0x17a452b80190826 0x27bc0a68048816b 0x1cbc3a3802501b2 0x2d401b8023002a))) (q (q (w 0x295c10180230d5a 0x8c14580190826 0x12600c8a570826 0x1dac3be862b0031) (w 0x73c46440b58092 0xa0406c80df94b2 0x295c05a8719006e 0x1243b5874f0032)) (q (w 0x27bc439819081b3 0x88c4ea80d11106 0x2a405a826f0e32 0x1dac00c80d90dfa) (w 0x123c13840b58092 0x247c05481490812 0x152414584690dfa 0x1dac00c877d079a))))) (q (q (q (q (w 0x2d4461855f0092 0x3ca024c40b14ae 0x1ab419680b58442 0x8c012828b0502) (w 0x22fc16f82ea81b3 0x1cbc3a3803700ae 0x1ab44f780d1002a 0x8c118828b0502)) (q (w 0x295c06c85e9004a 0x12400c84130ed2 0xaac00b861e80af 0xb1c18482c90afe) (w 0xa0452c832d0442 0x12400a873300a2 0x1e7200bc05714ae 0x1ccc00b80d99302))) (q (q (w 0x5e02b8719002a 0x1c6400b81d70df9 0x5e02b877d0032 0x64140823101bd) (w 0x12402880570ed6 0xe2a06fc01714ae 0x1f7c39940b5816a 0x3fe3b5829103ba)) (q (w 0x275406885cd13dd 0x2964088c76b0152 0x5c06f86fd01fe 0x12400c8a5700a2) (w 0x6ec036401780ae 0x1e2a00cc1a50666 0x5fc3bd4049847a 0x1da4397890f08c6)))) (q (q (q (w 0x16202bc7790ed6 0x1abc18788c90082 0x29400b823d04ce 0x5c00a80570466) (w 0x1b400c802280db 0x5fc2314019802e 0x1c417b842880db 0x5c02b4071853a)) (q (w 0x1643984057802a 0x62402086af0efe 0x5c0528109020a 0x1f7a02bc057002a) (w 0x29c07340598462 0xf1c1f384050866 0x29e12c82d10ade 0x187405380590e31))) (q (q (w 0x6c412c85c7025a 0x164c186830902e6 0x6400b877d0b2a 0x1e6c3b5878f0d66) (w 0x15e00a80570e66 0x285442c839f14c5 0x8ba02cc509010e 0x7ec0504087866e)) (q (w 0x15c0c48022814f 0x1dfc0e286fa81bf 0x8c00b80df0d5e 0x5f402f40df80ae) (w 0x1e6c37e80a900bf 0x8c00c801701be 0xbc4100401980ae 0x19ca054c0c700af))))))))) (q (q (q (q (q (q (q (q (w 0x67421540c7921e 0x5c331866101bf 0x6432f864f0cca 0x19c400b806c81cf) (w 0x1b600c86590cc6 0x146207fc61115c1 0x640368673002e 0x17a036c0190cc6)) (q (w 0x195432f8671002e 0x5419980e70032 0xa2c067401980da 0x10e422089870d0a) (w 0x5c3b48463006e 0x1dac01280230032 0x5c487876a806f 0xde01b87690ef6))) (q (q (w 0x7c020837f0215 0x4140848463069a 0x1dfc1c9877d080e 0x294036c23d0d5e) (w 0x62067c017006e 0x10e406e40e78502 0x42e110832d04c6 0x1dfc3be815d0331)) (q (w 0x37431a842d0d5e 0x414202808f0082 0x23e0848407003e 0x42c047823113dd) (w 0x4140688405078a 0xa2c00b80e7045e 0x33c01b80a50032 0x10e41a585148217)))) (q (q (q (w 0x45606e8105011e 0x45446480d110e5 0xdc06780a5002e 0x4ae21c832c822f) (w 0x1bf2047c0dd011e 0x1dfc01740dd8222 0x62423184670d5e 0x104203801f01ba)) (q (w 0x23c08581050212 0x2940288117045e 0x5c00c80cf006e 0xde11e8716805f) (w 0x502052c0c30115 0x30e51283a302ea 0xd340c285cf0235 0x33e23184670856))) (q (q (w 0xccc011801700d9 0xcb404340dd802a 0xf422784630872 0x3740288015002e) (w 0x33c33040878032 0x197c3318665002e 0x60206ec48b005e 0x44608d810b92d2)) (q (w 0x10ac158833f0cd6 0x19cc21c83a900d2 0x118c23380ad0162 0x199400c806d121e) (w 0xf34331865d0c9e 0x19a400b865f0cc2 0x41a034c02f01ba 0x6040718437008a))))) (q (q (q (q (w 0x2b405883b10236 0x19b4036846308ce 0x5c33083cd00d2 0x197c331864f0cca) (w 0x1a0432b4045805e 0x884196843901e6 0xbc33086630cbe 0x31c00c804500a2)) (q (w 0xbc3308663002e 0x1b7c40740698ca2 0x19cc05a826503ba 0x64028890f022a) (w 0x39c32a86c70c9a 0x197c3308017008a 0x39c199802f0cc6 0x64022805100d2))) (q (q (w 0x21c3394019805e 0x643318017121e 0x4a200bc02f0cc2 0x4f440d807d0ba2) (w 0xa40b0808b013e 0x8c01287470e5e 0x22c0054019802e 0xbe00b804d02c2)) (q (w 0x133c0ed83a51601 0xf34017809f0086 0xbe00b804d02c2 0x8740c6812101d1) (w 0x7c0a980c90be6 0x104068897f069e 0x1fdc20481f700c6 0x207405988ed11fa)))) (q (q (q (w 0x122c00b804d005e 0x13400c83ad079a 0x3fc186401f802e 0xbe37e88ed0e66) (w 0x7b458081b51029 0x76c05e830d074a 0x58414480431036 0x10e00b804d0016)) (q (w 0x2cc37d80cf005d 0x1b404f80430466 0x122c00b804d0032 0xa3400b4019803e) (w 0x502021c019003f 0x5a022c873141e 0x65c0f140698526 0x74c29a80690282))) (q (q (w 0x34400b829b0192 0x1f60848063020a 0x48411580af0e2d 0x504237814304e6) (w 0x18c082853500d2 0x1df2043c0230212 0x1f404340bd8fc2 0x3440318045017a)) (q (w 0x122c02681050212 0x5c00c829b0086 0x2c0c18c810680fb 0xfd429b40c78f46) (w 0x31c06881010a6a 0x1a7405880ad09b2 0xdac21840c98166 0x5740c0804b0236)))))) (q (q (q (q (q (w 0x103c064870512d2 0x2c4065869d0dfa 0x1f41fe80b3015a 0x5c026829b0466) (w 0x6602180230032 0x2cc06580cf0df9 0x8c00c823300da 0x4f200cc48b0086)) (q (w 0x10e00b802503e2 0x1f600b82890b7d 0x25fc37880b3006d 0x6b402440378046) (w 0x18201ac0350166 0x3dc3c34049841a 0x7ac1d1814480c3 0x9a064c19703ca))) (q (q (w 0x218a013ca0d1562 0x10c01140dd85a6 0x9fc14482168087 0xa2406040e7802e) (w 0x7fa060c01704fe 0xa4c2df40e98166 0x3c2079c0170536 0x39a078c5091292)) (q (w 0x142440587e90746 0x5c13f807c81cf 0x5c13f86ce80fb 0x3fc0bd80c081ff) (w 0x4060fa801681ff 0x1f4083c43f1421 0x1f60218101079a 0x9fc060817b14b1)))) (q (q (q (w 0x74407380ff00fa 0x13400c823b1466 0x21d4398407d802e 0x291c2af80fb11be) (w 0x64421c893f05fa 0x71c0ec838d01e2 0x202c3f48369072e 0x10c48d8509110e)) (q (w 0x6411d81d11466 0x2072060c017009a 0x285c21940e78fee 0xf3407380e5006a) (w 0xeb401a86fa81e3 0x28cc021803701e2 0x13400c823b03a2 0xd6060807d002e))) (q (q (w 0x41c386822b11e1 0x7445198043079a 0x5c02680190476 0x1f413f80c281e3) (w 0x13400c823b1466 0xa4c1b8407d802e 0xd4079829b01e2 0x6411d8a330182)) (q (w 0x216c03e8017009a 0x8ec0e88a330086 0x1f400b804d0032 0x6844fc80c2806b) (w 0x5c0268a33006a 0x5a01ac0190476 0x65c013407d8512 0x13341d18140804f))))) (q (q (q (q (w 0x30600b827f00fa 0x2b4058869d018d 0x39c072823d0166 0x1e2c0c58786818f) (w 0xdc0638731075a 0x3040e8804309b2 0x6411d8035004e 0x144a063c017009a)) (q (w 0x38c0c0806f0236 0x7dc084834f0682 0x2cc204806d020a 0x1c7c38d86a10de2) (w 0x5c02681c90e46 0xa6c214406f879a 0x30414987f7002e 0x74401a80270086))) (q (q (w 0x5c02680190476 0x3040e8804300de 0x6411d8035004e 0x31e0638017009a) (w 0x1c5c37d80cb01e9 0x30406380e38e62 0x6411d8035004e 0x10c42d8017009a)) (q (w 0xd401380c103a2 0x5c02680190476 0x261407c8ab88183 0x63c37488e505de) (w 0x9c06081a10186 0x8ec00b804d006a 0x2c40c040278032 0x2c40ae4035815a)))) (q (q (q (w 0x2bc3d1804b015a 0x9fc00b404b819e 0x50400880d68183 0x4600b804d001a) (w 0x31e25589fb0f8d 0x1f40c380c10021 0x12a078c017009a 0x1edc38f80e512d2)) (q (w 0x3ce35c87831092 0x9401380190f3e 0x1e1428e87c481eb 0x18c42a084ab13f6) (w 0x50c3a88063073e 0x28244938a35037a 0x5c0268207004a 0x3c414680270032))) (q (q (w 0x8b2078c0f5002e 0x157c21c82c905a2 0x2f42a489db0612 0x1c6410f877d079a) (w 0x6401280f10e66 0x23bc37440f1804e 0x67c03f800d013e 0x3600b8043027a)) (q (w 0x72c0f381c30835 0x1d1c00682070326 0x18240cf80ea8087 0x4f405b8411051a) (w 0x4f404f806d002e 0x134021807f83d2 0x49c3a540f5802e 0x3440e58ac30ece))))))) (q (q (q (q (q (q (w 0x14fc2b881c30a2e 0x64c42b81e7073e 0x7a402180f5040e 0x22a021c017009a) (w 0x22e00b804d013e 0x262c04285d10d69 0x5c026808b027a 0x404481f6810b)) (q (w 0x97c4b4854904aa 0x294c1a0877d079a 0x1e4c10f80850286 0x1dac39986b30f2a) (w 0x9a407882a50086 0x24a021c0270032 0x1fdc1d64085841a 0x2260118037103a))) (q (q (w 0x6403c87e50452 0x10c0018017009a 0x119c368814a8127 0x1e43f2805b0126) (w 0x8c00b804d0006 0x42001c0190086 0x1a02dc0170526 0x22414d805b0526)) (q (w 0x36a044c043002e 0xdc26f846b111a 0x1f94031805b004e 0x1b40a5840109a2) (w 0x2140b481ed0046 0x10c04484670752 0x9c00181ab0032 0x14ea01bc017009a)))) (q (q (q (w 0xdd41c38893018e 0x2c3c0038143005a 0x10e41d48085006e 0x1b4231846709a2) (w 0x5c02680030112 0x10c01180270032 0x11bc2b284d08007 0x241c1cf87c70062)) (q (w 0xea423284390b6a 0x6e429e853f0956 0x4d410385bb037a 0x6400b804d0006) (w 0xe0218023004e 0x1bf410f895d0ef9 0x6400180078e32 0xe0218023004e))) (q (q (w 0x42406880630089 0x81c0f9402d820a 0x1e0c26880ae8063 0xdac0bb40378d72) (w 0x740fb8181028e 0x23b41e689690306 0x3ac3e286c90166 0x8cc011881d075a)) (q (w 0x25a41288000803b 0x1a74382842904be 0x32c05980ad0162 0x7414d802d07fa) (w 0xa940118017009a 0x8c208840d081e 0x1a7408887048003 0x8c4e680cb015a))))) (q (q (q (q (w 0x52c19f83410802 0x4022c06d08c6 0xc40118233006e 0xc0218017009a) (w 0x8c01780270032 0x9fc00840018086 0x5c026807d03d2 0x2c40854003804e)) (q (w 0xf34340811b015a 0xeb43ee87c50d92 0x94207841112fe 0x9c1198017051a) (w 0xf3423589388023 0xd443c587c5133a 0x37c3c340438872 0x16e119815b0d82))) (q (q (w 0x118c02d828d0085 0x9407980030022 0x9c0008233002e 0x12b400640038032) (w 0x132006c7470e5e 0x3aa008c01700fe 0x5c2088043851a 0x33c3c1407f8326)) (q (w 0x22402d80428113 0x34008819300fe 0x5c02682330006 0xe01380190002) (w 0x1f62006c08b04f5 0x340a18305051a 0x1e5c3be825f0446 0x1dac39987950f26)))) (q (q (q (w 0x6400080170006 0x20c1df4003804e 0x53c2a786110082 0x8ac47688fd01d2) (w 0x460e6831c801b 0x1e1438287f70e41 0x25a434e80348083 0x257434087db0236)) (q (w 0x11ac11983cd00de 0x1bea01ac023006e 0xd43578717001a 0xdc119804108d6) (w 0x400180110046 0x1852006c019004e 0x4008800d081e 0xc01180270032))) (q (q (w 0x8c0138019000e 0xa6c01640018006 0xb2003c0170166 0x167446184ab07fe) (w 0x1adc37d400d8816 0x7400385a1001a 0x360118017009a 0x4208840d081e)) (q (w 0xc0138023006e 0x8cc01b80450032 0xc01180270032 0x60018023005e) (w 0x1bf4038889f0865 0x400a8023079a 0x400a802311fa 0x32c08240038a2a)))))) (q (q (q (q (q (w 0x12403385150006 0x5400b810f0422 0xf743f640038002 0x1bf437885350096) (w 0x2f2008c3cd0246 0x4405988fd015e 0x8c1e682330246 0x8c1e68b4e8023)) (q (w 0x6600080150dfa 0x1bc400c810f0cf5 0x660008015002e 0x64059810f0d0d) (w 0x400a8023002e 0xe9c43284f28033 0xb9428085e300aa 0x2b54559810f027e))) (q (q (w 0x5c01e83210342 0x54282401d8002 0x6600c810f0002 0xc0008017003a) (w 0x7608780168007 0x9e000828f002d 0x1b41d6829b010d 0x8c00b80110196)) (q (w 0xc004848b002a 0x64c15a40118002 0xb6000801505ce 0x5c0878027027d) (w 0x8245a140278002 0x44016802702b2 0x1340008003043a 0x640004003802e)))) (q (q (q (w 0x2ad40aa4011802e 0x30c00489ed0272 0x217c10c8137052e 0x54011810f0422) (w 0xb4000803d0476 0x3200cc017009a 0x118c55a8353081a 0x63c004803708ca)) (q (w 0x5c026823b007a 0x8c00180110032 0x217a001c001002a 0x4401e8003021e) (w 0x19ea000c0170002 0x1a7437e86f1008e 0x41405980cb0dfe 0x304001c515004a))) (q (q (w 0x9455a8726801b 0x5c3ff828d0e32 0x81c57c853e8023 0xa240ed822f073e) (w 0x660b08001002e 0x9434880f70d29 0x642be86370352 0x1340d4800d0022)) (q (w 0x3600b828d002e 0x2b6c260839f12bd 0x3600680028023 0x6540d182370261) (w 0x81c30f805d04c2 0x1f4117809d1412 0x56c34a40278002 0x9431b868d0d22))))) (q (q (q (q (w 0x1340b380270afa 0x5c060828d002e 0x360d4800d0006 0x1c9c4bf818b00a5) (w 0x5c026800b0e32 0x42411b83b68017 0x18c03c80d70fda 0x4064846f00ba)) (q (w 0xb600b804d02c2 0x40168289045d 0x13406080190016 0x2e00b828d002e) (w 0x1c9c4bf891700a5 0x6600b804d0e3e 0x7042da80b90249 0xb600b804d040a))) (q (q (w 0x8dc30f85b50345 0x79c01c819706e6 0x1a0421c802d032a 0xa2411787ed00c6) (w 0xd60008017009a 0x18f403281fd02bd 0xd4359878f021a 0xb4416582cd0076)) (q (w 0x6c04f80ad0592 0x1fb43ed830900c6 0x1340138019004a 0x245c3c34019802e) (w 0x643c1878b075a 0x2c0608027004a 0x6600b804d001a 0x1ce43a0815b0e79)))) (q (q (q (w 0x30401380190e66 0x2c0128017009a 0x2cc02f400b803e 0x4378872712fe) (w 0x10e41a54019804a 0x2cc2fe86810e1a 0x400c87db005e 0x35200dc0e3004a)) (q (w 0x1c1c19e803f0762 0x28c25382c30fd6 0x4214813902b2 0x7e34e86ff004a) (w 0x16d4016837303cd 0x7c09a88950d76 0x2074386843908ce 0x2cc05885fd0d02))) (q (q (w 0x1f6c01787a300c6 0x13400c80e50fda 0x38c00d8025002e 0x243c47e870c8037) (w 0x28c1d28842803f 0x94073801e804f 0x6c006401f81ca 0x84c1a5401b8016)) (q (w 0x89405f402d8002 0x1640d380850336 0xabc504822f041a 0x245c38540358002) (w 0x5443fb80378e06 0x7c016803501ce 0x940068017009a 0x2c00c80e50036)))))))) (q (q (q (q (q (q (w 0x660058025005e 0x1cc437d80cb0149 0x2c00b804d0032 0x1c3c05980a48033) (w 0x9400b804d0de2 0x1a4008822e8037 0x1c32008c00100a2 0x7e2fe86810256)) (q (w 0x146c05d80970205 0xb60008017065a 0x7e00087f7003d 0x1e3201ac0d90e65) (w 0xd400f87311302 0x94034822f005a 0x6400d8051055e 0xb6000800d0016))) (q (q (w 0x411082ab0041 0x32c070808e8043 0x8bc0108035003e 0x14400d802d00d2) (w 0x5c006800b0032 0xa005c001004a 0x2c00a8017021e 0x2dc03c82fa8007)) (q (w 0xa411f81db01da 0x584060806b0462 0xf3a005c001002e 0x97417781e10156) (w 0x14040f3400d8002 0x4fc0c9820705e6 0x8a00cc027001a 0x7e42f801b8ff6)))) (q (q (q (w 0x13400180190016 0x3400f4019802e 0x134001800b026e 0x139c08c4021802e) (w 0x4fc0c982f30a02 0x9600b804d0006 0x5c02680770365 0x11743fc86268053)) (q (w 0x8c0ea801b0fea 0x5c02680030016 0x1340ac80290032 0x7a00cc021002e) (w 0x2c0108019004a 0x6600b804d0006 0x118c01184350759 0x13c208858e803f))) (q (q (w 0xcc0fc855f003e 0x12ac1d3836906ea 0x19dc0b184a70a72 0xa84068834900f6) (w 0xc940fd80a9096a 0x77411c800d05da 0xc005802304ba 0x13400080270032)) (q (w 0x250c34f400d802e 0xbc416e82011586 0x3410a822f0326 0x40058023004e) (w 0x6400b804d0006 0x135c16d83a6801b 0x1ec0b184a706c6 0x5bc25a82a10692))))) (q (q (q (q (w 0x244245813705da 0xa8200fc0010016 0x8bc0c982f105ba 0x7c245800102de) (w 0xd240468156803f 0x2040308730804b 0x2134012832f01fa 0x64006801f02b2)) (q (w 0x134000800b0046 0xa4c006c003002e 0x2640994019802e 0x402880b50442) (w 0x46403b84e6803f 0xc0268019045e 0x40068051002e 0x10fc2af89508033))) (q (q (w 0x204c3b38619057e 0x24416e82a102e2 0x7c10a82a50022 0x2b0c1008193051a) (w 0x8bc00b804d05e2 0x144001801900d2 0x1d2006c001001a 0x26c01580ef027a)) (q (w 0x187c53886d303f2 0x5c09d825d03ba 0x37430f40118002 0x64c000806b04a6) (w 0x6fc56180ee8033 0x6403a8169036e 0x44000822f0326 0x1ac249861e803f)))) (q (q (q (w 0x16ac0fc40298002 0x86c41a83030136 0xe8c280812f0722 0x187c0d0817500f6) (w 0x4d40088001064a 0xae00f802900ea 0xb6000800f025d 0x2fc24e85ab0345)) (q (w 0x8d41238243035e 0x8340ab802d0026 0xce000802900ea 0x134097848d0231) (w 0x273401b4035802e 0x33422e87f5078a 0xd411a81d50036 0xac0628033001e))) (q (q (w 0x7c014802300ea 0x5c02680010022 0x132007c00d0006 0x460018017003e) (w 0x34000800f00a2 0x774176811c801f 0x11f200fc00104ba 0xae2338463023e)) (q (w 0x104401582f10a15 0xc4011820101d6 0x70410281ed05e2 0x8bc0c9801902d2) (w 0xc006800f003e 0xae0008017009a 0x8c18680070de5 0x64c00c816903da)))))) (q (q (q (w 0x34007801f045e 0x40018017009a 0x29841c840078056 0xc9430f817500f6) (w 0x194c2af84ee8047 0x1cc3c3402b83da 0x225c15b802b012a 0x1ec24681ed041a)) (q (w 0x5ac142802d02ae 0x1d401180a100a2 0x3400780070052 0x5c02680010006) (w 0x8d419781a28057 0x8c01580050026 0x1c028802900ea 0x34007801f0002))) (q (w 0x1600b804d0006 0x1e0008057045d 0x1df4001800b01a5 0x143b58017009a) (w 0xa844308676801b 0x43a7873305da 0x1400b804d0006 0xf801a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,115),(1,186),(2,1572961),(3,6899893027718841999514),(4,128655813894240),(5,127006143865007),(6,15503720604),(7,15503720629),(8,15436415132),(10,1581239),(11,152),(12,1035930730914767021),(13,1116992773615788124),(14,1581213),(15,1035930730780549277),(16,1117019713328873569),(18,127005338443911),(19,132506654728361),(20,1035930730914767017),(23,105565330866263),(30,16980123835),(38,1425561),(40,16711491698),(72,72544220187026724446658674),(83,1058472918575865970),(137,5111761502069761637371866501816416),(239,136905640812658),(279,98967590600818),(304,138555109695602),(366,127005338452103),(407,76471716269595242729095282),(431,9002880405514828873842),(498,842259452384034912),(556,100062001291290),(1071,16912711773),(1324,98967590600800),(1386,873804443132747949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x29641f2819305b9 0x5c026800f000e 0x3e00680050006 0x1e6c048832f0225) (w 0x3c0288027004a 0x5c026800b001a 0x4002874f0006 0x36014802e8017)) (q (w 0xc00b804d0022 0x3e002876b0016 0x2964068801908b1 0xc00f876b000e) (w 0x3c0068017009a 0xc00b804d0016 0x82002c0050ed6 0xc000835f03be))) (q (q (w 0xa641304007800a 0xf4000801715aa 0x8bc028801a8017 0x1340058015000e) (w 0xf442f8001002e 0x29a003c003000a 0x1c00440018002 0xc002801d0002)) (q (w 0x42000c017009a 0x1400e8001052a 0x2e 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h15 h31 h39 h55 h59 h61 h64 h79 h80 h92 h95 h103 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1202,Z2185,Z3706⟩,⟨(R u80 Z399 80),(R u92 Z1424 92),(R u34 (R u18 Z2561 18) 34),Z3947⟩,⟨(R u15 Z735 15),Z1547,Z2768,Z4043⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u34 Z1917 34),Z3004,(R Z4126 u109 109)⟩⟩,⟨⟨(R u1 Z102 1),Z1234,Z2265,Z3866⟩,⟨(R u15 Z513 15),(R u92 Z1444 92),(R (R Z2641 u119 119) u123 123),Z3985⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1692 65) 98),Z2805,Z4060⟩,⟨Z1064,(R u111 (R u103 Z1995 103) 111),Z3194,Z4142⟩⟩,⟨⟨(R u1 Z205 1),Z1274,Z2333,Z3911⟩,⟨(R (R Z564 u79 79) u107 107),(R (R Z1495 u95 95) u125 125),Z2678,Z4009⟩,⟨(R u82 (R Z916 u66 66) 82),Z1766,(R (R Z2910 u119 119) u128 128),Z4077⟩,⟨(R u82 Z1115 82),Z2056,Z3323,Z4158⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1323 82),(R (R (R Z2457 u16 16) u47 47) u176 176),(R Z3930 u109 109)⟩,⟨(R u15 Z632 15),Z1520,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4026⟩,⟨Z961,(R u98 Z1836 98),Z2966,Z4099⟩,⟨Z1167,(R u34 Z2125 34),Z3560,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1213,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3771⟩,⟨(R u1 Z420 1),(R u92 Z1428 92),(R u98 (R u82 Z2587 82) 98),(R Z3952 u112 112)⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R (R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64) u160 160),Z2781,Z4047⟩,⟨Z1038,(R u98 Z1942 98),Z3017,(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z118 65),Z1247,(R (R Z2274 u107 107) u112 112),Z3898⟩,⟨Z522,Z1453,(R (R Z2646 u119 119) u123 123),Z3992⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1730 98),Z2875,Z4064⟩,⟨Z1072,Z2011,(R (R (R Z3201 u61 61) u64 64) u190 190),Z4146⟩⟩,⟨⟨(R u1 Z212 1),Z1283,Z2342,Z3916⟩,⟨(R u92 (R u80 Z597 80) 92),Z1500,Z2682,Z4013⟩,⟨Z926,(R u103 Z1791 103),(R (R (R Z2933 u59 59) u61 61) u185 185),(R Z4083 u109 109)⟩,⟨Z1129,Z2067,Z3385,Z4162⟩⟩,⟨⟨(R u15 Z308 15),Z1341,Z2488,Z3934⟩,⟨Z638,Z1529,Z2732,Z4030⟩,⟨Z967,Z1852,Z2977,(R (R Z4114 u107 107) u109 109)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2135 34),Z3633,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1217,Z2229,Z3800⟩,⟨(R u65 Z440 65),(R u92 Z1433 92),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3957⟩,⟨(R u80 Z817 80),(R u92 (R u80 Z1644 80) 92),Z2788,Z4051⟩,⟨Z1048,(R u98 Z1949 98),(R (R (R (R Z3093 u28 28) u59 59) u64 64) u188 188),(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),Z1260,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3902⟩,⟨(R u15 Z530 15),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2654,(R Z3998 u109 109)⟩,⟨(R u82 Z902 82),(R u98 Z1736 98),(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z4069 u109 109)⟩,⟨(R u18 Z1087 18),Z2028,(R (R Z3225 u125 125) u128 128),Z4150⟩⟩,⟨⟨(R u65 Z227 65),Z1288,Z2351,Z3921⟩,⟨Z618,Z1504,Z2695,Z4017⟩,⟨Z938,(R u34 Z1802 34),Z2946,Z4090⟩,⟨Z1141,Z2080,Z3496,Z4166⟩⟩,⟨⟨(R u103 Z330 103),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2513,Z3938⟩,⟨(R (R Z670 u79 79) u109 109),Z1534,(R (R Z2748 u119 119) u125 125),Z4034⟩,⟨(R u18 Z982 18),(R u103 Z1881 103),Z2991,(R Z4118 u107 107)⟩,⟨Z1185,(R u98 Z2152 98),Z3642,Z1185⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1226,Z2236,Z3823⟩,⟨(R u65 Z449 65),(R u92 Z1439 92),Z2623,Z3981⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),(R u34 (R u1 Z1666 1) 34),Z2795,(R Z4056 u112 112)⟩,⟨Z1057,(R u103 Z1988 103),(R u92 Z3112 92),(R Z4138 u112 112)⟩⟩,⟨⟨Z172,Z1267,Z2329,(R Z3907 u107 107)⟩,⟨Z546,Z1479,Z2664,Z4005⟩,⟨(R u82 Z909 82),(R u98 Z1742 98),Z2904,Z4073⟩,⟨(R u82 Z1107 82),(R u103 Z2040 103),Z3317,Z4154⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1306 18),(R (R Z2378 u109 109) u112 112),Z3925⟩,⟨(R u15 Z622 15),Z1512,Z2700,Z4021⟩,⟨Z950,(R u34 Z1813 34),(R (R Z2960 u123 123) u125 125),Z4095⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R Z2116 u107 107) u109 109),Z3517,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u103 Z342 103),(R u92 Z1375 92),Z2539,Z3943⟩,⟨(R u80 Z701 80),Z1541,Z2755,(R Z4039 u107 107)⟩,⟨(R u82 Z1000 82),(R u34 Z1906 34),Z2997,(R Z4122 u107 107)⟩,⟨Z1192,(R u98 Z2163 98),Z3670,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1210,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3745⟩,⟨Z402,(R u92 Z1425 92),(R u98 (R u82 Z2577 82) 98),Z3948⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),Z1552,Z2776,Z4044⟩,⟨Z1023,(R u34 Z1922 34),Z3010,(R Z4127 u109 109)⟩⟩,⟨⟨(R u1 Z103 1),Z1235,Z2269,Z3868⟩,⟨(R u15 Z518 15),(R u92 Z1446 92),(R (R Z2642 u119 119) u123 123),Z3986⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1694 65) 98),Z2859,Z4061⟩,⟨Z1065,(R u111 (R u103 Z1999 103) 111),(R (R (R Z3198 u61 61) u64 64) u190 190),Z4143⟩⟩,⟨⟨(R u1 Z206 1),Z1277,Z2337,Z3913⟩,⟨Z565,(R (R Z1496 u95 95) u125 125),Z2679,Z4010⟩,⟨Z917,(R Z1768 u39 39),(R Z2911 u128 128),Z4078⟩,⟨(R u82 Z1120 82),(R Z2063 u112 112),Z3325,Z4159⟩⟩,⟨⟨Z300,(R u92 (R u82 Z1325 82) 92),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),(R Z3931 u112 112)⟩,⟨(R u15 Z633 15),Z1525,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4027⟩,⟨Z962,(R u98 Z1837 98),Z2968,Z4100⟩,⟨(R Z1176 u95 95),(R u34 Z2128 34),Z3602,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1214,Z2223,Z3773⟩,⟨(R u1 Z421 1),(R u92 Z1429 92),Z2594,Z3953⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2782,Z4048⟩,⟨Z1043,(R u98 Z1943 98),Z3071,(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z125 65),Z1248,Z2281,Z3899⟩,⟨(R u15 Z524 15),Z1455,Z2647,(R Z3995 u107 107)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1731 98),Z2878,Z4065⟩,⟨Z1074,Z2025,Z3221,Z4147⟩⟩,⟨⟨(R u1 Z213 1),Z1285,Z2343,Z3917⟩,⟨(R u92 (R u80 Z603 80) 92),Z1501,Z2690,Z4014⟩,⟨Z934,(R Z1796 u107 107),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z4084 u109 109)⟩,⟨Z1130,Z2070,Z3488,Z4163⟩⟩,⟨⟨(R u15 Z314 15),Z1355,Z2499,Z3935⟩,⟨Z650,Z1530,Z2733,Z4031⟩,⟨Z970,Z1860,Z2978,(R (R Z4115 u107 107) u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2145 98),Z3635,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1218,Z2230,Z3813⟩,⟨(R u65 Z443 65),(R u92 Z1436 92),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3958⟩,⟨(R u80 Z820 80),(R u80 Z1646 80),Z2789,Z4052⟩,⟨Z1051,(R u98 Z1950 98),(R (R (R (R Z3094 u28 28) u59 59) u64 64) u188 188),(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z129 65),Z1262,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3903⟩,⟨(R u15 Z531 15),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2655,(R Z3999 u112 112)⟩,⟨(R u82 Z903 82),(R u98 Z1737 98),(R (R (R Z2884 u55 55) u64 64) u184 184),(R Z4070 u112 112)⟩,⟨(R u18 Z1089 18),Z2029,(R (R Z3226 u125 125) u128 128),Z4151⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1293 18),Z2374,Z3922⟩,⟨(R u15 Z619 15),Z1507,Z2696,Z4018⟩,⟨Z940,(R u34 Z1810 34),Z2947,Z4092⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2083,Z3498,Z4167⟩⟩,⟨⟨Z332,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2525,Z3939⟩,⟨Z671,Z1535,(R (R Z2750 u119 119) u125 125),Z4035⟩,⟨(R u18 Z983 18),(R u103 Z1894 103),Z2992,(R Z4119 u107 107)⟩,⟨Z1187,(R u98 Z2154 98),Z3644,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1227,Z2240,Z3848⟩,⟨(R u65 Z450 65),(R u92 Z1440 92),Z2624,Z3982⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),(R u34 (R u1 Z1668 1) 34),Z2799,Z4057⟩,⟨Z1058,(R u111 (R u103 Z1989 103) 111),(R u92 Z3113 92),(R Z4139 u112 112)⟩⟩,⟨⟨(R Z188 u66 66),Z1268,Z2330,(R Z3908 u109 109)⟩,⟨(R (R Z560 u79 79) u107 107),Z1481,Z2665,Z4006⟩,⟨(R u82 Z910 82),(R u98 (R Z1745 u66 66) 98),(R (R Z2906 u119 119) u128 128),Z4074⟩,⟨(R u82 Z1108 82),(R u103 Z2043 103),Z3318,Z4155⟩⟩,⟨⟨(R u65 Z239 65),(R u92 (R u82 Z1316 82) 92),(R (R Z2379 u109 109) u112 112),Z3926⟩,⟨Z628,Z1513,Z2706,(R Z4023 u107 107)⟩,⟨Z952,(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125),Z4096⟩,⟨Z1156,Z2117,Z3525,Z1156⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3944⟩,⟨Z706,Z1542,Z2757,(R Z4040 u109 109)⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u34 Z1910 34),Z2998,(R Z4123 u107 107)⟩,⟨Z1197,Z2172,Z3690,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1211,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3756⟩,⟨(R u1 Z411 1),(R u92 Z1426 92),(R u98 (R u82 Z2583 82) 98),(R Z3950 u107 107)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1606,Z2778,Z4045⟩,⟨Z1025,(R u98 Z1936 98),Z3013,(R Z4128 u109 109)⟩⟩,⟨⟨(R u1 Z104 1),Z1236,(R (R Z2271 u107 107) u112 112),Z3895⟩,⟨(R u15 Z519 15),Z1447,(R Z2643 u119 119),Z3987⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1695 65) 98),Z2871,Z4062⟩,⟨Z1069,(R u111 (R u103 Z2002 103) 111),(R (R (R Z3199 u61 61) u64 64) u190 190),Z4144⟩⟩,⟨⟨(R u1 Z207 1),Z1280,Z2339,Z3914⟩,⟨(R (R (R Z588 u16 16) u28 28) u140 140),(R (R Z1497 u95 95) u125 125),Z2680,Z4011⟩,⟨Z922,(R Z1769 u39 39),Z2912,(R Z4081 u107 107)⟩,⟨(R u82 Z1121 82),Z2064,Z3327,Z4160⟩⟩,⟨⟨(R u15 Z302 15),(R u92 (R u82 Z1329 82) 92),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3932⟩,⟨(R u15 Z634 15),Z1527,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4028⟩,⟨Z963,(R u98 Z1839 98),Z2969,Z4101⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2131 34),Z3613,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1215,Z2224,Z3774⟩,⟨(R u1 Z423 1),(R u92 Z1430 92),Z2598,Z3955⟩,⟨(R u80 Z814 80),(R (R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64) u160 160),Z2783,Z4049⟩,⟨Z1044,(R u98 Z1944 98),Z3085,(R Z4132 u109 109)⟩⟩,⟨⟨(R u65 Z126 65),Z1256,Z2283,Z3900⟩,⟨(R u15 Z525 15),Z1464,Z2652,(R Z3996 u107 107)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1732 98),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4066⟩,⟨Z1076,Z2026,Z3222,Z4148⟩⟩,⟨⟨(R u65 Z225 65),Z1286,Z2344,Z3918⟩,⟨(R u92 (R u80 Z608 80) 92),Z1502,Z2691,Z4015⟩,⟨Z935,(R u34 Z1800 34),(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z4085 u112 112)⟩,⟨Z1132,Z2076,Z3493,Z4164⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2511,Z3936⟩,⟨Z652,Z1532,Z2745,Z4032⟩,⟨(R u18 Z971 18),Z1872,Z2989,(R Z4116 u107 107)⟩,⟨Z1182,(R u98 Z2148 98),Z3639,Z1182⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1223,Z2233,Z3816⟩,⟨(R u65 Z446 65),(R u92 Z1437 92),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3959⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),(R u92 (R u80 Z1649 80) 92),Z2793,(R Z4054 u107 107)⟩,⟨Z1052,(R u103 Z1985 103),(R (R (R (R Z3096 u28 28) u59 59) u64 64) u188 188),(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z130 65),Z1264,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3904⟩,⟨Z532,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2656,(R Z4000 u112 112)⟩,⟨(R u82 Z906 82),(R u98 Z1739 98),Z2897,Z4071⟩,⟨(R u18 Z1094 18),Z2031,(R (R Z3227 u125 125) u128 128),Z4152⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1297 18),Z2375,Z3923⟩,⟨(R u15 Z620 15),Z1509,Z2697,Z4019⟩,⟨Z948,(R u34 Z1811 34),Z2948,Z4093⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2086,Z3505,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u103 Z333 103),(R u92 Z1369 92),Z2537,Z3941⟩,⟨Z681,Z1536,(R (R Z2752 u119 119) u125 125),Z4036⟩,⟨(R u82 Z997 82),(R Z1903 u109 109),Z2994,(R Z4120 u107 107)⟩,⟨Z1190,(R u98 Z2157 98),Z3651,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1228,Z2241,Z3849⟩,⟨(R u65 Z452 65),(R u92 Z1441 92),Z2630,Z3983⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1669 1) 34),Z2802,Z4058⟩,⟨Z1059,(R u103 Z1991 103),(R (R Z3118 u123 123) u128 128),(R Z4140 u112 112)⟩⟩,⟨⟨(R Z191 u66 66),Z1271,Z2331,(R Z3909 u112 112)⟩,⟨(R (R Z561 u79 79) u107 107),Z1490,Z2671,Z4007⟩,⟨(R u82 Z912 82),Z1746,(R (R Z2907 u119 119) u128 128),Z4075⟩,⟨(R u82 Z1109 82),(R u103 Z2047 103),Z3319,Z4156⟩⟩,⟨⟨Z287,(R u82 Z1319 82),Z2446,Z3927⟩,⟨(R u15 Z630 15),Z1515,Z2707,(R Z4024 u109 109)⟩,⟨Z953,(R u98 Z1827 98),(R (R Z2964 u123 123) u125 125),Z4097⟩,⟨Z1158,(R u34 Z2119 34),Z3553,Z1158⟩⟩,⟨⟨Z353,(R u92 Z1421 92),(R u34 (R u18 Z2557 18) 34),Z3945⟩,⟨(R u80 Z713 80),Z1545,Z2761,(R Z4041 u112 112)⟩,⟨(R u82 Z1009 82),(R u34 Z1911 34),Z3001,(R (R Z4124 u109 109) u112 112)⟩,⟨Z1199,Z2174,Z3691,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1212,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3765⟩,⟨(R u1 Z417 1),(R u92 Z1427 92),(R u98 (R u82 Z2586 82) 98),(R Z3951 u109 109)⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2779,Z4046⟩,⟨Z1037,(R u98 Z1937 98),Z3015,(R Z4129 u109 109)⟩⟩,⟨⟨(R u65 Z117 65),Z1239,(R (R Z2272 u107 107) u112 112),Z3896⟩,⟨Z521,Z1452,(R (R Z2645 u119 119) u123 123),Z3988⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R Z1729 u2 2) 34),Z2872,Z4063⟩,⟨Z1070,(R (R u103 Z2007 103) u119 119),(R (R (R Z3200 u61 61) u64 64) u190 190),Z4145⟩⟩,⟨⟨(R u1 Z211 1),Z1282,Z2341,Z3915⟩,⟨(R (R (R Z590 u16 16) u28 28) u140 140),(R (R Z1499 u95 95) u125 125),Z2681,Z4012⟩,⟨Z924,(R u103 Z1778 103),Z2922,(R Z4082 u107 107)⟩,⟨Z1126,Z2065,Z3328,Z4161⟩⟩,⟨⟨(R u15 Z305 15),(R u82 Z1332 82),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3933⟩,⟨Z637,Z1528,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4029⟩,⟨Z964,Z1850,Z2972,Z4102⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2134 34),Z3632,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1216,Z2228,Z3799⟩,⟨(R u1 Z424 1),(R u92 Z1432 92),Z2610,Z3956⟩,⟨(R u80 Z815 80),(R u92 Z1643 92),Z2787,Z4050⟩,⟨Z1046,(R u98 Z1948 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z127 65),Z1259,Z2285,Z3901⟩,⟨(R u15 Z529 15),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2653,(R Z3997 u109 109)⟩,⟨(R u82 Z901 82),(R u98 Z1735 98),(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z4068 u107 107)⟩,⟨(R u18 Z1083 18),Z2027,(R (R Z3224 u125 125) u128 128),Z4149⟩⟩,⟨⟨(R u65 Z226 65),Z1287,Z2345,Z3920⟩,⟨(R u92 (R u80 Z610 80) 92),Z1503,Z2692,Z4016⟩,⟨Z937,(R u34 Z1801 34),(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z4086 u112 112)⟩,⟨Z1135,Z2077,Z3495,Z4165⟩⟩,⟨⟨(R Z323 u39 39),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2512,Z3937⟩,⟨(R (R Z666 u79 79) u109 109),Z1533,(R (R Z2747 u119 119) u125 125),Z4033⟩,⟨(R u18 Z974 18),(R Z1875 u39 39),Z2990,(R Z4117 u107 107)⟩,⟨Z1184,(R u98 Z2151 98),Z3641,Z1184⟩⟩⟩,⟨⟨⟨Z88,Z1224,Z2235,Z3817⟩,⟨(R u65 Z447 65),(R u92 Z1438 92),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3960⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),(R u34 (R u1 Z1663 1) 34),Z2794,(R Z4055 u109 109)⟩,⟨Z1053,(R u111 (R u103 Z1986 103) 111),Z3111,(R Z4137 u112 112)⟩⟩,⟨⟨Z139,Z1265,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3905⟩,⟨Z541,Z1478,Z2657,Z4004⟩,⟨(R u82 Z907 82),(R u98 Z1740 98),Z2898,Z4072⟩,⟨(R u82 Z1103 82),(R Z2034 u39 39),(R Z3229 u128 128),Z4153⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1305 18),(R (R Z2377 u109 109) u112 112),Z3924⟩,⟨(R u15 Z621 15),Z1510,Z2699,Z4020⟩,⟨Z949,(R u34 Z1812 34),(R (R Z2959 u123 123) u125 125),Z4094⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R Z2112 u107 107) u109 109),Z3506,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u103 Z336 103),(R u92 Z1370 92),Z2538,Z3942⟩,⟨(R u80 Z700 80),Z1539,Z2753,Z4037⟩,⟨(R u92 (R u82 Z998 82) 92),Z1905,Z2995,(R Z4121 u107 107)⟩,⟨Z1191,(R u98 Z2160 98),Z3661,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1229,Z2242,Z3854⟩,⟨Z512,(R u92 Z1442 92),Z2636,Z3984⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1689 65) 98),Z2804,Z4059⟩,⟨Z1063,(R u111 (R u103 Z1993 103) 111),Z3177,Z4141⟩⟩,⟨⟨Z194,Z1273,Z2332,Z3910⟩,⟨(R (R Z563 u79 79) u107 107),(R Z1494 u95 95),Z2673,Z4008⟩,⟨(R u82 Z914 82),Z1754,(R (R Z2909 u119 119) u128 128),Z4076⟩,⟨(R u82 Z1113 82),Z2053,Z3321,Z4157⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1322 82),(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z3929 u107 107)⟩,⟨(R u15 Z631 15),Z1516,Z2710,(R Z4025 u112 112)⟩,⟨Z960,(R u98 Z1828 98),Z2965,Z4098⟩,⟨Z1161,(R u34 Z2122 34),Z3559,Z1161⟩⟩,⟨⟨Z363,(R u92 Z1423 92),(R u34 (R u18 Z2560 18) 34),Z3946⟩,⟨Z722,Z1546,Z2767,Z4042⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u34 Z1916 34),Z3003,(R Z4125 u109 109)⟩,⟨Z1200,Z2179,Z3704,Z1200⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
