import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2526260 : Store4 := (node (node (node (node (node (lf 155655) (lf 35737953558569) (lf 139104396091597) (lf 10469507100)) (node (lf 1677910035) (lf 630857) (lf 13872528070709319761976) (lf 131953878499386)) (node (lf 88859811084653856798556166) (lf 16309199059) (lf 3440943) (lf 88859811084653856798556166)) (node (lf 62125695688749) (lf 106994141352965631956762658) (lf 3244397) (lf 62125695688749))) (node (node (lf 10134560903) (lf 33539064487979) (lf 13577380161132188991568) (lf 524323)) (node (lf 1269787) (lf 5973286983) (lf 139104597278908) (lf 15704342595)) (node (lf 11879653543) (lf 16443482325) (lf 3440955) (lf 11879653543)) (node (lf 63225878454323) (lf 1612345848116297798) (lf 3187075) (lf 63225878454323))) (node (node (lf 918828892453707914) (lf 35738222026805) (lf 1666395641519816754) (lf 100067235512366)) (node (lf 1812127759) (lf 5436448843) (lf 3293443) (lf 15705350250)) (node (lf 90068884532266470469812234) (lf 14832787659) (lf 3342667) (lf 90068884532266470469812234)) (node (lf 133603213598867) (lf 136904835915977) (lf 95667175669776) (lf 133603213598867))) (node (node (lf 1204243) (lf 139100906021021) (lf 112434676557187076642734132) (lf 12214517814)) (node (lf 10773348927599370633250) (lf 7583965261) (lf 3490079) (lf 136355146301546)) (node (lf 12684992653) (lf 16980353229) (lf 3162467) (lf 12684992653)) (node (lf 31339772796967) (lf 1941613) (lf 12214255640) (lf 31339772796967)))) (node (node (node (lf 1335431) (lf 66524279136281) (lf 9298226494919463764140) (lf 15369207836)) (node (lf 47832447000599) (lf 1745097) (lf 136905574121656) (lf 548928)) (node (lf 100617059360903) (lf 1744981) (lf 3211569) (lf 100617059360903)) (node (lf 62126769446959) (lf 1089999767986790562) (lf 3457393) (lf 62126769446959))) (node (node (lf 110510650499207) (lf 1414163272303001642) (lf 16175177937) (lf 1876003)) (node (lf 3959644171) (lf 14027399367) (lf 8658067577) (lf 16912449603)) (node (lf 15637881001) (lf 1540279456911474710) (lf 3350935) (lf 15637881001)) (node (lf 63225610002451) (lf 15504007335) (lf 3416479) (lf 63225610002451))) (node (node (lf 3154255887) (lf 68723570860085) (lf 134156727894226) (lf 11677646894)) (node (lf 19193315342) (lf 7315529805) (lf 3482023) (lf 16242221170)) (node (lf 8633859947400709554314) (lf 14765670554) (lf 3244369) (lf 8633859947400709554314)) (node (lf 3825639475) (lf 8855486620552901755048) (lf 9664380944) (lf 3825639475))) (node (node (lf 5570224147) (lf 1135011022027194524) (lf 139104664576213) (lf 128655075131446)) (node (lf 1876141) (lf 16174948557) (lf 3227941) (lf 138554572243056)) (node (lf 26941189349391) (lf 16980353229) (lf 3359079) (lf 26941189349391)) (node (lf 1396146674501730326) (lf 68726792478797) (lf 704536) (lf 1396146674501730326)))) (node (node (node (lf 89070240874630) (lf 66524816023593) (lf 1925351) (lf 133051376877596)) (node (lf 3691175943) (lf 1876181) (lf 68727329366077) (lf 15435874368)) (node (lf 8486322021408760414342) (lf 7852466261) (lf 3359031) (lf 8486322021408760414342)) (node (lf 62126769446953) (lf 893029) (lf 3424627) (lf 62126769446953))) (node (node (lf 5033287691) (lf 103916399648939) (lf 132507057856721) (lf 16107044899)) (node (lf 12550627475) (lf 1663051) (lf 8658034753) (lf 15704342614)) (node (lf 58827026571307) (lf 66526426882133) (lf 3506497) (lf 58827026571307)) (node (lf 92487031319405306755432466) (lf 62129454243913) (lf 3441023) (lf 92487031319405306755432466))) (node (node (lf 122891) (lf 68723839311925) (lf 2007157) (lf 128654538260526)) (node (lf 319523) (lf 15906480331) (lf 3211543) (lf 16913309820)) (node (lf 4094042157) (lf 1810525) (lf 3408215) (lf 4094042157)) (node (lf 4094074901) (lf 1630362445917470762) (lf 128652524994576) (lf 4094074901))) (node (node (lf 10403111059) (lf 11806492703664571351088) (lf 9150688575524852891828) (lf 138550679928886)) (node (lf 30239724216359) (lf 16174948497) (lf 3162407) (lf 30239724216359)) (node (lf 1360113478899384334) (lf 14832771233) (lf 3506535) (lf 1360113478899384334)) (node (lf 100617327796375) (lf 110016382146554406048989228) (lf 16107044888) (lf 100617327796375)))) (node (node (node (lf 4764852231) (lf 136901614297257) (lf 1974385) (lf 11678277678)) (node (lf 84023517546404981246148614) (lf 6912925767) (lf 14020102025498287898684) (lf 16643981376)) (node (lf 3825606697) (lf 16443416787) (lf 3506487) (lf 3825606697)) (node (lf 132503030833297) (lf 1941733) (lf 3252619) (lf 132503030833297))) (node (node (lf 13624270987) (lf 103366643826842) (lf 64329148555315) (lf 16643981347)) (node (lf 103914654638235) (lf 15772262603) (lf 3195139) (lf 16912449622)) (node (lf 58827026554891) (lf 66526426882073) (lf 3227973) (lf 58827026554891)) (node (lf 133603213615283) (lf 66528037642313) (lf 9663873040) (lf 133603213615283))) (node (node (lf 96216999387275) (lf 103916399665309) (lf 68727329415253) (lf 138550143057966)) (node (lf 1368227) (lf 183623811153934) (lf 3359007) (lf 136354877866086)) (node (lf 12684992683) (lf 1810637) (lf 3539287) (lf 12684992683)) (node (lf 12685090997) (lf 15906726059) (lf 138548129792016) (lf 12685090997))) (node (node (lf 14161240211) (lf 581699) (lf 66527500640313) (lf 12483076154)) (node (lf 56628540203047) (lf 63227623530515) (lf 3162411) (lf 56628540203047)) (node (lf 11745452175) (lf 14497218720) (lf 3391851) (lf 11745452175)) (node (lf 101167352037526) (lf 132507057873101) (lf 10469269532) (lf 101167352037526))))) (node (node (node (node (lf 9518817198302440800262) (lf 35737953558553) (lf 139104396091565) (lf 10469531676)) (node (lf 1677910023) (lf 696397) (lf 136905641238745) (lf 133053390143546)) (node (lf 88859811120682653817520134) (lf 14295916691) (lf 3457327) (lf 88859811120682653817520134)) (node (lf 35737416622121) (lf 106994141370980030466244642) (lf 3342701) (lf 35737416622121))) (node (node (lf 11208417415) (lf 33539064487963) (lf 13577380161132188991536) (lf 1335360)) (node (lf 1946378259) (lf 7047028807) (lf 139104060407996) (lf 16107044931)) (node (lf 12416524455) (lf 48934106587159) (lf 3473723) (lf 12416524455)) (node (lf 63225475784723) (lf 1612345848116297766) (lf 3219847) (lf 63225475784723))) (node (node (lf 1171471) (lf 35738222026797) (lf 1666395641519685682) (lf 102266258800686)) (node (lf 157231907782670) (lf 6241755211) (lf 3326211) (lf 16107044965)) (node (lf 102816082665643) (lf 14832787611) (lf 3457359) (lf 102816082665643)) (node (lf 6863008549520194945170) (lf 136904835915945) (lf 100065222246416) (lf 6863008549520194945170))) (node (node (lf 1812111379) (lf 139100905971869) (lf 139104933028083) (lf 12214640694)) (node (lf 1417385) (lf 7583965257) (lf 3522847) (lf 138554169589866)) (node (lf 15906349229) (lf 16980353181) (lf 3228003) (lf 15906349229)) (node (lf 31339772796951) (lf 68727060930667) (lf 12482723864) (lf 31339772796951)))) (node (node (node (lf 1204363) (lf 35737953542169) (lf 1974507) (lf 126454307012636)) (node (lf 3691175955) (lf 1876169) (lf 136905573990584) (lf 704576)) (node (lf 127005875364007) (lf 5973385299) (lf 3162419) (lf 127005875364007)) (node (lf 62125695688721) (lf 1876069) (lf 3482023) (lf 62125695688721))) (node (node (lf 110512261111943) (lf 1414163272303001626) (lf 16175177905) (lf 15435874339)) (node (lf 10404224881745549475850) (lf 14564335817) (lf 8658067569) (lf 827478)) (node (lf 8560118009301034123400) (lf 1540279456911376406) (lf 3375425) (lf 8560118009301034123400)) (node (lf 63225878437907) (lf 1044962122311188646) (lf 3359103) (lf 63225878437907))) (node (node (lf 139279) (lf 68723570860077) (lf 134156727894194) (lf 11677769774)) (node (lf 157231907782670) (lf 7315628109) (lf 3514795) (lf 16643981413)) (node (lf 1417261) (lf 14765605018) (lf 3293523) (lf 1417261)) (node (lf 4094074931) (lf 1925227) (lf 9664503824) (lf 4094074931))) (node (node (lf 3422773267) (lf 35738222010417) (lf 139104664576181) (lf 131953610063926)) (node (lf 1876149) (lf 14027432081) (lf 3260709) (lf 136355683172466)) (node (lf 26941189316623) (lf 14832738461) (lf 3408231) (lf 26941189316623)) (node (lf 1396146124410372118) (lf 68726792478765) (lf 827416) (lf 1396146124410372118)))) (node (node (node (lf 1006706695) (lf 66524816023577) (lf 1925295) (lf 136349911810076)) (node (lf 5838659591) (lf 125358554317000) (lf 14020102025498824900700) (lf 15704342592)) (node (lf 3288670247) (lf 7852499029) (lf 3408183) (lf 3288670247)) (node (lf 62126769446929) (lf 958565) (lf 3277173) (lf 62126769446929))) (node (node (lf 2885902347) (lf 103916399648923) (lf 1085497268139327664) (lf 16107462768)) (node (lf 12550627467) (lf 7181279307) (lf 8657969217) (lf 16107044950)) (node (lf 58827831877675) (lf 48934106603545) (lf 3522881) (lf 58827831877675)) (node (lf 102816619602099) (lf 62129454243881) (lf 3473791) (lf 102816619602099))) (node (node (lf 3154239495) (lf 68723839311917) (lf 68727597867123) (lf 131953073193006)) (node (lf 352291) (lf 15906513101) (lf 3424537) (lf 128658296356966)) (node (lf 7315267629) (lf 68725718491165) (lf 3424599) (lf 7315267629)) (node (lf 12416622771) (lf 1630362445917274154) (lf 131951059927056) (lf 12416622771))) (node (node (lf 12013723795) (lf 1441222253865304120) (lf 9298262528114529304756) (lf 12482773050)) (node (lf 56628003282983) (lf 1080978823225868432) (lf 3211559) (lf 56628003282983)) (node (lf 1360112928808026126) (lf 14765719760) (lf 3309929) (lf 1360112928808026126)) (node (lf 828762948696850582) (lf 110016824868412175078228012) (lf 16241279000) (lf 828762948696850582)))) (node (node (node (lf 2617434119) (lf 101717040857256) (lf 62129722695729) (lf 12214255651)) (node (lf 10134634630) (lf 5839052807) (lf 139104127525053) (lf 16912449600)) (node (lf 3288670217) (lf 14832836821) (lf 3522871) (lf 3288670217)) (node (lf 132503030800529) (lf 2007269) (lf 3375481) (lf 132503030800529))) (node (node (lf 11476885643) (lf 103366643761306) (lf 64329148424243) (lf 16644333688)) (node (lf 121506840682651) (lf 13758980235) (lf 3227907) (lf 15435874405)) (node (lf 58827831861259) (lf 16711885013) (lf 3293509) (lf 58827831861259)) (node (lf 102816619585683) (lf 66528037642281) (lf 85771570872336) (lf 102816619585683))) (node (node (lf 96216999387271) (lf 139100906021045) (lf 68727329415221) (lf 102266795671606)) (node (lf 1400995) (lf 183623811121166) (lf 3408159) (lf 138553901154406)) (node (lf 15906218155) (lf 2072797) (lf 3342685) (lf 15906218155)) (node (lf 16443187381) (lf 15772442795) (lf 10469212184) (lf 16443187381))) (node (node (lf 14161436819) (lf 614467) (lf 13872528070710125199448) (lf 15369453626)) (node (lf 56628003266567) (lf 63227757748243) (lf 3244331) (lf 56628003266567)) (node (lf 792729753094504590) (lf 1859683) (lf 3457387) (lf 792729753094504590)) (node (lf 100617260679318) (lf 132507057873069) (lf 95667980976156) (lf 100617260679318))))) (node (node (node (node (lf 1138823) (lf 66524816023607) (lf 139104127393965) (lf 10469687324)) (node (lf 3691192343) (lf 11953940565911115726914) (lf 136905641107641) (lf 136351925076026)) (node (lf 100617059377319) (lf 16309182611) (lf 3506479) (lf 100617059377319)) (node (lf 62125695688745) (lf 133606435250403) (lf 3285391) (lf 62125695688745))) (node (node (lf 13355901063) (lf 33539064422427) (lf 13577380161132188794928) (lf 704547)) (node (lf 3959660571) (lf 7047094345) (lf 1139544861982818492) (lf 16241279043)) (node (lf 15637749927) (lf 48934106488855) (lf 3506491) (lf 15637749927)) (node (lf 32439284424723) (lf 1612345848116068390) (lf 3375485) (lf 32439284424723))) (node (node (lf 1140973579) (lf 35738222026781) (lf 1666395090623021106) (lf 11677466670)) (node (lf 19193348118) (lf 7315497035) (lf 3350935) (lf 16108003440)) (node (lf 102816082649227) (lf 14161633435) (lf 3490127) (lf 102816082649227)) (node (lf 8929043885775664726162) (lf 136905372803273) (lf 102264245534736) (lf 8929043885775664726162))) (node (node (lf 1812127763) (lf 139100905906333) (lf 136905641320661) (lf 15369420854)) (node (lf 1876137) (lf 7583965201) (lf 3178789) (lf 133057014022256)) (node (lf 1433647) (lf 16980353237) (lf 3309923) (lf 1433647)) (node (lf 1396146674501828646) (lf 62129722712141) (lf 524312) (lf 1396146674501828646)))) (node (node (node (lf 1335435) (lf 66524816023605) (lf 1974503) (lf 128653330300956)) (node (lf 5838659603) (lf 1745101) (lf 136904768684216) (lf 827456)) (node (lf 127005875298439) (lf 6241820755) (lf 3277107) (lf 127005875298439)) (node (lf 62126769446957) (lf 827491) (lf 3539313) (lf 62126769446957))) (node (node (lf 1812062219) (lf 1414163272302936090) (lf 16175145169) (lf 15436374118)) (node (lf 10537361555) (lf 15638077641) (lf 8658067521) (lf 1876054)) (node (lf 1400875) (lf 1540278906820018198) (lf 3408193) (lf 1400875)) (node (lf 92484965266054652776169490) (lf 1908841) (lf 3383707) (lf 92484965266054652776169490))) (node (node (lf 3154255887) (lf 68723570860061) (lf 134156727763122) (lf 15369355310)) (node (lf 10805813393) (lf 14027432139) (lf 3547567) (lf 16644874360)) (node (lf 3288703019) (lf 120960373571738) (lf 3342675) (lf 3288703019)) (node (lf 4094107701) (lf 58830516477995) (lf 15369109520) (lf 4094107701))) (node (node (lf 5570256915) (lf 70922862534705) (lf 139104933028053) (lf 133053121708086)) (node (lf 1026919682631073954) (lf 16174948553) (lf 3309861) (lf 138554706460786)) (node (lf 1360113478899417126) (lf 16980353181) (lf 3424615) (lf 1360113478899417126)) (node (lf 101717107957927) (lf 68727060930637) (lf 15435874328) (lf 101717107957927)))) (node (node (node (lf 1543626759) (lf 94300641436780481642561560) (lf 1892527) (lf 138548935098396)) (node (lf 5838921751) (lf 1630279) (lf 14020102025498824900668) (lf 16107044928)) (node (lf 3825541159) (lf 14564368595) (lf 3424567) (lf 3825541159)) (node (lf 91882494582086001678942224) (lf 1876195) (lf 3309941) (lf 91882494582086001678942224))) (node (node (lf 5033385995) (lf 102816351084699) (lf 1990771) (lf 16241279011)) (node (lf 837755303000948874) (lf 7181262859) (lf 3162371) (lf 16241279062)) (node (lf 32438747488267) (lf 66526426882121) (lf 3547567) (lf 32438747488267)) (node (lf 133602945179827) (lf 66527500755017) (lf 3506559) (lf 133602945179827))) (node (node (lf 122887) (lf 68723839311901) (lf 66528306159701) (lf 133052584837166)) (node (lf 417827) (lf 15906611405) (lf 3490073) (lf 131956831289446)) (node (lf 7315365933) (lf 1567303803253391388) (lf 3473751) (lf 7315365933)) (node (lf 12685058227) (lf 1630361895557480490) (lf 133050571571216) (lf 12685058227))) (node (node (lf 14161207443) (lf 1441222253865304112) (lf 9298276040562678857908) (lf 12482797626)) (node (lf 56628540153895) (lf 1728595) (lf 3227943) (lf 56628540153895)) (node (lf 11879702699) (lf 14765719712) (lf 3342697) (lf 11879702699)) (node (lf 101167352135846) (lf 110016824881924623227781164) (lf 16643981336) (lf 101167352135846)))) (node (node (node (lf 4764917767) (lf 136351858458792) (lf 62129722499121) (lf 12215148598)) (node (lf 10330573028832560988180) (lf 6912794631) (lf 139104597410012) (lf 704579)) (node (lf 7046832169) (lf 16443449557) (lf 3211577) (lf 7046832169)) (node (lf 1466419) (lf 1892455) (lf 3424633) (lf 1466419))) (node (node (lf 13624369291) (lf 102816283967642) (lf 63228563054643) (lf 16912449571)) (node (lf 121508719763613) (lf 128656552321162) (lf 3260675) (lf 15436914790)) (node (lf 90067113590792198824411146) (lf 16711885001) (lf 3342661) (lf 90067113590792198824411146)) (node (lf 133603213631667) (lf 108807751456828358694338600) (lf 9663963152) (lf 133603213631667))) (node (node (lf 1187857) (lf 103916399599773) (lf 68727597867093) (lf 12214337590)) (node (lf 1466531) (lf 183623408467982) (lf 3440927) (lf 131957099724906)) (node (lf 12685025453) (lf 1810589) (lf 3318163) (lf 12685025453)) (node (lf 16443220149) (lf 129207851638955) (lf 286744) (lf 16443220149))) (node (node (lf 29139004497941) (lf 680003) (lf 13872528070710125199416) (lf 126456320278586)) (node (lf 56628540137479) (lf 12470386349580669698066) (lf 3359023) (lf 56628540137479)) (node (lf 1450033) (lf 63229100089443) (lf 3539307) (lf 1450033)) (node (lf 1515577) (lf 139104127639757) (lf 100066027552796) (lf 1515577))))) (node (node (node (node (lf 1204359) (lf 66524279136297) (lf 8855504637150434525356) (lf 10469810204)) (node (lf 5838675991) (lf 1679561) (lf 136905574121688) (lf 138550948364346)) (node (lf 100616656707719) (lf 133055135768722) (lf 3522863) (lf 100616656707719)) (node (lf 35737416622097) (lf 1053968771944571042) (lf 3375473) (lf 35737416622097))) (node (node (lf 92918464454791) (lf 32439015923739) (lf 13577380161131920359472) (lf 1335382)) (node (lf 3959644179) (lf 7047159881) (lf 3129472) (lf 16643981379)) (node (lf 12416589993) (lf 1540279456911474758) (lf 3522875) (lf 12416589993)) (node (lf 63225878470707) (lf 1612345298024710182) (lf 3391869) (lf 63225878470707))) (node (node (lf 1140973575) (lf 68723839311931) (lf 134706483585203) (lf 11677491246)) (node (lf 19193348110) (lf 6241787981) (lf 3449251) (lf 16241279077)) (node (lf 129205167055019) (lf 14765670602) (lf 3539279) (lf 129205167055019)) (node (lf 8929061900174174208146) (lf 136905372803241) (lf 9664200720) (lf 8929061900174174208146))) (node (node (lf 3422740499) (lf 851282596235411612) (lf 136905641320629) (lf 126456051843126)) (node (lf 1482925) (lf 12396716465226405969936) (lf 3195173) (lf 136355548954736)) (node (lf 26941189349415) (lf 14832803997) (lf 3342691) (lf 26941189349415)) (node (lf 1396146674501828630) (lf 62129722712109) (lf 548888) (lf 1396146674501828630)))) (node (node (node (lf 1335443) (lf 35737953443865) (lf 1974447) (lf 131951865233436)) (node (lf 47832446984211) (lf 1876173) (lf 2072701) (lf 1876032)) (node (lf 8486285992611741450374) (lf 7852433491) (lf 3309875) (lf 8486285992611741450374)) (node (lf 35737416572945) (lf 860261) (lf 3391859) (lf 35737416572945))) (node (node (lf 2885804043) (lf 1414162721943142426) (lf 16174948529) (lf 15704342563)) (node (lf 12550643867) (lf 15638143177) (lf 8658034801) (lf 15435874390)) (node (lf 32438747504683) (lf 1777753) (lf 3473729) (lf 32438747504683)) (node (lf 92487031301390908245950482) (lf 66528037642343) (lf 3408255) (lf 92487031301390908245950482))) (node (node (lf 3154239499) (lf 35738221977629) (lf 133605831098546) (lf 126455514972206)) (node (lf 10805805200) (lf 14832738507) (lf 3383707) (lf 16912449637)) (node (lf 4094009387) (lf 14094516378) (lf 3359063) (lf 4094009387)) (node (lf 7852204085) (lf 1630362445917470794) (lf 126453501706256) (lf 7852204085))) (node (node (lf 5570453523) (lf 1441187618913452080) (lf 139104933028021) (lf 136351656640566)) (node (lf 1368103) (lf 14027399313) (lf 3326245) (lf 138555109113976)) (node (lf 1360113478899417102) (lf 14832836817) (lf 3457383) (lf 1360113478899417102)) (node (lf 101717107957911) (lf 68727060930605) (lf 15704342552) (lf 101717107957911)))) (node (node (node (lf 2617368583) (lf 136901614297269) (lf 131957100691630) (lf 11677319203)) (node (lf 47832446984199) (lf 5839069255) (lf 14020102025498824769596) (lf 16241279040)) (node (lf 7046766631) (lf 14832804051) (lf 3473719) (lf 7046766631)) (node (lf 97318524526737) (lf 1908965) (lf 3342709) (lf 97318524526737))) (node (node (lf 5033517067) (lf 103366643826858) (lf 64329148555347) (lf 16241680498)) (node (lf 1286173) (lf 12175328511995280900106) (lf 3187075) (lf 16643981398)) (node (lf 58827831894059) (lf 48934106505241) (lf 3178821) (lf 58827831894059)) (node (lf 102816485367955) (lf 66527500754985) (lf 3539327) (lf 102816485367955))) (node (node (lf 385039) (lf 68723570810909) (lf 66528306159669) (lf 136351119769646)) (node (lf 811043) (lf 183623811153990) (lf 3244315) (lf 133056342933606)) (node (lf 11879686315) (lf 1810645) (lf 3490135) (lf 11879686315)) (node (lf 16443154611) (lf 15906726091) (lf 136349106503696) (lf 16443154611))) (node (node (lf 12013756563) (lf 1441222253865271344) (lf 2039929) (lf 12482953274)) (node (lf 30239724199943) (lf 63227757764691) (lf 3309863) (lf 30239724199943)) (node (lf 11879702671) (lf 14765654176) (lf 3359083) (lf 11879702671)) (node (lf 101167352135830) (lf 139104396091627) (lf 16912449560) (lf 101167352135830)))) (node (node (node (lf 4765048839) (lf 1531963) (lf 62129454063665) (lf 12482723875)) (node (lf 10330573028832560988168) (lf 1646665) (lf 139104597409980) (lf 15435874371)) (node (lf 7046897705) (lf 14564368533) (lf 3391803) (lf 7046897705)) (node (lf 32439284441139) (lf 57731273482279) (lf 3449251) (lf 32439284441139))) (node (node (lf 95118293082253) (lf 1548349) (lf 1666395641519816786) (lf 16912769148)) (node (lf 8117414157133615890572) (lf 1679437) (lf 3285391) (lf 15704342629)) (node (lf 90068884478223274941366282) (lf 136354006204616) (lf 3244363) (lf 90068884478223274941366282)) (node (lf 133602945163411) (lf 108807751488355205353373736) (lf 10939924496) (lf 133602945163411))) (node (node (lf 7674638247921714299016) (lf 139100906021037) (lf 112434528969722038816768052) (lf 12214362166)) (node (lf 1859747) (lf 1712209) (lf 3473695) (lf 133056611369066)) (node (lf 15906250925) (lf 16980353237) (lf 3514795) (lf 15906250925)) (node (lf 1499191) (lf 1062978719843958954) (lf 11677319192) (lf 1499191))) (node (node (lf 1237015) (lf 811075) (lf 13872528070710125068344) (lf 128655343566906)) (node (lf 88858040197222780681601030) (lf 12470512450370236071954) (lf 3408175) (lf 88858040197222780681601030)) (node (lf 35737416622125) (lf 106993846205060452603936802) (lf 3178861) (lf 35737416622125)) (node (lf 35737953558581) (lf 139104127639725) (lf 102265050841116) (lf 35737953558581))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62e0c581930c89 0x62c2e081890b8d 0x1bc615582928317 0x13622b4c5ad0ad1) (w 0x31429584d98b5a 0x1bd62d6852a8de7 0x14c2299c4cd0a65 0x14c627082770996)) (q (w 0x13f22cec59f0b39 0xebc23d46f78b5a 0x133c2d584a68df3 0x1bee2d685aa899f) (w 0xe9c37ec4c90add 0x1bee37d859a8dff 0x1c0e37c8701894e 0x1bc227ec6f509f9))) (q (q (w 0x16b42c346f1859a 0x1c1625384270b56 0x1602271c4cd09c5 0x3841f984e90b32) (w 0x1c1e07c816c87e7 0x8da384c0a10475 0x62413b470b837a 0x1c3e2da84a68e1b)) (q (w 0x137a388c4e10996 0x183a389c5030b16 0x1fc0fb4715848a 0x1c6609b816e8e2f) (w 0x1c6e06e81c10021 0x1394285c5a10a15 0x7920d7c0e1035e 0x91c138471d840a)))) (q (q (q (w 0x1c860ed84748e3f 0x1a6a391c1d30385 0xc54378472586b6 0xd2c1a4837506ee) (w 0x1ca62cc85388e4f 0x150a395c4630899 0xb6c2d9872d8b16 0xbb41bc472f894e)) (q (w 0x15162af85448e63 0x14b2263c4c70a29 0x147a28ac5a70b52 0x1cce26d852d8b52) (w 0x14f2311c6230021 0x1cd62778285098a 0xa4a39bc5b1094d 0x140a39cc36906ca))) (q (q (w 0x14bc0b8873b8992 0x14462d685108e7b 0x1cfe1cc839b0939 0x13743a0c59f0aa5) (w 0x153a3a2c32b0e87 0x153e195859b0b5a 0x423a3c4c709b9 0x162c2d9461d8c3a)) (q (w 0x5c43a4c4a70a06 0x141e26685068e97 0x1a2c33082050d6d 0x1d3e2d485a68e9b) (w 0x139a265c4cb09c1 0x1476070851d0b46 0x13ac0d884bf0a19 0x1ab431380ec897f))))) (q (q (q (q (w 0xe641cd849e8c4f 0x1b4431f80ec8ea3 0x38426284ee8c7f 0x13be231848a898b) (w 0xe543a9c39b0895 0x1d5e01d82368eab 0x112a289c52d0a25 0x12a434c475988c6)) (q (w 0xba41b9475b895a 0x11b41e287390526 0x1ada3aec48b091a 0x118c243475f8962) (w 0x12bc25986988ec3 0xb6c39684de8ec7 0x137c06447658192 0x322281c5030992))) (q (q (w 0x1da632487678e8a 0x1dae12382450c29 0x129c13a86f50b55 0x182a3b6c2550deb) (w 0x1a0a3b7c67d048a 0x1962341c611048a 0xe923b8c5fb04aa 0x14c40644773875e)) (q (w 0x1dd630c80108a63 0x43a281c50302e1 0x294305410f81b2 0x157c2da47778cfa) (w 0x322270c4e10ef3 0xe6c244477b8e22 0x13242c4477d872e 0x15de2d685768eff)))) (q (q (q (w 0xaf22c8c59f0b21 0x1e061a4834f059e 0x145624b851504e5 0x12022bbc5770b49) (w 0x76411c47838b36 0x14ac139478583a6 0x8f40ac81488f0f 0x168425a47898472)) (q (w 0x38400184e50f17 0x1e3e09881390f1b 0x163a22ac45508fd 0x4dc0b9458f8b52) (w 0x1b8410286928f23 0x1e5610185e88f27 0x1e5e0b784fd04e9 0x12d625b84b50005))) (q (q (w 0x110a25bc4510929 0x16a427f479988a6 0x84c2f4479b8a3e 0x1e7e3ca82728f3b) (w 0x1e8610182050be9 0x1e8e34281370cad 0x1e9632082050c89 0x149a3d3c0f902e5)) (q (w 0x114c24b44cd899a 0x1ea607c83a68a4f 0x12023c1c3af0f05 0x132429747ab875e) (w 0x14be228849c8993 0x109413b84c90b11 0x114411f84a08993 0x10fc1f0852e8f5b)))))) (q (q (q (q (q (w 0x1ebe1a1823a8a5f 0x15ea289c5130451 0x77424e457b8b16 0x69c11547b18946) (w 0x15e62d485788f67 0x9ca3dac3e10945 0x133411447b78f3a 0x8f406d87888f73)) (q (w 0xd1c05883068f13 0x61c2e947bb8696 0x5940c487bd8ca6 0x1ef60c587bc8f7f) (w 0x1a623e0c3e30931 0x167c2b642098412 0x1f0e1ac82928adb 0x18023e2c359068d))) (q (q (w 0xb3c1a447c7849a 0x1f2e18e82928f93 0x8723e6c33d0525 0x4dc339421d81c6) (w 0x12340ed84728f9f 0xd5c3e147d1890e 0x1a441be86928f87 0x14be29783ce8fa7)) (q (w 0xf223eac3ad0919 0x1f5e243848b0252 0x1f660fb8123021d 0x1e2c29b47db83f6) (w 0xe1a29bc2850006 0x1e323c5c4150826 0xa4a3eec19f034a 0xe6c3e847df85da)))) (q (q (q (w 0x6f411e47e1890e 0x1cd639a80e08fc7 0x1f961bb82ab06e9 0xa4c3f3c31d0939) (w 0x12723f4c2e90852 0xe541c347eb88c6 0x1fb60de81fa870f 0x122a3f7c35b0941)) (q (w 0x382094c4870252 0x1f241a744bf897e 0x1fc604380c48f93 0x11fa3f9c1bd089d) (w 0x114c23fc4a70df6 0xd1c01e82bc8df7 0x1d1c06447f58692 0x95413947f783ce))) (q (q (w 0x111c23847f9895a 0x33417947fb83ae 0xa34144837306ea 0x102616a84088ffb) (w 0x1ffe1ea82270889 0xf3a1eec3dd0479 0x1ca42a4480187c6 0x16cc2534549850a)) (q (w 0x15bc394c58b0b67 0x1f3619d87cc8adf 0x8da3efc2e90fbd 0x312401c1d703ba) (w 0x13840634805814a 0x201e02b84e1894e 0x20262ef82130901 0x8ea405c1bd0895))))) (q (q (q (q (w 0x1d1c0f3480d847e 0xfdc32c4747818a 0x74c1fd80ec901f 0xfee24581290fae) (w 0x12bc254880f0ca5 0xca43a180c8901f 0x1c4638880c49023 0xfea3a2c7450189)) (q (w 0x1864232844d0f9a 0x129a409c28d0c9a 0x205e2d488158b5e 0x206e24a88198b4e) (w 0x1de625387790aad 0x207e14c881d8656 0x16ba410c0870bbd 0x124a2d3c5a70b52))) (q (q (w 0x14f414245a99032 0x154c410832a8a7b 0x16be25385b10b3e 0x16bc2d8c3390bbd) (w 0x204c32b86490532 0x15bc1d045af8c9e 0x204e32983af0adf 0xfea218c431090d)) (q (w 0x157c2ab43fb8676 0x129c2d384989043 0x8bc26685b68b4f 0x14d428d422f894e) (w 0x129c0f385b70a37 0x162639485888a6b 0x9c02f47298842 0x167c26e80c4804f)))) (q (q (q (w 0x10442d745538aa6 0x11341c283fa8b5f 0x203c32b84650892 0xfee32686190b5e) (w 0x43a2d7c2190919 0x43e0fa81f70046 0x186616a82d1068d 0xfee32683fb0526)) (q (w 0x1f5a411c33f06e5 0x25406248258632 0xb541698372904f 0x16d425584a69053) (w 0xc9c2ab855f0b6b 0xb4c32c8373065e 0x192417a83fd05aa 0xa4c3e688248aaf))) (q (q (w 0x192414c8556904b 0x19341fd8653104a 0x10c41b945578c9e 0xa4c3e68319062e) (w 0xfec326855707f2 0x155e380848087f3 0x166c24082130c89 0x177c25385ab0b5a)) (q (w 0xdcc1978657075e 0xb4c16a8657101e 0x16b610985de8b57 0x1c06322859b1011) (w 0x193c1fc85ab0ca5 0xfe4180829287f3 0xc9a1fcc3fb0c9a 0x102c1fc43fb8b62))))))) (q (q (q (q (q (q (w 0x16ae1d783a087f3 0xc9a404c7410651 0x12b4322480f8ef2 0x20b603a81f69057) (w 0x147a29cc5390509 0x205e116851f902e 0x121a1fcc41107f1 0x1ce43f5482f8632)) (q (w 0x20c632684ab0cb2 0x20ce24b87710c89 0xf223e2c2b90f89 0x12c2e04125824a) (w 0x19343e282928793 0xa1629d8284906b 0x112422781d708e9 0x15be14c856e8a77))) (q (q (w 0xefa41bc21304e5 0x45e1d083a7022e 0x150c2c584df018d 0x121c1d6856e8a87) (w 0xdec146864d0f9a 0x192441a84650892 0xd943f5456f8c9e 0x79a2c5c82b0cb2)) (q (w 0x162c2b74839812a 0x194a2b7c83507f2 0x11ea2c5c64f0e06 0xebc19c80870a9e) (w 0x102c32985df0532 0x20ee2d8858a8a9f 0x15bc32b854f0c91 0x204a2a7c4510c9e)))) (q (q (q (w 0x195c32786490532 0x15bc205844906f6 0x16b4322454f8a9e 0x147e28f822a8b5b) (w 0x11a4409c3650939 0x196241ec4a90cb2 0x12c397483f893a 0x195c41e854e9083)) (q (w 0x153e2b783f9106a 0x15be1bb831b06f1 0x153a41ac7390939 0x12c3bd454f8822) (w 0x210e0fb8640907b 0x31a422c5a51065 0x80c13b48478096 0x193c14c88409093))) (q (q (w 0xdcc17585c105be 0xcbc407484186b2 0x192414982991082 0x153c17a864d0602) (w 0x12bc32b454f8c9e 0x194c2a7880f9062 0xe1a1fcc3f90816 0x3740e3438781be)) (q (w 0x11c61cd8470838f 0xe22239c39b08e5 0x3740e2438981be 0x52606d8148838b) (w 0x70a088c0d90221 0xe6c39041c381ba 0x11d61cd84748a9f 0x1c8a203c399080d))))) (q (q (q (q (w 0x37c3c5472181ba 0x1e2e1cd87fa8e47 0x1be209fc0d3027d 0x9ec15b46f9895e) (w 0x5060698140856f 0xefa1dec38f0779 0xe4c23043bf871e 0x117e1c9845e88c3)) (q (w 0x6b20d8c0d50361 0x34407f41ad81aa 0xfd61c883f481ff 0xbfa1f8c39107e1) (w 0x9f417e42ff84fa 0x4f6069813c85fb 0x402081c0d10205 0x35c1c0410181a2))) (q (q (w 0xdfe06b837e8703 0x6ba1c1c0d70705 0xd9c3fe41af81aa 0x1e3e069878e8ff7) (w 0x1d723f4c36f0fd1 0x12b43b6475d8efa 0x130626080028edb 0xa261c4c30005)) (q (w 0x12ec00144b98972 0xe25e80028977 0x38225ec4e501c1 0x13a407044e589ce) (w 0x13a627580e089cf 0x129a070c4ed01c1 0x167c26944a78b6e 0x13562af84d489a7)))) (q (q (q (w 0x13c2275c5a10ac1 0x168427c44ed8b42 0x12e62d184b889e3 0x158a272c5a309c9) (w 0x166427a44f98b32 0x12ee2cc84ba89eb 0x14e2273c59909cd 0x161400145398b32)) (q (w 0x13a62c284e88007 0x13022a5c55d0a95 0x157414244c18aba 0x130e29484c2850b) (w 0x4206cc0d90021 0x36c00840df81be 0x37606e801081b7 0x42294c62d0021))) (q (q (w 0x18cc008455d8c6e 0x158631d80108abf 0x3b2008c5bf0021 0x3407640098012) (w 0x3e00780ec801b 0xdfa076c27f0701 0x9fc1c1437f84fe 0x3b61c680ec8703)) (q (w 0xe021bfc38d06fd 0xe541c44381871a 0xe261ca87228707 0x1c7a2b1c3190f15) (w 0xbb43f44585895a 0xcd419882848b33 0xfe620883f88b3f 0xa4c18083570fe9)))))) (q (q (q (q (q (w 0x3722d0c3f90c9a 0x14d22d1c00d0012 0x91413945b7810a 0x18b641586588b7f) (w 0x1cd2319c2e9082d 0x1e2231bc3b5076e 0x14aa31dc00b00f2 0x18cc1b9471f899e)) (q (w 0x16262c484248c67 0x1912391c28d067d 0x18b23c5c6570962 0x130428747e988c6) (w 0x1c3c26587f08ffb 0x1924420c5df1063 0x18ca425c7c90142 0x21c194463386b2))) (q (q (w 0x1de62ef8779109b 0xbd43248633065e 0x18ce2d083f91096 0x12bc32982e91045) (w 0x16841ac828d0cae 0x203c329484b8c66 0x1122407c2d305d2 0x12c064484f8fd2)) (q (w 0x79c101864490a3 0x3341e448538112 0x21c06488050bf6 0x214c32081bd0c86) (w 0x203c1bb844b033a 0x138c28d87e906b2 0x213c17a884d0ab2 0xdcc19786490bbe)))) (q (q (q (w 0xe1c319884b101e 0xf262d0835907f2 0x18ce2258319089d 0x101a3f4c40d0ca5) (w 0x204c407c4a102c6 0x15de2bb88009027 0x1322425c2530989 0x17040c5821305ca)) (q (w 0x132632280cd0bbe 0x20f2427c71f04ed 0x20f62ef85c1010e 0xbac429c0cd06ed) (w 0x130c2a6485586d6 0x3c004877490af 0x150c16c4859801a 0x216e09987348a87))) (q (q (w 0x20223b4c0870ed1 0x30c2ef84dd0672 0x12c08687ed00fe 0x43605080b30eea) (w 0x19c0e483bb035d 0xca423f847b03c6 0x1c3c41084cf0b36 0x12c04a85308eeb)) (q (w 0x191408686410f4a 0x9c423c8774821b 0x128c228823f0456 0xf8c1f38659106a) (w 0x14ac2c38425084e 0x190c40a84cf0a5a 0x1934322818b021a 0xfe432884350c96))))) (q (q (q (q (w 0x17042d083590792 0xf8c2c4410d8142 0xc14086864887cf 0xd1c1a5865305ea) (w 0xbac16682d305d2 0x195c2d0835905be 0x16263918372821b 0x4362d0810d06b2)) (q (w 0x2102391c12103e9 0x1e961a587758142 0x138c2ef80a10fe1 0x1ef41f184250b1a) (w 0xb34174834b0ca6 0xd6432882df05d6 0xbd41a448098cb2 0x1fc419488418142))) (q (q (w 0x1c3c2658821010e 0x177c1ac8373065e 0x20c2404c6451012 0xb443d248318142) (w 0x43432488090fd6 0x4362d083f906b2 0x4341fcc4b30c89 0x9ca086c3c90fd2)) (q (w 0xd5c14943c98b5a 0x1c7c3fc45a18c9a 0x1e9638f82728b5b 0x1d1a3f4c3190941) (w 0x1fc3884747834e 0x1c5e0ce87169013 0x217632282130df5 0x204619c80871021)))) (q (q (q (w 0xd2242fc40d0c9d 0xbd43bc47758eea 0x168432485b10eea 0x12c40845b18cae) (w 0x10442c547758bbe 0x20c41a4458b88a6 0x20461f0883e8ef3 0x14ac32282470791)) (q (w 0xfb439a43c9899e 0x16841ba473587de 0x193414985b10676 0xdcc20582f29063) (w 0x1fd4216882e907f 0xdcc41f82f3105f 0x203c24e483f8676 0xd22430c46d101f))) (q (q (w 0x209427187f10142 0x102c20884a70bbe 0x19342d085b10c92 0x10843fc8810904b) (w 0x33432985fb0c8a 0xdcc16f883f085a 0xeb424581fd0b42 0xa4c2d8833b090e)) (q (w 0x133c29585870c9a 0x20c441287f50632 0x168632682930b42 0xd1a2d8c46d0939) (w 0x1bd2408c2f50562 0x7742384825848e 0x20fe0ce82389063 0x21742ef48638142)))))))) (q (q (q (q (q (q (q (w 0x20c4251485d865e 0x193442c4831893a 0x2196299854690b3 0x1f9a433c4c50b05) (w 0x11f23f3c8310636 0x21a61dd84270232 0xfc2435c3e30925 0x9dc32243f18b02)) (q (w 0x11ae235844a90db 0x21be16382c305ad 0x210a438c1e30359 0x1fc221819d03c6) (w 0xc415b484383fa 0xf3a439c2db05ae 0xca2161c2cb0586 0x13142ba48439086))) (q (q (w 0x21ae229886a90eb 0x52243bc2b105b1 0x11d243cc23d04be 0x7540e241dd83ba) (w 0xc1a23ac23d0476 0x1f1443dc34b00f2 0x1f1614683590572 0x19343ef885d06e5)) (q (w 0xdda42ec2890cae 0xf2432b487d8fbe 0x16221e4c6430cb2 0x16841ac85a105d2) (w 0x217642e86548b13 0x21741a8835d1065 0x162432b865508a6 0x162640a874f0cb2)))) (q (q (q (w 0xfea419c299064d 0xe1c14c853b05ea 0x1cdc3a0840d0c9e 0x192432b864d0816) (w 0xfee2c4810d0512 0xd6441182cd0f75 0x14ee1e485a1051a 0x177c42182f50ef1)) (q (w 0x1d041b9832f0df6 0x162622987370b22 0x19442ef83390b15 0x194c2c4835110d6) (w 0x162632c88150e9e 0x162e183807b0c75 0x192441d84110fea 0xa24143865508a6))) (q (q (w 0xbdc42184548c77 0xfb407087350b3e 0x124c2fd815504ae 0x18ec1a8835d092e) (w 0x192c2c482df10d2 0x194c32486170c8e 0x1cdc2ce85910e82 0x16cc3bf88150e9e)) (q (w 0xa7c32c865508a6 0x195c1fd83c90a76 0x17ec24884c884af 0x84c23f87f904e6) (w 0x129c29986570c8a 0x20f21e4c32f0bbe 0xf24264c37305de 0x194c32486590fca))))) (q (q (q (q (w 0x95e12b810d07f6 0x177c3228771106d 0xd7425385330cae 0x1044327425784ae) (w 0xfee0c680e08793 0x14ee17083ed0841 0xdcc17682e90b41 0xa1422b83fa8b13)) (q (w 0xee422a847f04ee 0x191438082130776 0x133c30b86470c96 0x129c29987370b3a) (w 0x194c1b9832f0bbe 0x95c418840105a6 0xafc14686570caa 0xee6200883085a7))) (q (q (w 0xb4e26482d30b41 0x1e41ddc2bd0695 0xfee3fa83070016 0x1156228823f0fdd) (w 0x14cc109847f04e6 0x95c32b8645094e 0xb4c264c32f0bbe 0xb4e12b835b0c92)) (q (w 0x9ca2cec1bd03e9 0x192231dc47f0f5a 0x1c061b982ef107a 0xd6c26482d3021a) (w 0x7f4139425784ae 0x139c27d813e85a7 0x1326200849c827f 0xd2c17a82b10a5d)))) (q (q (q (w 0x74c0e344fb8692 0xcb2297c1fb03f2 0x1f4239ac2fb011a 0xf143e847718642) (w 0xf043e847798512 0x1eee43d83468f5b 0x9d2411c24704e5 0x15cc08b4837848e)) (q (w 0xffc12f84a2822f 0x11bc12d84a08ae7 0x8ec03b81c49077 0x1084329483d846e) (w 0x1f42421c3ad078a 0x1eea42ec289055a 0x168416b82890562 0x151432487c50532))) (q (q (w 0xb7c208864f0e1e 0x138c423486986e6 0xeb405084210b1a 0xb343e885c10696) (w 0x21742d0828d05d6 0x95c1b982df0c9a 0x1964434865107c6 0x12622c6c5890ca6)) (q (w 0x191412a876d083a 0x150242ec4cf0b4a 0x21cc02880550986 0x192414c873505b6) (w 0xeb4329853b10ba 0x185c32387d10ef2 0xd742fd83510cb2 0x20842a284cf0b0e)))))) (q (q (q (q (q (w 0x1eb432786550e1e 0x16341ab83590b42 0x1eb61e5864d04ae 0x4f625e84f10279) (w 0x194c42e83e31085 0x196432887d10ef2 0x161c1ae85fb06a2 0xd5c1ac85a1099e)) (q (w 0x1eb432682570b1a 0x16341ad88688b1b 0x1f4616687ba8f5b 0x16341ad8373051a) (w 0x1cdc2c8843e9087 0x168414483fa90bb 0x16341ad87ad1086 0x14c602585308b1b))) (q (q (w 0xca405082f50f91 0x177c1978087018a 0x1f3438788210996 0x95c2c686490c9a) (w 0x168610b848a8b1b 0x1eb61ff82650945 0x1cda421c3c30b5d 0x119c2d048698b22)) (q (w 0xb4e16981f68b43 0x1282435c305089d 0x214062487b82c6 0x22060de823890ff) (w 0x1faa1e4c2990791 0x1912441c2930802 0x17ec267852b0ff2 0x19641b9835d0bf7)))) (q (q (q (w 0xcf424581fd055a 0x1fe612b858d021a 0xdcc1ae84cf1089 0x196419e87f908a2) (w 0x95c2c6810d055a 0x21160de810e8ff3 0x130c0e5808f0a69 0xecc00b84e701fe)) (q (w 0x193c1c083a1074e 0x150420884f909ea 0xb6c43980310a7e 0x194432483c905ae) (w 0x125c1f683ef07c6 0x16942a2856d0926 0x192c267870f0e6e 0x196421a86170c8e))) (q (q (w 0x12340fe848708a2 0x1634086833d0ff2 0x107443643c984ae 0x133c29585a50926) (w 0x7f424384510cb2 0x43419e87f9091a 0xf261e482570b1a 0x6740de85b70c81)) (q (w 0x145412386430472 0x2ec05e85df0c8a 0x162439885fb0b1a 0x121c246845103fa) (w 0xcf41e48653078a 0x196412b858d021a 0x2ec1a887008177 0x95c2c6810d067a))))) (q (q (q (q (w 0x2f61ad83728177 0xcf42318487055a 0x2ec12b858d021a 0x65427285088177) (w 0xa2423687d6832b 0xf26430829284af 0xa4a1f6c2ad090d 0x13121f7c7390b62)) (q (w 0xe8a20ec18d0322 0x322249c3b701ea 0x165422f44f5812a 0x119422444f9850a) (w 0x15060e0823c8a13 0xf522c4c50d0359 0xa341dc458d8276 0x165614684068773))) (q (q (w 0xcfa2d8c4cf0f05 0x21c06445b7850e 0x185e0ce81f48bf7 0xde41bb833d0e71) (w 0xfe61fc86528c83 0x1fd2321c4830939 0x10041fb8293062a 0x192402587688c97)) (q (w 0xa6442c819b0b82 0x1034219864f02ba 0x120c32284b30ca6 0xb44251849d08de) (w 0x43432487bb0bbe 0x193419e87cd0676 0x20ac32c835b065e 0x192c3f3464f8176)))) (q (q (q (w 0x192e1ad864d021a 0x193e05d864f0f15 0x19463e6833b0fa1 0x195c32584af0ca5) (w 0x193c155810d0ca2 0x1934415865906b6 0xd6c316464b8176 0x18b632580bb06e6)) (q (w 0x217c04382990ec9 0x17042ef804b0c92 0x1964255865305e2 0x193e31682df0176) (w 0xfba1fcc3f90175 0xba4176846d0862 0x193c1fc87df05d3 0xfbe316864b0c9a))) (q (q (w 0x137c1a3872d10ed 0xb7c3ba85fb05ea 0x19641ad804b0bbe 0x194c17885c10952) (w 0xfbc32b862d095e 0x36205dc6490176 0x5021f7c02300ea 0x8ea1fcc4bd09e2)) (q (w 0xce42f04431828a 0x84c33745c18cde 0x17ee0a3823c8bbf 0x18b605380a90985) (w 0x192e106825104e5 0x94413981cf092d 0x5fc0c184bc8c9b 0xdac1b382928c9f))))))) (q (q (q (q (q (q (w 0x90410582728ca3 0x5fc0c180e08caf 0x8ec0ea823c8cb3 0x3c006861c8e03) (w 0x112230ec0090cca 0x17823b2c31d062a 0x7542504769810e 0xd2c03c83468eeb)) (q (w 0x1e2e04387668f07 0x18723e8c31d067d 0x70411c461d8cca 0x6e4233844a8383) (w 0x8ec03b82368faf 0x20ae39c83488ff3 0x9a23b8c771090d 0x217e0ae885983aa))) (q (q (w 0x11d2430c14f0f19 0x3cc3c6486d828a 0x1df436640f381f6 0x110e2c7844290e7) (w 0x79243bc50702d9 0x6244244885834e 0x13f627e816c9093 0x221e13f838d0f19)) (q (w 0x2226295851103c9 0x122c09481d90435 0x21e643c82389117 0x5b411480ef0c2d) (w 0xc1a30bc507099a 0x1fa4415488d862e 0x8a21afc28906be 0x128a124c19f0492)))) (q (q (q (w 0xdf422047e9880a 0x2246231880a911f 0x7541ef82310385 0xff424e849f059e) (w 0xd0411883de859f 0x1eba1a0c49d093e 0x8cc1a543df8936 0xf5c1ec83df0942)) (q (w 0xabc24487210682 0x112403d82cf0526 0xb3e3b284630896 0x3ac072821b10e5) (w 0x127a10dc477059e 0xe5c2d183ff04be 0x4a4243872103a6 0x112403d821b0916))) (q (q (w 0xb6a0e9c4630896 0xb94213421b8532 0xd063a48172859f 0x1d2a1ecc0570ef5) (w 0x12cc42443df81f2 0x1a04052860e87ff 0x1c8604a87f68937 0x10823a4c4b30dd1)) (q (w 0x1ee4253474b8956 0x15723d7c2470ecb 0x1ee6364800d0012 0x4460bd84150221) (w 0x128c24f832108e1 0x3400786228643 0x153a311c68f0012 0x1a2a2a7c44b0c66))))) (q (q (q (q (w 0x20f2424c6910532 0x21ec24e489384be 0x22561c4844a90f7 0x225e205840d070d) (w 0x199a44cc463093d 0xb54203489b86fa 0x5ea24fc49f0942 0x2224138489d80b6)) (q (w 0xbac17782929113 0x122c1578124913f 0x49424648a18912 0x2284239831d0512) (w 0xc761d78422824b 0x19c43848a38312 0x1ce425148718392 0x2d601e80b4914b))) (q (q (w 0xdca130c261019d 0x15e41e848a78fbe 0x1272454c137102a 0x2bc1a448ab88de) (w 0x12ac1f18728915b 0x22be09b83d08e53 0x1bfe1be86ff0b65 0x22c634283390bc5)) (q (w 0x22ce144828d05e5 0x7e40fa8073038d 0xd9420384a4838f 0xd743934407851a) (w 0x1da63b48660916b 0x20da204c3990811 0x3c2d14837895a 0x149e25485268b47)))) (q (q (q (w 0x1de23e0c4ab0f81 0x12a432547798516 0x221e06b88868c97 0x95a451c4af1145) (w 0xe4c27c42578522 0xd7e148835e89f3 0x1c0a450c77d1141 0x12a437d4703895e)) (q (w 0x145625685148df7 0x3ca326c4ad0c99 0xe3c31b40f381a2 0x14ee255853a8c6f) (w 0x2092436c00b10d9 0x12b43d74825895a 0x22de1be83a28f5f 0x1b6a45cc5670701))) (q (q (w 0x42c45048bb8532 0xebc37748bd83f2 0x13cc07f48bf8db6 0xef643a83bc9183) (w 0x21d636b83af0dd5 0x230e36983af0dc1 0x24006800f0ac1 0x114c35c45618d9a)) (q (w 0x1c411c46cd8d6a 0x153e0de854e918b 0x211642281210b39 0x24006800f01bd) (w 0x6cc2d140df872a 0x232600780d8918f 0x1b92239c31908e5 0x4f2465c6e908a6)))))) (q (q (q (q (q (w 0x114c33748cd829e 0x17062e08660919f 0x231a468c3af08f9 0x234e11e823b04ba) (w 0x7da46ac0710479 0x235e0de859d0046 0x8c08388c703ed 0xc842ca84708047)) (q (w 0xaac2464471893e 0x57c1904595855a 0x1394460432188e2 0x12a440c852691b3) (w 0x236e0d381e69033 0x2376387854505b9 0x237e007800901b5 0x2386243836f0939))) (q (q (w 0x23841cd846d0fbd 0x103c05d48e18866 0x25404285e891c7 0x178c043867691cb) (w 0x1da6472876891cf 0x14a2008c00d0021 0x1af4006800f0012 0x1ee600787b88a53)) (q (w 0x129a474c2b107a5 0x12ac2d9487790ee 0x23b602b82dc91d7 0x2540f448ef8532) (w 0x5b4017886091e3 0x29443f48f382e2 0x13f627e827091eb 0x9ca47bc18904e9)))) (q (q (q (w 0x6940f548f98406 0x140e02b850291f7 0x130247ec0570191 0xd8c25048ff809e) (w 0x147a480c6b90c0a 0xe5c2434903814a 0x62c34a49058736 0x12c4373418b8f7e)) (q (w 0xf8c45749078966 0x242e102884e9213 0x5261c483db0291 0xf9a10ec0e70439) (w 0x1d1a1edc4ab05ca 0x212a3a3c6610ed2 0x10742cb484b84a2 0x71a486c1cf08be))) (q (q (w 0x1e7413b490f886a 0x244600d81008f3b 0xe8a489c1050c4d 0x15ec1e8491581f2) (w 0x2466295879e922f 0x1e9248dc0a90969 0xfc248ec247095a 0x133c48c43f189ce)) (q (w 0x1a2c12384ad0cc2 0xf8c48b88ea89cf 0x247e25684ce9233 0xde41ba8367113d) (w 0xb3e0c982ce9243 0x5ea491c7690ef5 0x1ccc065492581de 0x24425a40cb845a))))) (q (q (q (q (w 0x24a63b481e6924f 0x98e13182650c4d 0x1aca495c2030f49 0x14d2496c4b3081e) (w 0x24c6388892f8446 0x1f32499c0a10695 0x24c449549358802 0x19842f482030ed2)) (q (w 0xc3e18784609257 0x24aa230c4ed0979 0x24ae33b868b125a 0x21f643e833b06e9) (w 0x128205fc31f017d 0x69c28f431f88c6 0x24c625788d0925b 0x209249bc0910191))) (q (q (w 0xf8425b49398312 0x19dc27386b8896f 0xe9c15183be89cf 0x144c0f2493b8746) (w 0x5cc06081ea8a27 0x3dc0788886927b 0x24fe09b86b0910f 0x12f448dc0a71235)) (q (w 0x92c07b80f11283 0x8bc1148249127a 0x129c266851b0a0e 0x249e04589268497) (w 0x1f724a1c3590f99 0x4bc09a80f701e2 0x1d9609b8764928b 0x1f7426188b90925)))) (q (q (q (w 0xdac3e64493834a 0x1aca1b5c37706f2 0xc3c22248b98816 0x165c1bf830f8882) (w 0xdfe25e84c509d6 0x1ed21c2c38503a5 0xd41e987b586c6 0xe941d788b8928f)) (q (w 0x543ee43a5803a 0x23fe02988fe9293 0x15920e1c07b0385 0x22e22b2c0ed11fe) (w 0xe940f448b98312 0x4bc28885690926 0x9c427e852b026a 0x1aac34e86b11172))) (q (q (w 0x4be07c84b10c4a 0x4d6312869d11fd 0x4d43d386f70f0d 0x4bc09b84fd0cb2) (w 0x1894355819f034a 0x24fa097c0f90962 0x4d644485131172 0x12c409a81a7025d)) (q (w 0x161c451412f81f2 0xfdc0b686b30dee 0x252209ac3e11172 0x5cc0f480310306) (w 0x141c28d83d302da 0xe9640a84a70af2 0x128c1f081350d62 0x1894355869d0442))))))))) (q (q (q (q (q (q (q (q (w 0x90c11f80f90962 0x4bc122860506da 0x1c7428d84a6825f 0x12c407c812f026b) (w 0x62420686b2825f 0xf4c38f827087a7 0x1d3409786af0962 0x192427386b70d16)) (q (w 0x9c633b86611256 0x4bc35784110d61 0x4bc20886ae87a7 0x24ac32486b70e9a) (w 0x139c33b86610d16 0x1aac34e83a487ef 0x22a21d2c4b10c4a 0x3c425e84eb01da))) (q (q (w 0xf841fb86b1074a 0x1aac0d382210946 0x1d3409784b10c4a 0x198449586490d6e) (w 0xdb41208243047e 0x19dc13882450c0a 0x1102097c4e70d16 0xbc442943a590d2)) (q (w 0x4d6258813487ef 0x15e403289470981 0x1a7440a8535045e 0x3dc07880e10c4a) (w 0x4bc1e98137026a 0x90c12282410c0a 0x1d342588271047e 0x19dc31286ab0d16)))) (q (q (q (w 0x139c49586490cc2 0x15c0b940f18d6e 0x1484263892881ef 0x4a416887cc825f) (w 0xdb413187eb1266 0x1ab405286051202 0x181209ac463091e 0x8fc122831f06da)) (q (w 0x251428c81e884c7 0x1da406280cb0996 0x1894355869d00ae 0x32e13181350cc2) (w 0x9c634587950cc1 0x9c4065812f0455 0x1a2c330813504c6 0x3341b687268197))) (q (q (w 0x28405285c90c0a 0x1da43fb87470092 0x1e5433081a70d5a 0x198433b80cb0d6a) (w 0x3c4273892b0c92 0x1ce41ba40cb8d16 0x10441c183aa81e3 0x4d6389816e825f)) (q (w 0xf4e10b82190c4d 0x124e24484b70865 0x189a25bc1370451 0x19220ccc19b0332) (w 0xdf448c44e79272 0x22840eb812489fb 0x144648981c6824b 0x127a289c4510e05))))) (q (q (q (q (w 0x1486073846f03aa 0x11aa381c71f0e19 0x219c1fa446b836a 0x1c7616283f48e27) (w 0xfd23a3c1890de9 0xf5426282c50b06 0x11bc24f474d915e 0x20542bc83d48f0f)) (q (w 0x1dec00d891a8f2b 0x132c02b8173018e 0x1e9e2d9873b0e1e 0x1eda3fbc5751275) (w 0x91c25684cf0a56 0x7d23dbc68b0cee 0x1e720eac1d503b2 0x19623cec71f0962))) (q (q (w 0x23a43dd485391fe 0x1fbc251846d07c2 0xf4c3ae486786b6 0x1ab420084030f9a) (w 0x32c1e985108ebb 0x67403f82d287a7 0x1ada169c7110a56 0xdd2288c6b90f6e)) (q (w 0x15c3cb47b78f9a 0x7e2434c247095a 0x324077888980fe 0x149439d84cb02e6) (w 0x43c0ce82290a46 0x9cc0fe8493078e 0xbc448f852b0b4a 0x5f40c385c900ae)))) (q (q (q (w 0x1924358813710d2 0x32c207840d0816 0x1ae42888247095a 0xde2249c6770d16) (w 0xdd2291c3771286 0xbac44f87cd06ae 0x104c27345238a46 0x19dc412868a89cf)) (q (w 0x14ec1aa45258d72 0x1fc1d6855b100a 0x73c45e8489083a 0x1f0424a831308a2) (w 0x129c2c385a509c6 0xf8c12384ad099e 0x1aac38f827303fa 0x91c25680cb0c4a))) (q (q (w 0x1ae433b84e70d62 0x149428881890c92 0x122624986b30d16 0x1a2c35b84b10f39) (w 0x139e25986f48927 0x84c139845508f9 0x133c295859b0bd2 0x105435986af075e)) (q (w 0x115635b84b1081e 0x17a432b87a70c9d 0x1ac409b84cf0a56 0x124c22a86491172) (w 0x1aac34e86b70962 0x122434586770c4a 0x185c2be83d488ab 0x229c3dd84850562)))))) (q (q (q (q (q (w 0x8fc35a846d06fa 0x128c3f5849d026e 0x1d7432486af0d62 0x1ab4207840d0816) (w 0x124e1ad80cb0cee 0x11bc1fd840507a5 0x98c3f784a308da 0x19dc20984e7047e)) (q (w 0x124c359835b0d16 0x1eea1e9c48908aa 0x1fbc251846d07ae 0x139c1ad823f04c6) (w 0x124c359868b0cee 0x219a1ebc48908aa 0x13fc11f82630af2 0x4dc02b87190f2e))) (q (q (w 0xf4c32483d70d62 0x19dc24986b30966 0x98e22a84890d16 0x1274216848306e5) (w 0x240a1e9c75d11c2 0x91406584cf05a6 0x3343028677014a 0x12cc0c985c90a46)) (q (w 0x98c0be83d30d66 0x32c356835b08aa 0xdaa131c4890d16 0x17f2169c3670fbe) (w 0x1ff40d843d3840a 0x101643181e687af 0x8e411e815904d1 0x12ec26b80aa88ab)))) (q (q (q (w 0x9e413e832c8157 0x35403583d68913 0x8040c7827687af 0x135e0ff84bc8927) (w 0x139e02880550155 0x5ba288c3d90175 0x177c2f0452380ae 0x8242f245258f42)) (q (w 0x21c47e42098f42 0x15f600688de8a77 0x1ee2024c0490bad 0x3640fa45c98d92) (w 0x185e02685c68bbf 0x205a312c19d0a3d 0xe3c23d4649826e 0x100432146778726))) (q (q (w 0x3bc0fe81f88c87 0x896112816e8d57 0x1aae0b886ab04ed 0x46004800f0021) (w 0x1b822efc0dd0bbd 0x134404c46ad8f46 0x134615284f88133 0x13e625881891215)) (q (w 0x1c7e32784ed0205 0xe9a3a3c4b30e8d 0xbc260475d8532 0xf4e1e986128f2f) (w 0x187630e82050ac1 0x34004800f0abd 0x85628e8214801f 0xd3615883510699))))) (q (q (q (q (w 0x22da28ec2f70a6d 0x294063479d81f2 0x1a0446886848f43 0x4dc36e47a38cfa) (w 0x2942dd47a78d02 0x1b1400745bb8b8a 0x1ee614c86d4801f 0x71a008c5cd0021)) (q (w 0x1b3424b45cd83aa 0x1d6235bc6b90d6e 0x1bec37246cd8b46 0x4dc37147fd8dd2) (w 0x1ff437348638d0e 0x3400488c88ffb 0x1b74465888e801b 0xdf427d48678dca))) (q (q (w 0x21a602685d489f7 0xb3a0c5c1650315 0x1cc46242cf8966 0x1c36259870c80e7) (w 0x204a18ec4af0639 0xe3c1de436586ca 0x4f6069813c877b 0xfc2409c0d31199)) (q (w 0xe4438943f18722 0x1f7606a87dc8e27 0xd92092c77d0249 0x12c4485436588d2) (w 0xf9e25583e688d3 0x219e37388670da9 0xc1c18b828d0775 0x56c2be43178f02)))) (q (q (q (w 0x223e04388048777 0x15be1bc856f067d 0x22fa23fc33908fd 0xdd2450c5570df6) (w 0x1eea05fc367017e 0x17c21b3c3770de2 0xf8c18e46f18a76 0x22a6172821a9147)) (q (w 0x1cfa244c4890d39 0x6ec06e48b986b6 0x16260018588917b 0x155e2ab88a110e9) (w 0x1acc2f8849b0fe1 0x231620980ba9143 0x1ff2464c4150175 0x223c30545578aae))) (q (q (w 0x1ff6357867d0bda 0x211a465c05902f5 0x29411548cd8142 0x8ba46fc24d11a3) (w 0x1c8c08748e1826e 0x1c8e02585d6821f 0x1fb2474c0870be1 0x14ba3ecc1bd0fb2)) (q (w 0x36a480c1fb00f6 0x240e11d82390376 0x242e0a381bb0479 0x1e5a489c3630691) (w 0x184a3cbc0e1002a 0x6fc435491f86c6 0x35406b844490d7 0x133c295863a9253))))))) (q (q (q (q (q (q (w 0x10c621889028c77 0x20b227dc4fb0d25 0x75c3ba482d80f6 0x1a4427d869683af) (w 0x1dd60ec826689f7 0x240e03b8079089d 0x23ba28ec2fb0a39 0x153c46b492b8a8a)) (q (w 0xa1c1fe88348a9f 0x24ce0a2823c906b 0x1eea43cc1bb10f1 0xd2a49fc28d05a2) (w 0x7a215dc2bb0166 0xc043fa4943810a 0x9543e04945851a 0x7f42288514928f))) (q (q (w 0x27228ac48d090e 0xb3c335407d80fa 0xb3415e49498b86 0x253636282929297) (w 0x19724a2c7c31289 0x12a437442098412 0x12ac373494f895e 0x80c29849518952)) (q (w 0x178c2e28193010a 0xd02298c0cd0ce6 0xf1c2d7434181f2 0x81c07a81e892a7) (w 0x12ac256869481eb 0x1d8c4838694840f 0x82429a865c8ec7 0x1c5638a8694920f)))) (q (q (q (w 0x1d6c37784b10d35 0x255629287a48eb7 0x8e40dc81430b45 0x1d2434d41b98476) (w 0x51406d4207840e 0x25261d789488e93 0x19aa4abc3ff0bed 0x1b324acc6d501f2)) (q (w 0x87446b46cd81be 0x220401d870a843b 0x12840ec85c88077 0xa4c23681290916) (w 0x235e36484010806 0x12723a2c0870e89 0x1bb246bc46d11ae 0x256e34b84ad06b6))) (q (q (w 0x17240cd88690f15 0x1ad40ae85f30532 0xdcc45584a3065e 0x103436b842f0856) (w 0x12b4376840f0caa 0x10ca215c95b0d2e 0x10be3ef88a7126a 0x21a6144833b11ad)) (q (w 0x229c21786430f99 0x1bb44ad842b10d2 0x10ae3648697095a 0x1a2a321c73f1105) (w 0x1972434c6b9095a 0x17da441c671095a 0x1a42455c5e5095a 0x1a3a46bc6db095a))))) (q (q (q (q (w 0x1e2a49ac6d1095a 0x1e6c25b495b80ae 0x22ec4ad479b8e32 0x12b4424895a92bb) (w 0x43443488ab12ba 0x190c197840d081e 0x24143ef410d867a 0x4360868373021a)) (q (w 0xdca321c0871155 0x121c216810d0676 0x10ac08684650676 0x19cc12684b6821b) (w 0x119634d86930c02 0x152225bc95d0175 0xccc16082e70d9e 0xb7416d805d095a))) (q (q (w 0x33c232832b0912 0x14b43a0872d1156 0x23f426d84dd09be 0x67443486430532) (w 0x1d0c196405d80ae 0x190c14c88fd05cf 0x17422782f510d2 0x225c20788d70176)) (q (w 0x17620c840d0816 0x220c0ce87210d71 0x58c199c70b046e 0x119631f89350776) (w 0x10cc0ae81570665 0x10ca199c63f08ca 0x102607181270812 0x67444187210d15)))) (q (q (q (w 0x55c232c2370e16 0x58c232415782ba 0x188c0ab84330776 0x24d402e8333095a) (w 0x12340fe848708ce 0x103c05d840900ae 0xf14398848d0816 0x1f0c14f833d05da)) (q (w 0x434215893506ba 0x1abc390866680bb 0x4341ad805c82af 0xdcc146882e821b) (w 0xa7e2058905114e 0xef2199c04b1151 0xeee213842502aa 0x108a204c07f10a1))) (q (q (w 0xd443e044658faa 0x15260c985d488cf 0x322321c0af11a5 0x2c04d4135826a) (w 0x1b429b46b9800a 0x4544304537861a 0x5bc03280330036 0x141c06480c702e2)) (q (w 0x1722390c1cd09c6 0x47c1de45c98432 0x9dc3908274905f 0x18c06247218a66) (w 0x1aaa031c081013a 0x30a355c5330a0e 0x12c431d40c38142 0x218612a88f68c77)))))) (q (q (q (q (q (w 0x1792441c1bb11a9 0x1d43c04897810e 0x2c448588a98162 0x119e11f846691a7) (w 0x7dc08481bb01b1 0x114c34d48d583f2 0x217c071811091af 0x4dc09a40e390b2)) (q (w 0x4d61be86e08223 0x12da42cc0870bed 0xcbc103840f081a 0x191225bc8ab10d2) (w 0x21243c58057081e 0x22ac25b84ad081a 0x12de103832f10d2 0x208416b88110659))) (q (q (w 0x145e28b85190e5a 0x10d449a8771053d 0x1d6c103805d096e 0x10b43e183728a33) (w 0x10d449a87790a32 0x12dc3ad820700ba 0x1a14258867280bb 0x1a5c25886ea840f)) (q (w 0x1b942598696885b 0x146610185f0896f 0x1d6e00784b30c45 0xcf43b1477183b2) (w 0x1b842588692867b 0x158425886228ef3 0x1d0e3a183288ac3 0x2534259868f0525)))) (q (q (q (w 0x1a0425986728527 0x183c25986009023 0x17c425985e490d3 0x1a2c25986b29157) (w 0x1d7e3af868a9217 0x10b249ac57f07e9 0x1f3436c442b8856 0x172216c6910962)) (q (w 0x1741b785990e7e 0x10b6206842c86df 0xc6c18a840b0fe9 0x1494104431b851a) (w 0x14961ad83fa8413 0x3a42b0495b80ba 0xee24aec0eb01ca 0x12c432e43b986d2))) (q (q (w 0x102c4ad495f8cde 0x258618d805d0772 0x9ba4adc31b12b5 0x1cf610180f90e7a) (w 0x17342c582330f91 0xa3c08785a30242 0x98402e45cd82ba 0x15c3b4876684c3)) (q (w 0x120c21785cd0176 0x103c2648485051e 0x10041b487b10946 0x25844ad805d081a) (w 0x173614c832f0636 0x1734131819904c1 0x128c2648483085e 0xa3c32084010f62))))) (q (q (q (q (w 0x1744ad836906de 0x55a0ccc31b12c2 0x19f433381a70406 0x173c130804d038e) (w 0x1a442f6819b0242 0x10bc0ae81990a52 0x103c24184850176 0x132432087b10946)) (q (w 0xa3c20683690802 0xc6c1b7805d12b6 0x55e20589610856 0x10d4086831b067d) (w 0x1a420ccc2af02ae 0x250a0e3c6d90962 0x3e40b88501098e 0x185c0e3820912be))) (q (q (w 0x5742b085e50336 0x2ec02e87b10946 0x1034219817d081e 0x10d4086836f0332) (w 0x1fc088426182ae 0x98442281f9040e 0x4840be840d0ef2 0x15840cd8617024e)) (q (w 0x10d408684a302ba 0x10cc02e81570f62 0xdbc0cc840f0176 0x6743cd82068223) (w 0x2ec0be810f108a 0x257c39e85f4821f 0x4442588049021e 0x2ec2b0819b024e)))) (q (q (q (w 0x103c0be815d038e 0x8fc0cc8433081a 0xdbc02e87b10946 0x55c21a810d0ef2) (w 0x1e2c14c842c8093 0x25742fa875f065e 0x15c0ab8435021a 0x2ec02e80490802)) (q (w 0x1e2c20688488093 0x12c42f2875f065e 0x55c21a810d0092 0x102c20780bb00ae) (w 0x1b52024c05d06b6 0xca2086c6910966 0xd2c17a80a10aa6 0x432087c2d10c32))) (q (q (w 0x10fc05d837d082a 0x1544271858f0a76 0x12dc17a83290ab2 0x43c24e84510fd6) (w 0xcbc48588ab010e 0xcf419d829306d2 0x446024876300ba 0xa14136807d0cb1)) (q (w 0x3bc17b80bb0a06 0x1d041d58329082a 0xa5c26e810d09a6 0x31443482950532) (w 0x1f2405080b90e8a 0xe0c1b384830222 0x1fac24e84a3096e 0x1a8c3618087021e)))))))) (q (q (q (q (q (q (q (w 0x242c19784b30c62 0xda415f828f1156 0xcf43b1833b0526 0x1f602e80490796) (w 0x3bc05d813901ed 0x1cec26180b9882a 0x212426f853d0756 0x31414a829b052e)) (q (w 0x22ac19780870e8a 0x1a24310868d057e 0x120c1e5838300fa 0xa4c1b4893f093a) (w 0xbec02e833d0676 0x1d8c48584b705ee 0x21c06287430092 0x242c19787c90142))) (q (q (w 0xcec19e82931156 0x13ea07bc0490ec6 0x15ec2c7853b1192 0x15642aa855109c6) (w 0x242c19780870652 0xcec14983691156 0x1243b1805d067a 0x1eec07b82f5068a)) (q (w 0x1d8c19d829306d2 0x1f402e83cb067a 0x21c087407d8092 0x242c197807d0fd6) (w 0xcec14983691156 0x174024833d0ec6 0xff43f587c480fb 0xda425986dd01ef)))) (q (q (q (w 0xcf43b1833b0526 0x43e024807d00ba 0x1f408780f70d25 0xcf419d829306d2) (w 0x12602e80490ec6 0x1f61b680cd06e9 0x151c271889710a1 0x227c2e3804b05b2)) (q (w 0xdcc15882df0d1e 0x12402e848f0e4a 0x122c094877081ef 0x3dc236835f10f6) (w 0xd2c3b180491216 0x43e02e848f0e4a 0xbbc17584110791 0xdcc347876300ba))) (q (q (w 0x20a41e441118092 0x1d843f58385055a 0x212408888b3060e 0x1d8c17a8079065a) (w 0x1241b9805d0d1e 0x222c3f740799216 0x1e41a380f708da 0x13743a0890b0ec6)) (q (w 0x1742478725018a 0x1e608780a10092 0x3dc15e841104ad 0xdcc3b1803d059a) (w 0x12402e848f0e4a 0x21ec311403d821e 0x22cc18384630b42 0xcb442481111086))))) (q (q (q (q (w 0xf41a3878305ea 0x31426e874100f2 0x123c39283730ec6 0x43c050804900ba) (w 0xf648588971216 0x1d6a03cc1a703d5 0x17441d84a104be 0x7643f740f78ec6)) (q (w 0x219410d410f88de 0x1ef4086804d04de 0x91420984110176 0x1eb42b988691022) (w 0x242c3dd82cd07f6 0x43c3ad887b08c6 0x17416f876303fa 0xdcc362889f0ba6))) (q (q (w 0x13601e84b30092 0x20a42518265019d 0x165423782f30eb6 0xdd43b1804d0916) (w 0xdcc362889f00ba 0x13601e84b30092 0x7a420980f90175 0x22408682990a2e)) (q (w 0x16bc0fe866b0822 0x25341fd82ad0b2a 0x22ac48587bb059a 0x1d8c026812908c6) (w 0xdcc16f803d0966 0x1dd201ec05d0092 0x21ec245812901ee 0xf43fd846d0fde)))) (q (q (q (w 0xd6c3b1804900ba 0x1cc4078403d80ba 0xac40508542809b 0x1272078c3471056) (w 0xb7c07883190852 0x124026837105da 0x257401e87df00ba 0x13602e8049017a)) (q (w 0xf4026805711c5 0x3c61ad805c809b 0x1cfc1b982e9114d 0xf4024805d01e2) (w 0xb7c16c403d809a 0x13601e884e8093 0x9ca02ec03d0ef5 0x10c06340f1847e))) (q (q (w 0x43619c884c81ef 0xcb2087c1930849 0x97c3f441119042 0x49e01e870e8243) (w 0x201a09cc03d1029 0x110c40a4157807a 0xf8c255881a8333 0x71603d81c48337)) (q (w 0x12fa0e3c4b30e05 0x7a40e5820780ce 0x14cc28d827303ca 0x213c2538191031a) (w 0x9960e584be84c3 0x1a2c330823f0f3d 0x1e1a136c03d0a56 0x101443f426f81ce)))))) (q (q (q (q (q (w 0x17a406586610ed2 0x132c28d826d04e2 0x133c01e870f094e 0x78449d40cb807a) (w 0x9c601e84a684db 0x1a42142c03d1245 0x4cc3c642938b56 0x31c116802f002a)) (q (w 0x14b438784cb0e22 0x1eac333422d902a 0x14f2157c66f095e 0x1e3216cc2e305c2) (w 0x46c009815103a2 0x27c13b8063013a 0x91c2d340138192 0x27622985a880c7))) (q (q (w 0x27e1a380b50691 0x1fe405ac0b30abd 0x1aca08dc1090862 0x1a54373821308fe) (w 0x127c1378451007a 0x51c0a1857d0be2 0x46e08286c50236 0x46c12d825f001d)) (q (w 0x7640fb411b820a 0x41436288c7001e 0x7dc0fe85ac82a3 0xf408d86e90466) (w 0x54412e860f0d2a 0x674092886683a3 0x14cc13981fd03ee 0x8fc39b84a70b22)))) (q (q (q (w 0x1a540e887e30826 0x42c0a88159007a 0x424218410b8236 0x1dc05a411b8216) (w 0x50c11b81090236 0x2c42af40b58216 0x1b1405a88c70eae 0x42408d810b020a)) (q (w 0x9ca085c1f9016b 0x14ac34a811b807a 0xf411f81fd099e 0x2cc21841518216) (w 0x219a0a8c151000a 0x74619087370b22 0x11c2137c2c50e25 0x7f434a81b301e2))) (q (q (w 0x219c267852b0216 0x105401e87370b22 0x67405a87ed0826 0x28407b817a81e3) (w 0x50c12f823b03a2 0x132c2c8886701e2 0x1054209870f0e6e 0x6cc0ce80b50fda)) (q (w 0x23342e940f1807a 0x5ec11f805b0476 0x132c427817d04e6 0xf425385330e1e) (w 0x3c0a181fd0d2a 0x6cc08580f10432 0x2d40a881bb0abe 0x9ca05ac0b503f6))))) (q (q (q (q (w 0x1354265852b0026 0x1c3c2678711005a 0x1b0c31886a30ef6 0x1aca009c695007a) (w 0x7f403f80130672 0x3c62f886e7016a 0x3c410b8219001d 0x2843798272801f)) (q (w 0x1fc11b823d047e 0x50c05a81ef03fa 0x3e34a803d001e 0x284078c03d0e21) (w 0x1a5410980128217 0x1fc2f886b30672 0xe82009c0b50dce 0x207c2b6832f0faa))) (q (q (w 0x54614c837d0e6e 0x6f42ce83ef089d 0xe2436a81510dca 0x3c05a807f082a) (w 0xf435986dd0026 0x163c09c400f8826 0x3c35c80b48027 0x1a141028672801f)) (q (w 0x5460d3822e816b 0x237a0b6c18902d9 0xf3c35041d18e66 0x117a117c27b04fe) (w 0x91c03184950626 0x31a170c4cf0b4a 0x7fc10082431282 0x213c37a84e30122)))) (q (q (q (w 0xb8e01e84a70ef6 0x249c11582410979 0x246c26b42e98182 0x1f7417487110a6a) (w 0xba601e84a7099a 0x90c100805100aa 0x14ac13a827705c6 0x13d2171c03d099e)) (q (w 0xe92173c09505ce 0xf428842eb86fa 0xbee0c5852285db 0x122a18cc03d07b1) (w 0xc6e2398307062a 0x194442a80cd0f6d 0x1c440508780867b 0x6ec18d807f007a))) (q (q (w 0xc6e0d981ef037a 0x2439c81210791 0xd1609783c30782 0x1c22090c3690241) (w 0x120c095871102ea 0xda424f84a31052 0x8cc3c0412b8242 0xc1c09085a30256)) (q (w 0x1492095c03d051a 0x105c09587cd04ae 0x6ec0de831b068a 0x840f8807f0366) (w 0x22f40f7877d004a 0x8420982ec8043 0x103c176402180fe 0x26a010c02100fe))))))) (q (q (q (q (q (q (w 0x860dd8021000a 0x9637481890d35 0x26e2f2853b0d15 0x4ae03f862503ed) (w 0x20ba0f7c2e505b5 0x1e142be42ed854a 0xac4400431b8246 0xd7e3e6848c868b)) (q (w 0x1c420e8c1d11009 0x840fc412b8256 0x220c0ac807286cf 0xc6c06f875280e7) (w 0x48c0de87e302b2 0x5243f940df83b2 0x2c441807500e6 0x7ec06f888080e7))) (q (q (w 0x1f6203ac1bd03ee 0x1d448183890752 0x6f4003807303f6 0x37e01e880880e7) (w 0x1a4c34882eb0d2d 0x39c4494123807a 0x5661b381f48293 0x41e08382eb8432)) (q (w 0x112218dc1890f4d 0xa341b2436788c6 0xda6256882286cb 0x20d21b7c4b311ed) (w 0xb5449f4371851e 0xe16259886085ab 0x21e21d2c00b1151 0x1d4445243a98016)))) (q (q (q (w 0x4fe069813e8787 0x14da1ecc00b11a5 0x9f428e43ef84fa 0x101601e890687fb) (w 0x9d2214c94f0aad 0x12bc2d8442b807a 0x276254809c885b 0x10a2031c4ad00c5)) (q (w 0x2cc499442988ee 0xb9e14c82e6885f 0x110e016801707ad 0x105a22fc1050175) (w 0x132c093441782f6 0x178c109868488db 0x11ce0e483d688df 0x1b9a05ac0b50cb5))) (q (q (w 0x11fe3358695040a 0x58e18f81630fd5 0x1792242c20506d1 0x954343448b810a) (w 0xd3a254c76b0bfe 0x17b2255c34b111a 0xca4256c6670112 0x54c25e44af9066)) (q (w 0x9cc08c84990c9a 0x53409f427384ea 0x9d611582290066 0xbbe1b582ef0679) (w 0xdb403e87e50f95 0xdae01e85b2867b 0x1ce224cc3e30e95 0x1ce2258c36d0c12))))) (q (q (q (q (w 0x118c09443c18782 0x132c42385c28253 0x12de388870f012a 0x1a5c37282cf0ba9) (w 0xf40c58720897f 0x1a5431886c30d46 0x134e37886b28993 0x12da26ac53b0bc9)) (q (w 0xb9408744b7807a 0xeac0218416821f 0xaa415680c703da 0xf243e683730b2a) (w 0xf438784cb0706 0x57c2b9812101d2 0x8dc11d80a10806 0x57e12f84a302b6))) (q (q (w 0x158c2b981210fe9 0x97c251815b046e 0x4861ad887b02be 0x56c06d88990439) (w 0x484385803b00e6 0x84c300403b84be 0x23c47d40738bb6 0xb0416483ce811f)) (q (w 0x47c08a83a281b7 0x24140ec86cc822b 0x48618f84ef0252 0x58c18f889104cd) (w 0xdf433e412988d6 0x226c334415b8cfe 0x76609b870682bf 0x48210ec575077d)))) (q (q (q (w 0x14ec357412182c6 0xe1429584d90bda 0xd741ad860b0db6 0x1b541e2851482c7) (w 0x182c3e6825502c6 0xd741ac87c30db6 0x58e1a886bd06b6 0x1b7a12fc80d0e8d)) (q (w 0x1b5c37586ed1146 0x1bec19c860484cf 0xaa630980730bb6 0x4dc38c87070ac9) (w 0x23fc1a080ec8707 0x61425e80e109d6 0x4dc48483830302 0x6162cb82e08303))) (q (q (w 0xf443d7841d0872 0x23ac2bd83e30492 0x91c0cd84a7099a 0x61620e818485c3) (w 0x129c29981ff06d1 0x69c46f83548683 0x133420e81850ab6 0xd0403182c7094e)) (q (w 0x10e426884228707 0x9241e887af05c2 0x1334475857b0efe 0x91c0cd8313094e) (w 0x9261f18063058e 0xb1c12482a510b5 0x16141f384230402 0x129c29988eb0efe)))))) (q (q (q (q (q (w 0x18c123819b0626 0xf3416b424987c6 0x5419542a58a8a 0x1b417e84c105b6) (w 0xa8c15382a5088a 0x1b2c35386390a7a 0x163c38788210a8a 0xc4c20c8951102a)) (q (w 0xf8c03182470336 0x4ee2a686850276 0xa04161837d0779 0x23ac2bd841f0276) (w 0xf8c0c2841d00c6 0x384342841912a2 0x1b2c0c88639031a 0x4ec1c187288277))) (q (q (w 0xb840c281a70f66 0x1b2c35386390492 0x10644a884a7099a 0x18c123819b0626) (w 0xd0434286e107c6 0x18e342841912a2 0x32406280471235 0x2fc01f8406808f)) (q (w 0xddc42a889f067a 0x152434b403f86da 0x195c4a040bf819a 0x616043881e8277) (w 0x83e0c1820f109d 0x1ad2124c03d099d 0xf425384e30a76 0x104c140c6550be6)))) (q (q (q (w 0xa9e16483f2854b 0x214388822303cd 0x42a164c4a70a36 0x232c25f42db80fe) (w 0x133c37a858702fa 0x8fc01e869710ea 0x8ec372802103e2 0x103c20a886d047a)) (q (w 0x8616d8281028a 0x842ae82a50749 0x32422180c48043 0x1418b41f18d4a) (w 0xf438880a1000e 0x86152802100fe 0x106436480bf007d 0x50c01d8148817f))) (q (q (w 0x11c408282ea8293 0x127c11b8803118e 0xb8646a828085b7 0xb840ed85c908e1) (w 0xa0436482db028a 0x79a0edc419093e 0x19b4130808503e2 0x93c010814903b6)) (q (w 0x17cc3088683048a 0x131c26585d5017e 0x213c39b870f0326 0xa043638635054a) (w 0x1e92010c23f0966 0x1074425819b039e 0x5262078280817f 0xa020edc40f0dc9))))) (q (q (q (q (w 0x24bc3d241f1882a 0xf0a127c03d0e22 0x7f411f83e10b2a 0x1a5c42786f5084a) (w 0xf4267858705be 0x227c19d8256854b 0x1b2415281930baa 0x95e20c869703e2)) (q (w 0x17cc10980210f49 0xf434b82570dd6 0x18ea010c28103b6 0x2f20edc2130672) (w 0x61435a40218042 0x7c436b803d0be6 0x860108185865e 0x1b7c13383e308c9))) (q (q (w 0xa0442781fd0826 0x61401086ed0d2e 0x52437284cf0b0e 0x184212bc03d03e2) (w 0xde41a880cd128e 0xd741ba426786e6 0x8413386ec854b 0xf426785a5030a)) (q (w 0x1b9412b81930baa 0x104c36f86970292 0xd4c4a342678502 0x1fec1d886110a7a) (w 0xb7c44f87290612 0x175436f80bf04ce 0x95c0c981910826 0x52437284cf0b4a)))) (q (q (q (w 0x1a5c01086ed030a 0xa040f886d7007a 0x18d435286c70d92 0x2fe20a86448043) (w 0x4b41a584670475 0xf8c40083d10562 0x68c17c84448293 0x15fc2c084b50a72)) (q (w 0x47420d83f50e26 0xa8c018801902a6 0x141c45b817310ee 0x163c2d986fd094e) (w 0xdf43ca82c5102a 0x68e229819a830b 0x1d820f8c1870b71 0x176a12bc1210782))) (q (w 0xf44aa4267814a 0x8216dc5e50503 0x59c11441d383a6 0x92a170c1a7110a) (w 0x6940c0424b826e 0x141c2bd81a7033e 0x60625385b30496 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073959),(7,1080966727188471920),(8,810742502202146832),(9,371),(16,1982578),(17,68915671629080378624761991),(18,1135039055814598703),(19,62870636635062723996123271),(29,139100771770541),(30,129),(31,626470204061682447425381572753),(35,117578587792402862385053713),(36,183632468197390),(38,4362534960),(46,180238),(49,614088988508747883508341940279),(57,85770027606044),(58,1094477526070411414),(60,11437499272096353927190),(62,139102717714577),(71,11437373171306787553299),(76,118477903405421912725274630),(77,19193659439),(78,563016481593196636),(79,990907379225952402),(85,163425615864559321056148537350),(90,1116994974383554617),(92,1360214092266954763),(93,1425454),(94,16980312272),(95,15502671918),(97,157240564826126),(101,1491030),(108,91819019944070),(109,1630361895557537869),(110,98416089710726),(111,1237018),(112,14905419600110310195234),(113,5111635216467800335646038409986182),(118,194621209362531),(120,213014),(121,2089335797133173826439968242941962),(122,11437526317883373985814),(123,19194306586),(127,10846928735012546469894),(128,10847144907794660253702),(129,10847144912192706764806),(131,1121499123834757255),(133,1269782),(134,1540297598853333017),(135,13577380161132188672017),(136,1932092074401251350),(138,1612345298024603689),(139,8194979881215310306588647251050566),(141,175926223011896),(144,1139547611231650008),(145,8929278100439850025010),(146,623997044361407791257462661287),(147,428),(148,76473745663672971687288988),(149,6789226048229694988314),(151,1089998668676251814),(154,9150638968851158327395),(156,416),(157,3568293472953451970434335979400704360628559878),(158,247605539200129040543652315146),(159,262473513392659557448776220682),(160,10994736881380184383498),(164,940943844543340039500693594210),(168,4722884429266077171738),(171,385050),(172,1121499123901980838),(173,8634112156672665083962),(175,8634112154473641828406),(177,9187514498124532424751),(182,11142342363015744405542),(192,21270183513565901759080624585122897954),(194,11693395901397533929811390012770551132068507861026),(197,131951059410991),(202,2271877479334687806636249575604240),(204,576524531696025650),(205,563013732679901244),(209,4612231017211802509372),(214,11289668611578937106450),(215,282280554095039643588122443794),(216,11289920815357093109778),(220,73450656103665879947215002),(224,1094478076094660755),(225,950361788171845811),(226,1089987120515678387),(227,62126769504303),(232,562982392370012182),(233,9335174026812032729202),(234,103916131229862),(235,139102986346675),(236,91277847448039477437923375),(237,9335043359741347110937),(238,1135043461982617789),(247,1504264402646474766),(248,648554083757973528),(259,2312442300355490579888528234397719),(260,16644489273),(263,576496489585778713),(266,2434136759790973803798492227059736),(269,1504258906229702670),(270,15053083657681976754216),(274,91276150149420264703877134),(278,174242352316368503129464844244816872292370),(279,199027308986435),(292,413),(293,21270183498708504413061611276277768226),(295,292766415130648598),(299,9335174031210415161560),(303,6899847980174004461615),(304,21269960407058144679213519958347923490),(305,1523798),(306,2312442301262406305528384630046738),(307,85765866610712),(310,59822521210098784730594229708680224808),(311,307042983687451524422865059874),(312,432),(313,64475265903538122851603215420137898018),(314,52174349017582079009859655311515041832),(320,136351656190012),(322,1490958),(329,108207346902780901425987648),(335,136905372696792),(338,14496825501),(339,2515288693821595278891962281033762),(340,1116978477884399644),(343,931005871429744064899861381174),(347,1486246156249423882),(349,120960037904523),(353,1630361895557636173),(356,4722641234886266380313),(359,1657386792259166225),(361,9187564041576710930589),(362,16242286797),(364,15053052125886106181698),(365,136351656149016),(368,6369444173129812637842476311650351),(369,30225580753349874091950114),(371,463918595878346766),(372,136123914217843328727649065152279419633670),(374,297137347494756763937762803746),(375,1121521662279524497),(381,1360219038525284394),(382,1522263958689046546),(383,1522279351851835410),(391,921139219441970303187357696050),(395,1089999763020071050),(396,385046),(397,72544183090809514660061227),(398,13577348635934797389872),(399,1139547611231649980),(400,626472622208523650349258932401),(409,1504264404861640721),(418,13356357008817132494946),(422,115459056443467),(431,1121523865866567864),(434,1139544312495554773),(435,1139547611231699154),(436,1441220604597854264),(437,424),(439,1441214007528095791),(440,139104597401805),(447,4125806661722910743014263376384913609589063714),(448,194621209395299),(451,15705358563),(452,1859759),(466,128655411044499),(468,76473192009125538680750227),(476,1139547061408899277),(477,4103511361042210280158765329497078970909524002),(489,9150404801458388541468),(491,282270278373146871828672757766),(492,842273747377512595),(493,563012083009323025),(494,8670992143371883397274),(495,4722830383871055749134),(502,1121530462131069129),(503,2028471242300489109506482273075206),(504,277331515939561726010775109666),(507,132505916383377),(508,2150183023526277184971203076702218),(509,1089999767449796812),(510,2332724718724998253256490438705158),(511,11806425149669825175577),(514,1116992767441387542),(516,19194372113),(526,123616834470152191827386402),(532,76171255940843675956478008),(533,175926223011888),(534,544997684231733304),(535,102816284008587),(536,6936818045462168944774),(554,9298001285247925452954),(559,100616656707630),(560,10884029392041627942946),(564,66524816007216),(565,1139544311555612853),(566,287),(567,1116994966531817529),(568,626472622208523650349258932396),(569,282270278373169389826809610246),(570,8929066404872709161106),(575,1117024661197946937),(578,11806479223652350386231),(580,22951780374),(581,4295417879),(585,11806492703664235683857),(588,13577366650333239771216),(589,1080966175620202523),(596,1135009371148263485),(597,133054464213138),(598,1035927976699158551),(599,12618608874393092939858),(600,139103053611036),(602,14351864145614343323654),(603,100065222516762),(604,14499438098204019736582),(605,14647012050793696149510),(606,14315123789751604543522),(608,14942159955973048975366),(609,15089733908562725388294),(610,15089887040847405711394),(611,3449143),(612,15975961310915394396174),(613,3514655),(614,3547451),(615,3383424),(617,157246269816879),(618,157236001767471),(624,8590147598),(625,3547423),(626,14499591230488700059682),(627,19949415999091713996111887),(628,14794739135668052885538),(630,3186983),(631,1139547611231617208),(632,3186987),(634,157236001693710),(636,544997681681326127),(638,4612203994514123972650),(643,3547439),(644,1121529913046376658),(645,3186995),(649,1103448436743397464),(652,1080925487582617655),(653,3547447),(655,576493741612089370),(656,9335174029561348661427),(658,1139543762336907468),(659,14020088512500852293692),(660,1035926881885814886),(662,3416379),(663,8929061901822569136274),(664,56220991170807508924579895),(665,3547457),(666,576491542320398358),(669,157236001628185),(670,15052993570294320398402),(672,1094477525197996179),(674,3514703),(677,3318099),(679,76171477315281164759916679),(689,136355885244595),(692,3383655),(694,3449191),(695,136353402126496),(699,14056981996249688064074),(700,3416427),(701,3481963),(702,1026919682631098536),(706,11806479192865622130736),(708,1338782651207984607975840436797446),(709,8929278090550621724846),(710,13355924648406880313355),(711,3416435),(712,3449203),(716,1139543212178481361),(719,122408203798455938494070850),(721,1026919683100868776),(725,13208413754460270772294),(729,3473536),(730,28723617905),(731,136354006204621),(733,837755302261776400),(735,11806492703664504242205),(736,136351656386614),(751,828762946549137542),(765,1058448728716075162),(780,15906521293),(782,74960116241692341310070841),(785,98967590600768),(787,98967590600790),(790,15089733922307694616582),(793,133605831123122),(795,2454431560583041301546289728946210),(797,9335043359741414219832),(799,1135006073687965820),(801,8412557571358597644445),(804,4722848401019082498074),(805,1441220608355999797),(807,117269494144196338226946082),(812,122105197422654854925770786),(827,1693423836756484184),(853,1072111387911986405949902807054),(854,9150639005139001606187),(859,940910601334199732606021058620),(890,70373106745392),(891,3383599),(892,13872496542763753201752),(893,563016481593032760),(894,3481959),(895,4722884455657577693222),(896,102816485294234),(898,576522881690370096),(899,11142297321521979711530),(902,1441214007528063023),(906,1080949679992578107),(907,101167351095319),(908,11142315338119512449038),(909,1094477525801844870),(910,13429788193594314154028),(911,138851822372180542020913183647253517320198),(912,8782600301256811104263360223657998),(913,136349106503695),(914,14832074816),(915,125359090827418),(916,563012083009781840),(917,1139547611231568050),(918,3481935),(919,70374113460238),(922,1540294300318351379),(923,3440768),(925,3481903),(928,3449175),(931,62126769537071),(932,842269349062525062),(934,33067857343278268256500813882572209388418291269666),(935,3416445),(938,16309330098),(940,1139547611231699122),(942,1612345298024849446),(944,1139547611231748312),(946,4722848401019082522671),(948,1490967),(950,68723839205405),(951,8486340029205837258813),(953,13208413754460270542886),(955,1035930179346415643),(958,16711983288),(959,3481969),(960,128656954572938),(964,8633918497494601515146),(967,2170465435547780508135207559380998),(968,11142315338119445266446),(969,1117021357562339383),(970,576519582752784426),(971,16616688715104353277841031299877453839),(972,13651153631026661179442),(974,108203104088588605979025455),(976,157234122432526),(977,7626800101776549144912080545464376),(978,70373106745400),(979,8855491099955487432747),(980,13208332681418425950255),(983,562985691509047338),(986,139100838666349),(988,1080990361923018823),(989,133055672647882),(991,1080943079768596527),(992,14020088508102268911676),(993,15302631624),(995,702630265642000443),(996,14094540954),(998,136904500256972),(999,837728358858350635),(1000,136355885293768),(1001,1053968764360220736),(1003,1121529913046163637),(1005,8486326530506415587462),(1008,9298280542513307254996),(1009,1094477526070542490),(1010,14765596832),(1011,9335169527061367455961),(1013,1139547611231781084),(1014,1094477526070509718),(1015,16980541628),(1016,157236001456153),(1018,128657626120396),(1019,1010267275345448851108805279782),(1021,131955892592797),(1022,1288155949748682854),(1023,7505387856700126030729720984199195),(1024,13356005721448725102666),(1026,157234122432534),(1029,1099011914909311159),(1030,102815746965565),(1031,9335151511563212128460),(1033,247606446115881703097323814922),(1035,576493741612023834),(1036,563016481593065532),(1038,576509136654090262),(1039,576517383058546710),(1040,3514711),(1042,68723839295536),(1043,157236001693722),(1044,15906570445),(1046,116010826260627),(1048,9335169527061367455956),(1049,1540287703315832914),(1051,1441220604597854256),(1052,1396163716999209010),(1054,8929070911221921120426),(1055,103366643630131),(1056,14764630043),(1059,19193348113),(1060,15435620416),(1061,123617277192009961460531234),(1064,19193315345),(1065,2028404388097315963414624241598479),(1066,13758603409),(1067,12507189738243388162054),(1068,138546787311639),(1070,576524531696156754),(1071,1135011021960126620),(1073,9298212957725321977899),(1077,133605830877331),(1078,8929066404873044705419),(1079,183624683593798),(1080,1378133375638200343),(1081,15369437304),(1083,576487143736950822),(1086,1121528813669023904),(1087,157233853972505),(1090,11437499272096421175334),(1091,245128752427198072621331791882),(1092,101167352037399),(1095,1288077326143430681),(1098,134156727500975),(1099,5838995479),(1102,6494042137350181625991),(1103,125358554357905),(1104,1288161447306821744),(1107,1085492869287575764),(1110,120960373448861),(1111,13355929156955920621615),(1112,1116994968142667834),(1114,125355064271002),(1115,13208386729564038815782),(1116,2072805),(1117,1135033558256771143),(1118,842273747645841542),(1119,9298276032309361516649),(1120,14462490573459618586630),(1121,9150639029324163661929),(1122,1925166),(1123,8412557571359201657000),(1124,1892398),(1127,9150404784419448447030),(1128,1414163272303001629),(1131,1134973634403524672),(1132,2028374673607142817089751238328326),(1133,11437499272096421175318),(1134,70373710807054),(1135,1414199006430904349),(1136,4722848400468722704410),(1137,1974318),(1138,450583),(1139,12482723863),(1140,131948912238615),(1142,183623408468015),(1143,1504258906229653551),(1144,1396163716999208998),(1145,3367548648892260790728930442054176270729756678),(1146,1288061932712206361),(1148,11806492703664571342873),(1150,19193520150),(1151,14942159963120948363279),(1152,8929174493463661822102),(1158,19940793260981850140194676532354359330),(1159,6863017558368784269427),(1160,10847144907794660253719),(1161,139102315061402),(1162,13208337187768711438383),(1163,1914089222441812010),(1164,563012083009732650),(1165,14351864159359312551942),(1166,68723839295544),(1167,1139547059998621724),(1168,1026939473034977425),(1170,792729753094307879),(1171,14351864157160289263626),(1172,203417369329699),(1173,1932100870829850671),(1174,4722884429816101527578),(1176,13872496542763753201720),(1178,14315231909132372639788),(1179,157233853874183),(1180,563012080190840879),(1181,891425031574052344718489354278),(1182,767614100285683728870908674075),(1186,1094503367614046408),(1187,114852565058373786924490781),(1188,7464521000374109698301080084422710),(1189,128656887865482),(1193,1121528812863414441),(1194,1116992771736477756),(1195,96723363286691964153946159),(1196,8855473083357954695207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526260,get4 s2526260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69c0a888410331 0x67e02585c282a3 0xbae13c827b11d9 0x8217cc35b0691) (w 0x25140104309889e 0xcf604a80ca8657 0x821a0c72b0041 0x255434c43538896)) (q (w 0x1f8c11d803d047e 0x1f041a6880086eb 0xd3420786e6869b 0x111417a82f90dde) (w 0x16cc2c885a50af6 0x1b841be8737099e 0x67411d823f0826 0xf41ba80210db2))) (q (q (w 0xf4270434d847a 0x150401043758142 0x1a4c0d186948707 0x1c5437a43858d36) (w 0xe8e01e86810d2a 0x1cba1d5c03d0e09 0x230c36e43bd807a 0xef602b83bc877f)) (q (w 0x9d2149c2930d29 0xf0608c81a703fe 0x820dac1b50041 0x113401043c38892) (w 0xf2638d8020878b 0x8213bc03d04ed 0xf424043cf88c6 0xfce01e847a87cf)))) (q (q (q (w 0x821fac03d08f9 0x10d418343018602 0xc161828020860f 0x1092201c4470041) (w 0xf42104407807a 0x107e01e8422882f 0x125a210c03d0929 0x6f40104423807a)) (q (w 0x6fe0df8020837b 0x1f82212c03d084d 0xf429a4427886a 0x110e3f580208873) (w 0x82223c7ed0041 0x10d4418436586ca 0x112e01e87368893 0xfea226c6330041))) (q (q (w 0x10d43dd43fb886a 0x118e21a87e6889f 0x82232c4350a5d 0x10d443644678fae) (w 0x11f601e86fe88f7 0x21720e0c1c10041 0x1d640104481807a 0x125e44a8020892b)) (q (w 0x11c224fc80b0041 0x10d41904471886a 0x129e01e851e8643 0x2372259c03d11f1) (w 0xf43b244bf807a 0x134601e86f4899f 0x8218fc31f0041 0x11ac01044d789de))))) (q (q (q (q (w 0x49621a812488d7 0x19da26cc03d10ed 0xf41ef44dd807a 0x137e01e881687bf) (w 0x1ada249c03d0925 0x20f2270c435007a 0xf43d144eb886a 0x13ee01e892c89df)) (q (w 0x82214c4350851 0x10d416a450190d6 0xee621a83b885ab 0x82281c4351201) (w 0x6e401045118a9e 0x145601e85308373 0x1c8228bc4350b15 0xf41dd451d807a))) (q (q (w 0x4be21a812e8777 0xc5a28fc7e30041 0x10d42924317886a 0x149601e86aa8a47) (w 0x821b3c3670041 0xf42df452f8ec2 0x8b601e822c8a63 0x207a130c03d04c1)) (q (w 0xf43ca4535807a 0x14e601e881c8a6f 0x48a095c03d0255 0x1d40104123886a) (w 0x11d621a847480eb 0x820ccc03d0331 0x142401045418eaa 0x12ae21a84aa8a13)))) (q (q (q (w 0x43a2a1c03d0f49 0xf4470410f807a 0x9ce01e82728a8f 0x1922107c03d041d) (w 0x4840104549807a 0x4ee01e813a8243 0x820e2c4350389 0xf416441298252)) (q (w 0x61601e81848593 0x92a010c2570041 0xf40c0424b807a 0xf601e81508303) (w 0x8ea0a8c7150d01 0x16920e0c1c10e92 0x114421182578492 0x153622983f4886b))) (q (q (w 0x108a2a7c2030a85 0x80c2f1442388a2 0x154e0d384388aa3 0x15561b5837d122d) (w 0x22da2abc57b06d5 0xbb420f4559875e 0x1e7432d42ed880e 0x48a2aec67f0cfa)) (q (w 0x19722afc65d034e 0x164c18745618f3a 0x1a442b086928acb 0x151e0d385468ac3) (w 0x113a2b9c76901e1 0xa3614682b906c2 0xae61a38315089d 0x32c33781db0bc1)))))) (q (q (q (q (q (w 0xff21a3c65d06b6 0xa5c194812f0172 0x208428382950536 0x49c13885390cce) (w 0x127433485350906 0x1f3415f82d5051a 0x198c1ad8769068e 0x32c19786650c36)) (q (w 0xbd408583488173 0x19943e683590652 0x32c19781271042 0x82437d410b8ed2) (w 0x2e4338810b0cde 0x1d0422540b9865e 0x4be17a83c28217 0xaba146c0cd1241))) (q (q (w 0xa56124859b0412 0x199414a84110655 0xbc444f866b0172 0x33417785c10556) (w 0xdda05cc665051a 0x2e606680b906ba 0x2e42e1804b0509 0xa3625884a48173)) (q (w 0xdaa14ac9150d21 0x9b418742978dfa 0x13a426285930aea 0x19ca136c1ff0402) (w 0x24440f2429b8a86 0xc4c24041e783ce 0x1fc29242ab85ee 0xafe102811a855f)))) (q (q (q (w 0x1a62088c111024d 0x1f1c34d42d5870a 0x95c3e042f78952 0x91414686d084af) (w 0xe6c145823f048e 0xbc4008428b8732 0x3ac0be81870866 0xe641cb80e901ca)) (q (w 0x105a008c1890d8a 0x44471428d85be 0x3a407580e50c46 0x7f43be861c85e3) (w 0xd1e07480e501d6 0x150a095c1fd0255 0x77c1a3867b0516 0x3a407580e50c46))) (q (q (w 0x3942a1862286c3 0x10e21c2c0eb01d2 0x18240578095107e 0x18fc1c2823f04aa) (w 0x77c1a383611172 0x3ac07486270c46 0x2bc0a4434781ca 0xbc42bc86090d8a)) (q (w 0x13409c85a504aa 0x1b041be82490a86 0x188c20a84130a52 0xe6c24f88b90c7e) (w 0x3ac1a38665072a 0x1320a4c0e901ca 0x188c0a480bb0022 0x52607480e501d6))))) (q (q (q (q (w 0xc1e148882d060d 0x23121b0c35d1159 0x2841fd838582ae 0xc1c148828f0692) (w 0xa3e1ca839b093e 0x18fc31180110ed9 0x3ac07480e51172 0x7f418383610c12)) (q (w 0xe541cd849f0292 0x1b12148c3470cca 0x1b0412b84d105e2 0xd4414880bb0826) (w 0xd843048255051e 0x18fc0a481fd060e 0xe6c1ca849f1172 0x39407580e90c46))) (q (q (w 0x1dca0a4c3470cca 0x1b1407788730532 0x7f42b682f1121e 0x14a42a1844b09a2) (w 0xa2c1a38665082a 0x3a431386230cf6 0xa3e0a480e501d6 0xa3c05d801109a1)) (q (w 0x188c0a4867b0516 0xa3e07480eb01ca 0x188c33d828b09a1 0x3940a480eb01d2) (w 0xb1c22e83548523 0x126412b819b0ab6 0xebc36088df083a 0x1dfc4398413041a)))) (q (q (q (w 0x4e41b581fd0a5a 0x1b1420a85290a86 0xa4400882f10176 0x22e42a0863f033a) (w 0x52433d828b051e 0x39431186290716 0xa92008c0e901d6 0x1fc06140e5819a)) (q (w 0x71c33940c38086 0x12a433940e98d02 0x58402f40eb85ee 0x5860fe81f48293) (w 0x1662145c0110e4d 0x443e6428f8022 0x2600880088523 0x227a152c0110b45))) (q (q (w 0x4445342c78022 0xbde00888c685e3 0x15f2011c0110045 0x440dc43078022) (w 0xd1e00887c28373 0x22d21aac0110c85 0x4400643618022 0xd7e008835e801b)) (q (w 0xfa177c01105dd 0x4443e403f8022 0x8600880208717 0xb4a195c0110655) (w 0x215c17f40118022 0x14d4088830b00da 0x3c401680550532 0xc4c48642d380ba))))))) (q (q (q (q (q (q (w 0x66c12b854309a2 0xca417a83408337 0x49c21c8821033a 0x8c0ac40898112) (w 0xdba011c0e7042e 0x4dc33a8689101a 0x31c05083d5025a 0x1bdc2bc84cb0a56)) (q (w 0x9fc13d84ff0a0a 0xdd412f868881cf 0x5bc09687190cea 0x151417540e781ce) (w 0x2394088416f824e 0x95e13e82790d3a 0x91c1b483c1106d 0xbae0a783f884bf))) (q (q (w 0x191a17fc10b064d 0xb7c05e416f82de 0x2f613d827905ae 0x39a009c0130889) (w 0x191c344818900ae 0xcaa073c4110d42 0x39c35182f10512 0x15dc4a340e78822)) (q (w 0x1aa420686030d46 0x9ec1a8835b06ba 0xa26350868904fe 0xcbc13e827905fd) (w 0x1a74208828901ce 0x84c2f340e7882a 0x1aa405e832f07ce 0x15142bc859b1002)))) (q (q (q (w 0xebc2b8856b0ad2 0x9fc13d82790b56 0x2f620786a30d12 0xd6c22183e1045d) (w 0x9fc13d88010d52 0x2f435385570d42 0x1a7c20786a30d42 0x2f60b7841301ce)) (q (w 0x2f413e827f0025 0x2f612288d08027 0x1222073c41502dd 0xe9c07781fb00fe) (w 0x112c410819d0ada 0x39c34f81270026 0x95c32f827f04f2 0x8c08383068027))) (q (q (w 0x26083800881cf 0x132083c1971139 0x84c2fb416f8326 0x23c40168472832f) (w 0x146c41384f503d6 0x194a117c01309c6 0x247212bc5f10a76 0x121434042798406)) (q (w 0x1ba434a866b0dce 0x14c0b5822e84f7 0x25402e8271009a 0xe8415083f282d7) (w 0x8c004422f876a 0x35c3ae862a8013 0x4ac2a1402381a2 0x1a540a885428257))))) (q (q (q (q (w 0x132c0b487a084fb 0x1a0409383a309be 0x1f6a0b4c1510c1e 0x1c4003827f82ca) (w 0x14041c480bb00ee 0x4643cb87a080e3 0xe8c26581a1029a 0x3c425384df04fa)) (q (w 0x1a043618631024e 0xa2600981510c1e 0x2c4050806100e2 0x21fc2f84071815a) (w 0x19ac05081270996 0x15c464407180e2 0x1a0409384cb0f42 0x1c4056860f0162))) (q (q (w 0xbc6007878880e3 0x6743a784230789 0x25440281d109b6 0xbe430786e9049a) (w 0x1c41a4835106ba 0x19ac3598681060a 0xf14123843483a3 0x1ba418281bf0d2a)) (q (w 0xd241a8835b0d02 0x6fe18281d100e2 0x1c1e483dd0611 0x1c4182834f037e) (w 0x10543c441d18016 0xf240e88309070e 0x1c418281bf000e 0xd7445041bf8016)))) (q (q (q (w 0x49c0e8c4cb0692 0xa22126c07b00e2 0x15c27a42898936 0x2ec17fc1270996) (w 0x14642a14313828e 0x19ac0df84eb047e 0x93434a81bb036e 0x1e040dd866b0626)) (q (w 0x934038807b0016 0x6ec17841b78d66 0x214c26c424d8016 0x4c1b5873b0f22) (w 0x49c26584d285e3 0x2ec2fd87808627 0x2e038800b0626 0x132c35985fb04ad))) (q (q (w 0x232212bc071024e 0x25419687b905fe 0xbd412b824d0cd6 0x49c410800b0d66) (w 0x1b72005c1b700e2 0xbd40e841b786fa 0x45a0e8c199024e 0x15421e81178982)) (q (w 0xcdc19c86fd0152 0xdac078805d0222 0x18c436a87b90a6a 0x93600980870d86) (w 0x2a402a8437022d 0x74419b83390dfa 0xdac078805d0222 0x1b543dc824d0a6a)))))) (q (q (q (q (q (w 0x1c4361863100c2 0x21c0df800b0d02 0x105400985f10d66 0x17c404383190176) (w 0x4c3c7400b8d66 0x45e009859e80e3 0xa0dfc0130975 0x4c26040038026)) (q (w 0x93600984c283a3 0x12d212bc0130a79 0x4c25c42ff8026 0xc9e009862c8627) (w 0x18da079c01301e5 0x4c47943298026 0xd0600988fe8657 0x246a1bac013124d))) (q (q (w 0x4c05543958026 0xe5e00983d68157 0x14721ccc01309cd 0x4c116439b8026) (w 0xba600982e8845b 0xb62171c01305c5 0x4c09d42d98026 0xe8e00985888277)) (q (w 0x602023c013008d 0x4c0c241818026 0x92e009824a830b 0xe2a009c01305a5) (w 0x7f413b40118022 0x896112842a85a7 0x132c2998507018e 0x137a1c5c12704e2)))) (q (q (q (w 0x121437043a7814a 0x1b8c33486930cfe 0xf0640c86e0876b 0xeea14bc297116d) (w 0x13442c3811f0482 0x47e12483ab009a 0x1a4434a83330b8d 0xeee29d85e28757)) (q (w 0x13412982110979 0x924295864b09a2 0xf5e04385b8878b 0xe621eec3690bb1) (w 0x5a21f3c2990e6a 0x114409741698936 0x1632097c6f91066 0xcc11542b5856a))) (q (q (w 0x78c078422b8452 0xbc09f43f9894e 0x104e3e78692827f 0x46a211c299097d) (w 0x10ae0d6820b0396 0x9c204cc3130131 0xaa430a43138736 0x18e03186ee8553)) (q (w 0x3a20bdc17b0175 0x10d6101854f0592 0xada189c1890625 0xc9a0dfc1bf0a7e) (w 0x6423e42b780aa 0xd429b4019802e 0x50c05d43278066 0x10de19380c68287))))) (q (q (q (q (w 0x22221ec3010a11 0x74427b40898406 0x1e604a8078889f 0x14b4124852b04bd) (w 0x3440b9425f8272 0x91c0cd445d81a6 0x118623081e688e7 0xe061c0824d0acd)) (q (w 0xc6e0b9831b02e1 0x150a241c4dd0d95 0x55c464448581d6 0x1266472866a8913) (w 0x126e1c78391083d 0xd941b682c706ed 0x12a602b838a893f 0x1182258c375008d))) (q (q (w 0x12d612182410322 0x644028805505d1 0x12e6171805d031a 0x24c1ca820d0c9d) (w 0xc640ab838b0a86 0x206434344bb80ae 0xd441ae835b01d6 0x17f41228280897f)) (q (w 0x130e458863a8983 0x2dc26cc1a90731 0x1214078805d0872 0x2d404a84bf0986) (w 0x149a242c61f0cb6 0xd741ad872501d6 0x113c08144bf86a2 0x2f2227c1130036)))) (q (q (q (w 0x1a143378613034e 0x136e02b83128987 0x1e4225ac4b5057d 0x2a40538719089e) (w 0x2fc24480570632 0x141c310839d03be 0x4cc11440bf84e2 0xcac27b8102889f)) (q (w 0xe2c26880530682 0x122438f82f08913 0x122609b8211041a 0x29412283f90a61) (w 0x98a26ec2490a56 0x5ae32d80b502d6 0x139e068816d0c61 0xade02e82b701e1))) (q (q (w 0xadc048808b0499 0x18e426d86e68123 0x136c34044eb8d96 0xef227bc6790c3e) (w 0xdcc16f8319064a 0xe543274325865e 0x15c063822508ba 0x18ec10683190126)) (q (w 0xd6c13183250906 0x132c124859b0a56 0x13ac1388507024e 0x103420a80bb09ee) (w 0x122400d8790864b 0x9436186dd06d2 0x89422e80a70312 0xc9418c8057018e)))))))) (q (q (q (q (q (q (q (w 0x105405d84eb09ee 0x14ac2658507081a 0xe74124812704e2 0x1a4a012c41103be) (w 0x10440128673017e 0x136205fc281004b 0x10e402e80f10c3e 0x82447280b70aa6)) (q (w 0x121413142258172 0x9413884cd0986 0x105647284b8877b 0x91426085f90c0e) (w 0x103405f8151077a 0x2fe0128225004a 0x6c2112c8e5049d 0x142c0f381010002))) (q (q (w 0x94c0c884bd09da 0x11a415f82610c96 0x196c05a816b0d0e 0xe7433c861f0d0a) (w 0x9ec22584c7017e 0x9420682490a56 0x19c1164001864a 0x2014331861b0392)) (q (w 0x46405284dd017a 0x3ac2a184d107a6 0x9c426681270996 0x18c1028224816b) (w 0xed400080b50172 0xc94124852b04f6 0x60128411081a 0x69c031c8e50809)))) (q (q (q (w 0x2d6012865d0ce6 0x197205fc8f50bc9 0x405a406380c6 0x406066849e816b) (w 0x171c02584f504c5 0x19cc05f86010202 0x209c13140bf8cba 0x4063398601014a)) (q (w 0x89c2b380ed1231 0x239403180f1056e 0xd12031c65d0c42 0x2842b3834b01da) (w 0x1a6a0b5c0f1056e 0x1a5405a80bf00c6 0x1a4c09384cb081a 0x10441ce80010ce6))) (q (q (w 0x9141d34001804a 0x29448f834a804b 0x249405d40638142 0x81427c84b4816b) (w 0x18ac33381a708d2 0x92429586d50d76 0x12f205fc44b098e 0xfac1e841b1872a)) (q (w 0x3cc17841e78266 0x133c05480a70342 0x1b2c05d86ad0a92 0x652112c6e10c72) (w 0x14da113c4bd0962 0xc3c11083d10e3a 0x90c26285830b2e 0x93e22585910482))))) (q (q (q (q (w 0x68411680a105f1 0x120422082f50356 0x112c2c886390d96 0x4cc0a983d084c3) (w 0x9ec207822484f7 0x1b2c08a824f09a2 0x1b841be84190c72 0x102c225856d0db2)) (q (w 0x44c14b42f18d0a 0x150c026824f023a 0x15e4178832586fa 0x106420586e10272) (w 0x436c86390d96 0x21c02342f18d0a 0x3342fa85d704c6 0xb7c1d98377097a))) (q (q (w 0x128c1f08407083e 0x90c135861306da 0x1b2c11f82450482 0x23121a2c6850c72) (w 0x9242c383450e8e 0x1f421a2c1270996 0x1f406684a10fca 0x8fc2eb861306da)) (q (w 0xd142a1816f0a62 0xd16124852b0d0a 0x14dc00a803103a1 0x88c11080f1018e) (w 0x3842cb830f0356 0x132c1208243098a 0xc62258591024e 0x8b43ff82b100c5)))) (q (q (q (w 0x165c18781ab0876 0x134413081cf083a 0x18e436581150062 0x112c2c8856d0dde) (w 0x644018422186fa 0xdf41108543009a 0x4e42bc83450dc2 0x1a1437782f10dce)) (q (w 0x436586390db2 0x74402280c68443 0x11c04180810276 0x11e07084bd032a) (w 0x1764040c32f01c9 0x3960cb85428107 0x98a0cac8e511b5 0x132c20780bb0776))) (q (q (w 0x11bc2a14197824e 0x11e400d85348447 0xa6423e83a101fe 0x139413184f306fa) (w 0x15b42f785eb0bba 0x40b285ed0896 0x98425480ba84c3 0x814109821104d6)) (q (w 0x1d32130c2430482 0x181c178c37d026e 0xd16306860b0bf2 0x173c2de85cb05e1) (w 0xd141b683f70ba2 0x103c05d81870306 0x9041218261009a 0x102c20c8221048a)))))) (q (q (q (q (q (w 0x65c00081390af2 0x2f40d5822c830f 0x17bc2f585dd014a 0x83413884cd00e6) (w 0x2f62a182110426 0xfdc20781f10175 0x134410980bd06da 0x8840cb81870a86)) (q (w 0xbd417c40bd8816 0x22bc13783d4830f 0x17dc05d8863041e 0x10641208243081e) (w 0x15e4371863d0d0e 0x1b8c1be80e50272 0x420580bd0db6 0x55415340bd8442))) (q (q (w 0x844135831d084a 0x1fba0cbc3af041a 0x8fc23784ef08a2 0x9242cd80bd0446) (w 0x65c2f641ab8002 0x84c2f885eb0bba 0x76c131420f8796 0x88e30585ed06da)) (q (w 0x9860a8870d1189 0x17c41db87bf008d 0xfd403e86310d86 0x18ec228832f1262) (w 0x88c130836d0942 0x132c124859b0a56 0x904122823f024e 0x161c107804d0486)))) (q (q (q (w 0x4fc3d0420f8492 0x4fe09384cb004a 0xddc111c3e10519 0xdb403e80cd08c6) (w 0x6342dc813f00e6 0x17b41d781930312 0x9242c385f10bd6 0x13441088213041a)) (q (w 0x8841e5820f0a86 0x1f60d58001017a 0xf9425281170a25 0x98c070836d07c2) (w 0x17742f68073063a 0x9ac2f785f10bd6 0x9242c382130422 0x90c1208245047e))) (q (q (w 0x83e00f88c080e7 0x15641be84e50742 0x181c1d7870d0322 0x5443b7860d0bf2) (w 0xfe066803e82a3 0x1efc2e9818f008d 0x18c436185f1007e 0xfe01f85ce831f)) (q (w 0x11441b982230949 0xebc2168931065e 0xdb40c7816f007e 0x161c295819502a2) (w 0x49c26582490b36 0x8fc225856d098e 0x1341218241048a 0x83c2d5403f80e6))))) (q (q (q (q (w 0x156413d818909ca 0x17ac2ee85ed06fa 0x84c10885ef0be2 0x150c26882bf041a) (w 0x8840d5807d007e 0x15b4124852b017a 0x409c85790896 0x10a40b78082807f)) (q (w 0x9242c380eb032e 0x1ba431e86cf0db6 0x411080e50796 0x3fa039c0bd007e) (w 0x12f4279839502ae 0x1b3c102821109ca 0x90c120801f0c7a 0xf9420b407d8d0e))) (q (q (w 0xa8412b408381b6 0x10a4498841d0622 0x166c120807d009a 0x18f436786870492) (w 0x1b8c1be85ab0ab2 0x1ba4225856d0db6 0x8440c688d880fb 0x134415f8747041a)) (q (w 0x7c041807d0a86 0x1b8c1be85590b56 0x18f437488bf00e6 0x15e401f86db0d9e) (w 0x4e429585870ada 0x88400082490896 0x82c023401f817a 0x8940b285f50232)))) (q (q (q (w 0x132c295857904f6 0x9241be81390a86 0x1b841238825024e 0x1b2c31c86d90d0a) (w 0x102c20c801f0002 0xfa4161809c807f 0xfd4129830b0652 0x192c23785430df6)) (q (w 0x1204295859b0af2 0x19fc0ad82490272 0x11e229861f0cfa 0x98c11782ab04ad) (w 0x17742f6837d098a 0x15b4124859b0bde 0xe4416581530896 0x46410682130842))) (q (q (w 0x20942a188190b4a 0x11c12384530492 0x7c000840b007e 0x4ec02a805c807f) (w 0x1b2c13187f1010e 0x92429586850c72 0x91c2fa85430232 0x1b9c3428825031a)) (q (w 0x11e37385b50996 0xebc2cd846f07e9 0x114c33e86810492 0x38408b826280e7) (w 0x17c42ee85ed0df2 0x10841c882cb02a6 0x169408c820d0426 0x20942a188190b36))))))) (q (q (q (q (q (q (w 0x1cc12384530492 0x7c000803f008e 0x19c0d0822c803f 0xa4a01fc0f1094e) (w 0x98a023c7d31092 0xbd42f28073821a 0x1a6405084bf0692 0x49c41082490b4a)) (q (w 0x17943f8826280fb 0x7c03e81270996 0xb1c3f2856e803f 0x178a03ec36d019a) (w 0x1a141ad826303b6 0x23bc36c40838d0e 0x2f647181270a8a 0x1b9c03e83330bad))) (q (q (w 0x98c0938545017a 0x184c15889130602 0x28436c86ef00c6 0x24ac0934063814a) (w 0xd2c15888e30bda 0xbd4131810d06b6 0x2084050800105f2 0xbd403940bd824e)) (q (w 0x18541ae85f70692 0x208405280bd00e7 0x2840418063024e 0x17b205ec001003e) (w 0x1f42dc85f10666 0xc042a2800104ce 0xbd400f8263021a 0x49c41080a105f2)))) (q (q (q (w 0x400f808300c6 0x304009407d817a 0x1f403940bd8846 0x29403181271042) (w 0x28400f80010106 0x1ce168880e80c7 0x3c203ec15711c5 0xacc12b408391ce)) (q (w 0xb1c16b85d10b96 0xcd4198837305be 0x93414c8833065e 0x8c42380510bda) (w 0x21542e94051818e 0xc8c3fa809f025e 0x211c02885ed05ea 0x23404380c7002a))) (q (q (w 0x17d41b2835b070e 0x166c1c283870a02 0x15b441085450492 0x21c09384cb0896) (w 0x56078807d04c6 0x54078885904c5 0x15cc031801f0002 0x16c05d401580c6)) (q (w 0xd4412a827280a3 0x24c1a582ff0156 0x4c158803500ca 0x9242d2852b017a) (w 0x7c00a82630142 0x433e861f0cf2 0xbfc32c83c480b7 0x14ac325804f0682))))) (q (q (q (q (w 0x16c041404f8492 0xb0401a81be80b7 0x2f2031c21b05ba 0xd741a5807d8562) (w 0x28431c86d90c26 0x17b2041c0a504c6 0x112c2b680230026 0xe4c1c88420813f)) (q (w 0x27c38b82748157 0x7f413884cd0232 0xd740b540bd8a86 0x4c3bb86d501b7) (w 0x396225856d0046 0x6d425e814b0549 0x7e40fb8395020a 0x2f4072807f0126))) (q (q (w 0x8c25d80bb081e 0x112c2b688250232 0x8340fe81390af2 0x169405585430426) (w 0x98c04182470492 0x5402d801f0002 0x53405581ae8107 0x4642d2808d0392)) (q (w 0x150c07884a709be 0x20c13188250492 0x7c0ef805b048e 0x3d41324083802a) (w 0x10e4263825300d6 0xa02046c44b0a86 0x54041805b048e 0xd2c03e8262802b)))) (q (q (q (w 0x284052860106ba 0x4a02dc6730c42 0x1a443108263112e 0x56000801f002a) (w 0x7e100819104ed 0x4a03ec055126d 0x239c009408391d2 0x97c37140bd84c6)) (q (w 0x1ebc36d40e58d7e 0x14c12182e881eb 0x151c18987470152 0x3fe124852b003e) (w 0xbd440786190939 0x416220844508a2 0x35c31789190c79 0x5340d8410d81a6))) (q (q (w 0x1ebc27d820103fe 0x1ba4171824706d2 0x92429586310d86 0x69c09384cb00fa) (w 0x98c3b48012822f 0x2842b9412f8c36 0x54606b83808277 0x7ac0f481c9072d)) (q (w 0x32401680f900a6 0x316271851b018a 0x16ea0a9c01304c5 0x49c26580f110a2) (w 0x22bc0c287a882d7 0x12540e1836682df 0x51e0a380ba830b 0x2ea084c1090175)))))) (q (q (q (q (q (w 0x5e405d4145828a 0x5de0bb80ba82f3 0x2ea02cc0590175 0xe2405d417582ea) (w 0x65e23d80ba831f 0x2ea0d0c4970175 0x6e405d41ab8862 0x6d60b28516835f)) (q (w 0x2ea071c0e30175 0x5941d441b987b2 0x3e00780ba82cb 0x2ea0dfc42f0175) (w 0x1d2405d41c3869a 0x7060e080ba83b7 0x236a05dc1070175 0x25c19541078916))) (q (q (w 0x1c1c0f5808f01a6 0xbc175408f81f2 0x187c33e83df0e0e 0x23c315837e805f) (w 0x73401781a70486 0x6243a3801f038e 0x146c28382490a56 0xbe225859104e2)) (q (w 0x23e1c9838d0881 0x209c08880a1030d 0xa6413884e3012a 0x3440d840978cfa) (w 0x13d403c8827002e 0x1e61f0810e802f 0x19cc087c4350bc5 0x3e447281ea830f)))) (q (q (q (w 0x6c6138851b0d22 0xf2c0ef802f0195 0x1644047848f08ee 0x7aa017c0150896) (w 0x6c401789590932 0x146c0ef8187034e 0xa52017c8c504e2 0xdb41d6827d038e)) (q (w 0x135c090852f03fa 0x74c1b8837b0522 0x112c2b6802f079e 0xbe00a81df118a) (w 0x924295893912ad 0x61e06682ee8243 0x237c30080cb0756 0x151433981a703be))) (q (q (w 0xbc34d86950b6a 0x6c600a8271099a 0x1454075854f0bc5 0xa2c1a88272839b) (w 0x28405182ff04aa 0x13d4413802d07ce 0x169403e81cd0196 0x92426588210a56)) (q (w 0x19f434386810b6a 0x28e0ef861f0cf2 0x1ba20e6c1b1005e 0x23c12f863d082a) (w 0x7340d3844b0b22 0x6c60d8802f0796 0x6c40e6c8e50631 0x169405584b88363))))) (q (q (q (q (w 0x1fda0e9c2470492 0x1b5403e82b702a2 0x138c1fc80a903a6 0x78406a844b0ada) (w 0x7fc13a81a503c6 0x209408c8271099a 0x1694055852b06d2 0x32a03ec2470492)) (q (w 0x6c40ef87690026 0x1a4206ac67d0c3e 0x12e4374405b80b6 0x16c03e863d0d9e) (w 0xf2c0ef876901e2 0x6c4017801508ee 0xbe20581cd01aa 0x17dc10182c90965))) (q (q (w 0xba02dc2490a56 0x344230402f8822 0x221412182410226 0x9c428d8543009a) (w 0x69c2258591011e 0x1334170858480fb 0x34612385330a36 0x25e0ef80970195)) (q (w 0x4f206ac2511025 0xa6c26881ff031a 0x13f4400803701aa 0x1a0400f80970d0e) (w 0x19f40ad867f0ce6 0x15e4124852b0cf2 0x105201bc02f0272 0x112c2c881a7011e)))) (q (q (q (w 0x44e01787d301ae 0x44c08cc1b70da9 0x112c2c8835b020a 0x44e01b81a7005e) (w 0x79c22d80170195 0x146c27181df00b6 0x23c09c857904e2 0x69c22585910882)) (q (w 0xec4394413d803e 0xacc048825705b2 0x157c40082b508b2 0x1a6c34a86930fa6) (w 0x15e40ef86210d22 0x16440d3808f0272 0xcf425c40918896 0x23c0ef80d70232))) (q (q (w 0x35e2258591034e 0x35c124852b0279 0x24408b809101ca 0xde0898037005e) (w 0x1c427481a90ac9 0xc6c0b6814f0032 0xebc1d9836f03fe 0x19cc34080e901f2)) (q (w 0x19f40ad855d0cfe 0x14ac0ef861f0cf2 0x15b413885070492 0xdc017844b0b22) (w 0x76420d88ae8033 0x1a5434987d30ac2 0x17ba048c1df0d22 0x14ac36e83ff005e))))))))) (q (q (q (q (q (q (q (q (w 0xdc00c80910492 0x112c2b681390af2 0x35e01782710a0e 0x3e40ec826b1109) (w 0xbb2074c1a7099e 0x1dbc0c481c70f6a 0x90c07486d5017e 0x133c273823f0482)) (q (w 0x69c04880d7026e 0x9242c381df0032 0x15b4138851b0a0e 0xbc09c85790896) (w 0x19ca00cc48f006e 0x15b413885070122 0xbc09c85790896 0x640518091806e))) (q (q (w 0xbc09086dc8147 0x28c00c8091006e 0x4dc07480f4817f 0x28c05f80d7834e) (w 0x146c01b80910032 0x232400cc2710a0e 0x1284228803c806f 0x1a6c11f860106c6)) (q (w 0x4dc2a384cf014a 0x1a5434981a70302 0xdc33986210d1a 0x3fc371403d805e) (w 0x69c047810d1272 0x1b72048c44b0b22 0xda051c6e90496 0x139a05fc03d021e)))) (q (q (q (w 0x3fc1bf40f581a6 0x1c343a381ff0486 0x11dc124852b003e 0x16440d3808f091e) (w 0x221c08240ff8896 0x2a405382410486 0x151c267836d127a 0x3fc36e81690f4e)) (q (w 0x146c1ce80bf034e 0x64000844b0b22 0x9c4283803d01ea 0x28a000c037005e) (w 0x2fc0d3808f0122 0x141c01e80f50002 0xdc225859104e2 0x14840c24001805e))) (q (q (w 0x401781df092a 0x178a01bc18f0033 0x8419780cb0112 0x77c00a8019070e) (w 0x66339802f0002 0x19f406580950025 0x86000861f03be 0xf44413803501a9)) (q (w 0xe7407680cb1002 0x49c26583e30042 0x159c0ef81390af2 0x5423b819b1096) (w 0x187c33c867f0002 0xbc124852b003e 0x6434386810ce6 0x14c045832a803f))))) (q (q (q (q (w 0x3140ff82010a0e 0x1d1c138831301f2 0x19e430f867d038e 0xbb2010c6730312) (w 0x9240ff82530b0e 0x13e40c481c70e8e 0x1a1c1f18021073a 0x187c000801f0032)) (q (w 0x1a04339802f0cfe 0x7e01b80148033 0x8613884e30201 0xd8406580cd0755) (w 0x8447280f10142 0xd6093854503be 0x6401088e501b5 0x1a6c34986950c42))) (q (q (w 0xbc09c85790002 0x8600f8035073a 0x17bc2f885dd08e5 0x16c12382790156) (w 0x5423b82490b4a 0x400c8021003e 0x1852000c1cd005e 0x1834307860708e6)) (q (w 0x7e47180008033 0x86098817f0e0d 0xdf4127844f04d9 0x15e42b68271099a) (w 0x16440d3808f0272 0x5ba01ac2010896 0x1a443e9813701f2 0x15e42b686210d26)))) (q (q (q (w 0x16440d3808f0272 0x3a42f740378896 0x80c138851b0a0e 0x652044c5ed007b) (w 0x22e04b82710a36 0x4cc2aa81550451 0xc3c08a859309d2 0x48c34887d3039e)) (q (w 0x9c426686210d26 0x112c2c8808f0ada 0x80c044801e8123 0x25c0d3808b0122) (w 0x5423b848f005e 0x12540eb81848113 0x77c1c3808906b6 0x42068015005e))) (q (q (w 0x1a6446b81228113 0x138c02284368117 0x6a421c404584e2 0x24ec07e81d106ea) (w 0x212c07084bd0aea 0x14ac08d825104a6 0x246225856d0492 0x152c07880a705f9)) (q (w 0x85400b80e1010a 0x79c2228107022a 0x1f4c34d845908b6 0x188434981230d22) (w 0x15b4138851b09c6 0x23c23b81390af2 0x5e2258591034e 0xd631e80350db5)))))) (q (q (q (q (q (w 0xda403e863d0649 0x4e42bc82490a56 0x112c2c881a7011e 0x133c24888ae80fb) (w 0x1a4c09187d3006e 0xde0d381390af2 0x1b8c369803d01a1 0x22a01bc03701ae)) (q (w 0x22433981a7002e 0x1140484017805e 0x4406685c50926 0x420c811b01d6) (w 0x19e430f82490a56 0x224343802f0cfe 0x5c2a8801508ee 0x4633e802f02b6))) (q (q (w 0x8ac069814d044d 0xd412387af104a 0x11dc03e81ff0402 0x13342718419002a) (w 0x5c072800104e2 0x164400881a7011e 0x5e01780890896 0x146c28380370021)) (q (w 0x5c017808904e2 0x9440c182068023 0x46c02681e503d2 0x9c428d82490a56) (w 0x7c07c80210aa2 0x19fc339867d0d0e 0x141c008861f0cf2 0x5e017808904e2)))) (q (q (q (w 0x188434888e502a5 0x27c065401f8022 0x9e400881df11ca 0x7c044805b002e) (w 0x6000840d002e 0x4fa008c115007d 0x150c0a681910392 0x91401284d1094e)) (q (w 0x2940954017814a 0x863d085da803f 0x91437e837d0021 0x14ac00b80a50a62) (w 0x199c12485fd06d6 0x196c30d86630172 0x1832008c0010cba 0x180200bc6bf002e))) (q (q (w 0x21c44785350102 0x9633983ab0bca 0x21bc07582730d0d 0xff405b82ff05f2) (w 0xb402a833705ea 0x14d408880a107ce 0x239c2f180f100ba 0x187c33c82990e6a)) (q (w 0x14cc1b5872d04c6 0x208412485a504e2 0xbe4075402d824e 0x7ec0fe80770a86) (w 0xbe23281f90a06 0x7f42a183690061 0x1fc29a832f091a 0xe3c1d683b3005e))))) (q (q (q (q (w 0xa6423e83a101de 0x61c00b837d0046 0x14cc1b586fd08ee 0x5e00888c504e2) (w 0x2b40fe891307b9 0x3bc23281f90a06 0xa6419985d108fa 0x9c4299836b0e5a)) (q (w 0x1fec17c84268063 0x3c419782f50142 0xc403f85350222 0x17441be83a1075a) (w 0xdac37e872d0666 0x1fc0b540318532 0x11f40778031005e 0x5c14c83330ba2))) (q (q (w 0x1cb41318025005a 0x231413884e306d6 0x1ff2008c0150022 0xa8c08f4017830e) (w 0x12c17282cf03de 0x18ac00b85cf0326 0x11dc00886910cfa 0x138c1b5872d0efe)) (q (w 0x174a008c01504e2 0x3bc0c384650812 0x1ee439a847d0512 0x2c46286dd04c6) (w 0x138c000866b0daa 0x44093882104e2 0x40974011802a 0xb61ad81288003)))) (q (q (q (w 0xb4075801f0031 0x40c38023017a 0x98c01286fd08ee 0x9c4271836b0e5a) (w 0xccc1eb80128003 0x4011836b0e5a 0x63c131836b0dfa 0x60088015118a)) (q (w 0xd6c22180790b9d 0x1dfc27186db002e 0x1a441b5827108e6 0x11dc35d862b0cfa) (w 0x4240fa4013802a 0x231400986d2802f 0x98a000c0110002 0x431886d50106))) (q (q (w 0x1e8430040018022 0x136a008c67300ae 0x660c480138936 0x7e348802504c5) (w 0x13dc0c3818b0951 0x640b440238002 0x132c00f80f50046 0x49c3bf873b0e5a)) (q (w 0x6000801506d6 0x104420940199192 0x4008818705f6 0xdac39d81270996) (w 0x4a000c019002a 0x1dfc000818901ea 0x600c836b0e76 0x15c0b481870991))))))) (q (q (q (q (q (q (w 0x6400a800104e2 0x14ec02b80208003 0x647180008023 0x14ec1c5818703e1) (w 0x49c26580570022 0x49c26584d50776 0x61318001002a 0x1b6c37188bb08f9)) (q (w 0x4e10f80008023 0x5636c84fd0ddd 0x1b8c1df87930a99 0x9242cd86690dc2) (w 0x5600a86e68033 0x8f40cb81c50f01 0x200fc0010e02 0x96c00040218366))) (q (q (w 0x9612c80008047 0x2016c1470001 0x2cc000402f8792 0xd605880008063) (w 0x201bc0af0001 0x8cc000403d846a 0x11611b8000807f 0x2025c23b0001)) (q (w 0x8f4000404d8472 0x16e009814080ab 0x203bc0130359 0x50c0004079837a) (w 0x2060a2800080fb 0x2041c1bb0001 0x97400040858462 0x2262238000810f)))) (q (q (q (w 0x2048c3830001 0x65c000409788ce 0x28e0098870813f 0xe62052c2f70001) (w 0x144400040a78026 0x2ae0d580008153 0x2056c2bb0001 0x115400040af835e)) (q (w 0x2ce0da80008163 0x205bc51f0001 0xd5400040bd874a 0x3160dc8000817f) (w 0x2066c1650001 0x6fc000400f801e 0x34e0ac800081a3 0x203ac0750001))) (q (q (w 0xec00040d588ea 0x35e00983a28077 0x206dc1c30001 0x70400040e183b6) (w 0x3a645e800081cb 0x2073c0e70001 0x4c21540018012 0x4e009808c8013)) (q (w 0x38401783050611 0x209c04a8012811b 0x1b5437386e908fe 0x19ac31886c30d2a) (w 0xb9a009c27109c6 0xd0c18f40eb8e46 0x10c05a40ed807e 0x138c04a84f503d6))))) (q (q (q (q (w 0xc840bd40958a36 0x9c427180f6816b 0x5f413b808a81eb 0x14ac07a817b016a) (w 0x117c069408b8492 0x49406940b58432 0x19c4467843e81ef 0x4d436c40f982be)) (q (w 0x199c27e867081fb 0x2140ee81a081ff 0x1f407380e0810b 0x94043830681cf) (w 0x20a42244025817e 0x52043c35b0a46 0x238c16a8019057e 0xcbc11f808701f2))) (q (q (w 0x20842c884af009a 0xbd403d83030a56 0x1e0412481270896 0x27c096802d01c2) (w 0x231400f40158196 0xb418b4015802a 0x27c00a800701aa 0xd5c1808348802b)) (q (w 0xb6040808c8033 0x2b42b188e3101d 0x12ba03dc35b05f2 0x9c441080950b82) (w 0x10e2043c0cb024e 0x38c05c82090ed2 0x24406e807b033a 0x23141c3802d00aa)))) (q (q (q (w 0x21a046c01501ca 0x67417a808d02ee 0x23141c3802d00aa 0x1ec0ee83c3002a) (w 0xb4048805501ba 0x23141c3801901ca 0x2084257407b802a 0xb341b98127065e)) (q (w 0xbd41ad834b057a 0x252c1b940878f02 0x252432e408d8696 0x4c06484f5095a) (w 0x49c26582490b0e 0x44410288488027 0x4c0cf80c11072 0x32c25b82710a36))) (q (q (w 0x1b64075866e8027 0x17a009c0cb0026 0x1040158013058e 0x2341ae8359068e) (w 0x49c41084af065e 0x1e0417a80cb0032 0x2bc026819d000a 0x238c042817902ea)) (q (w 0x32c00c807d010e 0x54462807b000a 0x1274039834a8027 0xb6a00ac35b11c6) (w 0x49c41084af0672 0x36c025823f0196 0x143c082f50026 0xd4a009c8c500f6)))))) (q (q (q (q (q (w 0x3fc335401983ba 0x64022402b8cd2 0x4e09d80128033 0x13624a80ed06cd) (w 0x17e19784af0195 0xa6405389470da5 0x18400588491176 0x3240658317065a)) (q (w 0x132c3a788e501e2 0xd4409c858f1252 0x7c096835b0056 0x1e0417a805f011a) (w 0x231404f81271042 0x52005c13b11c6 0x63c46283cf009a 0xbcc20183ec803f))) (q (q (w 0xd2c04682cd01a2 0xae46288e30692 0x20401c80e301c9 0x100c1a78781000a) (w 0xd1c05882ad090e 0x2314163802b06ba 0x7c0c7843d012e 0xc1c0208026800b)) (q (w 0x1f4040802d02ea 0xa40a44027831e 0x12c071826910be 0xba013c0b1004e) (w 0x2c4013805900a2 0xd741ac8347019e 0x25c002837306f2 0x4c005818f003e)))) (q (q (q (w 0xbd4085805e800b 0x4c00282910f92 0x7b409240058276 0xaf418a85b68017) (w 0x1e041ad834b011a 0xcfc04640138102 0x251c1e0401f868e 0xfec1a884e10022)) (q (w 0x94154801f050e 0x7f40f980ef08be 0x9242d2800f0a86 0x38418180bd01d2) (w 0x8fc16a80810f02 0xb400980050156 0x2a200fc8c5070e 0x4c00f8007062e))) (q (q (w 0x23141c380050102 0xbe42b18014800f 0x17dc0d185ee8027 0x4c16a85430426) (w 0x36c0258055047e 0x3c4628007016e 0x5842a14007800a 0x5608480d88027)) (q (w 0x29410b80c503ed 0x2d403e80e7060e 0x2c0bd401f800a 0x57425583170072) (w 0x15404180a50076 0x7c05b80b50096 0x238c4628005000e 0x2e0238698800f))))) (q (q (q (q (w 0x424078807f03f5 0xf4050803501c2 0xb4a00fc005000e 0x5c2ef402582fa) (w 0x8fc005811b03fa 0x9c4299801f008a 0x2314002836b0dfa 0x2e0038031006a)) (q (w 0x2c010803f08e1 0x1446280070076 0x9e06f8088802f 0x11ac013845f0019) (w 0x2841c3803b002e 0x5e4628005000e 0x7f4013c88901e1 0x5ea014c1090116))) (q (q (w 0x9c42998027004a 0x49c26580c70086 0xa401880e8804b 0xfc010801f0142) (w 0x2314005819d000e 0x113400c400b800a 0x1400b800b00f2 0x2e00f88c5070e)) (q (w 0x8c311800d0025 0x3601d8045047e 0x32005c8e30015 0x5740bd400d816a) (w 0x7540fd82690186 0xdc01a8031002a 0x2c00f800d000e 0x11400281270996)))) (q (q (q (w 0xf6c2e3400d803e 0x940be86930d36 0x3a405d80f502f6 0x231400780a10062) (w 0x3dc0f68007003e 0x1e405a80a50076 0x238c00680050016 0x2422040059192)) (q (w 0xc04c84570a1a 0xbfc49a400380e2 0x155429b80fb058a 0x1e1b5873b02e6) (w 0x206421082cb07dd 0x2603780d70396 0x2407d801d08f9 0x132c02e80c7064e))) (q (q (w 0x164422085a5024e 0xdac37e822f0896 0x872004c2490b36 0x74151811d049a) (w 0x2e23e829702e2 0x3614280570009 0xc62007c07102e5 0x4e02b8271055e)) (q (w 0x132c04d40158312 0x134a00bc005024e 0x49c2658017002a 0xdca00ac005001a) (w 0x86c15882df0572 0x24240401791de 0x6620680148013 0xc9c00381670015)))))))) (q (q (q (q (q (w 0x141c22e806506fa 0x864069401f84e2 0x2c01082a501de 0x1fc032832704fe) (w 0x9c418c81570a0e 0x188434986910fa6 0x8e02b800108ee 0xd7c14784010865)) (q (w 0xa9410c83c712a6 0x5f403f827f0042 0x400280130632 0x102c20c80230076) (w 0x5400680050076 0x40c00740018032 0x3e0c1864f09da 0x7ec22d819d0245))) (q (q (w 0x19400580ef01e6 0x55c283807f064e 0x8c0a582710632 0x1a4c34887d30d36) (w 0x15c23b86210d1a 0xd2419d80b28043 0x142058163053e 0xa6404980628047)) (q (w 0x19409385450d62 0x141c22e831902ae 0x96002805704e2 0x59c2a184910aa9) (w 0x7ec0fe819d0882 0xc9c00580ef01a6 0x8c012837d003e 0x284032817f08ba)))) (q (q (q (w 0x4c283859100fe 0x9c4225831902ae 0x102c010805708ee 0x6400080050832) (w 0x1102000c015001a 0x1dc4768173079a 0x3c285801d0036 0x16c0b9400f8c9e)) (q (w 0x49c2a2800e8027 0x141c22e844b0b22 0x1e62007c05704e2 0x14c027806d00d6) (w 0x112c2c880f100ba 0x19c03481988037 0xd6c00b868a803b 0x1434d81270a8a))) (q (q (w 0x1f4c00440178d22 0x5c229840b0d26 0x188434686910d32 0x5400681df00ae) (w 0x5e0008019000a 0x7a010c40b0029 0x1b8436c839b02fe 0x11740ab83190d96)) (q (w 0x7e138850700ae 0xc54158804906e5 0xbe41ad85230956 0x49c2a280cd0772) (w 0x140ab80a100ae 0x4414e80028047 0xc9c003816708fa 0xe6c1be817f0306))))) (q (q (q (q (w 0x8c36d86cf0dc6 0x55c22e8065003e 0x10640ef80570632 0x164413885070a66) (w 0x3401080050896 0x5c0008019002a 0xc341f8809c8007 0x1dc3cc82fd0506)) (q (w 0x1964327854b0a16 0x11741cd817f0306 0x1e299864b0a0e 0x193c07984f10025) (w 0x141c22e839b02fe 0xc8c1cf83f28023 0x5cc03b87990882 0x193c019850b000e))) (q (q (w 0x132c063839b0022 0x9242cd8507024e 0x14cc325844b0b22 0x1e00d801d04e2) (w 0x143c22080a30a85 0x3cc0e8845b04a2 0xc9c0bf800b01f6 0x1b8436c80fd0736)) (q (w 0x117422585910d96 0x194138850700ae 0xe6a005c31902ae 0x117435d86d3001e) (w 0x194138850700ae 0x22007c31902ae 0x141c22e800706fa 0x35a003c45304e2)))) (q (q (w 0x23c45b832701f6 0x1c1c7838d0d7e 0x2c229864b001e 0xc640ab845d00ca) (w 0x9c4283853300ae 0x102c22585910ada 0x400c80170006 0x106400681df000a)) (q (w 0x28403a4001802a 0x1447e80c700fe 0x11b400280570002 0x1a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h76 h79 h95 h96 h97 h107 h109 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u111 := (R u127 (R u112 (R u109 Z2411 109) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2526260 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1399,Z2793,(R Z3946 u96 96)⟩,⟨(R u15 Z513 15),(R u34 Z1719 34),(R Z3096 u59 59),Z4061⟩,⟨Z940,(R u109 Z2096 109),Z3539,Z940⟩,⟨Z1186,Z2512,Z3813,Z1186⟩⟩,⟨⟨(R u65 Z116 65),Z1452,(R Z2880 u55 55),(R Z3987 u96 96)⟩,⟨Z618,(R u34 Z1801 34),(R (R Z3226 u125 125) u128 128),Z4093⟩,⟨(R u82 Z997 82),(R u98 Z2160 98),Z3593,(R u82 Z997 82)⟩,⟨Z1242,(R (R Z2615 u55 55) u59 59),Z3866,Z1242⟩⟩,⟨⟨(R Z298 u66 66),Z1501,(R (R Z2934 u59 59) u61 61),Z4017⟩,⟨(R u15 Z735 15),(R u34 Z1906 34),Z3325,Z4144⟩,⟨Z1048,(R u109 Z2307 109),Z3670,Z1048⟩,⟨Z1280,Z2681,Z3900,Z1280⟩⟩,⟨⟨Z406,Z1536,Z2991,(R Z4039 u107 107)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z2014 39),Z3465,Z4160⟩,⟨(R u82 Z1119 82),(R u109 Z2363 109),Z3765,(R u82 Z1119 82)⟩,⟨Z1343,Z2753,(R Z3923 u76 76),Z1343⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1404,Z2804,Z3954⟩,⟨Z522,(R u98 Z1736 98),(R (R Z3119 u123 123) u128 128),(R Z4065 u96 96)⟩,⟨Z960,Z2117,Z3546,Z960⟩,⟨Z1191,(R Z2539 u97 97),Z3829,Z1191⟩⟩,⟨⟨Z174,(R (R Z1469 u31 31) u61 61),(R u119 Z2888 119),Z4002⟩,⟨(R u15 Z632 15),(R u98 Z1826 98),(R u63 Z3265 63),Z4101⟩,⟨(R u82 Z1011 82),(R (R Z2193 u47 47) u59 59),Z3613,(R u82 Z1011 82)⟩,⟨Z1251,(R u119 Z2633 119),Z3875,Z1251⟩⟩,⟨⟨(R u15 Z308 15),Z1507,(R (R Z2959 u123 123) u125 125),(R Z4023 u107 107)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u34 Z1917 34),Z3335,Z4148⟩,⟨Z1072,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3691,Z1072⟩,⟨(R u18 Z1290 18),Z2696,(R Z3907 u107 107),(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1552 u96 96),Z2997,Z4045⟩,⟨(R u82 Z912 82),(R u112 Z2051 112),Z3491,Z4164⟩,⟨Z1132,(R u112 Z2369 112),Z3784,Z1132⟩,⟨(R (R Z1366 u31 31) u59 59),Z2761,(R (R Z3929 u76 76) u107 107),(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1412,(R u127 (R u119 Z2843 119) 127),Z3958⟩,⟨(R u15 Z529 15),(R u98 Z1742 98),Z3195,(R Z4073 u96 96)⟩,⟨Z967,(R u34 Z2131 34),Z3572,Z967⟩,⟨Z1200,(R u34 (R u18 Z2560 18) 34),Z3837,Z1200⟩⟩,⟨⟨(R u1 Z207 1),Z1478,Z2897,Z4009⟩,⟨(R u109 Z663 109),Z1852,(R u63 Z3271 63),(R Z4119 u107 107)⟩,⟨Z1027,Z2226,Z3618,Z1027⟩,⟨Z1260,Z2653,Z3883,Z1260⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1513,Z2965,Z4029⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1937 98),Z3424,Z4152⟩,⟨(R u18 Z1087 18),Z2329,Z3718,(R u18 Z1087 18)⟩,⟨(R u18 Z1305 18),(R (R Z2722 u55 55) u61 61),Z3913,(R u18 Z1305 18)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1628 u31 31),Z3015,Z4049⟩,⟨Z922,(R u112 Z2057 112),Z3498,Z922⟩,⟨(R (R Z1154 u31 31) u55 55),(R u112 Z2476 112),Z3791,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1381,Z2776,(R Z3936 u76 76),Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1429,Z2859,Z3982⟩,⟨Z536,(R u39 Z1763 39),(R Z3201 u61 61),(R Z4077 u96 96)⟩,⟨(R u18 Z981 18),(R u98 Z2151 98),Z3578,(R u18 Z981 18)⟩,⟨Z1224,(R u98 (R u82 Z2586 82) 98),Z3854,Z1224⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1496 u95 95) u125 125),Z2921,Z4013⟩,⟨Z700,(R u109 Z1886 109),Z3319,(R Z4123 u107 107)⟩,⟨Z1039,Z2233,Z3635,Z1039⟩,⟨Z1268,Z2664,(R Z3895 u76 76),Z1268⟩⟩,⟨⟨Z329,Z1532,Z2971,Z4033⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3460,Z4156⟩,⟨(R u82 Z1107 82),(R u112 (R u109 Z2357 109) 112),Z3724,(R u82 Z1107 82)⟩,⟨(R u82 Z1325 82),(R u119 Z2730 119),Z3917,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z450 65),(R u34 (R u1 Z1663 1) 34),Z3091,Z4057⟩,⟨Z935,Z2074,Z3517,Z935⟩,⟨(R u119 Z1171 119),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3803,(R u119 Z1171 119)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2782,Z3941,(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1400,Z2794,Z3947⟩,⟨(R u15 Z517 15),(R u34 Z1723 34),Z3111,Z4062⟩,⟨Z941,(R u109 Z2097 109),Z3540,Z941⟩,⟨Z1187,Z2513,Z3817,Z1187⟩⟩,⟨⟨(R u65 Z128 65),Z1453,(R Z2881 u55 55),(R Z3988 u96 96)⟩,⟨(R u15 Z619 15),(R u34 Z1802 34),(R (R Z3227 u125 125) u128 128),Z4095⟩,⟨(R u82 Z998 82),Z2174,Z3594,(R u82 Z998 82)⟩,⟨Z1245,(R (R Z2616 u55 55) u59 59),Z3868,Z1245⟩⟩,⟨⟨Z300,Z1502,(R (R Z2935 u59 59) u61 61),Z4018⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u34 Z1910 34),Z3327,Z4145⟩,⟨Z1051,(R u109 Z2309 109),Z3684,Z1051⟩,⟨Z1282,Z2682,Z3901,Z1282⟩⟩,⟨⟨(R u1 Z411 1),Z1545,Z2992,Z4042⟩,⟨(R u82 Z906 82),(R u39 Z2017 39),Z3467,Z4161⟩,⟨(R u82 Z1120 82),(R u109 Z2365 109),Z3769,(R u82 Z1120 82)⟩,⟨Z1344,Z2755,(R Z3924 u76 76),Z1344⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1406,(R u127 (R u119 Z2834 119) 127),Z3955⟩,⟨(R u15 Z524 15),(R u98 Z1737 98),(R (R Z3120 u123 123) u128 128),(R (R Z4068 u96 96) u107 107)⟩,⟨Z961,(R u34 Z2119 34),Z3553,Z961⟩,⟨Z1192,Z2541,Z3830,Z1192⟩⟩,⟨⟨Z177,(R (R Z1470 u31 31) u61 61),(R u119 Z2889 119),Z4005⟩,⟨(R Z643 u45 45),(R u98 Z1836 98),(R u63 Z3266 63),(R Z4116 u107 107)⟩,⟨Z1021,(R (R Z2195 u47 47) u59 59),Z3614,Z1021⟩,⟨Z1254,(R Z2644 u123 123),Z3880,Z1254⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1509,(R (R Z2960 u123 123) u125 125),Z4026⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1922 34),Z3337,Z4149⟩,⟨Z1076,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3704,Z1076⟩,⟨(R u18 Z1293 18),Z2700,Z3910,(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z423 1),Z1617,Z2998,Z4046⟩,⟨(R u82 Z914 82),(R u112 Z2052 112),Z3493,Z4165⟩,⟨Z1135,(R u112 Z2370 112),Z3786,Z1135⟩,⟨(R (R Z1367 u31 31) u59 59),Z2762,(R Z3932 u76 76),(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1413,(R u127 (R u119 Z2847 119) 127),Z3959⟩,⟨(R u15 Z530 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3198 u61 61),(R Z4074 u96 96)⟩,⟨(R u18 Z971 18),(R u34 Z2134 34),Z3574,(R u18 Z971 18)⟩,⟨Z1202,(R u34 (R u18 Z2561 18) 34),Z3847,Z1202⟩⟩,⟨⟨(R u1 Z211 1),Z1479,(R Z2911 u128 128),Z4010⟩,⟨(R u109 Z664 109),(R u39 Z1855 39),(R u63 Z3273 63),(R Z4120 u107 107)⟩,⟨Z1032,Z2227,Z3619,Z1032⟩,⟨Z1262,Z2654,Z3884,Z1262⟩⟩,⟨⟨(R u15 Z317 15),Z1515,Z2966,Z4030⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1943 98),Z3434,Z4153⟩,⟨(R u18 Z1089 18),Z2349,Z3719,(R u18 Z1089 18)⟩,⟨(R u82 Z1316 82),(R (R Z2724 u55 55) u61 61),Z3914,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1629 u16 16) u31 31),Z3016,(R Z4050 u96 96)⟩,⟨Z924,(R Z2060 u103 103),Z3500,Z924⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3799,(R (R Z1155 u31 31) u55 55)⟩,⟨(R Z1388 u95 95),Z2778,(R Z3937 u76 76),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1441 u76 76) u96 96),Z2872,Z3983⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),(R u39 Z1764 39),Z3223,(R Z4078 u96 96)⟩,⟨(R u18 Z982 18),(R u98 Z2154 98),Z3579,(R u18 Z982 18)⟩,⟨Z1227,(R u98 (R u82 Z2587 82) 98),Z3858,Z1227⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1497 u95 95) u125 125),Z2922,Z4014⟩,⟨Z701,(R u109 Z1887 109),Z3321,Z4141⟩,⟨Z1043,(R u112 Z2261 112),Z3639,Z1043⟩,⟨Z1273,Z2665,Z3896,Z1273⟩⟩,⟨⟨Z332,Z1533,Z2972,Z4034⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3462,Z4157⟩,⟨(R u82 Z1109 82),(R u112 (R u109 Z2358 109) 112),Z3749,(R u82 Z1109 82)⟩,⟨(R u82 Z1329 82),(R u119 Z2739 119),(R Z3918 u76 76),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z452 65),(R u34 (R u1 Z1666 1) 34),(R Z3092 u59 59),Z4058⟩,⟨Z936,Z2080,Z3521,Z936⟩,⟨(R Z1176 u95 95),Z2488,Z3806,(R Z1176 u95 95)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2783,Z3943,(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1401,Z2799,(R Z3950 u107 107)⟩,⟨(R u15 Z518 15),(R u34 (R Z1729 u2 2) 34),Z3113,Z4063⟩,⟨Z948,(R u109 Z2109 109),Z3542,Z948⟩,⟨Z1189,Z2525,Z3823,Z1189⟩⟩,⟨⟨(R u65 Z129 65),Z1455,(R Z2883 u55 55),(R Z3995 u107 107)⟩,⟨(R u15 Z621 15),(R u34 Z1811 34),(R Z3229 u128 128),Z4097⟩,⟨(R u82 Z1000 82),Z2179,Z3595,(R u82 Z1000 82)⟩,⟨Z1247,(R (R Z2619 u55 55) u59 59),Z3873,Z1247⟩⟩,⟨⟨(R u15 Z302 15),Z1503,(R (R Z2938 u59 59) u61 61),(R Z4019 u96 96)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 Z1911 34),Z3328,Z4146⟩,⟨Z1063,(R u109 Z2320 109),Z3686,Z1063⟩,⟨Z1285,Z2690,Z3902,Z1285⟩⟩,⟨⟨(R u1 Z417 1),Z1546,Z2994,Z4043⟩,⟨(R u82 Z909 82),(R u39 Z2021 39),Z3488,Z4162⟩,⟨Z1129,(R u112 Z2367 112),Z3773,Z1129⟩,⟨(R (R Z1363 u31 31) u59 59),Z2756,(R (R Z3925 u76 76) u96 96),(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1407,(R u127 (R u119 Z2837 119) 127),Z3956⟩,⟨(R u15 Z525 15),(R u98 Z1739 98),(R (R Z3122 u123 123) u128 128),(R Z4071 u96 96)⟩,⟨Z963,(R u34 Z2122 34),Z3559,Z963⟩,⟨Z1197,(R u34 (R u18 Z2551 18) 34),Z3832,Z1197⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1471 u31 31) u61 61),(R u119 Z2891 119),Z4006⟩,⟨(R u109 Z651 109),(R u98 Z1837 98),(R u63 Z3268 63),(R Z4117 u107 107)⟩,⟨Z1023,(R (R Z2196 u47 47) u59 59),Z3615,Z1023⟩,⟨Z1256,Z2647,Z3881,Z1256⟩⟩,⟨⟨(R u39 Z310 39),Z1510,(R (R Z2961 u123 123) u125 125),Z4027⟩,⟨(R u112 Z818 112),(R u98 Z1932 98),Z3339,Z4150⟩,⟨(R u18 Z1077 18),(R (R u109 Z2327 109) u125 125),Z3706,(R u18 Z1077 18)⟩,⟨(R u18 Z1299 18),Z2719,Z3911,(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z424 1),Z1624,Z3003,Z4047⟩,⟨(R u82 (R Z916 u66 66) 82),(R u112 Z2054 112),Z3495,Z4166⟩,⟨(R (R Z1151 u31 31) u55 55),(R u112 Z2371 112),Z3787,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1369,Z2767,(R Z3934 u76 76),Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1420,(R u127 (R u119 Z2850 119) 127),Z3960⟩,⟨(R u15 Z531 15),Z1746,(R Z3199 u61 61),(R Z4075 u96 96)⟩,⟨(R u18 Z972 18),(R u98 Z2145 98),Z3575,(R u18 Z972 18)⟩,⟨Z1205,(R u98 (R u82 Z2577 82) 98),Z3848,Z1205⟩⟩,⟨⟨(R u1 Z212 1),Z1490,Z2912,Z4011⟩,⟨(R Z665 u79 79),(R u39 Z1868 39),Z3317,(R Z4121 u107 107)⟩,⟨Z1037,Z2231,Z3620,Z1037⟩,⟨Z1265,Z2655,Z3885,Z1265⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1516,Z2968,Z4031⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),Z3437,Z4154⟩,⟨(R u18 Z1094 18),(R (R Z2351 u45 45) u48 48),Z3721,(R u18 Z1094 18)⟩,⟨(R u82 Z1319 82),(R (R Z2726 u55 55) u61 61),Z3915,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1630 u16 16) u31 31),Z3017,Z4051⟩,⟨Z926,Z2064,Z3501,Z926⟩,⟨(R u119 Z1159 119),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3800,(R u119 Z1159 119)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2779,(R Z3938 u76 76),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1446 u76 76) u96 96),Z2875,Z3984⟩,⟨(R Z588 u16 16),(R u39 Z1765 39),(R (R Z3224 u125 125) u128 128),(R Z4081 u107 107)⟩,⟨(R u18 Z983 18),(R u98 Z2157 98),Z3582,(R u18 Z983 18)⟩,⟨Z1235,Z2594,Z3860,Z1235⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1499 u95 95) u125 125),Z2932,Z4015⟩,⟨Z713,(R (R Z1901 u97 97) u103 103),Z3323,Z4142⟩,⟨Z1044,(R u112 Z2266 112),Z3641,Z1044⟩,⟨Z1274,Z2671,Z3898,Z1274⟩⟩,⟨⟨Z353,Z1534,Z2977,(R Z4035 u96 96)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3463,Z4158⟩,⟨(R u82 Z1113 82),(R u112 (R u109 Z2359 109) 112),Z3756,(R u82 Z1113 82)⟩,⟨(R u82 Z1332 82),Z2745,(R Z3920 u76 76),(R u82 Z1332 82)⟩⟩,⟨⟨Z471,(R u34 (R u1 Z1668 1) 34),(R Z3093 u59 59),Z4059⟩,⟨Z937,(R Z2086 u45 45),Z3536,Z937⟩,⟨Z1182,Z2499,Z3809,Z1182⟩,⟨Z1394,Z2787,Z3944,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1403,Z2802,Z3953⟩,⟨(R u15 Z519 15),(R u98 Z1735 98),(R (R Z3118 u123 123) u128 128),Z4064⟩,⟨Z951,(R (R Z2114 u97 97) u107 107),Z3543,Z951⟩,⟨Z1190,(R Z2537 u97 97),Z3826,Z1190⟩⟩,⟨⟨Z173,Z1464,(R Z2884 u55 55),(R Z3996 u107 107)⟩,⟨(R u15 Z630 15),(R u34 Z1813 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4099⟩,⟨(R u82 Z1007 82),(R (R Z2191 u47 47) u59 59),Z3596,(R u82 Z1007 82)⟩,⟨Z1248,(R (R Z2620 u55 55) u59 59),Z3874,Z1248⟩⟩,⟨⟨(R u15 Z305 15),Z1504,Z2948,Z4020⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u34 Z1916 34),Z3333,Z4147⟩,⟨Z1064,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3688,Z1064⟩,⟨Z1286,Z2691,(R Z3903 u96 96),Z1286⟩⟩,⟨⟨(R u1 Z420 1),(R Z1547 u96 96),Z2995,Z4044⟩,⟨(R u82 Z910 82),(R Z2037 u48 48),Z3489,Z4163⟩,⟨Z1130,(R u112 Z2368 112),Z3774,Z1130⟩,⟨(R (R Z1364 u31 31) u59 59),Z2757,(R Z3926 u76 76),(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1411,(R u127 (R u119 Z2841 119) 127),Z3957⟩,⟨Z528,(R u98 Z1740 98),Z3177,(R Z4072 u96 96)⟩,⟨Z966,(R u34 Z2125 34),Z3560,Z966⟩,⟨Z1199,(R u34 (R u18 Z2557 18) 34),Z3835,Z1199⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1473 u31 31) u61 61),(R u119 Z2895 119),Z4007⟩,⟨(R u109 Z654 109),(R u98 Z1839 98),(R u63 Z3269 63),(R Z4118 u107 107)⟩,⟨Z1025,Z2223,Z3617,Z1025⟩,⟨Z1259,Z2652,Z3882,Z1259⟩⟩,⟨⟨(R u15 Z314 15),Z1512,(R (R Z2964 u123 123) u125 125),Z4028⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),(R u98 Z1936 98),Z3341,Z4151⟩,⟨(R u18 Z1081 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3716,(R u18 Z1081 18)⟩,⟨(R u18 Z1303 18),(R (R Z2721 u55 55) u61 61),Z3912,(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1627 u16 16) u31 31),Z3004,Z4048⟩,⟨Z917,(R u112 Z2055 112),Z3496,Z4167⟩,⟨(R (R Z1153 u31 31) u55 55),(R u112 Z2472 112),Z3789,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1370,Z2768,(R Z3935 u76 76),Z1370⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1424,(R u119 (R Z2855 u103 103) 119),Z3981⟩,⟨Z532,(R u39 Z1751 39),(R Z3200 u61 61),(R Z4076 u96 96)⟩,⟨(R u18 Z974 18),(R u98 Z2148 98),Z3577,(R u18 Z974 18)⟩,⟨Z1211,(R u98 (R u82 Z2583 82) 98),Z3849,Z1211⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1495 u95 95) u125 125),Z2920,Z4012⟩,⟨Z671,(R Z1877 u45 45),Z3318,(R Z4122 u107 107)⟩,⟨Z1038,Z2232,Z3632,Z1038⟩,⟨Z1267,Z2656,Z3886,Z1267⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1519,Z2969,Z4032⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3445,Z4155⟩,⟨(R u82 Z1103 82),(R u112 (R u109 Z2356 109) 112),Z3722,(R u82 Z1103 82)⟩,⟨(R u82 Z1323 82),(R u119 Z2729 119),Z3916,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1631 u16 16) u31 31),Z3071,(R Z4054 u107 107)⟩,⟨Z934,Z2067,Z3505,Z934⟩,⟨(R u119 Z1165 119),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3801,(R u119 Z1165 119)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2781,(R Z3939 u76 76),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1447,Z2878,Z3985⟩,⟨(R Z590 u16 16),Z1799,(R (R Z3225 u125 125) u128 128),Z4091⟩,⟨(R u18 Z985 18),(R u98 Z2158 98),Z3591,(R u18 Z985 18)⟩,⟨Z1236,Z2598,Z3861,Z1236⟩⟩,⟨⟨Z287,Z1500,(R (R Z2933 u59 59) u61 61),Z4016⟩,⟨Z723,Z1905,Z3324,Z4143⟩,⟨Z1046,(R (R Z2273 u76 76) u107 107),Z3665,Z1046⟩,⟨Z1277,Z2673,Z3899,Z1277⟩⟩,⟨⟨Z402,Z1535,Z2989,Z4036⟩,⟨(R u82 (R u65 Z866 65) 82),Z2011,Z3464,Z4159⟩,⟨(R u82 Z1115 82),(R u109 Z2361 109),Z3763,(R u82 Z1115 82)⟩,⟨Z1341,(R Z2751 u125 125),(R Z3922 u76 76),Z1341⟩⟩,⟨⟨Z512,(R u34 (R u1 Z1669 1) 34),(R Z3094 u59 59),Z4060⟩,⟨Z938,(R Z2089 u45 45),Z3538,Z938⟩,⟨Z1184,Z2511,Z3810,Z1184⟩,⟨Z1395,Z2788,Z3945,Z1395⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
