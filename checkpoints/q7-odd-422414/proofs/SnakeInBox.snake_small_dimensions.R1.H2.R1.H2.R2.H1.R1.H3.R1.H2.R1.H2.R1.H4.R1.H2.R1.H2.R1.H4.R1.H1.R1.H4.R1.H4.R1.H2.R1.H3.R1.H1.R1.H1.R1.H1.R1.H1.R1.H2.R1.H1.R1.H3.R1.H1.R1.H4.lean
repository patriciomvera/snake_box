import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2563740 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 15369175064) (lf 548871) (lf 548871)) (lf 56628540137479) (lf 15638077641) (lf 1925351)) (node (node (lf 918828891648401546) (lf 119858445107246) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906349229) (lf 6510223439) (lf 208914457788476)) (node (node (lf 10256632912558071889926) (lf 16643981413) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12148170901) (lf 51133398212635) (lf 3375425)) (node (lf 8117414157133615939724) (lf 103366643761306) (lf 106994141352965631956762658) (lf 3441009))) (node (node (node (lf 4764917767) (lf 15369207836) (lf 4764917767) (lf 4764917767)) (lf 3825541159) (lf 113813212455051) (lf 64329148555347)) (node (node (lf 113809185431687) (lf 128655075131446) (lf 113809185431687) (lf 113809185431687)) (lf 3288719405) (lf 1008921229187940496) (lf 3383707)) (node (lf 101715631349911) (lf 101717107957911) (lf 53332555817045) (lf 3195211)) (node (lf 53328528793629) (lf 103916399599773) (lf 57731273482311) (lf 3449251))) (node (node (node (lf 92919001391241) (lf 15435874334) (lf 92919001391241) (lf 92919001391241)) (lf 58827026571307) (lf 7315529805) (lf 2007157)) (node (node (lf 7674638256168252833928) (lf 1876035) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 5973385299) (lf 3195173)) (node (lf 50031738740763) (lf 66524279136281) (lf 123709890928797) (lf 3473755)) (node (lf 123705863938201) (lf 11953940565911115726914) (lf 7047274537) (lf 3506559))) (node (node (node (lf 10403045515) (lf 15033720928) (lf 10403045515) (lf 10403045515)) (lf 6862972516324592599178) (lf 43435743043599) (lf 1693419988130267224)) (node (node (lf 14161436819) (lf 126458467762266) (lf 14161436819) (lf 14161436819)) (lf 102816619585683) (lf 14094483606) (lf 3522863)) (node (lf 1286173) (lf 1116994424494424216) (lf 53332690018385) (lf 3424615)) (node (lf 1417379) (lf 15503794375) (lf 1630362445917470762) (lf 126453501706256)))) (node (node (node (node (lf 1138823) (lf 136349643374616) (lf 1138823) (lf 1138823)) (lf 100617059377319) (lf 1663051) (lf 1892527)) (node (node (lf 25840603766799) (lf 126455514972206) (lf 25840603766799) (lf 25840603766799)) (lf 26941189349415) (lf 53331750395921) (lf 3195139)) (node (node (lf 10268893319) (lf 136354877866086) (lf 10268893319) (lf 10268893319)) (lf 16443187381) (lf 12765570287405265141786) (lf 3506497)) (node (lf 18144022454287) (lf 4094124077) (lf 1089997568963535010) (lf 3539313))) (node (node (node (lf 13355786375) (lf 136349911810076) (lf 13355786375) (lf 13355786375)) (lf 7046897705) (lf 129207314800843) (lf 1666395641519816754)) (node (node (lf 927837190414786698) (lf 113262180548666) (lf 927837190414786698) (lf 927837190414786698)) (lf 3288719377) (lf 12470404363979179180050) (lf 3211543)) (node (lf 828750302635278484) (lf 101167352135846) (lf 6241869909) (lf 3359055)) (node (lf 2214846481) (lf 4094107681) (lf 1612345298024710182) (lf 3375485))) (node (node (node (lf 900812294652502150) (lf 11677319203) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827026554891) (lf 14832738507) (lf 7852679221)) (node (node (lf 5570224147) (lf 16643981379) (lf 5570224147) (lf 5570224147)) (lf 32439284424723) (lf 7852499029) (lf 3326245)) (node (lf 102814874558611) (lf 8120639529) (lf 1008927827197329564) (lf 3318163)) (node (lf 123156108116120) (lf 1745101) (lf 8121032745) (lf 9663922192))) (node (node (node (lf 13624369291) (lf 15435874339) (lf 13624369291) (lf 13624369291)) (lf 4094009387) (lf 12322848423038629232654) (lf 136905641238713)) (node (node (lf 117108257235091) (lf 15033213024) (lf 117108257235091) (lf 117108257235091)) (lf 6863008549520194945170) (lf 14094483606) (lf 3359031)) (node (lf 121506840682651) (lf 33539064422427) (lf 12986944728738600517712) (lf 3211625)) (node (lf 1876137) (lf 15503777927) (lf 15772442795) (lf 85772107743256)))) (node (node (node (node (lf 1335435) (lf 95667980976156) (lf 1335435) (lf 1335435)) (lf 100617059360903) (lf 58829979639883) (lf 7315726385)) (node (node (lf 43432789794827) (lf 102266795671606) (lf 43432789794827) (lf 43432789794827)) (lf 1360113478899417126) (lf 114912858316945) (lf 3285391)) (node (lf 819738705199775878) (lf 31339772796967) (lf 120410684874907) (lf 3195205)) (node (lf 10551960966121102983190) (lf 4094124085) (lf 860261) (lf 3473779))) (node (node (node (lf 11208417415) (lf 12214255646) (lf 11208417415) (lf 11208417415)) (lf 11879653513) (lf 1053962173398221003) (lf 134706483716275)) (node (node (lf 82209907429036952849072136) (lf 15369453626) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288670225) (lf 14295916691) (lf 3522845)) (node (lf 1269787) (lf 100617260679318) (lf 6510321693) (lf 3539279)) (node (lf 2214830105) (lf 175925887434784) (lf 128108608413863) (lf 3473789))) (node (node (node (lf 5033287691) (lf 12482723875) (lf 5033287691) (lf 5033287691)) (lf 102816082665643) (lf 14027432077) (lf 136905641320661)) (node (node (lf 10403094675) (lf 15369617486) (lf 10403094675) (lf 10403094675)) (lf 92484965266054652776169490) (lf 16443416787) (lf 3162411)) (node (lf 120409073885339) (lf 136901614297269) (lf 53332690034767) (lf 3490145)) (node (lf 417827) (lf 1630279) (lf 128108608430249) (lf 100065222246416))) (node (node (node (lf 24740957921293) (lf 16241279011) (lf 24740957921293) (lf 24740957921293)) (lf 7315365933) (lf 13893198023) (lf 136905574121656)) (node (node (lf 954862087519248530) (lf 133055940280416) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825639475) (lf 66526963769417) (lf 3522871)) (node (lf 121506840682645) (lf 1414163272302936090) (lf 15101296848) (lf 3391851)) (node (lf 1026919682631073954) (lf 5973286983) (lf 7315742765) (lf 95667712540696)))) (node (node (node (node (lf 1543626759) (lf 113260167282716) (lf 1543626759) (lf 1543626759)) (lf 8486285992611741450374) (lf 99739700883462732043010058) (lf 202317388120112)) (node (node (lf 81605370723237347941498886) (lf 123157516910646) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11879702699) (lf 123709085556881) (lf 3449251)) (node (lf 48932092846089) (lf 1396146674501828630) (lf 120960977551514) (lf 3162439)) (node (lf 1318945) (lf 4094009373) (lf 1908965) (lf 3342709))) (node (node (node (lf 84122371432583) (lf 14630469662) (lf 84122371432583) (lf 84122371432583)) (lf 15637749897) (lf 1679437) (lf 134156727894194)) (node (node (lf 7674566190327676371080) (lf 136351925076026) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524493969) (lf 16309182611) (lf 3473695)) (node (lf 32437673615379) (lf 3825655849) (lf 123709890977997) (lf 3211609)) (node (lf 53328528744465) (lf 614467) (lf 1044962122311188646) (lf 3383707))) (node (node (node (lf 9597722763) (lf 13825761358) (lf 9597722763) (lf 9597722763)) (lf 129204227498123) (lf 1695823) (lf 2039929)) (node (node (lf 12013723795) (lf 136353267253326) (lf 12013723795) (lf 12013723795)) (lf 100617462112403) (lf 16443416725) (lf 3359023)) (node (lf 981870491076804746) (lf 136901614280857) (lf 6376087631) (lf 3309923)) (node (lf 1466531) (lf 12027628456416746422278) (lf 1925227) (lf 119856431841296))) (node (node (node (lf 95118293049483) (lf 100067235512366) (lf 95118293049483) (lf 95118293049483)) (lf 11611234445) (lf 53331750412365) (lf 7315628093)) (node (node (lf 30238650343447) (lf 15704342629) (lf 30238650343447) (lf 30238650343447)) (lf 7852204085) (lf 12691792317210304249880) (lf 3473723)) (node (lf 121508719730829) (lf 102816351084699) (lf 123709823778976) (lf 3539307)) (node (lf 56628540153895) (lf 7047159881) (lf 892973) (lf 113259898847256))))) (node (node (node (node (node (lf 155659) (lf 126454038577176) (lf 155659) (lf 155659)) (lf 88858040197222780681601030) (lf 14027399305) (lf 1925327)) (node (node (lf 918828892453707914) (lf 123156980039726) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906218125) (lf 53331750412305) (lf 3129438)) (node (node (lf 100615582834835) (lf 16644874360) (lf 100615582834835) (lf 100615582834835)) (lf 16443154611) (lf 12765570287955625001034) (lf 3408193)) (node (lf 8117414155484147122316) (lf 102816283967642) (lf 106994141370980030466244642) (lf 3457393))) (node (node (node (lf 4765048839) (lf 126454307012636) (lf 4765048839) (lf 4765048839)) (lf 7046766631) (lf 129207314784459) (lf 64329148555315)) (node (node (lf 113811198713999) (lf 133053121708086) (lf 113811198713999) (lf 113811198713999)) (lf 3288719405) (lf 1728595) (lf 3244303)) (node (lf 101715094462601) (lf 101717107859607) (lf 53332555817037) (lf 3244363)) (node (lf 18144022437905) (lf 103916332548268) (lf 1612345848116297798) (lf 3539321))) (node (node (node (lf 110511187435657) (lf 15704342558) (lf 110511187435657) (lf 110511187435657)) (lf 58827831877675) (lf 7315628109) (lf 8121131123)) (node (node (lf 1204243) (lf 15435874371) (lf 1204243) (lf 1204243)) (lf 32439284441139) (lf 6241820755) (lf 3227941)) (node (lf 50031738707987) (lf 3825639449) (lf 123709890863261) (lf 3490139)) (node (lf 123705863938193) (lf 1679561) (lf 66527500755017) (lf 3539327))) (node (node (node (lf 11476787339) (lf 1876003) (lf 11476787339) (lf 11476787339)) (lf 8633859947400709554314) (lf 12322848423588720623686) (lf 1693419988130267192)) (node (node (lf 7748434236364146507923) (lf 128657491050586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133603213631667) (lf 1720470) (lf 3162419)) (node (lf 85835946946058649289785356) (lf 1531963) (lf 53332555800657) (lf 3457383)) (node (lf 1482915) (lf 13490512007) (lf 1630362445917274154) (lf 128652524994576)))) (node (node (node (node (lf 1204359) (lf 10469228572) (lf 1204359) (lf 1204359)) (lf 96218610196615) (lf 50033081294923) (lf 1695919)) (node (node (lf 43432789811215) (lf 128654538260526) (lf 43432789811215) (lf 43432789811215)) (lf 26941189349391) (lf 6510223433) (lf 3219847)) (node (node (lf 12282175639) (lf 133056611369066) (lf 12282175639) (lf 12282175639)) (lf 12685058197) (lf 121510733439179) (lf 3522881)) (node (lf 18144022421519) (lf 4094124061) (lf 1089999767986790562) (lf 3359091))) (node (node (node (lf 10134610055) (lf 286750) (lf 10134610055) (lf 10134610055)) (lf 12416524455) (lf 120410416439435) (lf 1666395641519685682)) (node (node (lf 927837190414786694) (lf 119859250413626) (lf 927837190414786694) (lf 927837190414786694)) (lf 401455) (lf 12470512450370236071954) (lf 3277079)) (node (lf 828746454143238280) (lf 101167352135830) (lf 6241869853) (lf 3408207)) (node (lf 53328528793617) (lf 4094042145) (lf 128108608643271) (lf 3391869))) (node (node (node (lf 1138699) (lf 11678277678) (lf 1138699) (lf 1138699)) (lf 90067113590792198824411146) (lf 13758980237) (lf 8121131093)) (node (node (lf 3422773267) (lf 119860592590926) (lf 3422773267) (lf 3422773267)) (lf 63225878470707) (lf 6241820693) (lf 3162407)) (node (lf 120407060603027) (lf 8120639513) (lf 1008927827197264028) (lf 3375457)) (node (lf 1335331) (lf 1876173) (lf 108807751456828358694338600) (lf 9663963152))) (node (node (node (lf 13624500363) (lf 15436374118) (lf 13624500363) (lf 13624500363)) (lf 3020251149) (lf 114912858300615) (lf 16712106216)) (node (node (lf 99516339658901) (lf 15369764960) (lf 99516339658901) (lf 99516339658901)) (lf 8929043885775664726162) (lf 66526963769429) (lf 3408183)) (node (lf 86322065875085) (lf 32439015923739) (lf 12986944728738600517664) (lf 3309929)) (node (lf 1482925) (lf 1035941177416278150) (lf 1062978719843958954) (lf 10200793112)))) (node (node (node (node (lf 1335443) (lf 100066027552796) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 50033081278475) (lf 7315529777)) (node (node (lf 25840603750407) (lf 12214362166) (lf 25840603750407) (lf 25840603750407)) (lf 1360113478899417102) (lf 123709085573321) (lf 3293443)) (node (lf 1253401) (lf 31339772796951) (lf 120960977617098) (lf 3227973)) (node (lf 10551960966121102983182) (lf 4094124077) (lf 893029) (lf 3539315))) (node (node (node (lf 13355901063) (lf 12482723870) (lf 13355901063) (lf 13355901063)) (lf 15637815465) (lf 981897982156300426) (lf 134706483585203)) (node (node (lf 97316510998665) (lf 126456320278586) (lf 97316510998665) (lf 97316510998665)) (lf 401449) (lf 133605361361107) (lf 3359007)) (node (lf 32437673631771) (lf 1515577) (lf 6241755165) (lf 3162451)) (node (lf 2214830097) (lf 175925887369248) (lf 15504007367) (lf 3506557))) (node (node (node (lf 2885902347) (lf 12483584058) (lf 2885902347) (lf 2885902347)) (lf 96218878664843) (lf 15906611405) (lf 136905641320629)) (node (node (lf 12013707411) (lf 126457662455886) (lf 12013707411) (lf 12013707411)) (lf 92487031301390908245950482) (lf 14295916693) (lf 3244331)) (node (lf 120409073868947) (lf 101717107875993) (lf 6510338139) (lf 3514795)) (node (lf 811043) (lf 56630151028807) (lf 136904835670185) (lf 102264245534736))) (node (node (node (lf 86321394720907) (lf 16241680498) (lf 86321394720907) (lf 86321394720907)) (lf 7315234829) (lf 13893165199) (lf 16712007864)) (node (node (lf 1237015) (lf 136354475212896) (lf 1237015) (lf 1237015)) (lf 4094074931) (lf 53332287234073) (lf 3211577)) (node (lf 121508719763613) (lf 1414162721943142426) (lf 123709823778976) (lf 3441003)) (node (lf 1368103) (lf 7047028807) (lf 7315742797) (lf 100065759117336)))) (node (node (node (node (lf 2617368583) (lf 119857237147676) (lf 2617368583) (lf 2617368583)) (lf 8486322021408760414342) (lf 99740291179273090748661770) (lf 202317387923504)) (node (node (lf 96216999387275) (lf 12214640694) (lf 96216999387275) (lf 96216999387275)) (lf 11745452199) (lf 123709085524113) (lf 3482023)) (node (lf 88520954929301) (lf 1396146674501730326) (lf 990912328639266970) (lf 3211591)) (node (lf 18144022470681) (lf 499757) (lf 1941733) (lf 3252619))) (node (node (node (lf 110510650499207) (lf 15033171998) (lf 110510650499207) (lf 110510650499207)) (lf 8560118009301034123400) (lf 5436448843) (lf 134156727763122)) (node (node (lf 7674638247921714299016) (lf 13825065027) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318457409704) (lf 133605361344659) (lf 3490079)) (node (lf 50029859659795) (lf 3825655833) (lf 123709890977949) (lf 3342681)) (node (lf 6509830169) (lf 680003) (lf 1908841) (lf 3408255))) (node (node (node (lf 10403029131) (lf 14630469667) (lf 10403029131) (lf 10403029131)) (lf 102816082649227) (lf 44535523139655) (lf 66528306077785)) (node (node (lf 14161207443) (lf 123159932829786) (lf 14161207443) (lf 14161207443)) (lf 133602945179827) (lf 1098999269653364884) (lf 3440943)) (node (lf 981886983818403986) (lf 136901614182553) (lf 6376087583) (lf 3342691)) (node (lf 1859747) (lf 12027736542807803314182) (lf 59930564976683) (lf 123154966773776))) (node (node (node (lf 112710479093899) (lf 102266258800686) (lf 112710479093899) (lf 112710479093899)) (lf 12685025453) (lf 5436465229) (lf 208914994790492)) (node (node (lf 30238650327059) (lf 15705350250) (lf 30238650327059) (lf 30238650327059)) (lf 7852236853) (lf 12691900403601361141784) (lf 3506491)) (node (lf 6936696433977169445004) (lf 846779546229620890) (lf 1859683) (lf 3285391)) (node (lf 30239724199943) (lf 14027399367) (lf 130307833233612) (lf 119856968712216))))) (node (node (node (node (node (lf 548883) (lf 128653061865496) (lf 548883) (lf 548883)) (lf 88859811084653856798556166) (lf 15638012041) (lf 1925295)) (node (node (lf 1171471) (lf 11677769774) (lf 1171471) (lf 1171471)) (lf 8707709976289488486540) (lf 5436465169) (lf 3162371)) (node (node (lf 10268893331) (lf 128658296356966) (lf 10268893331) (lf 10268893331)) (lf 12685090997) (lf 12765570287955625000986) (lf 3440961)) (node (lf 8117414157133615890572) (lf 1548349) (lf 133606435250403) (lf 3482023))) (node (node (node (lf 9597689991) (lf 128653330300956) (lf 9597689991) (lf 9597689991)) (lf 3825606697) (lf 120410282221707) (lf 64329148424243)) (node (node (lf 113811198697611) (lf 136351656640566) (lf 113811198697611) (lf 113811198697611)) (lf 3288719401) (lf 63228026200147) (lf 3522833)) (node (lf 6789122479188201341064) (lf 100617327796375) (lf 6510321755) (lf 3293515)) (node (lf 2214846489) (lf 103915929829532) (lf 1612345848116297766) (lf 3187075))) (node (node (node (lf 110512261177481) (lf 16241279006) (lf 110512261177481) (lf 110512261177481)) (lf 32438747488267) (lf 7315496973) (lf 66528306159669)) (node (node (lf 1812127763) (lf 15704342595) (lf 1812127763) (lf 1812127763)) (lf 63225610018867) (lf 6241853525) (lf 3260709)) (node (lf 85231410240267290920763402) (lf 8120639541) (lf 1008927827197329612) (lf 3539291)) (node (lf 123705863905425) (lf 1745097) (lf 66527500754985) (lf 83572547584016))) (node (node (node (lf 13624270987) (lf 1335397) (lf 13624270987) (lf 13624270987)) (lf 1417261) (lf 12322848423588720623630) (lf 1693419988130136120)) (node (node (lf 10182981059645284720658) (lf 133055537627226) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 133602945163411) (lf 14094483606) (lf 3277107)) (node (lf 85837127663781805736280084) (lf 33539064487979) (lf 53332555800609) (lf 3539303)) (node (lf 1417385) (lf 15503843527) (lf 1630361895557480490) (lf 133050571571216)))) (node (node (node (node (lf 1335431) (lf 10469269532) (lf 1335431) (lf 1335431)) (lf 100616656707719) (lf 58829174317131) (lf 128658297176238)) (node (node (lf 43433863553039) (lf 133052584837166) (lf 43433863553039) (lf 43433863553039)) (lf 26941189316623) (lf 6510223377) (lf 3227907)) (node (node (lf 12282159251) (lf 136355146301546) (lf 12282159251) (lf 12282159251)) (lf 16443220149) (lf 121510733439131) (lf 3547567)) (node (lf 17044242358287) (lf 499771) (lf 1876069) (lf 3391859))) (node (node (node (lf 11208351879) (lf 1335326) (lf 11208351879) (lf 11208351879)) (lf 15637749927) (lf 129206509461643) (lf 1666395090623021106)) (node (node (lf 927837190347636870) (lf 123157785346106) (lf 927837190347636870) (lf 927837190347636870)) (lf 3288719377) (lf 14698586323) (lf 3244315)) (node (lf 828750302635278472) (lf 828762948696850582) (lf 6510321749) (lf 3457359)) (node (lf 6509830175) (lf 3825606689) (lf 15638257863) (lf 3416479))) (node (node (node (lf 1812062219) (lf 12214255651) (lf 1812062219) (lf 1812062219)) (lf 90068884478223274941366282) (lf 14832771277) (lf 8121131061)) (node (node (lf 5570256915) (lf 123159127523406) (lf 5570256915) (lf 5570256915)) (lf 63225610002451) (lf 7852433429) (lf 3260711)) (node (lf 102814874558603) (lf 94300641405253634983526424) (lf 995415378645057692) (lf 3408225)) (node (lf 319523) (lf 1876181) (lf 136904835915977) (lf 10939924496))) (node (node (node (lf 7453250302387237781643) (lf 15704342563) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315234859) (lf 14027448523) (lf 136905574121656)) (node (node (lf 117108525703317) (lf 126458870415456) (lf 117108525703317) (lf 117108525703317)) (lf 8929061900174174208146) (lf 53332287332377) (lf 3424567)) (node (lf 103914386186389) (lf 1414163272303001642) (lf 12986944728738600452128) (lf 3342697)) (node (lf 1876141) (lf 1646665) (lf 1941613) (lf 10200834072)))) (node (node (node (node (lf 89070240874630) (lf 102265050841116) (lf 89070240874630) (lf 89070240874630)) (lf 127005875298439) (lf 58829174300683) (lf 7047094321)) (node (node (lf 43432789794823) (lf 113261912113206) (lf 43432789794823) (lf 43432789794823)) (lf 1360113478899384334) (lf 114912858284177) (lf 3326211)) (node (lf 31337759301653) (lf 31339772698647) (lf 990912328639266970) (lf 3293509)) (node (lf 10551960966121102950414) (lf 4094124061) (lf 958565) (lf 3277173))) (node (node (node (lf 13356032135) (lf 548894) (lf 13356032135) (lf 13356032135)) (lf 12416524425) (lf 1053955576194228362) (lf 133605898215603)) (node (node (lf 114910844559497) (lf 128655343566906) (lf 114910844559497) (lf 114910844559497)) (lf 401425) (lf 16309248211) (lf 3408159)) (node (lf 50029859676187) (lf 3825655861) (lf 105180088500219139439820828) (lf 3277139)) (node (lf 6509830173) (lf 175925618933792) (lf 15504007335) (lf 3539325))) (node (node (node (lf 5033385995) (lf 1335363) (lf 5033385995) (lf 5033385995)) (lf 102815948431499) (lf 14832738445) (lf 1103514964915290292)) (node (node (lf 14161191059) (lf 128656685744206) (lf 14161191059) (lf 14161191059)) (lf 92487031319405306755432466) (lf 16443482325) (lf 3309867)) (node (lf 120409073868939) (lf 136901614297257) (lf 6510338127) (lf 3539297)) (node (lf 1368227) (lf 56629748359175) (lf 1117020816129425608) (lf 9664225296))) (node (node (node (lf 95117487743115) (lf 16643981347) (lf 95117487743115) (lf 95117487743115)) (lf 11879686315) (lf 936862535504150670) (lf 7852630109)) (node (node (lf 17044108140563) (lf 15435874405) (lf 17044108140563) (lf 17044108140563)) (lf 7852171315) (lf 66526963769369) (lf 3359035)) (node (lf 121506572181645) (lf 103916399648939) (lf 15101296800) (lf 3457387)) (node (lf 30239724216359) (lf 5973352521) (lf 7315742765) (lf 102264782405656)))) (node (node (node (node (lf 4764852231) (lf 123155772080156) (lf 4764852231) (lf 4764852231)) (lf 1384489) (lf 99740291233316286277107722) (lf 202317119488048)) (node (node (lf 113809185431691) (lf 15369420854) (lf 113809185431691) (lf 113809185431691)) (lf 792729753094504590) (lf 1008921229322191048) (lf 3514795)) (node (lf 84122774184073) (lf 1396146124410372118) (lf 120410617757850) (lf 3342663)) (node (lf 18144022470673) (lf 499741) (lf 2007269) (lf 3375481))) (node (node (node (lf 92919001325703) (lf 827422) (lf 92919001325703) (lf 92919001325703)) (lf 1400875) (lf 6241755211) (lf 1099011914909499570)) (node (node (lf 7674638256168252850316) (lf 14630469699) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318457409680) (lf 1089990970819895442) (lf 3522847)) (node (lf 32437673615371) (lf 8120639543) (lf 121510733455517) (lf 3359067)) (node (lf 6509830161) (lf 811075) (lf 8121032807) (lf 3441023))) (node (node (node (lf 11476770955) (lf 14631067738) (lf 11476770955) (lf 11476770955)) (lf 129205167055019) (lf 44535523139599) (lf 66528305946681)) (node (node (lf 12013756563) (lf 14630559834) (lf 12013756563) (lf 12013756563)) (lf 102816485367955) (lf 14161600663) (lf 3457327)) (node (lf 981886983818403978) (lf 833265998702641304) (lf 6375989279) (lf 3359079)) (node (lf 10773348927599370633250) (lf 13893181639) (lf 58830516477995) (lf 9664503824))) (node (node (node (lf 95118293082253) (lf 11677491246) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 53331750412361) (lf 208914994790460)) (node (node (lf 30238650327047) (lf 16241279077) (lf 30238650327047) (lf 30238650327047)) (lf 12416622771) (lf 1794139) (lf 3522875)) (node (lf 8117288054694580748428) (lf 103366643826858) (lf 63229100089443) (lf 3375473)) (node (lf 56628540203047) (lf 15638012103) (lf 130307833233580) (lf 123155503644696))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133051108442136) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88859811120682653817520134) (lf 1044949476249747592) (lf 1892559)) (node (node (lf 43431850270727) (lf 15369355310) (lf 43431850270727) (lf 43431850270727)) (lf 1433647) (lf 6510223437) (lf 3187075)) (node (node (lf 100615582834823) (lf 133056342933606) (lf 100615582834823) (lf 100615582834823)) (lf 12416622741) (lf 12765570287955624935450) (lf 3473729)) (node (lf 18144022454295) (lf 4094124085) (lf 1053968771944571042) (lf 3506545))) (node (node (node (lf 10134560903) (lf 133051376877596) (lf 10134560903) (lf 10134560903)) (lf 7046832169) (lf 129206375243915) (lf 1666395641519816786)) (node (node (lf 783705509597364358) (lf 12482797626) (lf 783705509597364358) (lf 783705509597364358)) (lf 3288719401) (lf 63228026183699) (lf 3178773)) (node (lf 720660063086346376) (lf 828762948696850582) (lf 53332555816989) (lf 3342667)) (node (lf 53328528793625) (lf 4094107697) (lf 1612345848116068390) (lf 3219847))) (node (node (node (lf 900812294115631238) (lf 16643981342) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827831894059) (lf 14027432139) (lf 7852679253)) (node (node (lf 3422740499) (lf 16241279043) (lf 3422740499) (lf 3422740499)) (lf 63225878454323) (lf 7852466261) (lf 3309861)) (node (lf 85232590957988797898440714) (lf 3825541145) (lf 8265136760400524181660) (lf 3342685)) (node (lf 88521156264080) (lf 1876169) (lf 8121032777) (lf 85771570872336))) (node (node (node (lf 11476885643) (lf 1876131) (lf 11476885643) (lf 11476885643)) (lf 3288703019) (lf 12322848423588720590862) (lf 1693419987324829752)) (node (node (lf 86321931657363) (lf 136354072559706) (lf 86321931657363) (lf 86321931657363)) (lf 133603213598867) (lf 1622166) (lf 3309875)) (node (lf 85837127663781805736280076) (lf 33539064487963) (lf 53332287299617) (lf 3178857)) (node (lf 1482921) (lf 13893165191) (lf 15772442827) (lf 136349106503696)))) (node (node (node (node (lf 1204363) (lf 10940022812) (lf 1204363) (lf 1204363)) (lf 127005875314855) (lf 58829979623499) (lf 7315726417)) (node (node (lf 25840603750411) (lf 136351119769646) (lf 25840603750411) (lf 25840603750411)) (lf 25841409253391) (lf 123709085573325) (lf 3260675)) (node (node (lf 12282159239) (lf 136355683172466) (lf 12282159239) (lf 12282159239)) (lf 1499191) (lf 121510733373595) (lf 3178821)) (node (lf 10551681742394114621454) (lf 33539064504349) (lf 827491) (lf 3424627))) (node (node (node (lf 13355835527) (lf 11677319198) (lf 13355835527) (lf 13355835527)) (lf 12416589993) (lf 129207314768011) (lf 134706483716307)) (node (node (lf 82209907429036952849072140) (lf 12483076154) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 401453) (lf 16309199059) (lf 3375389)) (node (lf 828750302635262088) (lf 101167352037526) (lf 6510321741) (lf 3490127)) (node (lf 18143888220177) (lf 175925887434800) (lf 15638257831) (lf 3441021))) (node (node (node (lf 2885804043) (lf 12215148598) (lf 2885804043) (lf 2885804043)) (lf 90068884532266470469812234) (lf 15906513101) (lf 112434528969722038816768052)) (node (node (lf 5570453523) (lf 13825253454) (lf 5570453523) (lf 5570453523)) (lf 63225878437907) (lf 14832804051) (lf 3309863)) (node (lf 120407060603019) (lf 101717107974297) (lf 1008927826794610844) (lf 3440993)) (node (lf 352291) (lf 125358554317000) (lf 136904835915945) (lf 95667175669776))) (node (node (node (lf 15944059559947) (lf 15704809578) (lf 15944059559947) (lf 15944059559947)) (lf 4094042157) (lf 14027448519) (lf 16712106168)) (node (node (lf 954862087250813074) (lf 128657893703776) (lf 954862087250813074) (lf 954862087250813074)) (lf 1482805) (lf 66526426865689) (lf 3473719)) (node (lf 121508719730843) (lf 1414163272303001626) (lf 12986944728738332016672) (lf 3359083)) (node (lf 1876149) (lf 5436416071) (lf 893035) (lf 10939990040)))) (node (node (node (node (lf 1105927) (lf 10469531676) (lf 1105927) (lf 1105927)) (lf 6715398561535624495238) (lf 58829979607051) (lf 202317388120144)) (node (node (lf 43433863667727) (lf 119858981978166) (lf 43433863667727) (lf 43433863667727)) (lf 1360112928808026126) (lf 123709085573265) (lf 3350935)) (node (lf 48932092846103) (lf 1396146674501828646) (lf 120960977617050) (lf 3342661)) (node (lf 10551960965571011592206) (lf 499765) (lf 1876195) (lf 3309941))) (node (node (node (lf 22541666230281) (lf 13825064990) (lf 22541666230281) (lf 22541666230281)) (lf 15637881001) (lf 1053962173263995018) (lf 134156727894226)) (node (node (lf 6493974569610265067656) (lf 133053390143546) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524526737) (lf 14698569875) (lf 3440927)) (node (lf 50031738724379) (lf 31339772813337) (lf 123709890978005) (lf 3342675)) (node (lf 2214797329) (lf 581699) (lf 127008828350631) (lf 3359103))) (node (node (node (lf 5033517067) (lf 13825064995) (lf 5033517067) (lf 5033517067)) (lf 129205167038635) (lf 8707854109071898132620) (lf 1117027413064843444)) (node (node (lf 10403111059) (lf 133054732320846) (lf 10403111059) (lf 10403111059)) (lf 102816619602099) (lf 14832803989) (lf 3326251)) (node (lf 837755303000948874) (lf 136901614297241) (lf 6510338079) (lf 3162467)) (node (lf 1400995) (lf 56630151012359) (lf 1049465172316979368) (lf 113259361976336))) (node (node (node (lf 112709673787531) (lf 16644333688) (lf 112709673787531) (lf 112709673787531)) (lf 12684992683) (lf 1712209) (lf 7852630077)) (node (node (lf 17044108140551) (lf 15436914790) (lf 17044108140551) (lf 17044108140551)) (lf 4094107701) (lf 66526426767385) (lf 3391803)) (node (lf 121508719730837) (lf 103916399648923) (lf 15101198496) (lf 3506539)) (node (lf 56628003282983) (lf 7047094345) (lf 893005) (lf 10201096216)))) (node (node (node (node (lf 2617434119) (lf 10469810204) (lf 2617434119) (lf 2617434119)) (lf 3288670247) (lf 120410416455883) (lf 1990771)) (node (node (lf 96216999387271) (lf 126456051843126) (lf 96216999387271) (lf 96216999387271)) (lf 1450033) (lf 941365585509941392) (lf 3547567)) (node (lf 88520954929289) (lf 101717107957927) (lf 1810525) (lf 3162443)) (node (lf 2214846493) (lf 103916399665309) (lf 1892455) (lf 3424633))) (node (node (node (lf 110511187370119) (lf 1875998) (lf 110511187370119) (lf 110511187370119)) (lf 32438747504683) (lf 6241787981) (lf 133605831098546)) (node (node (lf 7674638256168252850312) (lf 15033172035) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318457376912) (lf 1744981) (lf 3178789)) (node (lf 50029859659787) (lf 66524279136297) (lf 121510733389981) (lf 3391835)) (node (lf 88521223381137) (lf 630857) (lf 7047274569) (lf 3473791))) (node (node (node (lf 13624254603) (lf 15033172003) (lf 13624254603) (lf 13624254603)) (lf 129205167022219) (lf 44535523106831) (lf 66527500640313)) (node (node (lf 14161240211) (lf 15369715802) (lf 14161240211) (lf 14161240211)) (lf 133603213615283) (lf 1720518) (lf 3506479)) (node (lf 981886983751221386) (lf 1116994424628740264) (lf 1843297) (lf 3408231)) (node (lf 1384611) (lf 113812943986823) (lf 1630362445917470794) (lf 15369109520))) (node (node (node (lf 112710479126669) (lf 113261375242286) (lf 112710479126669) (lf 112710479126669)) (lf 12684992653) (lf 5436465225) (lf 208914994659388)) (node (node (lf 10256524826167014998022) (lf 16242221170) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12685058227) (lf 51133398278219) (lf 3350935)) (node (lf 8117414157133615939732) (lf 103366643826842) (lf 106993846205060452603936802) (lf 3408241)) (node (lf 56628003266567) (lf 13490512009) (lf 130307430383788) (lf 10201374744))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x220a488c4b509bd 0x1f3a489c7db055a 0x118a48ac2b50556 0x239c46c85510902) (w 0x1554231455191e6 0xef42d149178902 0x74c2d24919876e 0xad43f3491b839a)) (q (w 0x247e48a861c923b 0x1aca490c7b90eb9 0x249638089238f72 0x16f447949278322) (w 0x13d4401492991da 0x1c02496c5bd1257 0x24941d9492f8f72 0x24ce0a081909263))) (q (q (w 0x211c45c8553035a 0x18c053493591ce 0x1c2e34f870a926f 0x24ae484892b11d9) (w 0x1aec1da869d0e11 0x24ee098837e9273 0x1c1449ec7a10f3d 0x25060a088ac927f)) (q (w 0x1d3a4a1c7b90db1 0x15bc3a7c79f0f42 0x6b42ab856e8f3f 0x251e2de8660928b) (w 0x6544a4c9230e95 0x1a843db86829297 0x253e3dc87b6929b 0x254e34189518e96)))) (q (q (q (w 0x24843ce49558ade 0x255e2de89470b46 0x1f8237ac7b90de9 0x12343e44959891a) (w 0x1c543a486c692b7 0x1d8a4aec3c103ba 0x25862d4895f8d36 0x1e724b1c22b0655)) (q (w 0x2596341894f929e 0x144a36cc92f0db1 0xccc19549678852 0x25ae25a851292d3) (w 0xf3a4b6c7b90ef9 0xf3a4b7c491092a 0x37431f497188ae 0x1af634f86bc92e7))) (q (q (w 0xe024bac1fd0521 0x250c3be4977847a 0x25ee15583b492f3 0x1a744bec7c10d05) (w 0x1ae24c0c6bb12ff 0xcaa4c1c6dd0f0a 0x7cc198498581e6 0x42427349878b52)) (q (w 0x262e0a081929313 0x27402c82bf0509 0x440f88063014a 0x247e2de891e931b) (w 0x263e2a985571071 0x263c46d855b1075 0x26461238292931f 0x264e0d681a90fb5))))) (q (q (q (q (w 0xed42b7865f0c39 0x2656380874b0efa 0x265e0ec82e70029 0x1b8a4ccc3e511c1) (w 0x77416986bf0f4a 0x266e19e83168dc7 0x195a4cec38d075d 0xfec273499f8612)) (q (w 0x1d764b6875c9343 0xba249dc3851275 0x1bd438049a385fa 0x1b6e36d8294934b) (w 0x269e1d989250329 0x1a2e345873909f5 0x4924d4c6a10f51 0x1d4c3a849ab86a6))) (q (q (w 0x15b44d7c709135b 0x26ce3c2872c9363 0x1d4c39749b58f7e 0x1bb24dbc6df0e5f) (w 0x26a435949b98d32 0x25264a4856c9377 0x26f63d587ad0e05 0x26fe0a5814f0029)) (q (w 0x1d2c4e0c7b90e79 0x1bde3d686f69387 0x26fc45549c58d6a 0x217400a49bf90a6) (w 0x5440a4814d10bb 0x27043d449bf937e 0x27264308014938f 0xf3a429c8530029)))) (q (q (q (w 0x1a0a4e5c5390926 0x1a6634c87bd8f7a 0xa544e6c69b0db9 0xccc18d49cf8e0e) (w 0x574007815a93a3 0x57624783ce82b7 0xf3c433c8670029 0x1ba63dc86e893a7)) (q (w 0x1aca4eac2c106dd 0x1ada359c61d12da 0x213c00a46b79372 0x1b743c287be909f) (w 0x275e14a86dd8d06 0xcc2370c69f0dc1 0x1eb43d549d98426 0x277634e86ba93b7))) (q (q (w 0x277e44c833d11e5 0x77437987a70d81 0xa5434e86de8d83 0x1a44372469d8d76) (w 0xf02348c6c505aa 0x1a5c36446df8e1e 0x167431c469783ba 0x278625b84e28d93)) (q (w 0x278e0ea81d90661 0xeca4f2c9a90e51 0x1ee439449e7939e 0x1cfa4f5c74b13d3) (w 0x26cc35c49ed8f5a 0x1a7634e818e93df 0x1c424f8c3330cdd 0x3c2345c3c10d16)))))) (q (q (q (q (q (w 0xc2e18584d702ee 0x135e43f855d105d 0x1eda4f9c42b0a25 0x24be34183b3125e) (w 0xe7440849f5873a 0x27e61ce882493ef 0x27ee423855b11cd 0x23624fec5bd0b4d)) (q (w 0x6524ffc8470aba 0x1d7430e49399272 0x2404360834c9403 0x280e42580148d83) (w 0x524f1c9e30029 0x155c420485990b2 0x15f44214a0591da 0x23ba504c845140f))) (q (q (w 0x155c4788a0b8afa 0xc040784a0d9412 0x20fc2ab88ea941f 0x21842ab882c9423) (w 0x207409a88da90c3 0x165c2ce86369427 0xa544c18194942b 0x286625884e2942f)) (q (w 0x208a10cc1d50431 0x286e45988410266 0x1aee35d87530f81 0x19b23e0c9810329) (w 0xcaa50ec5990b3a 0x1e0a50fc10305c2 0x14ac46d4a218d36 0xf242504a23903a)))) (q (q (q (w 0x1ee43b744a1878a 0xdc2512c79d0edf 0xed2513c395048e 0x25e430c4a298552) (w 0x1e3e3d0878e9457 0x28b602e8063016d 0x1e4a517c7b90f15 0x26f41d847938d3e)) (q (w 0x28ce1ce8a318cfe 0x1ea251ac9bd0cfd 0x28e62ef8a378ede 0x1baa51dca2f0ef9) (w 0xdf2375c78d0f5a 0x28f61c2823d0582 0x19fc3c5c9a90f15 0x28fe11b84069353))) (q (q (w 0x290617e830506fd 0xdba521c7010761 0x291e1d88a45934a 0x1afc524c7a50d09) (w 0x924525c1dd000e 0x190c4234a4d8482 0x1e363d6878c949f 0xeca528c33d1219)) (q (w 0xc9a529c2930db2 0x1a52ac1f30582 0x1dfa342c6870d0a 0x190c315468793b6) (w 0xcec19e880894af 0x26964d2837094b3 0xc6a52dc33d10f1 0x1a7c37e4a5d83fa))))) (q (q (q (q (w 0x1bf60fe85a88d3f 0x16260ed85970b11 0xdbc52fc6f50f51 0x1bbe34d86ee94c3) (w 0x19fa531c3831159 0x1bac3154a6194c2 0x299e19e83b494cb 0x29a624682ad0c39)) (q (w 0x1c1a394c96d0e51 0x155c41b469b8d36 0x157441d496d8aaa 0x10a44b6c96d119a) (w 0x1a6c3c14a6b931e 0x20c2536c3b50d37 0xa4a537c8990aae 0x28ae44189131456))) (q (q (w 0x101a430c8610029 0x155c4174a718b76 0x2243ed4a739106 0x145a53bc83b14eb) (w 0x155c4214a7982a6 0x1e143ba4a7b91de 0x1d8a37cc6f90eeb 0xb2c1b746ef8dde)) (q (w 0x1dc63d687708ec7 0x1be61b886f90bc1 0xa4a53ec69f06d9 0x1e94399497992f2) (w 0x1c7a53fc70f0e67 0xf0420c870f0f4a 0x1c7e29b89ca8833 0x1a024e5c5750aee)))) (q (q (q (w 0x8f41c14a818bde 0x2a161ee84e69507 0x186a543c4b50a39 0x1e843b04a898bde) (w 0x1e864b182188ec3 0x15c24b1c539079d 0x1e4c3164a8b8a6e 0xd427347938de2)) (q (w 0x2a3e1f384e8951b 0x139c22383fb079d 0xb041984a918ae2 0x2a560f283609527) (w 0x195254bc4cf079d 0xc2633586730612 0xaf24b1c53712c5 0xe0a15ec2bf03ca))) (q (q (w 0x26a431542bf8582 0x137a4d4c2cb072a 0x1904335446b88d6 0x16ec3394a998b76) (w 0xd7254ec3331537 0x8dc2eb4a9f85fa 0x19ca550c66b0cde 0x28e43404aa38466)) (q (w 0x2a963ba85e29473 0x8620aec49302b9 0x1e841984aa78456 0x1fbe3f780149553) (w 0x1a8635087a90d01 0xf040038a490e1d 0x182430285868e1f 0xb0c1648a4a9493))))))) (q (q (q (q (q (q (w 0x7f450085a49557 0xc3432b4a018b7a 0x138c2678574955b 0x77e0ef8014955f) (w 0x2ac6335859d0611 0x1be2559c401079d 0x15ec31c46f9848e 0x2ade1718330956b)) (q (w 0x2ae62bb844d0ae9 0xe0a55dc3330651 0xcec3f84abd85c6 0x165c2c34abf90f2) (w 0x15241e4854a8b0f 0x152e246856e8a93 0x138a560c7530f0d 0x135431b4ac3896a))) (q (q (w 0x2b1e2598517158b 0x19aa522ca450765 0x8dc3374ac98ba6 0x2243e842378cd6) (w 0x1a440ee4acb90f2 0x113422a80ba8d23 0x1114139895c959b 0x1a041a28349099a)) (q (w 0xec40b281670cfe 0x9ce38086af0f52 0x111628e84490a2d 0x1ad2567c2e30c7d) (w 0x253c3324ad18f5a 0x15aa4a7c6430d06 0x27b43dd4ad392a6 0x2b5e341850315ab)))) (q (q (q (w 0x1c3a56cc5530a4a 0x9ca205c40b0826 0x9ce0cf839d026a 0x145c28980690869) (w 0xc6435b81948827 0x2b6e1ce83b08d6f 0x15c42ba81c3093d 0x18b256ec3c9078a)) (q (w 0x1cf256fc5e506d6 0x136a350c5030d42 0x17bc2ef44db89ba 0x2b46568873e8e7b) (w 0x2b8620881350a0d 0x2b8e181830d06f9 0x199a572c1330321 0x1e7e2de84f50f3e))) (q (q (w 0x2b9e1e784ad0865 0x2ba63e2819d0fd1 0x30405e80250091 0x1a0c35d8192804b) (w 0x24541da46bb812e 0x1a5437f872695d7 0x1d4220dc0070836 0xacc30c47519582)) (q (w 0x1b1c0ee85c11583 0xe6c1e087150e92 0x19ec34084c705f6 0x18e2576c77d0f52) (w 0x122c30b4aef85c6 0x17245604af18b7e 0x2bce160863a9583 0x1a6618c86990dd9))))) (q (q (q (q (w 0x642376c64115e5 0x120430b4af39302 0x2bde039806c95eb 0x15ba57cc25f1579) (w 0x13d42b54afb88fa 0x2bfe0d387f095fb 0x2b4a580c7bb0d05 0x14945694b038a62)) (q (w 0x2c1e05d87ce960b 0x1eae3d587ad0f75 0x2c2e33d8b098d06 0x19f238bc7170781) (w 0x42c3f84b0d8f52 0x2c4623b8570961f 0x168a589c38d10f5 0x1a0258ac6170eba))) (q (q (w 0x265a3d5c6830f56 0x1a7c3e14b1784be 0x2c6e34183731633 0x180c58ec3eb09bd) (w 0x1bc638686f0963f 0x20ba590c3951021 0xcc2714b23826a 0x6ec5694b2589be)) (q (w 0x2c7e5928b1e964f 0x2c7a594c39506dd 0x1bc418e4b1f8c02 0x2c765928b1c9657) (w 0xce01a8033065d 0x186a596c3550ce5 0x254c2b44b2f8902 0x2cce4b289469663)))) (q (q (q (w 0xcac59ac0310431 0x79c59a4b378652 0x168a59ac3290656 0x1efc3414b398ec2) (w 0x1e0e3c187851677 0x113c2b84b3d8c2e 0x13445504b3f88a6 0x25943334b41879e)) (q (w 0x2d0e0e287f092cb 0x18e25a2c5bd0b45 0xf025a3c65305b6 0x1a1c33d47138e26) (w 0x20ba5a5c6171693 0x540828aff95fe 0x5041b9484b9096 0x2d361ab832e86e7))) (q (q (w 0x1d2c5a7c1ad0ad9 0x1ede34187b70f72 0x144a3dcc0390171 0x175a5a8c4230a72) (w 0x190433f422d845a 0x1c5638a83c096a7 0x18da5aac55b0d05 0xc0c32b4b578af6)) (q (w 0xec25acc6370c7e 0x19825adc34b0362 0x6b4417474f8e9e 0x29fe53f83c096bb) (w 0x14723a9c7530e85 0x2c643414b5f82aa 0x2d862dd85a29633 0x222258ccb1906dd)))))) (q (q (q (q (q (w 0xd2c5874b63968a 0x25442b64a5b94b6 0x15b24a8c52516aa 0x4c4282495392a6) (w 0x1a0c56a8504961f 0x2d561f284de95ab 0x2b523a1c97f0e85 0x22c3e0497f8262)) (q (w 0x26d64da868296cb 0x111c2b84b6788c6 0x14125b5c44916d3 0x1eec3d6873f1646) (w 0x150c408851f0d06 0x12bc1e784a30e7f 0x21fc4408559110e 0x64a3d6cb1f0c06))) (q (q (w 0xf4423347bb8116 0x3cc3c284e70e5a 0x1cb634187c10f7e 0x1cb23c2c33b0769) (w 0x664417872d8116 0x11dc24c87bf8f9e 0x22042ac85710aea 0xf3c3d6860310fe)) (q (w 0x12d458f8887095e 0x1a421947ad963e 0x34e0698a0e9647 0xbb22c3c1db0b0d) (w 0x75410b42ed83b2 0x19562ce8654842f 0xbaa2c5c1db0b15 0x75c13042eb83b2)))) (q (q (q (w 0x98e0eb826284c3 0xba210dc1d50435 0x16744cf42e983b2 0x195e2ce8656933f) (w 0x175a2eac5990ba9 0x166c2ff45d78b32 0x17ee2cd85fa8bff 0x268a2fec59b0bf9)) (q (w 0x76c52449a383b2 0x292626a8aac941f 0xf6a126c1cf0499 0xee420e43db876e) (w 0x93e0e7824e883b 0x193a2e5c5910b95 0x74416a464f8b2a 0xb4e0e882d285ab))) (q (q (w 0x80a168c1d105a1 0xeec2544203839a 0x12ae1dd84aa8953 0x81a125c1cf0495) (w 0x7341024207839a 0xf661db83d8840b 0x15fa2c0c1d30b01 0x74c2c1457f83a6)) (q (w 0x28660828a188b07 0x1b8a499c55b1265 0x21d436046e383a2 0x2ab62a08adc8d83) (w 0x293220dc3b90835 0xee42054a4d839e 0x2b762a98b048817 0x1a4a8c55712a1))))) (q (q (q (q (w 0x1a5400346938d26 0x1a2634480068d2b 0x1a346c68d000d 0x1afc0ee40078d1e) (w 0x1afe36181dc8d1f 0x772361c6c503b9 0x1c441e041dd8d8e 0x1a0e3e186828783)) (q (w 0x1ac2352c70d0d49 0x1e943ab46b18e1a 0x1b1e3d287188d8b 0x1b42365c7a50d95) (w 0x1e9c39046d18f4a 0x1a263d386888e1b 0x1a321e0c7a70781 0x1e6c35f468d8f36))) (q (q (w 0x1c463cd87128d7f 0x1a366c77b0d99 0x1dec36140078ef6 0x1c4e3a487248d87) (w 0x1c52349c7490d25 0x1bfc36b47158e92 0x1a5637f86948daf 0x520eac1d50029)) (q (w 0x76c00a41e383c6 0x72e0e5801483b7 0x520ebc1d70029 0x78400a41d983b2) (w 0x1bfe42a801483c3 0x5238cc8650029 0x21ac00a4721905a 0x1d2643980148e4b)))) (q (q (q (w 0x523abc80f0029 0x21bc00a477b90ee 0x563e680148f37 0x7c2006c00d03e1) (w 0x4c0f840118022 0x7c61de85808027 0x160a2bfc3bd0afd 0x163c0f84581877a)) (q (w 0x15fe2c7857e83e3 0x162a2c0c58f0b01 0x165c50745838b2e 0x1e962ce8a488b17) (w 0x185a3d3c4490ae1 0x222c2de87c38bde 0x4dc59447cd8f5a 0x20b619089a2901f))) (q (q (w 0x21563d685870c6d 0x20ba432c0d909c5 0x21be4a6886b8ab6 0x16f42f786170efa) (w 0x1354447857108ee 0xf3c44488550ca2 0x1eb44458881110e 0x21de1d3866290e7)) (q (w 0x276c3ce86190cfa 0x2cec580894d1442 0xf3c2578872941f 0x2c940ec4873910e) (w 0x37428984130856 0x12cc56385370c7e 0x161c44383cf10e6 0x340ec48738f5a)))))))) (q (q (q (q (q (q (q (w 0x11dc3e64a498022 0x1f3439f85708f9b 0x128c4358b3b1442 0x1f3656d88108e7f) (w 0x21ca582c38b0761 0x215444488810e7e 0x141409b88108e7f 0x223a42ac51f0a86)) (q (w 0x104456b473f8e7e 0x1cfc4438aa095af 0x2ca61fa895c8e7f 0x2db62b8848f1639) (w 0xed2247c48f0c19 0x17144ae4b6f8696 0x21bc3d445c58b86 0xe7433f486f9102))) (q (q (w 0x147c2a1881110de 0x2db4439873f0c82 0x2c8433f486f90e6 0x98a590c51f0a86) (w 0x36c5544b6d80ce 0x9dc1d24b718016 0xdfc13b826296e7 0x25343804b758706)) (q (w 0x2de61e8847496ef 0x1412247c48f0ae1 0x1ea44f6867f1276 0x22045bdc94d1602) (w 0x2204435851f0946 0x2704435885496fb 0x2df443d8b210f52 0x186a42ac4a31102)))) (q (q (q (w 0x1a6c30d4b218f06 0x21cc42a848e96fb 0x21bc31986410f5a 0x3cc271448f8e7e) (w 0x215634986e68e7f 0x12d429c8b690a25 0x123e439848f10df 0xc62439c2b303b9)) (q (w 0x133c5624b698de2 0x18e4268863e958b 0x2e062d984de96ff 0x2b125c1cb5510fd) (w 0x2cea5c2c4cf1702 0x2e1e445873d0eea 0x1df45c4c2b50c35 0x137c1e88b669717))) (q (q (w 0x21fc20988810822 0x123c5c2857108ee 0x1eb44458887079e 0xf3c257848f16aa) (w 0x104c4404b67910e 0x2e3643f8559095e 0x2d9c5c684af16a9 0xf3c24787ad170a)) (q (w 0xe6c34b4b67910e 0x24544fb83b2970b 0x26ee4dd8680971b 0x2e3e1c6869b0765) (w 0x2b825c1c5591705 0x128c5ab4b918a56 0x1ea41ce868096af 0x17bc4178ae11382))))) (q (q (q (q (w 0x2b862a188110a3e 0x22c23289e91715 0x12643e785ef105e 0x1044570857108ee) (w 0x1eb63d6888b16ce 0x1eb45c9c60710fd 0x26d4232448f891e 0x26d603182628f5b)) (q (w 0x19f25becb7d0765 0x2ddc1da4b958d0e 0xed449f8666972f 0x4c0068a029733) (w 0x128c31d4b9b8022 0x2e7e121895c973b 0x1eaa55ac2c11569 0x2e8644587ab8bde))) (q (q (w 0x25aa4b4c2c112d1 0x2c825d1c4470a72 0x2e8c4404b218bde 0x15c25d1cb67091e) (w 0x2d9c24788810a72 0x54443d448f9746 0x2e9622385129747 0x22025d3c4b909d1)) (q (w 0xfa4274486b90d6 0x144c20f84d69753 0x123c4358539096a 0x276c33f448f96ce) (w 0x129e253840a96cf 0x1d7a5d5c3d108c5 0x17bc5b1867b13b6 0xf44301888b0afa)))) (q (q (q (w 0x133c28f8b1d09be 0xf3c247888d0c86 0x2d8e4478889110e 0x118a52dca5b0761) (w 0x17bc208867b13ca 0x2794300888a93cb 0x2d5426f887f07a2 0x223c32184770a3e)) (q (w 0x14dc4408b63099e 0x123c4468887079e 0x1c2c52d84e293cb 0x6644fb867f0f6a) (w 0x223c28f86430aee 0x133c4f2848f111a 0x279644383cf0a82 0x2d8c4f28b831101))) (q (q (w 0x221c1e78537099e 0xf3c26a8aa093cb 0x1a8252dc9e5110e 0x137a350c5ef0822) (w 0x2d8e33585ad8b5a 0xf3c26a84cf14b6 0xec24f2c9e5110e 0x2c2433f4a5b96ee)) (q (w 0x203c31285049707 0x1ca4231480f8cfe 0x1c043e64bad8c2e 0x7143f8894d0696) (w 0x221c1e78aad093e 0x27942ba81990ae2 0x2ebe0798af28f9b 0x24525d5cbab09bd)))))) (q (q (q (q (q (w 0x27942ba4bb18386 0x2ed607984e69767 0x247c5dbc6071111 0x15c423b87cd092e) (w 0x223c4a6877d13ca 0x2ee616089848f9b 0x1daa5ddc6410c4d 0x289439e476b8e2a)) (q (w 0x2896321857d128e 0x280a5dec4ad1639 0x2efe2718b2501ae 0x2f06289851700d2) (w 0x221c1e78bc3895a 0x1f345e1886a978b 0x1f364f28887079e 0x2f1e2fc85f712b9))) (q (q (w 0x2c725e4c49f0ae1 0x1f3444386011682 0x20bc5c888109683 0x2f244be81c30ea6) (w 0x222c43f8bb313ca 0x2e2a5a0c8811682 0x125c3e78477129a 0x180c44585ef0ae2)) (q (w 0x27945e189e51682 0x138a5a0c887079e 0x19043374b8b8946 0x2f2e33f8bb38666) (w 0x24ba5a5c6411695 0x4dc4074bcd871a 0x1a6c30e480f8a56 0x2f144354bcf876a)))) (q (q (q (w 0x14124f2c9e51682 0x2dc25a0c1350a56 0x2dbc3f84b7181c2 0x70c0cc81c1122a) (w 0x60406880ee96df 0x128c26f4bc5830a 0x2f4e2818bd187a2 0x12aa5cdc8871735)) (q (w 0x741ed4a7f94fe 0x2f5e27f862697ab 0x15b2598c4811661 0x2f525ecc48116ba) (w 0xf0423284630e36 0xec25edc4f10ac6 0x8943314bdd8376 0x19ea5efc5c90c3a))) (q (q (w 0x2f4c48b4be18bde 0x137c06d84bc97c7 0x2f9e1f08be589ce 0x2f664be89ad17b1) (w 0xed239ac7350955 0x2f542314be9853e 0xfa44c44bd588ca 0x2fb65ae8ad297d7)) (q (w 0x139a5f7c52517b1 0x6434a4bf18216 0x2fce233846300a2 0x17e430d826f0cf9) (w 0x15fc31482f103ba 0x19842e387150eb2 0x1e3c321894f17be 0x2c044ed87bd127a))))) (q (q (q (q (w 0x253a5facb3b1442 0x33c2544bf7875a 0x2efa5fcc6290c4e 0x2fee2898517085e) (w 0x146425b814f1405 0x14420e4bfd8a26 0x2e25ffc46708c6 0x12d45e04c018896)) (q (w 0x186a601c51f1783 0x251c5fa85ef17ee 0x223432184810ade 0x2214297852d1806) (w 0x2204447884910fa 0x26b43de893d17de 0x2fd659d8a2112fa 0x212e425810915fd))) (q (q (w 0x2ff257fc10f1751 0x22245ed840917d6 0x1fc4275887d110a 0x280a5d4c51f09ea) (w 0x10bc5fd8989096e 0x2f6c0848bfc97b7 0x222c5ff83d109ce 0x1c8c2b18ba90afa)) (q (w 0x13ac43e88850e22 0x147c27a87f109e2 0xe3433e47119102 0x204429787108e47) (w 0x1e3c3978bf90a62 0x1b7c39987bd12fa 0x21f4442852f0c86 0x139a388c4eb09e2)))) (q (q (q (w 0x10f42ef4ba987a2 0x2fbc388443d8886 0x2f04446888f17ea 0x1c465f788810a3e) (w 0x153a3b6c6970ed9 0x137a5faca87029e 0x26bc2b54bf787c2 0x2ff65fb8b1e97f7)) (q (w 0x10bc1e183c517e9 0x2f625fac4b5163e 0x190c5f047118e22 0x30160a78a8697b3) (w 0x301e0aa842f0a31 0x30260aa842f0a35 0x2cd2605c0d30255 0x195a59ac657133e))) (q (q (w 0xfa42734c0d861a 0xe0417f82ea981f 0xf8c2734c118706 0x30561f183ce9827) (w 0xe0a4a4c9490321 0x5341c04c1780d2 0xed260dc25f1833 0x4145014c1d8e02)) (q (w 0xd244ce4c1f8212 0x197433f4c218566 0x9ce29582729847 0x2d6e40889f716b5) (w 0x1f3c40881b31719 0x2e345ad8b42971b 0x2d6e2f7888a9687 0x2454444861b0c02))))))) (q (q (q (q (q (q (w 0x123c23b849b123e 0xd2415983ae923f 0x19fc326864b178e 0x2dbc5a14b8d8d02) (w 0x30962fb86169687 0x2d0c2ba4c2788f6 0x1c4444186830e16 0x27dc5c14c29911e)) (q (w 0x220c614851f0a76 0x223c44686430e22 0xf141fd8be49857 0x2f9e1e28be6985b) (w 0x150c3e68c2d0aed 0x276c5a1867f13ee 0x147c3418b010e16 0x22343218c2b1852))) (q (q (w 0x1f363888883111e 0x2d0a48fc783123d 0x247c2bb4b4396ee 0x1c4444187cd111e) (w 0x247e0798b8a8f9b 0x220c4478b430f99 0x128c31547118e22 0x2d0e20485188f9b)) (q (w 0x30a624282b50c39 0xec2615c2e30651 0x14f41e74c2f8666 0x19043364c318a7e) (w 0x932619c3330cdb 0x172a61ac6bf0da6 0xfe4296852f0ed6 0x186c2b6856f044e)))) (q (q (q (w 0x25f451089ad0c2e 0xbf4176476b9676 0xed261bc331065e 0xb343424c398666) (w 0x19d443c86df0c56 0x15bc2b6810f09da 0x128c25b884b1406 0x2f6c26f84e70fe2)) (q (w 0xf441eb83d30122 0x30ee0878c0e97b7 0x10bc2328bdb08c5 0x212443e88850812) (w 0x20441b88ba297b7 0x2d3c09885310cf2 0x2f6c28c85eb047a 0x16ec30b8c270bda))) (q (q (w 0x1ef43c788870612 0x28844d98b010dee 0x22344be89ad1676 0x220c3888bc30902) (w 0x22242c48881105e 0x13541844b4f8c02 0x2f0e2e683089747 0x2eae204850b1755)) (q (w 0x147c44184810f6d 0x1daa3dbc82f169e 0x196443e8885035a 0xe341d8476b8b3e) (w 0x139c2d8832e969f 0xd5c085867317b7 0x1c44240876a987b 0xe341d9476b8bde))))) (q (q (q (q (w 0x1dae3b5888a987f 0x2bcc06580910d09 0xb1c3144c418f82 0x1b5c34b824b0c92) (w 0x19ea36bc849110a 0x1b5c38b852d0c8e 0x185c30d82670b82 0x10542068af10bc2)) (q (w 0x22145c384810bde 0x1ea43be857d10fa 0x1dc43de878f129a 0x1dac444888b1602) (w 0x1edc4178883111a 0x8ac1918216882b 0x1b5e27385b90062 0xdf41c080dd05d5))) (q (q (w 0x1ede2dd86168ed7 0x2140458083160d 0xa7c0ca825704be 0x17b430e80f30bd6) (w 0x101420087b709ce 0x1622583c5bb07fa 0x10041844c438c02 0x12644f24c45878a)) (q (w 0x20bc3968c450f9e 0x11dc2ba8199110e 0x1cb620a87110ae2 0xe744fa86130d01) (w 0x311e0cc894d0f52 0x3cc5838ae510f5 0x66462384e71756 0x3114184857707fa)))) (q (q (q (w 0x162429d88110a3e 0x1cbc4ee894d0efa 0x14e44f28bc312fa 0x1054440872d0a6e) (w 0x2c1e41788870e22 0x312634786d10495 0x15dc62385ef0f6d 0x147c4458c450612)) (q (w 0x25343be853b1022 0x1cb429b853913ca 0x221c38884151102 0x1e3c3134415960e) (w 0x22c49c472d8f7a 0x2fbe5f78882960f 0xb841984c47882a 0x19ba626c10d1897))) (q (q (w 0xc3432a4c4f86a2 0x314e0988af298a3 0x4b262ac5cf1659 0xf244f24c578082) (w 0x2e3c30e4c59878a 0x175c0f38654971f 0xff43008c5b9542 0x13f4443830917ca)) (q (w 0x311c62c8711082a 0xf4423b8bac98bb 0x17bc5708be50ae2 0x2f0c18489e50b76) (w 0x222c20884fd110e 0x3164388841518ba 0xf445f24ae1988e 0x2f0e2dd8ab0975b)))))) (q (q (q (q (q (w 0x1ef43b08bad0b46 0x13f457088890afa 0x105462e888b111a 0x10566238c590e22) (w 0x2b72253c4a5094d 0xff426f4ae18376 0x194c6274bad963e 0xb8c12b837c988f)) (q (w 0x28c41c2838d10f6 0xd5c5cd87f10376 0x2eb25cdc33306aa 0x12ec31f4bad896a) (w 0x27a44e08be28977 0x313e07c819097c7 0x16ac31b85ef1695 0x16ec1fe8b1d0902))) (q (q (w 0x137c28f888b08b2 0x317622683ce9697 0x1f0a62fc2e306fd 0x2eb45a54c618902) (w 0x1b7a5a5c4b51782 0x20bc27682011882 0x1fc418c831b08f2 0x222443c856b0ada)) (q (w 0x2e6c4258c1f07da 0x22145fa8b1f17fa 0x1ef44dc884910fa 0x12d427180f31782) (w 0xccc33586530c82 0x2fbc4408b4b0ce6 0x1054441894d0e96 0x190433d8b5b0e22)))) (q (q (q (w 0x220c3888b4b0cd6 0x1ea420a8bef1102 0x2fbc4408c03129a 0x2ec42a6484b882a) (w 0x1df430e85710aee 0xf0c62c84fd129a 0x212c24784010b76 0x24444404b1f882a)) (q (w 0x123c1fe8b1f1697 0x153258fc4151096 0x2e6e2b885770386 0x10041e18c5909fa) (w 0x1f3c20a884b091e 0xff45a58b1f090a 0x2c7e20a884b091e 0x2cda3c1c7830c39))) (q (q (w 0xdfc5894b4b85c6 0x128c31985050262 0x25f43a9888109be 0x25343d4867f070a) (w 0x15da589c4150c82 0x2c4c1fd8b9b0f7e 0x2c7c33583c318b2 0x1c444258415091e)) (q (w 0x27de4fb8a308f7f 0x554408839510f5 0x2eac28e853b177e 0x1cbc33f84b51782) (w 0x1efc4a6897d0f52 0x212c58f866b0c82 0x27da3dfc711082a 0x1f3c2bb81990386))))) (q (q (q (q (w 0x19043df8477090a 0x2c7c33983330cd6 0x2baa3dfc7111096 0x10042b847cf8332) (w 0x27de4258415091e 0x15c42ba849b0f9d 0x19cc199894d0e02 0x123c3df851f13ee)) (q (w 0x105638884151096 0x1062388c395101d 0x1784323841980ae 0x87c4ae47bf8cf6) (w 0x9a432386490f9f 0x186457886170876 0x2e1c2d285e10cf6 0x22245d0857d0bde))) (q (q (w 0x1dc430186071116 0x2c043be87a90ec2 0x21f4442894d0f7a 0x223420a887f1092) (w 0x180c5ad480f8b76 0x21fc4a687a90cf6 0x203c3358641082a 0x212e30a83b4901f)) (q (w 0x280a407c80f1105 0x2e4a4fbc0a1013a 0x10043354aeb882a 0x2e1c2f787be9627) (w 0x1ea420a887d110a 0x222c5808771129a 0x1ede21d87b68f7f 0xdfa58fc0d906fd)))) (q (q (q (w 0x30c428c4b5b861a 0x1054301887e9727 0xf141ee8be49737 0x3a607480e29757) (w 0x13a25d6c6430cfd 0x1ea45ec4bb18946 0x222c447888d129a 0x2f061e0871a977f)) (q (w 0x203e4078b9b177d 0x2efe15782b30d2d 0x1b8a5f7c3110cc5 0x1e5c3274bf585e2) (w 0x2fb444147978e2a 0xbec263879697db 0x300e0aa8af897fb 0x307e25c810d09c5))) (q (q (w 0x19ea620c6510c6d 0x2ada5fec68117fa 0x1b0a3d0c2e30f42 0x186c3ca85c104de) (w 0xbec243864f0c2e 0x2bc433d8bfd098e 0x25345d0877d0f52 0x22245cd888b0bde)) (q (w 0x212443e888515d6 0x2fb4407861f1106 0x1df432d86168d87 0x17bc584894d0cf6) (w 0x185c2438aec8f2b 0x222c2f7894d0efa 0x212443e88851736 0x2bac44485bd09e2))))))))) (q (q (q (q (q (q (q (q (w 0x1b0e361888317da 0x2a5a407c4b909c5 0x1b941684a978892 0x1784578841895d7) (w 0x2cec5c387711442 0x21f4442857d1602 0x2edc44585ef082a 0x1494297852d0c06)) (q (w 0x105443f88830d86 0x2ebc5474419911a 0x4c40a5882f1406 0x147c25a89f30a2e) (w 0x105443f85311022 0x1b0c29288810832 0x36c5aa44199106 0x1982361c3e509ce))) (q (q (w 0x1d3c2b7482f8f3a 0x173c1ad86728e9f 0x15bc42586669407 0x25344d6893d0e02) (w 0x1872333c97d0f7a 0x2d7420c484b8ea2 0x5742bb44199106 0xf7425c84de9107)) (q (w 0x2d764cb837e95db 0x15c25cdc105024d 0x142c26f4baf82ba 0x191c1f787ce976f) (w 0x169430c82fb04d2 0x2e8433d86170b46 0x15c4558851f0b76 0x276c510840f0bc2)))) (q (q (q (w 0x2cec5c387610ee2 0x22342be87bd1602 0x574424887d110a 0x2224443841918b2) (w 0x180c44585ef0c0e 0x2afa3e7c41510fe 0xe341da887b18be 0x24543418ba10e16)) (q (w 0x70c0e0816902e6 0x15c40cc851f0a9a 0x1f3c24783c30aee 0x221c20c8c5902ba) (w 0x220420a887f0c06 0x2f645eb8b868f9f 0x1e3c440857d0c86 0x223c58089db0f7a))) (q (q (w 0x222c30388890f9e 0x212620a887f0c06 0x15dc2b88b6f0a99 0x2124446848f0786) (w 0x1f3c44786830e16 0x221c20c8c5902ba 0x1efa3e7c41510fe 0x223c1f68ab10f6e)) (q (w 0x147c29c8bd913ca 0x2e1c4ed8a210ae2 0x22342be8b011676 0x221c20c8c5902ba) (w 0x222c2f786071112 0x13f420a887f0c06 0xf7426f47b78f9e 0x123c424c4b50f7f))))) (q (q (q (q (w 0x21fc20c87cf0f6e 0x21423a4415882a 0x1ede2678b1c8833 0xdc23e7c72f0eed) (w 0xb3c34248858d3e 0x19343258bc69113 0x279622580809117 0x198a55fc1370a09)) (q (w 0x36c0ea4b6f93be 0xf9c2734b878062 0x1a3c368824e9743 0x2fb61a588a497af) (w 0x30fa62cc25d0705 0x1a024d8c5251362 0x13d44524c63872a 0x171c2e48bc698cb))) (q (q (w 0x31a634d8a8898cf 0x31ae09c813d0d29 0x31b61a283970761 0xe5c1d882f90cfd) (w 0xa84152868e98df 0x26964d28c3e98e3 0x31ce09d813f0d25 0x31d62a18541079d)) (q (w 0xd0c1d84c778ae2 0xa940ee4c79870e 0xbfc1c14c7b8542 0x444274c7d8702) (w 0x204a63fc89d0026 0x31fa640c543073a 0x14420d4c7f801a 0x33e06786e28837)))) (q (q (q (w 0x31fa641c9eb08c9 0xb9c1bf4c7f913a 0xaac2de8b98990b 0x60406881849733) (w 0x28404e884e81a3 0x213c4cb84ba990f 0xb7c32986389913 0x323632d867a9917)) (q (w 0xdf25abcb570e79 0x64a647c38101ba 0x2182648c1350ab6 0x181c4b64c9380c2) (w 0x325e23784de992b 0x25b44c783cf095a 0x25b424884951422 0x326e06b88609933))) (q (q (w 0x293c4ab85611629 0x158642385bd0afa 0x263a4abc60314f5 0xe5437c4c9d8a26) (w 0x2a3c01584748df3 0x283437c4c9f87ce 0x54c06e88330c7e 0x32862ec8131131e)) (q (w 0xe545138a5f1501 0x21840aa88331947 0x17642f785871942 0x32860988a05131e) (w 0x30c4405851d12ae 0x182c5398c9d0a3e 0x327c303898f1422 0x14724abc96d1932)))))) (q (q (q (q (q (w 0x13a423a809d1936 0x25b464f895707ba 0x1be24abcc99131e 0x20cc4058c9b8bda) (w 0x14340aa814f08ae 0x16ec59c4c9d8262 0x15842f08ab10ee6 0x3274036823d0bde)) (q (w 0x29cc53d8a0d00ee 0xf743058603079e 0x284404e847507a2 0x25b43038a051076) (w 0x12d442284ad1932 0x11d203bc98f12ae 0x138a2b0c3e70142 0x12dc4ab4b3981ae))) (q (q (w 0x1dc4304957931e 0x32644b6856112ae 0x255e0f9829480ef 0x3276086810f10c1) (w 0x25b264fc4b71671 0x137a652c07708e2 0x1d842d24ca7896e 0x1cf40fe87731953)) (q (w 0xf3c5378a711957 0x12b464e8027141a 0x29cc26f84e71222 0x284465388610c16) (w 0x10ac20f84091932 0x29ac53d896d131e 0x32545028ca500ee 0x29c61bf883280ef)))) (q (q (q (w 0x32563a689db1501 0x202a5d1cba30cd5 0x29cc28f8c311942 0x284430585130a3a) (w 0xf9c53d859f131e 0x32664b684df07ba 0x28e41c2839514e1 0x138c50680d90bde)) (q (w 0x143c6188ac51016 0x167c2c38a7b0a3e 0xf7420f83cf0812 0x326421588611422) (w 0x25b426f83e7131e 0x143c59c85168a1f 0x263c64c842b10c2 0x143e4b684df07ce))) (q (q (w 0x185a51ccc5b0611 0x16f43138a3b9476 0x28e2538c847149e 0x1b844ab4b398786) (w 0x167c5088b3892af 0x2ce64c784ad096a 0x29cc0fb82410d2d 0x19241ec871d0c16)) (q (w 0x16942f086270046 0x1df4490876f145e 0x25b422c8b150c2e 0x1f24246883d1056) (w 0x2f0c2f7883b00ee 0x284459c83cf07da 0x1f242468a71095a 0x29ec2f7883b00ee))))) (q (q (q (q (w 0x263c25a8845141a 0x25b203bc50f0946 0x180c03b450f8c06 0xafc316407792da) (w 0x189c375831a94e3 0x19ac33986410666 0x137c5c384e68dd7 0x1dc3038840962b)) (q (w 0x1bbc2d4407792da 0x1ea454046ef8636 0x5540a988609673 0x30c440e8ca3115a) (w 0x147428981310a3e 0x13a454783dd08e2 0x1dc2ab898f1422 0x180c53d860b14e6))) (q (q (w 0x2c9443044e992da 0x263c06b8155170f 0x11c426f4bc389d2 0x11c64b6898f0a3a) (w 0x207262dc09d10c1 0x137c1ee8c311946 0x284428f8bc3115a 0x29cc03b8557131e)) (q (w 0x25b43018a7b0c16 0x2e1a5e1c4710262 0x11c406b8bc313e6 0x11c64c7896d09d2) (w 0x18642d282890bc1 0xa26510895f0eea 0x13a6544824712f1 0x7f450086eb11e5)))) (q (q (q (w 0x22b40aa8c9d14de 0x1f6c489808909d2 0x128c23b8401092a 0x263c23884b511e2) (w 0x3cc53980770aae 0x25e64b683dd09ce 0x280623a802b1925 0x25b41ee84e712f2)) (q (w 0x25e64c78471096e 0x12dc4b684dd1401 0x2072500c98f08e2 0x53c22b88ad1936) (w 0xf9c430805b02aa 0x29cc25b8a0109ce 0x28344bc83cf0262 0x28143018a7b096a))) (q (q (w 0x25b430585190c0e 0x28444c78471095a 0x1a72500c0770aae 0x2074537819d03fa) (w 0x22b40aa8151193a 0x244c079808909d2 0x11bc24884e70fb6 0x25e41e78a0108ee)) (q (w 0x29cc53d8131141a 0x182c3018519140a 0x155c4b68a110c0e 0x11c425684b500ee) (w 0x11b44b6419d931e 0x1dc439e4491833a 0x2834655469d8ebe 0x182c2dd8a0514e6))))))) (q (q (q (q (q (q (w 0x29bc24884070c0e 0xf742738c9d004e 0x10ac53d83cf10c2 0x6742048a6b083e) (w 0x12b425b896d1422 0x6764c78471096a 0x8f412382c114c5 0x28462d44918c5a)) (q (w 0x263c23884b712da 0x1e4453888ac8ebf 0x28ac144823d048e 0x67428688f10946) (w 0x155c2878a0d14f6 0x263c23884b500ee 0x1d7c0428a73140a 0x16ec5d189288ebf))) (q (q (w 0x17bc25a8a110ebe 0x25b4303850f14f6 0x155c238898f033a 0xa243d8475f80ee) (w 0x23cc49485ef17b2 0x1d7c23a83dd1472 0x23c42568a1114e6 0x143c5068a7b0a3e)) (q (w 0x25b43038a05096a 0x263c238819d0a16 0x25b430580770aae 0x244c23b8a888a1f) (w 0xf3c3018a7b092a 0x12b40ce850f089a 0x155c508898f08e2 0xa4a3afc96d00ee)))) (q (q (q (w 0x1df43708a2f0922 0x29ec506875f0f12 0x2243038603140a 0x23c42518a731226) (w 0x12543ed850d096a 0x12b40ce844d079e 0x143c508898f08e2 0x182c03b855712da)) (q (w 0xad4544407792da 0x67654087b11442 0x11c613d82ff0749 0x3172248c0d903b1) (w 0x143e28e8519099e 0x138a3afc4b912e5 0x17d433e479181be 0x12d431f47b18712))) (q (q (w 0x18dc181863e90c3 0x9a4525496d896a 0x25b4174863e92e7 0x96c60842e9896a) (w 0xad46348c3e92f3 0x2806109832e931f 0xcaa502c1bb0ff5 0x8640f3822b05da)) (q (w 0xaac1484a0d986e 0x7fc0fb8a4a9423 0x298e25784e29457 0xafa535c57d0c4d) (w 0xafe148831d047a 0x1862537c40908e9 0x19bc2dd8641172a 0x28744814a718ce6))))) (q (q (q (q (w 0x29ee368868e94e7 0x2e1e1db8bc107b1 0xa425cac78d0c55 0xb2c18b4bc18dc2) (w 0x316e30388f69787 0x139a3c2c2ab0f09 0x1b6414843e587ca 0xef42c78a4a98bb)) (q (w 0x324e19d831a98d3 0x244264cc3fd09cd 0xd7264dc3cf07c2 0xd763378237060a) (w 0x1e3c18c8bb30c55 0xfac2734c9d9372 0x146422985ea9943 0xa042ff4ca58846))) (q (q (w 0x32ae64c8672994f 0x295a656c6430cc5 0x3842714caf8582 0x32ce11e806c9963) (w 0xdb265ac1fd11d9 0x5721c8c2c30722 0x2a4a65bc5770a82 0x1c45254a9383e6)) (q (w 0x15f4314406f80de 0x23404b87c880e3 0x20dc04487d69973 0x135c20a4cb99972) (w 0x32f6242861c9977 0x1b760fe86dd052d 0x275a65fc0970f81 0x32d444c49d783fa)))) (q (q (q (w 0x1204641856e996b 0x330615589389907 0x1462661c39d1039 0x18da662c4230a72) (w 0x4cc40c4cc7896a 0x264a664c8a9106e 0x24e2665c1990182 0x332e03b8ccb122a)) (q (w 0x332c41c8ad91075 0x32e46654ccd9972 0xccc0f080610176 0x1ada665ccbb01e6) (w 0x2bd444c46b780ee 0x1ae451086b7112a 0x61465c81990326 0xac0ac80ef0176))) (q (q (w 0x32ec66580091312 0x1dc09880f30666 0x1a6441846b78a8a 0x3cc19980770d6e) (w 0x15dc0b4854c8d6f 0xb0435b4ccb8ae2 0xa041c08ccb05fa 0x32ea35bc9a30bda)) (q (w 0x153405d8571199a 0x102421983a100ca 0x128c35b85eb050a 0x180c30285bb0666) (w 0x10141fe83c50786 0x326407984b50802 0x268c12b86011542 0x8dc33782fd1492)))))) (q (q (q (q (q (w 0x166431c863701c2 0x2c8c1c046b78cd6 0x95c13e827b0bd6 0x17ac02f84329647) (w 0x12d459186b70506 0x180455083c30c06 0xbf452489a304ae 0x18dc07082370cde)) (q (w 0x10ce33585990c72 0x186235bc48108c9 0x329c1c049a38556 0xe3453e86829647) (w 0x92c34986d494fb 0x440068748999b 0x344294ccf91fe 0x86a668c8b10022))) (q (q (w 0x3342669c29d0c12 0x133c25e4cd18026 0x443904cd58a1a 0x119266bc83f001a) (w 0x12142088a890e52 0x20fc0098cd699b3 0x18e45bf899e99af 0x337601f812699b7)) (q (w 0x337e29885251035 0x3386117822b0539 0x1fea671c58b0c71 0x1ba672c8e709ea) (w 0x12343cf4037806e 0x149c40a406f8372 0x1d6c0f8479f915a 0x10442314ce78d2e)))) (q (q (q (w 0x33866708cd299d3 0x10d2675c3d108d1 0xcc2676c51d088a 0xbac1bf4cef8422) (w 0x190c46b4cf19482 0x33d6321890a99e7 0x153267bc6430fc9 0x227a67cc5751572)) (q (w 0x19045ce4cfb8afa 0xf0c1e2854c973b 0x288e66f8a2299fb 0x210a67fccfd0ae9) (w 0x11dc2bb4d018bde 0x138c59281109a07 0x341e28f85749a0b 0x82c684c09f0539))) (q (q (w 0x126c1e74d0b8572 0x8b43394d0d8932 0x343e3378655078a 0x89417b843f1651) (w 0x19f433d861704de 0x53c28c4b298c32 0x340a689c42f1a23 0x19c1bf4d158332)) (q (w 0x27405087209a2f 0x3466240856c8143 0xaac68dc5bd0c31 0x347e02181269a3b) (w 0x1eb2690c6c70d1d 0x55a3d6c5590822 0x1e3c316415780d2 0x157c03b8b269a47))))) (q (q (q (q (w 0x349e20888389a4b 0x2e0a694c4110a0d 0x54428b4d2b8c82 0x2f9400583ea9a5b) (w 0x17bc59e4d2f897a 0x34c612385e0967b 0xcaa699c5251071 0x12e431f4d3599b6)) (q (w 0x34e62e683ce9a6f 0x211a69dc06902bd 0xcec5cb4d3d8ce6 0x258459d4d3f8376) (w 0x38417649618afa 0x350e18186331a83 0x15c41e283c9093d 0xca26a2cba30612))) (q (q (w 0xff41e74d478606 0x2a2c286853909be 0x1df430b4a8b8ae2 0x137c1fe8b1c9a93) (w 0xca406c82ec9a97 0x4240964d4d865e 0x66c6274d4f807a 0x137c1fe8672989f)) (q (w 0xf0400082069aa3 0x172c3b387690d96 0x20ea3b3c5910446 0x6f64c987c9037a) (w 0x20a3b4c4811129 0x14ec2ba499380be 0x3556075812e9aa7 0x31426abc0971129)))) (q (q (q (w 0x37c66a4d5989aa 0x279602f89e499ab 0x27da116c5990459 0x4c52449f78146) (w 0x33be0878cee9493 0x1eea5a0c55b1681 0x15645c847bb8aba 0x262e2ad898a9723)) (q (w 0x31a26adc55712f9 0x28545ac4c6983a6 0x29fe1dd8a7e96b3 0x33323cbc5950f2d) (w 0x164c5e34ccd839e 0x26c62a989b0978f 0x222a633c59118cd 0x734515488b8b26))) (q (q (w 0x17162c885c49457 0x2a605480090155 0x3462055c5550d6d 0x155464146b78aaa) (w 0x25e600789789907 0x2b5a598c5551661 0xe2c4974ad78ab2 0x1a3435180989a33)) (q (w 0x33464588cd09abb 0x357e5bf86570c71 0x1aee41986bb10f5 0x1a3a43dc211186d) (w 0xed43428399068e 0x1c2c07b80f50766 0x3344177868315e6 0xa7c15c82b70fea)))))))) (q (q (q (q (q (q (q (w 0xffc05c80bb038a 0x229c457885107f6 0x3586686857299a3 0x1aec22c860907d5) (w 0x358e09888330aba 0x334405c81c31029 0x26c6b183fb07fe 0x157435d804b00b6)) (q (w 0x1e4235dc1311066 0x22a435d885301ae 0x2b0a35dc19907ba 0x15f42d24cd181e6) (w 0xbb400582189ac7 0x359e08681d69acb 0xf141e484cf1791 0x172e3b685ca9793))) (q (q (w 0x23323b6c5b50c71 0x18626b4c7db090a 0xe545d64b499692 0x35b608587ea9ad7) (w 0x35be48385bd121d 0x35c648285bd1219 0x3400880130ef5 0x10442f24d739206)) (q (w 0x35de320863c9aeb 0x35e65a089c70cfd 0x336a6bdc10b0655 0x83c2c34d7d85c6) (w 0x35fe1718c2b1abe 0x104a541c1311505 0x17fc2f54d81895a 0x23fa6c1c42f198a)))) (q (q (q (w 0x333a6c2c9030c86 0x44009877b0c86 0x76a667cd85001a 0x165c00680110026) (w 0x362616b8a489b0f 0x352c6c5c4d10ca9 0x9a46244d8d8cde 0xe0403481589b1f)) (q (w 0x135451c4d91991e 0x36562de86629b27 0x365e2f786051141 0x1ada6ccc4b51649) (w 0x3dc34a4c95992a 0x366e0a8851881ef 0x2a226cec42f16bd 0x367e54086878d0e))) (q (q (w 0xe0c1c083a11b11 0x310e62185ea9b43 0xdf26d1c10f065d 0x4341954da585c6) (w 0x30ac018832a9b4f 0x36241954da985c6 0x1c5a6d5c031041a 0x27c3904dad977e)) (q (w 0x36c603087209b5f 0x19ca6d9c5bb1979 0xf7c23a4db58802 0xb8c16b86549b6f) (w 0x36366c686729b73 0xcaa6ddc2e11b4d 0x36f6170837b01ae 0x1f226d8c02b1b61))))) (q (q (q (q (w 0x102428e4dbf855a 0x370e10983289b83 0xcac197820f1b11 0x2eb65848bac9b8b) (w 0x2e762828b9d0cfd 0x25f44a687530f52 0x372630188429b8f 0xc626e5c6011085)) (q (w 0xd546c34dcd8596 0x2d6c5774dcf86a2 0x25f4397846896b7 0x19c0358a869ba3) (w 0x375604e81c69ba7 0x375e3fd855b0fd5 0x37663fc855d0fd5 0x1e6a4e7c9cf075d))) (q (q (w 0x23ec0098011001a 0x37761288c8e9bb7 0x377e009800d03ad 0x4c008800d10b1) (w 0x7f444a4de191a2 0x4cc40d4de391a6 0x379e2be88e09bcb 0x37a6466841111b5)) (q (w 0x27226f2c1411bc9 0x37ae0088013001a 0x37b609b81411015 0x37be2ac855b106d) (w 0x200a6f8c1351029 0x1f6a6f9c1fd01f2 0x526fac1a3034e 0x23ac6f54df78022)))) (q (q (q (w 0x4c00687249bd7 0x11926fcc8f70022 0x1a0a4dbc293136e 0x7f44844bc19782) (w 0xff44884dfb914a 0x37fe1fd89109bfb 0x3640ec842b1a95 0x3664488863b0b56)) (q (w 0x37f41e784d5158a 0x145c2228ac3150e 0x25c4a54e01896a 0x13c4b9494b8d6e) (w 0x3472701c2950522 0x2ad2536c2ab14da 0x198c4cd85a50c82 0x2ad649e89b90ec2))) (q (q (w 0xec2702c2ab0765 0x75a703c33b034a 0x442704c1050212 0x3c004835906a2) (w 0x383604b88cc9c17 0x24e2707c097142d 0x19aa708c2a90112 0x2412709c59d0b32)) (q (w 0xa544c888a103fa 0x385e11782ba9c2b 0xaea698c5ef1a61 0x386605e80b90462) (w 0x35e25cbc33d172d 0x37826bcc39d0a56 0x98a70dc35906b6 0x2a5270ec58b0bd2)))))) (q (q (q (q (q (w 0x9f405e4a9583d6 0x147c0c042838506 0x388629687149c3f 0x19fa5eec34b17b9) (w 0xe5c5c24e238aca 0x30962438c24970b 0x93a712cbbf0f31 0x14b438b4e27809e)) (q (w 0x38943274e298a5e 0x2e1433e4e2585f2 0xa4471382949c57 0x2bee2788afa9c4f) (w 0xcba710c52f1c41 0x7c2716c215020e 0x19346734e2f8eb2 0x171c38b4ce78c86))) (q (q (w 0xa4c00d82069c63 0x7c10242078522 0xa466468568840b 0x323633186770c31) (w 0x1782719c349178d 0x1c741ed4e358eea 0x13c45e343db8d2a 0x4f43424e3789d6)) (q (w 0x17bc71a8b3a9c73 0x221644286829c77 0x38f62ab81ad14b5 0x343271fc4970aed) (w 0x39062bb85750a82 0x2e764ed89ed1739 0xc7404281f30539 0x391607e86849c87)))) (q (q (q (w 0x155c0a085251291 0x39262438dac9c8f 0x1a3a55fc527157d 0x132c07246cb8d96) (w 0x132e32087cc81cb 0x1eea3e6c48d0c35 0x149c4a949819302 0xa5c0c6831c9c97)) (q (w 0x38e609c8e389c9b 0x7ec0fa8e4f8d1e 0xdb41c88e4d0726 0x1a7c37886e11636) (w 0x3ec72243938d06 0x39362c085a49c8b 0x19fa728c4f10ad1 0x19143144e538a4a))) (q (q (w 0x19163ac81dd0afe 0x3956049808f0d25 0x2e724c1c9830525 0x5044ea85250282) (w 0x395e123836c93ab 0xdc41b680cb17e9 0xf4c23e846297eb 0x10763938717083a)) (q (w 0x396633783031a1d 0x1bd44998bb906dd 0x5041d987011246 0xcb60f9832c9773) (w 0xca272dc1bf0301 0x2f3272ec2ff060a 0x25c4c54e5f8556 0x2a6654c867c9cc3))))) (q (q (q (q (w 0x346a067c2f1019d 0x353243bc5bd10ee 0x3cc1974e638412 0x399e0e285749ccb) (w 0x204a734c643104d 0x215416a4e6b867a 0x215629288e685ab 0xe0a60cc25b1831)) (q (w 0x51a5b9c37f16e6 0x1a020a3c68d0d5a 0xcd463d87150882 0x39b63498c7a8883) (w 0xb560e880cb05a9 0x1a3a737c39d1031 0x2540a34e71866a 0x19045b34e738122))) (q (q (w 0x39d604487c696cf 0x39de24684810fad 0x2e0a73cc4d51b71 0x355c4184e7b8a4a) (w 0x29645f687f29aaf 0x2fb604b819494b3 0x377a73ec2ab125d 0x440ac4ddf8022)) (q (w 0x2345294e7f8026 0xcf43e84e818552 0xaac5974e838fce 0x3a160ea8328965f) (w 0x1d4659787510d6d 0x3a1e240884b0d6d 0x28a2744c4d901a5 0x26bc4bd4a2996ee)))) (q (q (q (w 0x120c4a849af8d6e 0x139667584e496ef 0xeec45e8ad71189 0x211c19e8a5a99d7) (w 0x255c1974e8b9062 0x3a361a48b8492af 0x255a747c14115e5 0x255e3e0868301e6)) (q (w 0x262a748c2c11631 0x2f3444289dd0516 0x3a4e0a0838d12fa 0x3a562ca85910cc1) (w 0x3a5e0f98333065d 0xed274cc3690525 0x2d3274bc2951d2e 0xa2c1b84b4d8216))) (q (q (w 0x3a6e38486fb0766 0x141a74ec2c11af5 0x2c044a989ed0876 0x2c0ac443b8a46) (w 0x54c42c4e9f8012 0x2e147144ea182aa 0x340098df69d47 0x3a961ce88289bef)) (q (w 0xa12744ce89025d 0x5044484ea7870a 0x3aae03f817c9d53 0x3ab622b80d11a75) (w 0x3abe29e80ed02f9 0x3a12758c0eb0249 0x31ac7144e8583b2 0x315e1a98c569d67))))))) (q (q (q (q (q (q (w 0x35ea080c6a90201 0x1e5a16dc34f05b6 0xaac5cb46a987ee 0x3ade03980b89d6b) (w 0x60275ccdb90cdd 0xb2c58c4ead9d5a 0x3af62408b209d77 0x51275fc1b513e9)) (q (w 0x3340a2c68d0d5a 0xb0407986988d5b 0x3b0e117835e9d83 0x1412728c47d1ca1) (w 0x19ba253c507094e 0x335a1acc3590ca6 0x2352762c3a1073e 0x39ac4144ec78bde))) (q (q (w 0x225419e88d89cd7 0x31fc19e8d729d93 0x34660da8d1898ff 0x5f2765c52511c5) (w 0x146a13fc3a304fe 0xdca28dc4090a3e 0x1f3c39e4373848e 0x4fc20b85088f9f)) (q (w 0x3b3613a8dde882f 0x2432767c1fd1ac5 0x22e2768c9051b2a 0x289a769c8b31b2a) (w 0x22e441488470266 0x2d405984569dab 0x42c6058d7a8167 0x22a404b88329817)))) (q (q (q (w 0x3b6615687d69daf 0x12aa76dc1a115c9 0x4cc3e344ab8e66 0x6ec3f54edd8fa6) (w 0x3442e4edf835a 0x2362770c0130022 0x2552771c7f909ea 0x237c7704ee58902)) (q (w 0x3b9e27a88b89dc3 0x1f4a3efc7df1bed 0x3b9c3fa4df78112 0x3ba629888289dcf) (w 0x1faa775c5311031 0x1f120dcc1ab0372 0x69e0dc87c9034e 0x6e6465808d0fb1))) (q (q (w 0x1f640dc82ad0529 0x3bb676386808373 0x3bbe0c98ad11a51 0x1b2778c02b156d) (w 0x11342a24ef38892 0x1f640a087d29deb 0x3bde0ca81910112 0x3be6086810f03b5)) (q (w 0x145276aced51219 0x25c6414efb829e 0x39a44a388229907 0xa5c02981929cd3) (w 0x25f434189dd0dc2 0xd45064efd811e 0x3bfe2738b71186e 0xf445d84f0189c6))))) (q (q (q (q (w 0x256467b89469763 0x16f44b249598fce 0x1e7e3cf88aa9e07 0x3522782cadd1071) (w 0x2ccc598894d0cea 0x22aa6a4c4810b7a 0x315a783c815026a 0x16f45344f098216)) (q (w 0x30162178c0494d3 0x1872785c0350431 0x16f43c14f0d8efa 0x2cdc6b28d4c8f07) (w 0x33d62f78cf49a9b 0x359657289331035 0x255a787c5ef1615 0x1cc70f49578112))) (q (q (w 0x1f363e687e69c3f 0xa0a788c42b1d09 0xa0e2fe85fb089e 0x3802789c6431665) (w 0x15646744e018b32 0x2afe2a98abe99d3 0x105a76dc5571db5 0x157470744178ab6)) (q (w 0x2d6e16b8b5a9c1f 0x311257dc55515f5 0x16442e54c45878e 0x31260e78c488b97) (w 0x339a6c7c1cf1b1d 0x6fc7204ce783a6 0x38460d48e109e2b 0x252a2abc5571291)))) (q (q (q (w 0x74455549498aaa 0x2aae2ae8cbe9297 0x35fa65fca1d1a1d 0x15646e84d0f83ce) (w 0x374650e8e589aff 0x2a2a4c0c55d1301 0x154c4ea4a8b8b32 0x36c606b8db093ab)) (q (w 0x34a2728c5551ca1 0x16546734d298ab2 0x154e2a98e7a99cf 0x1072253c559094d) (w 0x33cc4a3441d8aaa 0x12344ac455591a6 0x18642f787e28ab3 0x25667888518928f))) (q (q (w 0x138a72cc27504c5 0x23ba6a0c32b1a82 0xb940ab4e7b8bde 0x3c5e31f85170a26) (w 0x186441b85ef1b91 0x37263e48dbf197a 0x1f1a343c68717b1 0x2ba43f541a38346)) (q (w 0x496083812495d3 0x66e574819b0345 0x328a0d1c5ef1a35 0xb840ec4ca3826e) (w 0x2bae0038aea9e33 0x3c6e4b2894f1add 0x1c5a78ecb290cc5 0x8c5c34f1f8c96)))))) (q (q (q (q (q (w 0x46433040238b4a 0x1a9449e80b10cc6 0x121465e87890f02 0x2e1e15687e08233) (w 0x2ed208cc5bd0231 0x1c741ec4cbd87a2 0x17042df895c8e3b 0x3c8e02b8c489e43)) (q (w 0x33fe67f8dff0aed 0x2ca2731c1e71cc5 0x2a3410c4f25978e 0xe54099836e9e4f) (w 0x20e42958ca29e53 0x328e41988431016 0x2642557caaf1a19 0x2fdc1e74f2b8dc2))) (q (q (w 0x3cb65628b5897ef 0x15c278bc4b51e2e 0xb041b9446f88de 0x1f2408c883686e7) (w 0x36fc42388410fd6 0x6bc3e441199972 0x66e0cd8ae91016 0xf443168a930b51)) (q (w 0x6be27184e70946 0x2a4e6f68de51071 0x1f3648685ef0f99 0x1ef449e855912a9) (w 0x22cc78988b68ab3 0x201c2de8cac95d3 0x253427a892b0f3a 0x4344f04f2f9e36)))) (q (q (q (w 0x1fbc1a58b989e63 0x1cc0e44b998e4a 0x201a0e4c0bf0176 0x3cce1a588031e26) (w 0x1c2c4bd4f359e36 0x30ac14d8ae29e6f 0x162c6718d7d1abe 0x2d6c6af429b85c6)) (q (w 0x2b8e1718af90b0e 0x2d6e56e8e5f1155 0x3ce6217842b0c19 0x22a43fc838d17b9) (w 0x11dc5bc4bdd8c16 0x157c7998f2e96f3 0x310c6528b229e67 0x16240aa8f3904be))) (q (q (w 0xb840868aa89647 0x283c17b8e329e73 0x201c3218e7d1e5e 0x13c449687ed0fee) (w 0x105479984f509d6 0x17bc5944e338abe 0x246448d87ff100a 0x197427a84eb1256)) (q (w 0x1df43d487610cbe 0x25343de8f2f1e66 0x3b7c7194b298abe 0x3c12719cb290c0a) (w 0x15ac3aa86bd0322 0x4c40aa814d19be 0x2b8a66fcb9915c6 0x13d43f787eb18a6))))) (q (q (q (q (w 0x2aa4079841519be 0xb8c76f829b183e 0xe347114c539c66 0x3b9c3d4865d1cbe) (w 0x3cd420a894d1e5e 0x2ca659486050abe 0x145c28980691731 0x2d6c28f84b5183e)) (q (w 0x314c20a8b2915a6 0x3b945ee4b299dbe 0x2ca476f894d0e02 0x31b45df4b2998a6) (w 0x2e3438b8565179a 0x288438087a9184a 0x1fdc59d838d129a 0x3b9c49687ff0fda))) (q (q (w 0x2ca427a84eb09e2 0x3c4c392492d98a6 0x2a9c6254b298e92 0x1cc72d4b5b943e) (w 0x2c0c56e8e69137e 0x2b4c28f894d0f3a 0xd8c73e8559070a 0x40c5ad4559882a)) (q (w 0x210478988448207 0x2ca42ac8b03835a 0x15522acc92d0206 0x2534772879d0c16) (w 0x2f1a2aacb030ab2 0x20622acc86d118a 0x3c3c2ac86031836 0x19741a486191d7e)))) (q (q (q (w 0xbdc2b184810cbe 0x39f44ca897b070a 0x105427884eb0556 0x19764a6877d0e02) (w 0x40c32e810b13c5 0x230c5c287168207 0x17242fb8bad10d2 0x186c2c88d6f0b7a)) (q (w 0x15942b382ab0c3a 0x105427884eb0206 0x1554496894d0efa 0x241c6d68d1a8207) (w 0x33d46128871118e 0x13ac2ca865b0c86 0x17bc507465b89e2 0x2f6232ecd6f1216))) (q (q (w 0xed47688bbf1c52 0x163c1608d7b0666 0x189c31581d3077a 0x42c27184a30cba) (w 0x1c042788c6d0cb6 0x25343d4879d0efa 0x189e3028b010f1a 0x2f1a32dc64d0cb5)) (q (w 0x3b4443688c505ee 0x3c3c33d8bdf0cfe 0x1df427884eb0cb6 0x15944a687a90f3a) (w 0x40c31386050ace 0x3a12081c92d0aaa 0x1e822aac1db1afa 0x24b4081829b0216)))))))))) (q (q (q (q (q (w 0x229c4288bc68207 0xd241a28619071a 0x1c044bd8e7d0cbe 0x13c4275894d0efa) (w 0x42c780429b8556 0x19f232dc103125a 0xe345e686430c26 0xe24497465d920e)) (q (w 0x1c5438b81dd177e 0x246448d8b330992 0x122c74a865d0b7a 0x1d841a48345090e) (w 0x2554569879d0f52 0x2c0c4a687bd1e36 0x22da32ec10315d2 0x38461b4a0f871a))) (q (q (w 0x190c7114ae98662 0x22cc4838627071a 0x1ef43d4876113fa 0x7cc27383d1129a) (w 0x24b408584e315d2 0x189e32d81030cba 0x397c33c8d1d1165 0x253473e8ad30efa)) (q (w 0x1874245888a8cb7 0x246448d8b331a36 0x1d844a6877d0b7a 0x197678183490f7a) (w 0xaac32d81ad1082 0x22a232dc103082a 0x2c0e4598d490c16 0x182c34b88bb1c51)))) (q (q (q (w 0xec474a8bf5039e 0x122c15982af18da 0x2f34380879d0d3e 0x1a0c7728ad312aa) (w 0xe3430f830f129a 0xeb432e4b039606 0x2c0c0d688411e06 0x196e08186270cb6)) (q (w 0x210232ec14f1725 0xaac2b381ad0f06 0x40c32d84150536 0xcbc5df8c388537) (w 0x30942c781f30e2e 0x246448d85a313fa 0x2a02581cc6d0b7a 0x2384482838d0a4a))) (q (q (w 0x2cf44214b299166 0x16f45818567035a 0x1df43d487611652 0x13ac4a687bd0e02) (w 0x42c27383d109e2 0x138c25a829b0c0a 0x40c313865b0216 0x8f45e04103925a)) (q (w 0xe14529429b8702 0x159e1c1837f047a 0xe041bf82e103ad 0x196e62e83b28c4f) (w 0x1e0a496c61f1419 0x6fc0bd4b038902 0x6d40d6880a9653 0x2d6e0d68836836b))))) (q (q (q (q (w 0x1c825ccc1ad1081 0x10c05c4bdd835a 0x36ec1c28c2e97eb 0x2742048cb2984b) (w 0x15f446c873d0bc2 0x243403985ef1d7a 0xe144148c1b0f9a 0x39f475f877d0ee2)) (q (w 0x2b8c487894d1602 0x1f3644782ab1212 0x1f363e68f390ef5 0x1f3445c8e5f111d) (w 0x368477447cd8206 0x26c35b829d0412 0xad430587e711b2 0x2534497874b053e))) (q (q (w 0x40c4818381070a 0x189a617c7cd04b6 0x1dec4a68701184a 0x36b2313c103185e) (w 0x2c6424584c105e2 0x2afc1d88ad30876 0x149c68c81371c96 0x1d4c4a687010716)) (q (w 0x17043604abf92fa 0x12342a5861d022e 0x1422360c77d0e96 0x1b434684090192) (w 0x1f9c04c80730d46 0xb0458d823d0d82 0x262c07980190656 0x29442389350282)))) (q (q (q (w 0x1f34143830f08b2 0x25f43a989dd0096 0x24044738abf1052 0xe1c1c488751192) (w 0x1c041da8333125e 0x189c45c8909129a 0x148479046c18206 0x120435b861d0a46)) (q (w 0xe241c386c111b2 0x24044648875125e 0x24244a6877d0e96 0x40c47386271172) (w 0x26841ff80ba8d83 0x3cc30584e707d6 0x1f9c04d8073126a 0x20a4360829f056a))) (w 0x232443a88e7157e 0x25f44ee87cd1202 0x1b0608186271172 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(17,59485062437019639940388342522091995207),(18,515043509127709532471063355532),(25,109413756493959),(27,136123913954110099019494177768791812939782),(55,36573806509522561362239505),(56,13651113095330943262770),(59,1835103),(80,932325396946477086),(84,113261375783055),(85,1504255607157899278),(89,71334740848004539675189385),(103,282280555164973319511150526504),(104,8117414157133615882380),(105,116560246309013),(114,10183021592041931055122),(116,64383048328715367900954771),(123,1012654900665982928595003260938),(128,14462490561363849658374),(129,74961887142613322434355294),(140,5030607096388973708999303287275550),(146,55617339931263982684405895),(162,1338782645162543749576811622776838),(163,1825580289944514897476308764278790),(171,914332989407846546),(173,119859250954395),(174,1026944424327389391),(205,85772108693537),(206,481935743032721425),(209,1657391190507315248),(211,83572548182049),(215,111838847007351177598525538),(218,10469777441),(220,91281943089141334170525734),(222,15033565217),(228,554660008236408864685138469000),(229,80273610948643),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(238,14905419600110310195234),(239,92918531571846),(240,95117554827398),(241,99515601338502),(248,194621209362531),(257,10846928735012546469894),(258,10847144907794660253719),(259,747804643539490373091471999016),(267,819750800968704134),(268,1035923583082487942),(269,1035927981128999046),(278,128108541313191),(283,16712106153),(293,10994520702001000833034),(294,10994736874783114616842),(295,10994736881380184383498),(304,837765199746654346),(305,1053937981860438154),(313,8356652368420498398775396960296989),(319,544750745893543643508466991252),(321,1067481765285863566),(324,128452353312716612721983535),(328,7708187195749282681807231766986832),(333,56826413297777161466667046),(350,11879694480),(351,6288294749438710112992674367979542),(360,11289668611578937106450),(361,11289920813158069854226),(362,282270278373146871828672757766),(365,133602945179801),(372,8966135553747634798738),(373,1089971177462849682),(374,1089973376486105234),(388,1121529363693338836),(389,121508719665298),(406,828762948696719399),(428,136905506594969),(430,1121530460318908568),(441,94907281256061970101428255),(456,1414162722278776874),(457,16617256657240110539194005292897812511),(480,14499591248083033849922),(492,1468216364308684806),(493,252561531298705554139634548742),(498,15503843478),(517,2028466290842674116885172300431366),(521,8634067138824709456076),(522,11677712430),(523,12765628834200420605963),(524,936862535504150543),(525,262466865186225991416331493382),(526,4549806655356813774617112663118893514687528970),(537,9187577560622870315190),(541,3579091738697572548634),(542,1630361895557636173),(544,34711779049106740402409148945044988408885317853218),(546,120410617782426),(565,115462748365003),(567,123709823770823),(568,103915862761628),(583,1094498417932353582),(584,98416425255046),(592,123159598211216),(595,57491443542417847953778846112267059206),(596,1522266157712302098),(597,1751962932847730706),(605,1094498968963268755),(613,1666466566462398514),(619,113261375381550),(621,9003002016999626956948),(626,100953054245924120553930766),(628,3947963552182848315406),(647,8412701700842472407194),(653,986403777450582091),(676,123160135155868),(677,12986944728738331623441),(680,827018907908573373639843987526),(681,63778184716348),(682,74962366776000577105117318),(683,29319845686869884500394006),(684,70726182315091620224466984),(688,936862535503716487),(691,56523849801454888566390798),(703,194620672491619),(704,194621209395299),(705,16242262243),(707,15705358563),(708,16242229475),(709,1859759),(726,15638257874),(738,2454431560583041301546289728946210),(741,297137347494716228791800496162),(746,136355080093896),(747,128108541313192),(765,15906717900),(766,15906717868),(767,15906472108),(787,5030607090647719809008279933927456),(802,549957784193497929607120731413282958934050),(807,13724918087124272185396),(810,134706416484532),(811,136355885252788),(813,2213825487468602114080),(814,8412701696994047139979),(819,4464548966684518973472),(822,136904768422005),(833,3539038),(834,14351864145614343323654),(835,4464630038624905855024),(836,14499438098204019736582),(837,297135835857880420980431011864),(838,14647012050793696149510),(839,14315123789751604543522),(840,2312442300355490579888528234397714),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,423369154989801494),(845,3023169),(846,197369518637130),(847,3547451),(848,32342234076958386819817532),(850,3547409),(852,2434178864865653283477311055216692),(854,1683603422718953213516427619811334),(856,3547421),(857,157786898563120),(859,1585320401323024416),(861,4564039872868341008046624271810618),(862,3547423),(863,14647165183078376472610),(864,41210733363338403111111944601783222304),(865,15503843475),(866,3187043),(867,3187015),(868,133606032556210),(869,10884029392041627942946),(870,3285287),(872,3186987),(875,8560329705973257543854),(876,2629935),(877,1891538234929102862),(878,3800452647788864684046),(879,14315123807345938333762),(880,3547439),(881,282280554095039643588122443794),(884,3383607),(885,616564261504849560192244039702),(886,133604756594739),(887,31133455732197912253612054),(888,3547447),(890,3383611),(891,3416379),(892,32644945174211963790794778),(894,13208332681418425950255),(895,80273610948675),(901,3547457),(902,3219787),(903,2028448957264014187361744988487686),(904,940939013525358918276846411805),(905,3318091),(906,14942313105852063088706),(907,15052993570294320398402),(908,80273610948709),(910,1837511533753065478),(911,8412728729038447321295),(912,80273610948638),(913,208914994790459),(914,1035908187906162790),(916,3023183),(918,522480785271013458),(919,3514703),(921,3187027),(922,1801502528748806162),(926,199018786078794),(927,1720343),(929,2842718),(932,1089951383434608754),(935,299616552193190518950048956448),(936,3984933619667954950176),(937,3514715),(939,702641815480746012),(942,3023207),(943,133605830647955),(944,3449191),(945,11585073225236054728730),(947,297137347494770285183347638311),(948,927841585306673206),(949,8929070911221921120426),(950,1099011915244781735),(951,3383659),(952,3416427),(954,3481963),(957,1116972981198831736),(961,544992186069549104),(962,1441182120482701337),(965,3121523),(966,3416435),(967,3449203),(968,10403102867),(969,1400682712608161842),(970,4464594002681061384272),(971,297140974714950986839901093940),(973,1053922586415644778),(975,8265123232005697019962),(976,73450729886136376067539078),(978,136355885326525),(979,123709018448075),(981,58830181072956),(982,481935193277063182),(984,1711431637256331309),(987,1035949424625959112),(988,62870046267194771252543623),(989,10551893412126692425745),(990,3440734),(991,14094557385),(992,423355959239426062),(993,202317321011280),(998,5030607089438461948000323987292192),(999,184175379103818),(1007,810742502202146832),(1015,684627416971264024),(1031,16308682899),(1046,837771247530205330),(1047,1855549574715605080),(1060,133605361311945),(1061,194070782279728),(1063,819735405792378934),(1065,837749804301860922),(1066,1117012562409168989),(1068,927821796849270862),(1070,981864992377716826),(1072,133605831172274),(1074,14094327955),(1075,125903880405126),(1077,119858445148206),(1079,133605764063437),(1081,14905419600110645772322),(1083,113652604392412726487212093),(1085,73146875099735434166681735),(1089,1026944424327372960),(1090,423371354281426970),(1092,963152109616575732607795412998),(1093,36574323072387726801436706),(1160,16309248198),(1161,1008901983707070513),(1162,11678122033),(1163,1504255607157899334),(1164,196819561537603),(1165,196819561537571),(1166,136349106503729),(1167,679959),(1168,3383655),(1169,3383583),(1170,2629919),(1171,11843233051280771596310),(1172,1117019166458323040),(1173,9150621011629736509529),(1174,569508639874179046496250413171),(1175,51681073430560),(1176,157783945510944),(1177,10551947470165694996502),(1179,783720353071489158),(1180,28411823012470417455759374),(1181,102816283074587),(1182,3449209),(1183,3088705),(1184,8264979067335235330075),(1185,3383599),(1186,1585320401054597151),(1187,13577857559734851600400),(1188,29319845682374531277381654),(1189,2028404386284037923462673126735878),(1190,3383390),(1191,544998783139381304),(1192,436899197002973215),(1193,436900847076114464),(1194,436900846807679008),(1195,455617246281471394927800999953),(1196,544759813611972031365770264710),(1197,79171347423262),(1198,2028448957264014187371642338213922),(1199,3481959),(1200,4243233078744483151910),(1201,1026944424931451080),(1202,544992735825428536),(1203,1058466873409683663),(1204,100615380738099),(1205,133605428519114),(1206,133605831172277),(1207,1026937277300465809),(1208,584376615431939793531317059724),(1209,16616688737389691836617105506075492358),(1210,11142297321521979711530),(1211,103366643630123),(1212,8929066404873044705419),(1213,175925618925600),(1214,3506270),(1215,698109625463693394),(1216,355801964828901393),(1217,1292559484488859662),(1218,101167352135703),(1219,108205613165563492789141574),(1220,13288808583),(1221,10551947470165694996494),(1222,584376614952216345828366868619),(1223,481929144553439249),(1224,11142315338119512449038),(1225,918845935957803149),(1226,124523823969273488976773152),(1227,1094477525801844870),(1228,981898531575742554),(1229,1396182408629731366),(1230,175925820325936),(1231,136355885252793),(1232,14027399318),(1233,202317388120111),(1234,2213875027614258954266),(1235,28411970586423007132172302),(1236,35063091934337448918048797),(1237,55314591967526261657600136),(1238,3514721),(1239,3579082724899838877728),(1240,3579078221850168655904),(1241,3481935),(1242,1053937981860438159),(1243,232756908816962640674497576974),(1244,3449143),(1245,157787167096892),(1246,3121473),(1247,707150362641645626),(1248,3383643),(1249,2892123),(1250,2580767),(1251,3121499),(1252,1008886590141939808),(1253,1026944424797135008),(1254,3481903),(1255,2213861516815712436238),(1256,1396217593001721878),(1257,7822338331537795268742),(1258,1032536902406401416674587140127),(1259,3800452647788931833870),(1260,1040432131183337622),(1261,3416445),(1262,3514655),(1263,1117015865104793657),(1264,14698070163),(1265,824241204979908742),(1266,111611974123661),(1267,2213825487468333629454),(1268,3383631),(1269,2892111),(1270,3416411),(1271,2744607),(1272,16712106041),(1273,990912328639307915),(1274,51680267993117),(1275,932325396946477102),(1276,128653330300989),(1277,136354072559711),(1278,1612355193964904486),(1279,136353267253343),(1280,1040432681274695830),(1281,136904701190297),(1282,981868288160776225),(1283,1053905541636317214),(1284,1089999759597133854),(1285,8634085096041432768608),(1286,599232499111764944048062873734),(1287,133053390143549),(1288,166029410254886),(1289,8265123215508995563547),(1290,16309330130),(1291,232747236229651964539936358414),(1292,14295441555),(1293,1035930179346415643),(1294,16711983288),(1295,842274297670213779),(1296,3481969),(1297,123159933321309),(1298,4464630038625644118090),(1299,11585037195888474431514),(1300,423369154452783121),(1301,2089335797133173826439968242941962),(1302,6494024117452704669832),(1303,3383667),(1304,522468138336845856),(1305,522468138068213789),(1306,176479401639996),(1307,3121515),(1308,9187568546276320116936),(1309,203966655561808),(1310,102808431255595),(1311,7674750867052342616200),(1312,102816753819802),(1313,226503422312480),(1314,2213875028714173235226),(1315,2213875032012842336282),(1316,1026919683100868776),(1317,2028404384168011861222355525255174),(1318,2170465435547780508135207559380998),(1319,136347294523422),(1320,1117021357562339383),(1321,2213825487468602064910),(1322,828762946816860199),(1323,1666398390298755122),(1324,136351656902713),(1325,51681073496096),(1326,11437445227251558113302),(1327,3121467),(1328,4280058989255642726426),(1329,16309198998),(1330,1400683263504826418),(1331,1441218404903419936),(1332,13577348630436500594705),(1333,13651113095330943262802),(1334,4464598511226074816544),(1335,936862535235256395),(1336,1121497469533257776),(1337,15369437304),(1338,8264789916147932979215),(1339,1008885487811026959),(1340,990912328639144083),(1341,11031603344631304355874),(1342,51681006338090),(1343,34458075586179676921987090),(1344,208914390679612),(1345,102816282927131),(1346,13893181590),(1347,133605361270938),(1348,202317320814640),(1349,1049462422933995675),(1350,11208409223),(1351,115462613680263),(1352,8412728728488221696150),(1353,119857236893723),(1354,136351858401432),(1355,1026942225236975816),(1356,1711504754847064124),(1357,16711614569),(1358,16710967353),(1359,833265998635532440),(1360,1121530463070748872),(1361,136901547139241),(1362,1914089222441615402),(1363,1035929630799093894),(1364,8486326530506415587462),(1365,355810211233259542),(1366,123709354000541),(1367,8412728722437417648273),(1368,136905439903956),(1369,1049464071731683532),(1370,1042418959786412277014991396902),(1371,1094477526070509718),(1372,15101173920),(1373,100617260679225),(1374,1094477526070542490),(1376,202318260568105),(1377,16309248150),(1378,133605831188693),(1379,1094498968963555482),(1380,136905573867689),(1381,6715398548333900587023),(1382,8154384215269987958920),(1383,1094498968359362743),(1384,2842911),(1385,436900847076180000),(1386,423388948615282714),(1387,481935743771099215),(1388,53332421525578),(1389,175925618802717),(1390,53332421574688),(1391,7505387856700126030729720984199195),(1392,53332421574681),(1393,74962366969657562588463243),(1394,86441664356061815668711446),(1395,68916557171886655438127242),(1396,8929174493463661822102),(1397,1338782651207984607975840436797446),(1398,133604555956371),(1399,1099011914909311159),(1400,1657384043413250121),(1401,423355959239458838),(1402,1657384043480358991),(1403,61057026490673648194666635),(1404,8966176068551893532811),(1405,12987052816778052313120),(1406,106389936675054052161355801),(1407,127007687368839),(1408,3407966),(1409,4464575989931953479728),(1410,1441184320109936669),(1411,232756605736840407239085965329),(1412,3121246),(1413,63778922938460),(1414,226507180834876),(1415,12765845008632473411666),(1416,15101296721),(1417,136905573933257),(1418,13288923274),(1419,8966176068551625236614),(1420,423371354281492506),(1421,423370803921633306),(1422,126457931743432),(1423,846779544618852499),(1424,58830180974640),(1425,73148683092348031928221835),(1426,1720455),(1427,436900847076179993),(1428,56825306493165181198278796),(1429,1950088878576943126),(1430,136904768413865),(1431,1657384043010449455),(1432,53332488683599),(1433,544999333499224152),(1434,74962440756647601322213550),(1435,8486331036855090659496),(1436,226506576724028),(1437,3473502),(1438,58830852178000),(1439,15906644173),(1440,1558295504352436253),(1441,120960977158219),(1442,1612355193965133894),(1443,1121529913046130869),(1444,522476937382953008),(1445,73450729886136926427529384),(1446,136901479940249),(1447,175925820325920),(1448,1058469622188753101),(1449,208923651702844),(1450,15503868111),(1451,13356541721272637874250),(1452,1117026313418997970),(1453,113256207859745),(1454,8965964399367460831366),(1455,986403780672577675),(1456,1612416766616289350),(1457,136905574113490),(1458,3468343687822224572433),(1459,229264616816700),(1460,1950089428668399638),(1461,15101173963),(1462,1053937981860438171),(1463,931005871208383140415272714336),(1464,1035943925054292115),(1465,842272098311438490),(1466,8633918497494601515146),(1467,3579078221298600763409),(1468,932356183070220359),(1469,56523849630343394514133074),(1470,486432744248049696),(1471,133605831123122),(1472,15504007378),(1473,63777983397948),(1474,1842027227269890082),(1475,1035907085977919535),(1476,202317387923473),(1477,1228883),(1478,7708107967586473211003917939736610),(1479,468418345671458848),(1480,12765628834200219279389),(1481,8412701696994047139994),(1482,1878064824006098994),(1483,544987235649716256),(1484,126450683093025),(1485,720660062952120456),(1486,1032515441575013017177448480794),(1487,145657470096019569166547312004427082432546),(1488,13892763783),(1489,1121529363693338845),(1490,990912328639324365),(1491,133603951558803),(1492,1228871),(1493,133055538389193),(1494,544998783139414076),(1495,1026944424864284879),(1496,10067009607),(1497,16711065657),(1498,1622039),(1499,121510733373638),(1500,455617246170844980279215652895),(1501,1666466560019808338),(1502,1035948325114331336),(1503,1842027226665984034),(1504,423364756406353958),(1505,11437499272096421175334),(1506,544757697290793403921059741836),(1507,32946327961798488759795746),(1508,1013427028308377744),(1509,1711504753772953657),(1510,51681006321696),(1511,468418345470132256),(1512,680007),(1513,12765570287955624935495),(1514,827042477460491789297842208840),(1515,2150183023526277184971203076702218),(1516,1711434386572664924),(1517,1049465719119863958),(1518,657601420891791393),(1519,13873608934620693921833),(1520,208914994782300),(1521,124825169966949710556684362),(1522,133055538430150),(1523,133056410894537),(1524,175933739171872),(1525,15503401095),(1526,86441664446142054620454934),(1527,113643491678315715204898855),(1528,13289054361),(1529,67963555842068352477073370509482319890),(1530,62871558931738411075223692),(1531,1040456872476950732),(1532,111838108835827811588194388),(1533,11843246596168608317472),(1534,63140763971218915807341201539184787522),(1535,6775141880085588885621298107613254),(1536,62871706699349633019265160),(1537,8966176086144348250251),(1538,1094503916765421707),(1539,1058466873409495179),(1540,8670960626972128403595),(1541,7822248250200070234248),(1542,136355885252797),(1543,15503376519),(1544,8929066404872709161106),(1545,13490110599),(1546,1026937276964855943),(1547,914333540640178315),(1548,846779546028187787),(1549,1058449279075721355),(1550,226503153811488),(1551,16308953235),(1552,175929981100073),(1553,14020070482157679116345),(1555,202317119479885),(1556,202317119479825),(1557,1094477526137757862),(1558,133055538405577),(1560,1026942225773822109),(1561,136904767873081),(1562,2150183021712667094620374800023562),(1563,8929061901822569136274),(1565,15503646855),(1566,136904701304985),(1567,175925820260384),(1568,1121529913046376658),(1569,1090000867967975594),(1570,136905439715529),(1571,136905506611381),(1572,247605539200129040543652315146),(1574,102816619479187),(1575,86441664338046867269173273),(1576,134706416484541),(1578,136904701305001),(1579,6752269527285920612497),(1580,1058448728716075162),(1581,15369625702),(1583,1094478076094898330),(1584,1657383493724545103),(1585,1711427238203187229),(1586,9150404769024406110233),(1587,36574027906474746008993826),(1588,29922832695026112912244742),(1589,123615100291544634567647238),(1590,175929981050912),(1591,1711543786435682336),(1592,14315123789751940145186),(1593,122407096840658888262115334),(1594,1026944424931295389),(1595,1026944424058880157),(1596,1441184319908610073),(1597,14905419600110645796898),(1598,102816485294234),(1599,9150404814659709632569),(1600,8302030241399103266870),(1601,29319698108436786014584863),(1602,1094478076094660755),(1603,7637771781922016583734),(1604,601707171482019217629267410998),(1605,1121529913046163637),(1606,113652604392406126262943792),(1607,103366643761299),(1608,10551947455322220896270),(1609,1396146123604959254),(1610,3948040131520535953440),(1611,14094573775),(1612,15638012054),(1613,8966158076695788814540),(1614,127248629510947468810272790),(1615,14698111123),(1616,1035941177415876742),(1617,8634058113479887675422),(1618,8670987648569556943002),(1619,15906472125),(1620,1896072624640639014),(1621,136902688047254),(1622,1693419988063158328),(1623,1666430276538884178),(1624,12013715603),(1626,8486511180284925698087),(1627,8412728729037641613469),(1628,113259361722383),(1629,13825851438),(1630,581655),(1631,9187568546273367064743),(1632,28411823007966817828388878),(1633,123155772080189),(1634,1058469622188712090),(1635,134156727894235),(1636,927843788289327131),(1637,8302016734450257854619),(1638,163425616307353245215308726278),(1639,9150675030637351862389),(1640,16309248023),(1641,55012618834602977764950150),(1642,133055739748507),(1643,98967590600734),(1644,32342234072448187840471054),(1645,1117026313418776754),(1646,7416311777694326096007),(1648,55919534564749182701256838),(1649,134156727500975),(1650,9150566928848098377817),(1651,4464639043075850993704),(1652,12322906976431257542726),(1653,1053962165746786371),(1654,8634062630277010899082),(1655,100617260753031),(1656,73146948904731627220058258),(1657,1089984367642452046),(1658,1089999760805240941),(1659,1089950282781990928),(1660,1013429777154179228),(1661,8486321992267675230262),(1662,121510666248348),(1663,1094498417999347868),(1664,15704367134),(1665,15100805201),(1666,115460935975058),(1667,15100805213),(1668,6494042137350181625991),(1669,788223404620783751),(1670,1026944424327389329),(1671,74962366987671961165291689),(1672,990912328102027403),(1673,1058466873409249419),(1674,15100157985),(1675,846779546229629067),(1677,1657391190574424112),(1678,1657391190574424111),(1679,7416311777694326096017),(1680,12064621012759039246370),(1681,1896078671618916402),(1682,53332488683545),(1683,981843547941068830),(1684,12765628834750780792858),(1685,134696483389500),(1686,990912328639144093),(1687,73148498570860252624437448),(1688,1630361895557357615),(1689,119853277749278),(1690,9150679559526484951190),(1691,133605830836371),(1692,9187528014429429596364),(1693,981896331680506002),(1694,127555697836062),(1695,436900844592824345),(1696,8929061902373466046614),(1697,134704335896755),(1698,75264561540102814525145232),(1699,1103483076057931942),(1701,128108541395150),(1702,599232499111769452597506064552),(1703,828755250907390087),(1704,136903292166328),(1705,123709756276893),(1706,6789217058629136621704),(1707,927841582420713487),(1708,134706416558269),(1709,28723388447),(1710,1582191371073917348503010435743750),(1711,1117026313418735794),(1712,8412728728488221343889),(1713,13208386729564038815782),(1714,708167594684214036332414230550),(1715,824252750187544710),(1716,1008919575893114961),(1717,14020070494802264154141),(1718,100615447625752),(1720,1117021365884239977),(1721,1116991675178483832),(1722,13355924648408021327914),(1723,1094498968359288949),(1724,522467590057222173),(1725,101167352135833),(1726,9150679559526753444023),(1727,409871001766641678),(1728,8634067138824910782668),(1729,581900131074958171808061407371),(1730,136355684065397),(1731,124806650757288),(1732,8412557571359201657000),(1733,134706416476340),(1734,9187568546274843492532),(1735,247606446115881703097323814922),(1736,8043694750228364476572),(1737,75264672265604352769237192),(1738,1693419988130259000),(1739,100067303071798),(1740,16309248135),(1741,990912328102273181),(1742,1058466323049701515),(1743,481935743032721456),(1744,68915671624569631903293594),(1745,101167352037511),(1746,1094478076094898346),(1747,101167352135827),(1748,1094477526137757831),(1749,68915671629080378624761991),(1751,6457018031068129869854),(1752,85222285762590),(1753,1657452761278971921),(1754,136903225057464),(1755,7674777890850203615367),(1756,1103498469489172659),(1757,102816686727315),(1758,6936818046012461760659),(1759,79168125919262),(1760,120410617364555),(1761,1040432681274720431),(1762,69823878640316744065187990),(1763,73448811005867911578877978),(1764,1657403834689249310),(1765,15503015966),(1766,11437499272096421175318),(1767,1121521114201645228),(1768,9187568546273367056551),(1769,133605361016971),(1770,7637677211827869704331),(1771,119856968753176),(1772,113259898986520),(1773,1053941280395296874),(1774,846779546028318867),(1775,1026919682631098536),(1776,927840490828922958),(1777,8486430115490425069607),(1778,981870484633411611),(1779,8486484121854260568154),(1780,8265123242997524987979),(1781,1008905284121591904),(1782,85768014356507),(1783,13825204315),(1784,6862891406993494630427),(1785,69518842685763405895426071),(1786,1008885483583037465),(1787,6862837345655286128655),(1788,1035926881885814886),(1789,9150620988537844391975),(1790,133606300934345),(1791,133605361328329),(1792,133606300934298),(1793,3367548648892260790728930442054176270729756678),(1794,175925887361056),(1795,1441184869798633497),(1796,94018513068170),(1797,1121498024188764299),(1798,8265069139324829949967),(1799,23878056036510077672480790),(1800,3468240113277132259345),(1801,2040037),(1802,747786514375139103323181146126),(1803,101716705263788),(1804,62870562861605474578579596),(1805,9187406391946964574286),(1806,124806113878154),(1807,56825417187140971892138077),(1808,14942313113000029519938),(1810,297140974715023048830978760738),(1811,747805852612901954708832616486),(1812,15052993577442286829634),(1813,123626685103568789487026210),(1814,1040432681274515591),(1815,222109000056931),(1816,123314898185690955624579138),(1818,1914089222441812010),(1819,299614436314715732124461498402),(1820,117570471193471488694116358),(1821,58830449524778),(1822,53330340937759),(1823,123708950970513),(1824,1026944420837302417),(1825,767576023550124882096065527823),(1826,117570471175457090184601610),(1827,29319808793396580555415574),(1828,2028481146123219314910669719347234),(1830,108211921663782136115421222),(1831,16616688732437931716369072554770653190),(1832,12987052816778924777545),(1833,1711431636585504828),(1834,122406174417886809864421391),(1835,11585037196439035723823),(1836,1053939631262097546),(1838,103916131229862),(1839,51681006313504),(1840,86441553765684210439553055),(1841,8929061902373466005673),(1842,101167352037399),(1843,123709823328401),(1845,1116992773615460380),(1846,2028404384168196360188290012364806),(1847,113260167282749),(1848,117269494108169190139822114),(1849,14955417426364607916704153666395979791),(1850,5756032695184325312527),(1851,113259362132049),(1852,1103503417291497651),(1853,128657893728352),(1854,51681073422368),(1855,68916815309192502525001883),(1856,2914855805465093472273),(1857,1116992772810154000),(1858,828762946549137542),(1859,3837359667078278545440),(1860,74053495659447466765525128),(1861,9150404767373192331294),(1862,15089981642829000548386),(1863,3468397745861227175958),(1864,806196014372839450),(1865,3468397745862233817119),(1867,792372905794208177751364730894),(1868,91276150149420264703877134),(1869,129357276573792385525563407),(1870,101167351930931),(1871,119857237680263),(1872,8080601748622762098766),(1873,247617327739620402908436430882),(1874,136349911810109),(1875,8707655931444491026493),(1876,6863008500583537827867),(1877,66498483964537087903039633),(1878,39216688545572550453213186462837874828),(1879,66196547657538609962229900),(1880,55617266144289887205113992),(1881,16617317571321613030398454394714808326),(1882,544987235649708064),(1883,62870046285209169762017416),(1884,9187433414645045977267),(1885,4243174508307478405146),(1888,806227352735907895),(1889,1116994424628740273),(1890,851283145185796126),(1891,128656685768782),(1892,1117005969499996217),(1893,1053962166686457949),(1894,1026919682966642856),(1895,108203104088588605979025455),(1897,113648177664765879021682744),(1898,94909827478753528008081455),(1899,927843781712404495),(1900,927820693310414895),(1901,10551974491763392094230),(1902,6862891436128740794384),(1903,10201341985),(1904,981883686357368922),(1905,9150512885652569923662),(1906,436900846807670816),(1908,1116978477548707933),(1909,927827291655610446),(1910,14020579451587936239676),(1911,2170450588126765901213887908495374),(1912,8965959893569615552647),(1913,66800715464475091397607563),(1914,1008927827197329617),(1915,5801308944721869864786460504481814),(1916,124806851911818),(1917,8117553796212875042955),(1918,3468199575932750782475),(1919,73148498539320759702372502),(1921,544992186069614648),(1923,8043618171433854951451),(1924,824251651280019601),(1925,1035937327380496551),(1926,226506375299120),(1927,63778855829596),(1928,66196326490279354777616518),(1930,1026944420635943057),(1931,74962366951660756466589852),(1932,842273747645841542),(1934,4237653433547609753243741341620183448370561058),(1935,123314898239734150616121410),(1937,247610677356250354299502420008),(1938,34714767381633774185717547384786136761868587696162),(1939,1035923583082487958),(1940,1414162721943052317),(1941,15975362285431414972430),(1942,1117026313419071698),(1944,14698340499),(1947,238048025894944),(1948,8486344547653704114310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563740,get4 s2563740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3aca3e6c60b0f99 0x2bcc404809509e6 0x21d4079810b0f82 0x60a49ac9011192) (w 0xcac6a082ff0602 0xec419989351586 0x22e44a68701071a 0x1cc423851f11b2)) (q (w 0x3ba45e682b50fce 0x1f3446c8ee50d6e 0x22e44a6874b0d82 0x12ea180c1030c4e) (w 0x2e2c28244bb85ca 0x106a360c97d0ea6 0x128c0d785090afa 0x6460f84e3121e))) (q (q (w 0x1d4c3c687611316 0x1ef4747843b13ba 0x30c43a897d1602 0x239a0d7c141021a) (w 0x116442381af13c2 0x25420541af821a 0x211c233855107da 0x239c5f283d107d6)) (q (w 0x1adc25b84b1098a 0x236427184811dca 0x25f43a5872f035e 0x30c0868c1f129a) (w 0x189c45c83010ef6 0x242448088750abe 0x3cc36041af8206 0x239c293830195e6)))) (q (q (q (w 0x554205c8471052 0x6bc0988103029a 0x4c418088468837 0x149408188e7035e) (w 0x25a221dc10311ce 0x2bcc71e8b1901e6 0x22e4414838b108e 0x106c21d814f0a4f)) (q (w 0x106e0d781310206 0x4c40a481530815 0x6bc081841b0ef6 0x10ec0a585268817) (w 0x40c20d877b0816 0x211a0d7c1af0262 0x40c0d7840b835a 0x6be26c81828207))) (q (q (w 0x138c25e83c51941 0x7440e9862c8837 0x28a419989568877 0x3a341da44d98552) (w 0x1c5c38a8c7b125e 0x1c046368ad9081e 0x2b5c421440f929a 0x2dc45064527906e)) (q (w 0x189e1ff812a8aa3 0x38f2360cae30aa9 0x15f46ba47cd8666 0x255e0d6883e926b) (w 0x2752196c3330659 0x2b0a4eac6f7071a 0x25a41b749e1821a 0x1bee38486fb0762))))) (q (q (q (q (w 0x1c1c4ed8a990511 0xe742f783b30e06 0x25a62be82898556 0x28e24e5c9cb00ed) (w 0x139c70984ad07c6 0x43c61d84e31b32 0x20e42ae88ca9533 0x139c1f38abf9bde)) (q (w 0x2a6654c83e7821e 0x2e82571cd7d1b51 0x15744684c25821e 0x12b460a4c2f907e) (w 0x234a60acb2509ce 0x2c9261cc8410aba 0x2c43d810f1dfe 0x49a625cd99021e))) (q (q (w 0x143c0a8819b01a6 0x6642b984471a1a 0x1dc29c83c90786 0xa7414f8bce8ae7) (w 0x15c428c847706f2 0x16f42b9860d1522 0xa4198832f0666 0x14e42738035005e)) (q (w 0x30bc61c8c150792 0x1dc6258c2513fe 0x20522b9c10f1532 0x15ca548c38d073a) (w 0x285460a45739876 0x2a6603b84b516a2 0x30bc13084290bd5 0x2d42130c1ed0b36)))) (q (q (q (w 0x1dc1308c151dfe 0x15cc54c85890012 0x180c6174261821e 0x2cfc621459b982a) (w 0x2a3403b833106f2 0x9842cd8cc50846 0x43c2b98a9900ee 0x2912130c5730c0a)) (q (w 0x30ec1304573871a 0x23842ad884084c3 0x98613083e68b37 0xf9e41f855b11bd) (w 0x1e6a522ca8d156d 0xe3472b4a9997c2 0x30565198814967f 0xf3a625c25b0705))) (q (q (w 0x14dc5ac8c539aa2 0xc8478885130a72 0x12ec50a826100ee 0x12d427184b50c7e) (w 0x1c842ae885898bb 0x2b1c3398b589967 0x3c5a662c4b51c02 0x144c29c853718a6)) (q (w 0x32cc6628069029e 0x2b3c62e84e30642 0x98403b84bb0c7e 0x28c2629c4b5142a) (w 0x66460acc15071a 0x1dc6a88cff0666 0x31743028b3498bb 0x53c6ce863b0c82)))))) (q (q (q (q (q (w 0x14dc1e7851f150e 0x307c0ed842f0a26 0x314c2c38b5104c2 0x317625a8a1500ee) (w 0x331665c818f1b91 0x1aec66fc38d06dd 0x1dc67f8199198a 0x16f454383dd0262)) (q (w 0x32ea35dc3dd1872 0x1a7c3be86bb0c0a 0x2d143b289210d7a 0x18c4190867113fe) (w 0xf442bd8c5d0582 0x2a1c0a78d9d01e6 0xf3c1ee8c391bfa 0x76c21785130a6e))) (q (q (w 0x138c4888261183e 0x1dc629858716a2 0x217235dc4b5142a 0x11d2629c7210ab6) (w 0x174c5964c5d9baa 0xaf41428011198b 0x17ec2a681730386 0x2dac035805f152e)) (q (w 0x17ec662898c857b 0x71c2a1817318ee 0x15dc15e8475013a 0x57459a8571188e) (w 0x18fc5bf859d09ba 0x2afc08580770c72 0x98435d810d18a6 0x12bc5d742bd8b0e)))) (q (q (q (w 0x11bc03b498d80ee 0x22ac6f2857288df 0x15ce1558ca30ab6 0x2afc4c6846f09bd) (w 0x2afa237c6bb07ce 0xd2c5e7498d8c06 0x26342c34b6b8b7a 0x22d449988429947)) (q (w 0x1c042f7892311c6 0xaac1a583b514da 0xc84319866f13f6 0x21ac15e819905c6) (w 0x166c079860b0aee 0x574301810b1bae 0xf9c03b846f158a 0x15ca15ec6bb157e))) (q (q (w 0x182c2bb886b0332 0x137c16083dd18ee 0x180c15e863f159e 0x2afc03b8ac502ba) (w 0x328c23786bb07ce 0x194455042bd8d76 0x21ac160857288df 0x98430587a11552)) (q (w 0xf3c55c8c770332 0x1dc54283e7095e 0x180c27186bb057a 0x298c0ae4573857a) (w 0xaf41f385731573 0x34da15ec0770d76 0xaf455f42e585ca 0x17bc53642bd8d76))))) (q (q (q (q (w 0x1df43d48f1c8ae7 0x13bc3b9876f127a 0x17bc2de8a250e7a 0xd2c53646bb8afa) (w 0x144c2568bae8ee7 0x2f445354a2580ee 0x1ea44908a2f168a 0x102435d4a6d8afa)) (q (w 0x219c0858a250fde 0x98437f87190396 0x2a6428f89e30c86 0x9843cd864314da) (w 0x11ae23585128d77 0x1dc2b8815d095a 0x11d414489f69533 0x42c2858199038e))) (q (q (w 0x2a1424984df1396 0x2e8c51c875707fa 0x1dec54c85370a76 0x1e6c659857d0d76) (w 0x1dc3a4872510ce 0xa2679882bd04c2 0x1aee471855b1085 0x434271860b16e1)) (q (w 0xa2455f826118a6 0x3cc43018cb28513 0xa244c6828904c2 0x17bc37c88868513) (w 0x22c4410860b0afa 0x289447b88ff11f6 0x5540a785190262 0xa2421582bd0a32)))) (q (q (q (w 0x1d261ee8c5c8df3 0x1dc0ae83cf0aee 0x2f623abc10b0512 0x3614481898d94da) (w 0x1d5c47b88ff11f6 0x272a3abc51f057a 0x384c0ae83cf0e92 0x14e4144842b0eae)) (q (w 0x1dc37c853b0a6e 0x29b433d47498216 0x17bc47f8d851206 0x23dc47d8e130eaf) (w 0x1d2454283cf1397 0x1be428f85390a6e 0x144a37cc2bd00ee 0x157446b4749884a))) (q (q (w 0x1cf4504857d13ef 0x17bc30b877d0ede 0x210c2ae88d4944b 0x27de4fb884494db) (w 0x144c51784a314d5 0x289430b84090efa 0x29b42f785bd0c86 0x2ef451c4a2593ee)) (q (w 0x11dc51289ff188a 0x30e461780770ae2 0x2f4637c82bd144b 0x29aa4c6c6431319) (w 0x1b23c5c67b0f16 0x26c008807504a6 0x190433781c71c16 0x142c085860d0f16))))))) (q (q (q (q (q (q (w 0x174c2bb84a319aa 0x2e8c6228d4b1932 0x14e41e7853b0bde 0x30bc03b85370512) (w 0x2f4428f898d13fe 0x30e453682bd13ee 0x34340e340758df2 0x154408585710aea)) (q (w 0x1464256814f0c0a 0x98403b8c070a26 0x180c15e8c2f085e 0x3052129c28900ea) (w 0x147c2bb81990696 0x42c6ec80770a76 0x18140078b23141a 0x27fc321826104a6))) (q (q (w 0x1d430182bd13ee 0x1acc0c746f98512 0x4642ae8cc91db2 0x11dc686819b1972) (w 0x27fc2de86430df2 0x14dc4fb8c39185e 0x180c26b80770a76 0x2c8c506810b01e6)) (q (w 0xa241298605001e 0x4661308075057a 0x18c12c82bb0175 0xccc79b419b80ba) (w 0x7ac30c8d4d0f12 0x66c6218d830bda 0x15dc0cc81c70556 0x16ec2e984051516)))) (q (q (q (w 0x42c08c8ba3188a 0x181426b8b23141a 0x14e429b853b079e 0x10bc3018c2f04a6) (w 0x1624130807700ea 0x1d6144800f057a 0x70440d855b1015 0x2dac1d98dd7073a)) (q (w 0x185c3c4870b122a 0x15d423b84970332 0x2afc03b860b0ae2 0x49a08cc5ef0b7a) (w 0x4644fd419b89a6 0x46603a86bb0b36 0x94e472855b1089 0x46412cc51f1319))) (q (q (w 0xaf4129859b13f6 0x15c208cc0750d76 0x28e426a84d1192e 0x2eac1f381191542) (w 0xaf403a8077157e 0x1d603a8abf0c06 0x29aa08cc3951031 0x127a144c5ef1476)) (q (w 0x2dc427142bd988a 0x16f45d485a6880b 0x1be619186728d67 0x283621281550a31) (w 0xfaa51dc57100ed 0xaac14a4a6b87fa 0x76c77c8ba69517 0x181c03a4b238b06))))) (q (q (q (q (w 0x32cc25b8a7896d7 0xd2c4bd4a79941a 0x37645ec87b50e16 0x139c488810b13ee) (w 0x1d40cc83cf07c2 0x14e428f8a6d185e 0x2dc65b580770a6e 0x2e9e454855d1065)) (q (w 0x135a3a4c7490825 0x1824300857716e2 0x28ec5b5807700ea 0x2e8a5b8cb6b13fe) (w 0xf3c1f085cd1222 0x384c2b885390a6e 0x2afc03a807716e2 0x15743e44b7196d6))) (q (q (w 0x10bc2894ba98fae 0xaac5c74bd18826 0xf8420085b8980f 0x283414a849f03e6) (w 0x13a43c48ba70dc2 0x2ea465c82ad0c36 0x1d242f784ad1a1a 0x180426b8a6d0b06)) (q (w 0x1dc79886091966 0x30bc5b8847700ea 0x32ca24fc261157e 0x145c28980691e62) (w 0x98455f849f096a 0x1a1c3008a6c84c3 0x27dc4ff84d7055a 0x2ea46ff8c450c12)))) (q (q (q (w 0x14e429b8d0d079e 0x30bc55f82610a3e 0x2dc423b807500ee 0x16ec1998bce80eb) (w 0x1d65b5807484c3 0x1d4418855d1129 0x16ec0f985b8893f 0x15765d2841289d3)) (q (w 0x2ea45368477131d 0x30bc2ae84ad1a1a 0x1dc2ba819900ee 0x28f433e46879476) (w 0x28bc4ed82930c56 0x1e243be877f0dc2 0x135c65c82ad1512 0x11dc4ff86430c12))) (q (q (w 0x1dc2f78d0d1752 0xdc4054a0d985e 0x2c4057883d106a 0x135c65c82ad031e) (w 0x1a940e882c5059a 0x1e0464e86090d7a 0x5440798dd90f12 0x303c08486170262)) (q (w 0x29e42dd8519002e 0x283415e8d45088e 0x17bc2ba8a250332 0x29b423b849f13ee) (w 0x12b46868ba90946 0x1dc51d8c2f0aba 0x32ca01bc687174e 0x2d4428b8bd101ae)))))) (q (q (q (q (q (w 0x2be03b8b2509c6 0x1b6a058c33d093d 0x16f40fe8663127a 0x135c61c8cb9055a) (w 0x190c05886050c02 0x2ea424f89f713fe 0xdc05784ad1a1a 0x63e03b8a3b185e)) (q (w 0x63c62286011471 0x28ec61780af095a 0x11ac51d4037806e 0x16f4144418f806e) (w 0x240c6c288fb11ee 0x128c256815d11fe 0x28ec23b8607031e 0x2a620c7c03700ee))) (q (q (w 0xdc301818f1c26 0x20c42ad8896806f 0x2fbc038418f80ea 0x2484517893d0b4a) (w 0x15f430b877d0f02 0x181c2f7859b0b7a 0x2afc35d8a3b08ee 0x94c4fd8643031e)) (q (w 0x181c55f4071806e 0x156e19e818e8513 0xdc55f860300e1 0x2a842688c9680e3) (w 0xf9c0ae8c450512 0x1c42b88abf00ee 0x157201bc03700ee 0xdc25a8a3b08d6)))) (q (q (q (w 0xa262f8895c80e3 0xdc25a8967015d 0xb046bb407180e2 0x24f42ad83190cc6) (w 0x185c3c487810de2 0x11bc2f789fb0b7a 0x3cc5aa859b0b0e 0x124c0ae8ab9095e)) (q (w 0x1dc35d8a3b08ee 0x1c40c783e7157e 0x1c455f8603006e 0x17bc3c58c38806f) (w 0x19cc25186410b9a 0x2c44ff8d510cde 0xccc4fb80370a3e 0xc6c274866280e3))) (q (q (w 0x1ed43d786f1127a 0xf842738bd901e6 0x29b424f80370a3e 0x96401b40af8c86) (w 0xf3c0578a6d1872 0xdc29c8c2f0a6e 0x1e4c6e6425980ee 0xd746788ba70596)) (q (w 0x1e2c320866f0242 0x12dc28680f30afa 0x32642f78c390946 0x27fc18485cd1a96) (w 0x147c03a857704b2 0x1c42c1849f13ee 0x30bc29b83cf14da 0x1c601b80770a72))))) (q (q (q (q (w 0x7f41658a650639 0x18141bf84d7174e 0x32641818c3901e6 0x190462886550b9a) (w 0x19bc33984a30a1a 0x27dc05889ff1aa2 0x14dc29c83cf093e 0x1c46178077006e)) (q (w 0x32f44fe42598666 0x135c181c1fd0636 0x1e7437889210c0a 0x30e42de86630f46) (w 0x964038849f0c02 0x25ea1aec9f70c86 0x7f418d86e90e02 0x30e4079860509ae))) (q (q (w 0x27fc18485cd1932 0x127c2bb819906ba 0xdc29b8539079e 0x9640388c2f00ee) (w 0x227c4c688a080e3 0x181c301833d1146 0x1c401b851f00ea 0x22844b4887884b3)) (q (w 0x228c4528813113e 0x37ec4f3430980ea 0x1d4414888f073a 0x20944d488b486bb) (w 0xe045a485ef1216 0xd74337864118a2 0x101c48a85bb0612 0x4440e2811f126e)))) (q (q (q (w 0x182c23a80850056 0x12dc285850d0c0e 0x2a1430184df0946 0x1d453983cf07ba) (w 0x664038853b0a3e 0xdc29c85370aee 0xccc12c830980ee 0x198c67a861884b3)) (q (w 0x1c14383893d1442 0x101c48a85bb076a 0x714090811f0612 0x182c23a802b0222) (w 0x2a1426f84b70a16 0x180c4e583cf07ba 0x14e428f80750c0e 0x15dc0cc82590a6e))) (q (q (w 0x1c603b803700e2 0x3646a881211a09 0x138c03a886116b2 0x14dc29c83cf19fe) (w 0xdc29d84b5142a 0x1bb4331411f80ee 0x2484378879d0632 0x2c42de8b450eca)) (q (w 0x162c65d40b1893e 0x354419986ef03fa 0x47c2bd80b113fe 0xf4424f84e301e6) (w 0xf3c48883e11872 0x1dc01b85370a72 0x2c603884b5142a 0x12d450a8849079d)))))))) (q (q (q (q (q (q (q (w 0x14e403880b1023f 0x1c603b80370a6e 0x18044fb8583015d 0x1bc452e84d6815f) (w 0x29b433187a30c0a 0x2bc61c898d0b7a 0x3cc4ff8643067a 0x27dc28f89a1188a)) (q (w 0x14dc29c83cf093e 0x1c46178077006e 0x180c3ab8dda815f 0x7a40f68e1318b6) (w 0x1dc28f871f03de 0x2be0388037015e 0x12d46ff8a15079d 0x14dc29c8071015e))) (q (q (w 0x166a038c077006e 0x147c35d8607131a 0xdc55f825313f6 0x1c42ad40af80e2) (w 0x2afc30180ae8163 0x156c2b940af80e2 0x15dc03889fb0332 0x182c2cd886b00ee)) (q (w 0x1c435d8abf0c0e 0x1e240588b6884a7 0x16f431e86170582 0x2d542f7859b0b0e) (w 0x2ae425784d501e6 0x1aec129847702ba 0xf9c55f803700ee 0x1c405789fb031e)))) (q (q (q (w 0x2be0388abf0c06 0x2a2a058cd931541 0x94e038818f03fa 0x16ec339833312f5) (w 0x21423a83d10b4e 0x1c2c370892104a6 0xf3c3da87a90892 0x190426a81fd0cf6)) (q (w 0x2a842cd886b0bde 0x147c35d86070c16 0x15dc0cc818f157e 0x1dc01b83e7015e) (w 0x1c455f860300e2 0x94e0e08cfc831f 0xac23a8603086d 0x2a1412981110012))) (q (q (w 0xf0c1ee8bab15da 0xdc03a8577031e 0x1d60388077157e 0x133c26a8b551541) (w 0x2bc03a849302ba 0xdc0388abf07ce 0x17bc2ac403780ee 0x1d60cc857680e3)) (q (w 0x138203bc4b719d9 0x142c2b840af87c6 0x9661ce8a80831f 0x19bc11b8a9f0c71) (w 0x204c51388908613 0x30a43e8435d9142 0x17bc2f143e7912a 0x205412c88b488d7))))) (q (q (q (q (w 0x135e2578b1c893f 0x137a270c9630ae9 0x111c21a44e987f6 0x6761ce819c8a17) (w 0x3ba2accdff12c5 0x18cc21940ef81aa 0x4b418380f08867 0xdc4a6455b824e)) (q (w 0x15ce22484308abb 0x160e01b838d14b5 0x238a2cdc0371799 0x27b428285f19502) (w 0x3a2a31ec03713b6 0xac2734687806e 0x67c3e3402f805e 0x3e440046a58352))) (q (q (w 0x149c41c46bb913a 0xdc0a085048a4f 0x1bb62518ad68db7 0xad407c833b160d) (w 0x7040e187f50fa6 0x33a2377c0370332 0x10444f489c117a6 0x37d441d4705806e)) (q (w 0x275a0d3c1a70ffa 0x210c4508905012e 0x2d6c466471f806e 0x1d960d688ee8eaf) (w 0x18f2382c7051671 0x1c123c0c0f31716 0x6b441c47058902 0x1e4e3b288428f17)))) (q (q (q (w 0x34a43d1c0370e85 0x21ae0d287e88f5f 0x178c69483691501 0x25343ba87530f52) (w 0xdc2f78b3b12fa 0xe342f843698822 0x24de01b8ad2911f 0x205424f89c71721)) (q (w 0x3a446e34967916a 0x1bb450a4969806e 0x3e449346ed91f6 0x1512493c0371c0e) (w 0x25a21e1c3c3078a 0x308a4c6c141071a 0x2c045698e3d13b6 0xdc36e49a9806e))) (q (q (w 0x272e3c588da8dbb 0x11e423e8c6f0f2d 0x254c38589db098e 0x1a0c580855315ba) (w 0x248c7304797806e 0x15ec79649f78e02 0x27fe1c68eec93f7 0x210a506c2b50fc5)) (q (w 0x2c044ed89ff06d2 0x2fda1b4c0370a3e 0xdc35049ff942a 0x285630484148d43) (w 0xda628f898d06d1 0x263663a83ed1719 0x147c1b48b09111d 0x4dc4b44a25806e)))))) (q (q (q (q (q (w 0x1e545984137872a 0x20623cac0370902 0x4dc38589db131a 0x233c28f86831602) (w 0xe3446888571176 0x25a24c6c8d9006e 0x289e28f838d1bda 0x21a463a83ed178d)) (q (w 0x2d12517c8f71186 0x1a5c1e9875b0b02 0x16f448d8919171a 0x164c28f8c21145e) (w 0x193432586010bf2 0x187c28f86810cfe 0x276c341870b0bb2 0xdc3de87611602))) (q (q (w 0x289c512898d071a 0x263624d85768b03 0xe344b48141108d 0x222a2c0c51f0b02) (w 0x20ec41a882b1ca2 0x19fc6108141106e 0x1a0c38589690d02 0x25f44d68b0113b6)) (q (w 0x211a4b4c38d006e 0x275601b8b0113aa 0x23ca3a6c74d0d6d 0x147c2c0896913aa) (w 0x7bc2cb8d5e8b03 0xcfc0fc831a92d3 0x1c4c1e98bfe867f 0x193430081dd11c2)))) (q (q (q (w 0x19fc1df847f0bf2 0x1cbc6108b8d0d02 0x2c044be870b13b6 0x22f42ec851f0d06) (w 0xe34465885b11ba 0x160451288e7006e 0x384c69c866a8b03 0xda2389c5410a86)) (q (w 0xe345a943698c02 0x384c28f8cfd1542 0x100403a8b4e93ab 0x1904337866b0666) (w 0x276c341870b0cfe 0x31d41c680371602 0x276c28f8e1313aa 0x2a824eac0371602))) (q (q (w 0x276c33f8a258c82 0xf2c1c680371602 0x147c58e84cf0a8a 0x16041b489d50786) (w 0x19cc30486d686d3 0x17341f0862f13ab 0x150c3898c7513fe 0x20b606c882c944f)) (q (w 0x2a82517c3571af5 0x271c6944a3b9c26 0x16ac31b49c79502 0xaac50a4a3d8cd6) (w 0x285601b8199187e 0x135452eca3d09bd 0x1c2c50a4a65899e 0x180467c888f0f6a))))) (q (q (q (q (w 0x16045328a270a3e 0x1ada50ac36911be 0x223c3d989ad0f16 0x147c50a88db0c02) (w 0x28ea3d9c3691196 0xe3428f8cfd1a56 0x1ece01b85810f66 0x70c3ec82b51799)) (q (w 0x2672447c0370332 0xccc15a8641146a 0x10046da87d90cd6 0x31d444785771a1a) (w 0x160428f87b30a82 0x16061b4838d11be 0x1ee23d9c03712a5 0x1e2c3d9488f805e))) (q (q (w 0x160446d84810a3e 0x2f8a1b4c3691196 0x70c4c64581806e 0x21ae0cf886a931b) (w 0x1cf250ac4811195 0x16f46144a278822 0x126c0e2857694db 0x29e61f1898894e7)) (q (w 0x23bc4868afd1009 0xdc4be8ad7135a 0x20740cf883a9533 0x39c5cd41b5836a) (w 0x2afe2408836953f 0xeba57ec10f1825 0x34943fc4b078556 0x1bb637688d09673)))) (q (q (q (w 0x24ba5a4ca590769 0xb8c59a492f806e 0x15ec5134b3595de 0x128c3b78b5916a7) (w 0xe7424f86a10f52 0x127e45488b5102a 0x296e01b8a5914b5 0xdc6408eb51d49)) (q (w 0x296e0cc8a5b16b7 0x4c468080970acd 0x276c5ce8eed0d02 0xdc15583b30e06) (w 0xe1468b8da496d3 0x30ec171855516d2 0x33e40cc8a5b183e 0x127c304848f0a9a))) (q (q (w 0x33f42a4851f06d2 0x1fac0d8880a94b7 0x2b5c412486b90d6 0x27b428281351032) (w 0x128c01b85271602 0x296c2c38b5916d3 0x2da458e4a5b8a3e 0xdc5848eec96d3)) (q (w 0x2c043c08af296d7 0x1eac4124781806e 0xdc3438781026a 0x1dc4673873c8f03) (w 0x10445808f0f0566 0x20a4412839b172e 0x1e046408e6f073a 0x1e0601b85490a3e))))))) (q (q (q (q (q (q (w 0xcc427385b71a69 0x167c3c082e30216 0x296c2a68cfd16d2 0x127e28f8369093e) (w 0x67c4218b0904b1 0x19045ab4781806e 0x2c047878ad70ee2 0x206441287ab8822)) (q (w 0x147c24f80370f02 0x137c2d98b1c893f 0x33f424f84cf158a 0x20cc3a18b40893f) (w 0x180467e8b1d0946 0x127c01b8369102a 0x2d6c52c83b08e87 0x17ac31a83828f03))) (q (q (w 0x32e41558293047a 0x14140988781038a 0x1a0c4f6870b0dc2 0x128c0cc851f1602) (w 0x1e0601b84530892 0x2cd42f4897f1579 0x1814247851f0f02 0x128c2a48cfd0a9a)) (q (w 0x1edc3a18b1d006e 0x33e467e849f0c02 0x33f42a486010f6e 0xdc580449f893e) (w 0x1e060cf88388e87 0x147c4bfcb090be1 0xdc24f881b073a 0x123c3c08e7c94b7)))) (q (q (q (w 0x206c1ce8a5b0c0a 0xdc2a48cfd093e 0x128c5a98636893f 0x1eae01b87aa8f03) (w 0x296e26f85b31e59 0x211c4528135189d 0x2c2601b88091052 0x250c24282ad1e19)) (q (w 0x6e646581b90fb2 0x2d4e40c8b41106d 0x10444128b411085 0x2d0601b850316a6) (w 0x2d5e40c8c91106d 0x259e45489671065 0x19aa0cec4850339 0x104432087e31b66))) (q (q (w 0x276c51085030cfe 0x1c0438187071382 0x1c1e01b839d0766 0x3b1c73789bb16ad) (w 0x29745b387029377 0x1c1c1ce84a30766 0x209466c87c68e0f 0x32e44dd8707006e)) (q (w 0x4d449347078556 0x1fe441b88951cde 0xe7470249279032 0x128c3208a5c9377) (w 0x27044ed8b410cfe 0xe744dd87010e06 0x3e419d8cc094bb 0x202c40987e9012e))))) (q (q (q (q (w 0x249e493803714ba 0x19c566827b1b49 0x1240ac8e7f00c2 0xb8c60f8c3b16e6) (w 0x7144938c55188e 0x182424789670e0e 0x384c67e83690a3e 0x127c532854d0332)) (q (w 0x26f470247078a92 0xe7412c848f124f 0x1c1c40d88e30c12 0x6642a48cfd0a3e) (w 0x175c37c8cd28e0f 0xe9413d81e5053a 0x18403384e706fa 0x2dcc74f815907d6))) (q (q (w 0x18cc329860d12ce 0x1be658e84b91476 0x20e40c881151465 0x6743ec81c50ff6) (w 0x1ac45b9813102ca 0x9641ce87b50d7a 0x232c455881b11c6 0x190432986330df2)) (q (w 0x6643838a3b163a 0x127c67e83690a3e 0x11ba08ac0370a92 0x19ea0cece1314ca) (w 0x45467c46b19d8e 0x152424f8cfd033a 0x1f840fe87d0822b 0xe7451a8e04833b)))) (q (q (q (w 0x97c0ac8b728df3 0x1c1c37c88148e0f 0x123c0cc83690a3e 0x2e0a247ccfd0a92) (w 0x181424746f9806e 0x194c319862f0bd6 0x33e42298a3b0c82 0x1edc25c8a970a9a)) (q (w 0x384c08a8601163a 0x45667e8549093e 0x123e16f82511491 0x2d7224fc8651a09) (w 0x3b8c59c45499832 0x21c356454d919a 0x11942818d29009a 0x15b43a589e91382))) (q (q (w 0x21e01b84110906 0x11e453f813b1a51 0x2b5c27584f10ea6 0xdc56e8d5b12a6) (w 0x26cc07984e48907 0x2b5c59d8b650946 0x20ec3ed84110116 0x139601b88cd11de)) (q (w 0x13ac278848912b9 0x254c1cb839b0562 0x1f5c4d48b9715ba 0x215c46c8837112a) (w 0x122601b88cf1176 0x20d441580870f91 0x1f7424140879086 0x21c5bb87e30fce)))))) (q (q (q (q (q (w 0xdfa241c4e50912 0x1e5a244c381091e 0xdc777448f9352 0x194e4cb8b7489cb) (w 0x3f409f8c6f1cd9 0x13944ed8701019a 0x2c044a68ad71556 0x20ec44c8097172e)) (q (w 0x217c46688ef11e6 0x1ab601b88e9117e 0x103c638813b0955 0x13ac27883970602) (w 0x22545698e3d172e 0x236446a88371d92 0x187c46788bb10ae 0xc0601b84150d5a))) (q (q (w 0x103e039807d04c5 0x12ae10a810f156d 0x317c033814903ad 0x6b441946ad9b4a) (w 0x6c0a24707915a 0xf4418d804b08d2 0x137c079810517ba 0x20d476f84e3164a)) (q (w 0x34a406680371056 0x27b44dc89b30946 0x2c043de8b3b15ae 0x211c4188411067a) (w 0x1e5e01b81ad1086 0x22d2432cad711dd 0x38424aec8a915ae 0x51a4b3c33301e6)))) (q (q (q (w 0x2aac0c980fb01fa 0x20e43c580971dfa 0x5840fe897d13ba 0x51e01b885b117a) (w 0x289c33d8ac119cd 0x270451087750f52 0x1a84281839b0e82 0x19ee01b85ef0822)) (q (w 0x28d62a0854313fd 0x1df43d4829118c1 0x17bc3bb876f135a 0x289a148c0370902) (w 0x28d4456829113f6 0x22d445c867b0946 0xa462cf851f1152 0x2c041bf89ed161d))) (q (q (w 0xdc5b5838513f7 0x141449d8b8c94bb 0x25344f689db0e02 0x21b447c890d1602) (w 0xfb452e8ad7118a 0x147c2cb863518ea 0x240a49dc0370946 0x2c8233dc8fb0cf6)) (q (w 0xaac532ceb51a2a 0xdc46c88d5112a 0x24ee49d8a3494ff 0x8f414986d91691) (w 0x70c1c082ab1972 0x6640b981690382 0xa6e01b829a8db3 0x4bc0428a59139d))))) (q (q (q (q (w 0x5e40bb837500da 0x79c6af829b070a 0x2c54018814d042e 0xaac2dc86d703e6) (w 0x1b642bb84010806 0x139c49d8609082a 0x19ec01b8c7507c2 0x167c28f841514fe)) (q (w 0x24ec5ac84a30c12 0x1ab2018c0370a82 0x85e2558aef0f4a 0x76a018c93b0062) (w 0x6f4241429b8292 0x79413a80248907 0x5a470e8e090906 0x147c1bf837d029a))) (q (q (w 0x3864241402582c2 0xe840b98383136a 0x113422a802502de 0x133c31a84e70a8a) (w 0x187c28f8a5b0b66 0xc41e1860902c2 0xda408a85730522 0xc063ab8300804b)) (q (w 0x294a33dc7ab11dd 0xaac0de86d79972 0x8d411e8a2d082a 0x30ac55e8d871c2e) (w 0xe7c1d081731646 0x16cc2da838502de 0x182401284ab0d5a 0x4542b982910062)))) (q (q (q (w 0x254a012c03706d2 0xc0433d87970902 0x9410b8161006e 0x147c14880310c12) (w 0x962b9811506d2 0x31d42e683e113a9 0x1c4c4ff8e130c5e 0x2a22018c5410a86)) (q (w 0x26b43be86b70756 0x85e24087770ede 0x23bc5138a371501 0xd6c020812e8523) (w 0x235476385e08603 0x5240eb837c8c5f 0x30642a4867b932e 0x120410b8d9e8a93))) (q (q (w 0x22b420a8a270556 0x85e01b88a9116a 0x1fe40dd8bfb0f09 0x1b6601b88cd112a) (w 0x119a14dc14d0535 0xdfa389c0370902 0x276c5fe47978536 0x1d5c3c284f30e06)) (q (w 0x3b1c44a87f90db2 0x1b6646688cf1176 0x1af40c980871075 0x2e43a281bd1972) (w 0x147c09881690a0a 0xdfc043c03702c2 0xbc08480270db2 0x105432c851f181e))))))))) (q (q (q (q (q (q (q (q (w 0x11543cb84ab006e 0x18d42a28439089a 0x187c5c084a3099e 0xc4304857b042e) (w 0x147c1b48115004a 0x1c2c3ab8e048e8b 0x1e5e43f8eed0f6a 0x341424f800f16e9)) (q (w 0x386415586d68f6b 0xe0c226823d00c6 0x133c31a81db0a8a 0xda410b87b50972) (w 0x15ec1488edf082a 0x159a148c0370a3e 0x10415581bd1972 0xd6c338812f0c62))) (q (q (w 0x1e5c2e784150522 0x147c2bd8369042e 0x83c1944291806e 0x85c14882e31b9e) (w 0xe1428f83690af6 0x5cc0bb817902de 0x1d141d0839f1b0e 0x454018857b042e)) (q (w 0x1824012851f06d2 0x2dd431a8b2482f3 0x1d140b781790012 0xda428f857b042e) (w 0x182408a80250062 0x2a242c0877c82f3 0x105420882ab0902 0xdc45488b5115a)))) (q (q (q (w 0x5340a48858842f 0x1ea432086b08523 0x386c3b785cf0ce2 0x8f412a862f1bbe) (w 0x159e642838110b2 0x2e122c0c9271501 0x9543ad8ddf043a 0xe042b3885903e2)) (q (w 0x167c30f8291190a 0x16045f58857119e 0x196430f86d90eae 0x159e43f88d51916) (w 0x159c317c4ab0d59 0x159c1c287968acf 0x19ea2b3c0310a3e 0x18cc1844631829a))) (q (q (w 0x280c358cd050cf7 0xe044cb82551bbe 0xf2c3188c8506fe 0x147c01882171916) (w 0x21c33d837e8c63 0xbc2518109004e 0x10543188b25181e 0x85c2b38455089a)) (q (w 0xf2c21c851f0062 0xc410b862f006e 0xc043da40878a3e 0x1a842c084a3037a) (w 0xdc20a88ef1bd6 0x386438287e28c5f 0x18c611e80631d02 0x1b435883010151))))) (q (q (q (q (w 0x18c2054c00f0706 0x2a40318e19037a 0x322c31786530022 0xe841c28037082a) (w 0x194c62a80108153 0x2a61d08c8b0152 0x3458a85cf0b71 0x5cc054800907d2)) (q (w 0x21c0b781770742 0x113421c83cb0ace 0xc410b8c8b08aa 0x5e456285450a3e) (w 0xda401280310c12 0x3ad2012c573022a 0x225c41c87fb034a 0xdc1f08afd1312))) (q (q (w 0x1ab45328896810f 0x2a601b82ab11ce 0x17443ec8045080d 0x367c7708477090a) (w 0x2a41c2839f0742 0x182444082ab010e 0x237c28f8c7507c2 0x239a022c8e711c6)) (q (w 0x147c02288db0f2a 0x1d42022c8e31156 0x236c30488810f16 0x238c2f780450062) (w 0xda428f80251196 0x147c4ae4025822a 0x297476084e6808b 0x3b2444a8c7507c6)))) (q (q (q (w 0x21e01b851f11a2 0x31cc1cd839710e5 0xfb42828b8d191a 0x1df43ce85bd067a) (w 0x31d44f689db0e02 0x23e448689051142 0x2c044a68ceb10da 0x21c2938ad70dda)) (q (w 0x147c2a4801715c6 0x2b145ac84a3008a 0xda408a80250b0e 0x222c4864087806e) (w 0x874340867f10da 0x29244ed8ad707da 0x2c045b58ceb18ea 0xe7c1d08d5f0dda))) (q (q (w 0x2d64251851f070a 0x2a601b8587158a 0x23647638d1d11a5 0x2b5c155871e82ef) (w 0x10544a6877d02ee 0x2a428f8087166a 0x2b145ac84a3008a 0x4541b480250b0e)) (q (w 0x27c3dc4087806e 0x2a60b08483037e 0x15344328edf1531 0x161c30f8ae30152) (w 0x21940d6848e8153 0xe142938b6b19d6 0x187c28f80a90a92 0x4545ac84a3008a)))))) (q (q (q (q (q (w 0x151422a844d06d2 0x942c38ac5010e 0x2e12022c0250c1a 0x3cc2f88717067e) (w 0x276c4dc864b08f6 0x2c2c59e889709ce 0x2b8c1f18b010f7a 0x216c46e88bd0a92)) (q (w 0x239c2de88e30bde 0x25fa043c03707da 0x2a601b851f070a 0x25c15589d7112d) (w 0x21c41c8881166a 0x2b1428f8c750152 0xdc47088df0b0e 0x21c3ca88da810f))) (q (q (w 0x232c45588e311ce 0x4541b4851f008a 0x147c3d54045804a 0x27ea043c8a9116a) (w 0x262425183090c66 0x161c2a483e3164a 0x34ac33540a9806e 0xe140b985770802)) (q (w 0x384c63a851f0152 0xda4043860d006e 0x2a608a8025008a 0x2af40bcc25b03ad) (w 0xb94356860d02de 0x31d4054858715fa 0xda402280871c26 0x2b4a043c115004a)))) (q (q (q (w 0x1df45788bfd0eae 0x234c580894d13b6 0x233446788bb1d8e 0x18cc51d40a9806e) (w 0x12044a84217963a 0x21942938ad70eca 0x2a41e18b1d0946 0x161c56285450872)) (q (w 0x940228659010e 0x332a043c51f0c3e 0x19ac1c284890802 0x276c32085f11592) (w 0x150c63a8b011e1e 0x237c4718ac50a3e 0x21c45580250b0e 0xdc08a804506d2))) (q (q (w 0x276c2df8bfc8153 0x22f45808b31167a 0xdc24085ef11ba 0x2a42a288db0872) (w 0x1964562861f0a3e 0x21c47088e31196 0x18340128587008a 0x309c38b4025804a)) (q (w 0x19dc2de8d1b177e 0x3b4c45982fb0c96 0x1df43ce8601171a 0x2c044a689db0e02) (w 0x22bc4288891067a 0x11601b88b9114e 0x112043c6050049 0x22c463a83ed0a3e))))) (q (q (q (q (w 0x2a63008024808b 0xe5c12781f714f5 0x2e3414982950736 0x3b5c4ed8701139a) (w 0x22cc580894d1676 0x214c02582ab0152 0xfb40228afd183e 0x176408a851f18ea)) (q (w 0x22bc42888b1004a 0x22a420a88b9114e 0x11601b808706d2 0x22b445982ab1605) (w 0x22e401280450c02 0xda44548087082a 0x6b435b4045806e 0x3c542de83e68153))) (q (q (w 0x1c0475a8b49113e 0xdc155894d0efa 0x1f840d4884085cb 0x15dc23b8d0d0f06) (w 0xdc15582e50332 0x37ec04b8a8a85cb 0x273417288d9108e 0x2ad2172c0371676)) (q (w 0x15041724301867a 0x940438601082a 0x1ef2172c037022a 0x240c2de81fd0602) (w 0xb9447b889d110e 0xdc04380250c02 0x2bf414d86c085cb 0x25a459a8c75183e)))) (q (q (q (w 0x150417282e30c02 0x21c0228025022a 0x7f46f9884085cb 0x1ef44dc8699062e) (w 0x31945934309806e 0x296418488990fe6 0x17a46af4309806e 0x11361bf8383073e)) (q (w 0x7c06281cd0289 0x1ef44dc8699062e 0x17a45ac4145806e 0x5bc282837d0946) (w 0xdc28f844d0262 0x37ec0c38eb488ab 0x58434c8317028a 0x51601b87bd1372))) (q (q (w 0xccc6a781710255 0x377c704803d028a 0x15412f8257162e 0x140c28285eb0772) (w 0x147c58e84a30c6a 0xb7c1608b0113da 0x10541608309006e 0x20c20a2c0370a3e)) (q (w 0x2a644a88990152 0x2c044f6814508a9 0x1edc4be89ad0152 0x114c22480370a3e) (w 0x4541b487b70a8a 0x9430083c3008a 0x1512054c08705ca 0x36920a2c3cb079a))))))) (q (q (q (q (q (q (w 0x2cd422685e902de 0x18041e181150f6e 0x2a40b8c2e3004a 0x11404382e5028a) (w 0x2a60d48938808b 0x10541558ed713ad 0x22cc01b88910c0a 0x454018802506d2)) (q (w 0x17a42198d04828b 0x7041c08c8506fe 0x141212bc17302d2 0x1b844f682931506) (w 0x18cc01b86831602 0x32e433584df0946 0x343420083fb0556 0x150428f82570aee))) (q (q (w 0x21c20a8e1318ea 0x4540128045028a 0x6a43dd4145806e 0x70c26c87d284af) (w 0x2a2172c0370332 0x26843e9833301e6 0xdc7098d0d1b6a 0x2a417285768153)) (q (w 0x20cc63a85410556 0x9430284151dae 0x1140a281151c26 0x75a054c03706d2) (w 0x1ab40b78abd15f2 0x51460f8afd0152 0x9408a8e1318ea 0x1c1c35b40a9808a)))) (q (q (q (w 0x1d2c45688a90a3e 0xdc0548369129a 0x128c3208b7a828b 0xdc58e8a3b042e) (w 0x18040a280450a3e 0x11601280a90786 0x7f42de898d0371 0x21c300888111c2)) (q (w 0x237c012811518ea 0x26ba054c045112e 0x147c30288810f16 0x11446d80251196) (w 0x239c44b833d0152 0x259c3ec40a9808a 0x237c6868db51342 0x1e143fd4145806e))) (q (q (w 0x5142bb81990382 0x25c14a89430e02 0x22040fe88390556 0xc463a808711c2) (w 0x232c46f81150a82 0xc602280a9112e 0x238430281471101 0x454018860111b6)) (q (w 0x225c1b488cb004a 0x2be442e4031808a 0x31d460f8afd137e 0x389a043c8ab11be) (w 0x1afc37081f30da6 0xd0c3aa85f91856 0x1adc3a88333068e 0x1fec50282ab135e))))) (q (q (q (q (w 0x176428f8171145e 0x236c171885b11ba 0x21c30288811196 0xda44558031022a) (w 0x1ef2012c045004a 0xdc5cb4031806e 0x202c0d987c8808b 0x2a620588f2810f)) (q (w 0x45644c81ad1061 0x210a0a2c03715a9 0x19c6d241479a4e 0x1a94043416f98be) (w 0x2c743db8d2e810f 0x33cc46c4171804a 0x6e65f38c748367 0x85e1988cef1acd))) (q (q (w 0xcc419982c1148d 0x642109c2131402 0xdc0ca4191806e 0xb9601b856e832b) (w 0x64a184c0370ad5 0xdc0cb4193806e 0xda601b8506832f 0x140a1e1c0370a09)) (q (w 0xdc2b64401806e 0x10ce01b85688817 0x2652226c0370a11 0xdc2324455806e) (w 0x119e01b846688cb 0x11a2231c03708c5 0xdc4d34469806e 0x123e01b87c08907)))) (q (q (q (w 0x24e226cc037142d 0xdc4fa4503806e 0x141e01b854a8a0b 0x2b92284c037129d) (w 0xdc34c4543806e 0x153601b86828a97 0x2cea2b3c03712f9 0xdc5ff4569806e)) (q (w 0x15b601b8bd48ad7 0x2c6a2b7c03717e5 0xdc5794573806e 0x17a601b87108ba3) (w 0x255220ac0370829 0xdc53e45f1806e 0x18c601b8b3c8c5f 0x1cb233dc03712c1))) (q (q (w 0xdc3a74683806e 0x1be01b806e8d33 0x2cca352c0371a7d 0xdc62746ad806e) (w 0x1afe01b89b68d63 0x2eb2360c0371615 0xdc58c46d3806e 0x1b6601b8dc68daf)) (q (w 0x2c82376c0371c75 0xdc72f4705806e 0x1c7e01b8b9c8e23 0x2f021c9c0370725) (w 0xdc4eb472d806e 0x1d3e01b88848e8b 0x2d923b2c0371c21 0xdc749476f806e)))))) (q (q (q (q (q (w 0x1e2e01b8eb48f0b 0x3aea3cac0371cf9 0xdc7814797806e 0x1ed601b8f0e8f57) (w 0x3bda3dcc0371ac9 0xdc4b247bd806e 0x40e01b81028f83 0x3b92432c0371451)) (q (w 0xdc3334873806e 0x1e0e01b87828ccf 0x2fb243fc0371d1d 0x1e8c5c84037806e) (w 0x22064b181708f47 0x22160c889331be1 0x652443c4090801 0x2240ca488b8116))) (q (q (w 0x24e678a8826924f 0x5f249dccbd08cd 0x14ec0dc494d80e6 0x13b427987168373) (w 0x254e1e88466929f 0x38144aac6090829 0xd446a3866e92bb 0xb6616c8da692c3)) (q (w 0x1df420584430c35 0x1862221c4870e96 0x25c23349659536 0x25a628f8a8092cf) (w 0x175a4bec39d104d 0x4cc0c9497f9932 0x26360a88da09313 0x260e04489830329)))) (q (q (q (w 0x2656491874b05c9 0x1c3a4d3c0370902 0x25ca387c4c3019a 0x314029801f0442) (w 0x6540c982950526 0x25ce17b86bd0dc2 0x31400f80530d29 0xdc0c982950526)) (q (w 0x26be04b89231286 0x172a4dac9eb0815 0x25cc1d949b78452 0x3a5a4b9c70b076a) (w 0xcba4e7c70b0dc2 0x139c33983fd045a 0x6b442249d586ae 0x27b6098819693af))) (q (q (w 0x65c4fac6bd0a99 0x27fe2278c4293f7 0x157438587a91719 0x2112501c38d0a9a) (w 0x3ada502c7e50352 0x67c49c4a17813a 0x275c47888ff108a 0x15743804939940a)) (q (w 0x1d0a502c3af13af 0x6944224a2993b6 0x14d249cc939100e 0x91c2b94a358e8e) (w 0xb944f58466946f 0x9bc34b49eb8902 0x291e292840084df 0x296e17080d70705))))) (q (q (q (q (w 0x54e0a980db19d9 0x7524b4c38512d1 0xcbc195821105c2 0x1ca6394846494bb) (w 0x1132532c57d1219 0xa5420a4a7d95a2 0x1cc435e819294ff 0x2a666a5866a9507)) (q (w 0x3072541ca8308c9 0x1d144484a9b8aba 0x228a55ace151166 0x169c2d181fd0afa) (w 0x27164e283709583 0x1742521c55d1485 0x22aa564c7b31426 0x21923dcc7b9110a))) (q (q (w 0x19a459b4885836e 0x2b363c780308cd3 0x15a2568c51f0815 0x14ac09b4ad39442) (w 0x1c7e295871e826f 0xe841d8819f1031 0x2e543a14ad5870a 0x2a96552856895c7)) (q (w 0x26ae01e81071355 0x642572c5250611 0x1fc5594af3924a 0x642559c0b70476) (w 0x1dd42b44afd8262 0x2c0e2ae8b0c9603 0x3c8c2f04b0b8bde 0x1bc415f4b0d8e7a)))) (q (q (q (w 0x38417542bf8dc2 0x2c5e246840a961f 0x1a4258cc0c70d21 0xcdc16a469185e6) (w 0x2c6e3978566866f 0xdf2552c4111549 0x1132590c37f16da 0x28a43404b238822)) (q (w 0x641218a4a8d03 0x17440c98371009e 0x1d0c37b856713ba 0x11fc23d87169497) (w 0x12dc25a82ea88f7 0x14c629887b2964f 0x1b02340c38d0d01 0x55c28b4b318c86))) (q (q (w 0x22042b841578a26 0x2cd60cf8b049667 0x18a259ccaf30761 0x2142474b3b959a) (w 0x2c0658085e4967b 0xaea5a0c33d1171 0x20a215dc1e103be 0x1e9428b4b57833e)) (q (w 0x2cae595854c8f4b 0x15ca5adc23d0c5d 0x177c46245738596 0x193a5aec3b9077a) (w 0xe34340867d0992 0x2cba5b2c55d0f52 0x393c0c9469b8d36 0x3f419a83390712)))))))) (q (q (q (q (q (q (w 0x123c54d892f0d7a 0xe1c3474b678a9a 0x2da60c68e4506de 0x17442a58e391ce1) (w 0x153434f894b16d2 0xce4048809516d3 0xecc1da8b670712 0x186a5b3c55d0e02)) (q (w 0x111c60047298e52 0x254e4a984e696d7 0x21fa58fc0d7163d 0x1a6c7024b6d81f2) (w 0x2dc60df8d1e8d37 0x11a25bbc14902f5 0x22426c4b7b812e 0xcac16086d689b3))) (q (q (w 0xad449887ba9703 0x2e0e65480309263 0x29419082d71b19 0x3ae2052cc5505c6) (w 0x2e2e33985d7078a 0x29605286090642 0x20ea5cac4810e09 0x2e5e76f87fd034a)) (q (w 0x394a505ca0b11d9 0x20da4dec3b3137a 0x2a225cdc84318c2 0x340430c4b9d8556) (w 0x264e2258992974b 0x9e605d827904c5 0x3c624ffc44713fd 0x6bc6dc4ba7821e)))) (q (q (q (w 0x1e40d7c66f1cf2 0x2ea673d89a280f3 0x2eb649c87951119 0x2e2a5e0c385125d) (w 0xc94304829d1546 0x2945d3825b0642 0x134425e40a5974e 0x2a8e0528414864b)) (q (w 0x15e25e3c10b10d5 0x60403d8073057a 0x19ba15ec14d18ea 0x8e415e886b1d12) (w 0x2f360cc8a1d0ba6 0x2e2c2e682bd178d 0x2e9c1718673179a 0xaf61908199143a))) (q (q (w 0xaf615e810b172d 0x20ec47784e511b5 0x3a1c41d44e59d0e 0x137a272c4e5012e) (w 0x174c1f5866f1b16 0x19cc5d380090b9e 0x173e17182d70642 0x3b1c35c8a211345)) (q (w 0x13925e3c8370322 0x5545118bc70556 0x16ec07983810262 0x1e2272c67304aa) (w 0x173c52484e5029a 0xc8450e8ba705ae 0x28e203cc2bd1546 0x7942e985ff0792))))) (q (q (q (q (w 0x1a462186011716 0x19cc03c825f0702 0xc8450e8ba705c6 0x1ae4510861880f3) (w 0xdc7378a7089cb 0x302446544e589ca 0xdc40c81351d8e 0x2c4430e45cf8322)) (q (w 0x13942e786b91442 0x19cc2dd82ab01e6 0x310a272c66f1b16 0x340412f8c091b22) (w 0xe741558a710bda 0xaf455184e51016 0x1e43378e791b16 0xc8417182d7174e))) (q (q (w 0x17602e8380857b 0x19bc6dc8aad0579 0x19ba03cc0790642 0x362c33742bd9ab2) (w 0xc9433744e58a2e 0x173c2d6860c8b9f 0xddc15e84e50ce6 0xb5c551828700f2)) (q (w 0x16b619082e305c2 0x173c2d686011a95 0x1e41bb82bd09ca 0x19cc17182e105ae) (w 0x109c62140798642 0xdde0cc8574857b 0x2dea272cd331075 0x26f22d6c03713de)))) (q (q (q (w 0x17fe41d88390556 0x6d40de814d1299 0x25c42049bd8332 0x255e4ab88ea93df) (w 0x1cc11c8233016d 0x6d40de814d1b42 0x35a2538c5990332 0xa3430e4aa39cee)) (q (w 0x14944cc4b118b4e 0x1df43b08ba91622 0xf442ae8031091e 0x5540a68a229333) (w 0x19bc73c85749623 0x1cc0d74bc78642 0x2f1c0da81bd029a 0x6be0cc8321174e))) (q (q (w 0x2f1c0de809d14e1 0x1e45d383210ce6 0x6be0d783750332 0x21144208a091675) (w 0x240aa89589413 0x123c3be8ba492b3 0x2141558a718aba 0x19cc2dd81af01e6)) (q (w 0x1e430184150642 0x2c428c4b3b814a 0x287400481551e22 0x7262b881c8978f) (w 0x125c4cc840b1751 0x190450481c908ee 0x3cc085866f09be 0x159c4d686730b76)))))) (q (q (q (q (w 0x2c42e7855d0efa 0x2244a341c9943a 0x7241558a71174a 0x8e42ae877d178e) (w 0xb045c582330ba6 0x6bc5d380f305c2 0x105419086730b76 0x29403c860305c6)) (q (w 0x1e603c86071676 0x3742052c2ab1535 0x29241aa832f1b8a 0x6be03c82d705c6) (w 0x262a0e4c93d0061 0x69c26c423993ea 0x2e0216bc7db1226 0x121423344d981e6))) (q (q (w 0x251e44188949227 0x377a4ccc3f7136d 0x38fa4dbc22b1482 0xd5c3394a418386) (w 0xfbc1f986169677 0x2e06098817c87df 0x394a5c5cda71d09 0x1742312c6db0c4a)) (q (w 0x16c411644d989b2 0x2e9e03c832e8b63 0x2c7a016c02d1de1 0x232a5d4ca5b04ee) (w 0x20dc0c88dd318e6 0x2f1e07988571176 0x9dc4db8d870d91 0xc1411582e3157a)))) (q (q (q (w 0x20e438f880a8d93 0x1c0438189230326 0x2c7c0eb49b78762 0x3b7c41d4bcd9b4a) (w 0x387456745ff8bfe 0x3c52d80db1752 0xcc43648c5e94b7 0x1e82364c2e30656)) (q (w 0x1b243af858b0b6a 0xb8c0058a5b0662 0x3c2c0048b1494b7 0x8ac2c585b5154e) (w 0x8ae17183310656 0x232c40c8d79106d 0x5340aa86070b6b 0x296c52281d50f42))) (q (w 0x2b3c25183310d92 0xb8c11586390c82 0xa4475085b48f43 0x19043d082110c16) (w 0x8ac56786390946 0x8ae17183310d92 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(17,59485062437019639940388342522091995207),(18,133605495619790),(22,1094477526070321287),(23,1171591),(24,420),(25,109413756493959),(27,10551893420373096783894),(34,66524144861216),(46,846779544618770571),(55,4464575989929402900497),(56,8633567165039774171176),(58,15101198369),(59,8634062628074497925258),(60,1121499123834839191),(67,10470162465),(80,932325396946477086),(82,3758481440),(84,136354475212833),(85,1504255607157899278),(87,115462211027079),(88,9187568546276320190664),(89,71334740848004539675189385),(103,282280555164973319511150526504),(104,8117414157133615882380),(105,116560246309013),(114,10183021592041931055122),(116,64383048328715367900954771),(119,954879131560116373),(123,1012654900665982928595003260938),(128,14462490561363849658374),(129,1117019163707097185),(138,123157516566561),(140,927827290380279867),(143,1094495120203047116),(146,55617339931263982684405895),(155,133596770164765),(162,50583642456090),(163,1053962164874338334),(169,70730241049204429214081162),(171,8117553796211801292946),(173,119859250954395),(174,1026944424327389391),(183,1094478076094898315),(184,1035949424961503432),(187,111230326043575214477525039),(188,842269349062525062),(199,1013430326843277515),(200,1288047087694594070),(201,1288047087694594062),(202,1288047087694561294),(203,1288046537603203086),(205,7859263322892843270280),(206,8486322008206566809616),(209,1657391190507315248),(211,123155504037921),(215,9187505472239016763564),(217,1117025762320228430),(218,15033663521),(220,8929264588548772438173),(222,15033565217),(228,377),(229,80273610948643),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(238,14905419600110310195234),(239,92918531571846),(240,95117554827398),(241,99515601338502),(248,194621209362531),(257,10846928735012546469894),(258,10847144907794660253719),(259,747804643539490373091471999016),(265,571983612963129055019895357466),(267,6752310067930112245898),(268,1035923583082487942),(269,1035927981128999046),(277,1094477526070378574),(278,128108541313191),(283,16712106153),(284,409860003831472142),(293,10994520702001000833034),(294,10994736874783114616842),(295,10994736881380184383498),(297,8302030248547204735129),(299,1288072926217846801),(300,208914390679581),(304,1049440423371997216),(305,1053937981860438154),(311,123616354679158742884614178),(313,8356652368420498398775396960296989),(316,4746598883509989897574609851596936),(319,544750745893543643508466991252),(321,1067481765285863566),(324,18112901908010467600567090409097199650),(328,7600900817820719300686),(333,1022419930287661190),(349,797232801355219078),(350,8929287110393857392779),(351,1072112596985051201050039861270),(360,11289668611578937106450),(361,11289920813158069854226),(362,282270278373146871828672757766),(363,4543690600296139727320391474208790),(364,101167352160403),(365,133602945179801),(370,1585320401054597152),(372,8966135553747634798738),(373,1089971177462849682),(374,1089973376486105234),(384,127248408177052279909048358),(385,108210298381827194577412143),(388,1585320401323098144),(389,121508719665298),(402,1103514964244193426),(406,824256598410469415),(411,18942837722587165978532398015749111814),(415,11437526317883373985814),(428,136905506594969),(430,777497073694674804761036185626),(436,1558296054712582170),(441,94907281256061970101428255),(443,15101296673),(456,1414162722278776874),(457,2028404386284037918960722901221407),(480,14499591248083033849922),(481,1558296054712647706),(492,1468216364308684806),(493,252561531298705554139634548742),(498,15503843478),(499,13577731479838690967606),(503,202317387866183),(512,1558296054712647754),(514,1035928531287326867),(517,1585320401323032608),(519,8633859946850014077069),(521,8634067138824709456076),(522,1425454),(523,12765628834200420605963),(524,936862535504150543),(525,73148498570856949995421830),(526,4549806655356813774617112663118893514687528970),(537,1585320401323098192),(541,203417369329699),(542,1630361895557636173),(544,34711779049106740402409148945044988408885317853218),(545,1855536377958367264),(546,120410617782426),(550,1558295504352788506),(554,15200662105623265411104),(561,1504246261309063238),(562,1504246261309063182),(563,1504246261309030414),(564,1504245711217672206),(565,199018785882154),(567,9187573049875947495624),(568,103915862761628),(573,15052993570294656000066),(577,2213825479221526577166),(580,73450656103665879947215002),(583,17594266599438),(584,98416425255046),(591,115460936196248),(592,123159598211216),(595,57491443542417847953778846112267059206),(596,1522266157712302098),(597,1094501715594895495),(605,1094498968963309715),(613,1666466566462398514),(619,1094501167584100552),(620,55617339480852335115362330),(621,9003002016999626956948),(624,1026944424797077664),(626,123159932805150),(628,14094573769),(641,2066251526631850164238),(642,3221487645),(643,1585320401054203921),(644,66528171720760),(645,1053957225595887754),(647,8412701700842472407194),(653,986403777450582091),(659,8634058124470709272606),(664,53331682918429),(673,10551803340134145040406),(676,8965964399368870273158),(677,30790016974870),(678,432),(680,599232500034115663481835536518),(681,63778184716348),(682,74962366776000577105117318),(683,29319845686869884500394006),(684,8966144564247773536465),(685,64078972100324597892792456),(686,413),(688,936862535503716487),(691,428),(692,424),(693,827043686533867342118183862342),(694,100957333674368742474727496),(695,8296332496021207130562548075782162),(697,517946396431958042),(703,194620672491619),(704,481935741690437664),(705,3959881760),(707,15705358563),(708,16242229475),(709,1859759),(717,3959816224),(726,23879015370789649801011222),(728,128106528039079),(738,2454431560583041301546289728946210),(741,297137347494716228791800496162),(743,9187568539678109270162),(744,17594266632214),(746,136355080093896),(747,128108541313192),(756,114860719424482289627127837),(760,53332220182560),(765,15906717900),(766,15906717868),(767,67707889363446290209693726),(786,63145347798261896322271409214503411743),(787,7416487435122425118868),(791,3959832618),(792,7181500496),(798,126039150752886889338339354),(802,549957784193497929607120731413282958934050),(807,13724918087124272185396),(809,73450877460084016599351430),(810,134706416484532),(811,136355885252788),(813,2213825487468602114080),(814,8412701696994047139979),(819,544988887131815968),(820,616568194867789439816921628840),(822,136904768422005),(829,517972787932479526),(832,7248511035),(833,63779392733266),(834,14351864145614343323654),(835,1116992767172804638),(836,14499438098204019736582),(837,297135835857880420980431011864),(838,14647012050793696149510),(839,14315123789751604543522),(840,2312442301262406305528384630046738),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,36574286156395326617550880),(845,3984933612519854301216),(846,197369518637130),(847,3547451),(848,3948017612972844769340),(850,53330005327897),(852,2434178864865653283477311055216692),(854,66528238952536),(856,10551785325185745502233),(857,1612371138091737126),(859,1585320401323024416),(861,1031424380426772503),(862,3547423),(863,24181431311148993462222862),(864,7785513052),(865,15503843475),(866,3187043),(867,3187015),(868,1094477526070411414),(869,10884029392041627942946),(870,3285287),(872,3186987),(873,66528171753532),(875,32989308665882),(876,8965919311140156309530),(877,12765561280206010277919),(878,463901001343385614),(879,14315123807345938333762),(880,3547439),(881,282280554095039643588122443794),(884,3383607),(885,616564261504849560192244039702),(886,7181451306),(887,557129238669591904271804588063),(888,3547447),(890,3383611),(891,3416379),(892,7785381948),(893,129361814882669232803545114),(894,13208332681418425950255),(895,80273610948675),(898,7181303856),(899,123157785034785),(901,3547457),(902,3219787),(903,16617236416925606785221221818539524102),(904,3959808032),(905,1504255607157866510),(906,14942313105852063088706),(907,15052993570294320398402),(908,80273610948709),(910,1837511533753065478),(911,126039482614135679782985754),(912,80273610948638),(913,208914994790459),(914,1035908187906162790),(916,3984857051327128535054),(918,26391433527334),(919,3514703),(921,3187027),(922,1801502528748806162),(926,199018786078794),(927,1720343),(929,416),(930,463901001410535438),(932,8634067138824709456011),(934,1873550777474736160),(935,32989308600346),(936,3984933619667954950176),(937,3514715),(939,123159127375905),(942,3023207),(943,133605830647955),(944,3449191),(945,11585073225236054728730),(946,252227419736555537),(947,297137347494770285183347638311),(948,927841585306673206),(949,8929070911221921120426),(950,1099011915244781735),(951,355801964828868625),(952,3416427),(953,4464598511225470713881),(954,3481963),(957,1116972981198831736),(960,109416789780665450002800719),(961,66527366348848),(962,409860004838113311),(965,66524144853024),(966,3416435),(967,3449203),(968,10403102867),(969,128657893703713),(970,4026916896),(971,517946946456313882),(973,1053922586415644778),(975,8265123232005697019962),(977,481935193209561117),(978,9150688562879261024410),(979,123709018448075),(981,66527366414392),(982,481935193277063182),(983,481935743771074586),(984,1711431637256331309),(985,53332488618016),(986,7785504860),(987,1035949424625959112),(988,86446239720617418101612566),(989,10551893412126692425745),(990,708167595791243854139286085654),(991,14094557385),(992,66527433523256),(993,202317321011280),(998,101711335620639),(999,184175379103818),(1007,810742502202146832),(1015,684627416971264024),(1031,16308682899),(1046,102266997989527),(1047,1855549574715605080),(1060,133605361311945),(1061,194070782279728),(1063,819735405792378934),(1065,837749804301860922),(1066,1117012562409168989),(1068,927821796849270862),(1070,981864992377716826),(1072,133605831172274),(1074,30789479956497),(1075,125903880405126),(1077,10470228001),(1079,133605764063437),(1081,53332220174368),(1083,113652604392412726487212093),(1085,73146875099735434166681735),(1087,409860003831472150),(1088,8486529218331325087944),(1089,1026944424327372960),(1090,30789479899153),(1091,1558357077675171922),(1092,963152109616575732607795412998),(1093,10551893412126692392977),(1095,7674566194725924208775),(1160,16309248198),(1161,1504245710948802574),(1162,11678122033),(1163,1504255607157899334),(1164,196819561537603),(1165,196819561537571),(1166,136349106503729),(1167,679959),(1168,3383655),(1169,3383583),(1170,2629919),(1171,10551749296938616537105),(1172,1117019166458323040),(1173,9150621011629736509529),(1174,569508639874179046496250413171),(1175,4026925088),(1176,2914855797218018017297),(1177,10551947470165694996502),(1178,109412029908202684592807978),(1179,53332488683552),(1180,16241279009),(1181,1504246261308645390),(1182,3449209),(1183,3088705),(1184,8264979067335235330075),(1185,3383599),(1186,1585320401054597151),(1187,68917073707730219555209270),(1188,29319845682374531277381654),(1189,2028404386284037923462673126735878),(1190,66496823744058005491163275),(1191,123314123386405014953541657),(1192,436899197002973215),(1193,1504284744283185166),(1194,1892398),(1195,15369764897),(1196,544759813611985542716354347147),(1197,79171347423262),(1198,175937363083296),(1199,3481959),(1200,136901480063142),(1201,1026944424931451080),(1202,1657461564418916400),(1203,12322785372643577421855),(1204,208922041884779),(1205,133605428519114),(1206,133605831172277),(1207,1026937277300465809),(1208,584376615431939793531317059724),(1209,8782530966338077492384473463119886),(1210,11142297321521979711530),(1211,103366643630123),(1212,8929066404873044705419),(1213,175925618925600),(1214,133051376877629),(1215,128108541051030),(1216,355801964828901393),(1217,14508844018487257410486289),(1218,101167352135703),(1219,108205613165563492789141574),(1220,10551803340134145040398),(1221,10551947470165694996494),(1222,68916852234211894783967389),(1223,481929144553439249),(1224,11142315338119512449038),(1225,111611974221965),(1226,1292586425275514912),(1227,1094477525801844870),(1228,297137347494756763937762803746),(1229,1396182408629731366),(1230,175925820325936),(1231,136355885252793),(1232,14027399318),(1233,202317388120111),(1234,2213875027614258954266),(1235,29319698108421941600968726),(1236,4464548965583128100895),(1237,6752269527285920596103),(1238,3514721),(1239,8377647825138995449960361045000223),(1240,3579078221850168655904),(1241,3481935),(1242,1508759207657734176),(1243,4929165329347438966067799850696718),(1244,3449143),(1245,175925014822941),(1246,8265132239754171080737),(1247,707150362641645626),(1248,3383643),(1249,2892123),(1250,1292566082363932698),(1251,3948017612972643287066),(1252,1008886590141939808),(1253,123159932780577),(1254,3481903),(1255,130872972157180921396854798),(1256,1396217593001721878),(1257,7822338331537795268742),(1258,1121522763334623382),(1259,321),(1260,1040432131183337622),(1261,3416445),(1262,3514655),(1263,1117015865104793657),(1264,133605361115283),(1265,824241204979908742),(1266,111611974123661),(1267,2213825487468333629454),(1268,3383631),(1269,3579064710502268796942),(1270,1288114707659669518),(1271,1035883994690215951),(1272,16712106041),(1273,990912328639307915),(1274,287),(1275,97019654687312215718232095),(1276,128653330300989),(1277,17044175241230),(1278,1612355193964904486),(1279,1090000316467355818),(1280,1040432681274695830),(1281,36573695806528027011538978),(1282,4026990640),(1283,1053905541636317214),(1284,8929278100439849910302),(1285,8634112177563386011744),(1286,128652524994609),(1287,133053390143549),(1288,166029410254886),(1289,8265123215508995563547),(1290,981897974974726225),(1291,62871780292669494613074056),(1292,14295441555),(1293,1035930179346415643),(1294,16711983288),(1295,842274297670213779),(1296,3481969),(1297,123159933321309),(1298,1121522766354907253),(1299,1630361895557619791),(1300,381),(1301,2089335797133173826439968242941962),(1302,6494024117452704669832),(1303,136901480038553),(1304,522468138336845856),(1305,522468138068213789),(1306,123313975794438577060413468),(1307,481917599077490714),(1308,9187568546276320116936),(1309,136905574105288),(1310,9187577560622601748679),(1311,7674750867052342616200),(1312,123708950945937),(1313,4026990624),(1315,1558298803491717194),(1316,1026919683100868776),(1317,1193225992035504769351963476334033625973735442),(1318,2170465435547780508135207559380998),(1319,136347294523422),(1320,1117021357562339383),(1321,2213825487468602064910),(1322,828762946816860199),(1323,1666398390298755122),(1324,136351656902713),(1325,133603213631635),(1326,6899911046515867697290),(1327,3121467),(1328,4280058989255642726426),(1329,16309198998),(1330,9150638968851158327395),(1331,1441218404903419936),(1332,13577348630436500594705),(1333,1049465170840576134),(1334,1657391190238683153),(1335,936862535235256395),(1336,8633544627247743418382),(1337,123708548259985),(1338,8264789916147932979215),(1339,1008885487811026959),(1340,13490135175),(1341,11031603344631304355874),(1342,1292583126337929242),(1343,1360182748199043086),(1344,208914390679612),(1345,24181431311140196295327758),(1346,13893181590),(1347,133605361270938),(1348,202317320814640),(1349,166029410222094),(1350,11208409223),(1351,115462613680263),(1352,12483526717),(1353,119857236893723),(1354,136351858401432),(1355,1026942225236975816),(1356,1121530463070601422),(1357,3758489632),(1358,16710967353),(1359,720662262310920328),(1360,1121530463070748872),(1361,123159127916625),(1362,486447589735653418),(1364,8486326530506415587462),(1365,355810211233259542),(1366,123709354000541),(1367,8412728722437417648273),(1368,136905439903956),(1369,2542573546809453783006064981091250675653918856),(1370,747786514375157185341655736334),(1371,1094477526070509718),(1372,8966144564246968131734),(1373,100617260679225),(1374,1094477526070542490),(1375,113256207884318),(1376,886438214855515747064765530159),(1377,16309248150),(1378,133605831188693),(1379,1094498968963555482),(1380,554663029812817886590540177430),(1381,6715398548333900587023),(1382,371),(1383,1094498968359362743),(1384,1585388571379499040),(1385,369),(1386,792343891796065057443456417823),(1387,481935743771099215),(1388,53332421525578),(1389,175925618802717),(1390,53332421574688),(1391,7505387856700126030729720984199195),(1392,53332421574681),(1393,63779392602162),(1394,1585320401255989280),(1395,68916557171886655438127242),(1396,8929174493463661822102),(1397,1338782651207984607975840436797446),(1398,133604555956371),(1399,1099011914909311159),(1400,1657384043413250121),(1401,1445673074652561430),(1402,1657384043480358991),(1403,61057026490673648194666635),(1404,8966176068551893532811),(1405,12987052816778052313120),(1406,1288114707726852118),(1407,127007687368839),(1408,58830449360938),(1409,7785513020),(1410,1441184320109936669),(1411,175925887434799),(1412,86447346507247450219020379),(1413,7785504828),(1414,60149757574454032797687876154454016040),(1415,1089987120515678387),(1416,1008909131271200861),(1417,136905573933257),(1419,1585320401322639377),(1420,2312442300355490579888528234397719),(1421,335),(1422,126457931743432),(1423,103366643605651),(1424,8633923006042299809964),(1425,12765628834200420999194),(1426,1720455),(1427,986404329086156979),(1428,56825306493165181198278796),(1429,30239925518358),(1430,136904768413865),(1431,1657384043010449455),(1432,66528171884636),(1433,8486529218330452672712),(1434,1441184320109928477),(1435,8486331036855090659496),(1436,2213861508018545573910),(1437,136904768413849),(1438,78617229123606),(1439,1414189110826254383),(1440,1116994966062047287),(1441,120960977158219),(1442,1612355193965133894),(1443,1121529913046130869),(1444,11807033199947459985440),(1445,73450729886136926427529384),(1446,136901479940249),(1447,175925820325920),(1448,1058469622188753101),(1449,12766074726298262585422),(1450,15503868111),(1451,1116978477548183583),(1452,1117026313418997970),(1453,11476099122),(1454,199027308986435),(1455,986403780672577675),(1456,1612416766616289350),(1457,136905574113490),(1458,13724918085474601885748),(1459,2028436574840827119644608366379039),(1460,1115127104275570395223909618900013957127421958),(1461,7564079388915934544008),(1462,3357573164031870754841),(1463,931005871208383140415272714336),(1464,7416298266895443984529),(1465,842272098311438490),(1466,8633918497494601515146),(1467,56826413324833400558870668),(1468,932356183070220359),(1469,12322780866295170981919),(1470,486432744248049696),(1471,133605831123122),(1472,8117288054694178029595),(1473,57181517660198),(1474,1842027227269890082),(1475,1035907085977919535),(1476,202317387923473),(1477,828762948696621190),(1478,7708107967586473211003917939736610),(1479,468418345671458848),(1480,12765628834200219279389),(1481,8412701696994047139994),(1482,58830382293040),(1483,15033630753),(1484,126450683093025),(1485,13577857593819712462878),(1486,202317320814639),(1487,145657470096019569166547312004427082432546),(1488,13892763783),(1489,1121529363693338845),(1490,1657453312712507422),(1491,9187320823005027131558),(1493,133055538389193),(1494,133052584837180),(1495,1026944424864284879),(1496,10067009607),(1497,16711065657),(1498,1622039),(1499,121510733373638),(1500,455617246170844980279215652895),(1501,1666466560019808338),(1502,1035948325114331336),(1503,1842027226665984034),(1504,12683968544),(1505,11437499272096421175334),(1506,544757697290793403921059741836),(1507,67297968657459135525368041517724467206),(1508,1013427028308377744),(1509,1711504753772953657),(1510,73449180359634182921601158),(1515,2150183023526277184971203076702218),(1516,1711434386572664924),(1517,1049465719119863958),(1518,657601420891791393),(1519,13873608934620693921833),(1520,208914994782300),(1522,133055538430150),(1523,133056410894537),(1524,175933739171872),(1525,15503401095),(1528,13289054361),(1530,62871558931738411075223692),(1531,1040456872476950732),(1532,111838108835827811588194388),(1534,63140763971218915807341201539184787522),(1537,8966176086144348250251),(1538,1094503916765421707),(1539,468418345671450656),(1541,7822248250200070234248),(1542,136355885252797),(1544,8929066404872709161106),(1547,914333540640178315),(1548,846779546028187787),(1549,1058449279075721355),(1551,16308953235),(1552,175929981100073),(1554,13893034119),(1555,202317119479885),(1556,202317119479825),(1557,1094477526137757862),(1558,133055538405577),(1560,1026942225773822109),(1561,136904767873081),(1562,2150183021712667094620374800023562),(1563,8929061901822569136274),(1566,136904701304985),(1567,175925820260384),(1568,1121529913046376658),(1569,1090000867967975594),(1570,136905439715529),(1572,247605539200129040543652315146),(1573,842270998598467723),(1574,102816619479187),(1579,6752269527285920612497),(1580,1058448728716075162),(1581,15369625702),(1583,1094478076094898330),(1584,1657383493724545103),(1585,1711427238203187229),(1587,36574027906474746008993826),(1588,29922832695026112912244742),(1589,123615100291544634567647238),(1590,175929981050912),(1591,1711543786435682336),(1593,122407096840658888262115334),(1594,1026944424931295389),(1596,1441184319908610073),(1597,14905419600110645796898),(1598,102816485294234),(1599,9150404814659709632569),(1601,29319698108436786014584863),(1602,1094478076094660755),(1603,7637771781922016583734),(1604,601707171482019217629267410998),(1605,1121529913046163637),(1607,103366643761299),(1609,1396146123604959254),(1610,3948040131520535953440),(1613,8966158076695788814540),(1615,14698111123),(1616,1035941177415876742),(1618,8670987648569556943002),(1619,15906472125),(1621,136902688047254),(1622,1693419988063158328),(1623,1666430276538884178),(1624,12013715603),(1626,8486511180284925698087),(1627,8412728729037641613469),(1628,113259361722383),(1630,581655),(1631,9187568546273367064743),(1633,123155772080189),(1635,134156727894235),(1636,927843788289327131),(1638,163425616307353245215308726278),(1639,9150675030637351862389),(1640,16309248023),(1643,98967590600734),(1645,1117026313418776754),(1646,7416311777694326096007),(1647,172627285393434),(1648,55919534564749182701256838),(1649,134156727500975),(1650,9150566928848098377817),(1652,12322906976431257542726),(1654,8634062630277010899082),(1655,100617260753031),(1659,1089950282781990928),(1660,1013429777154179228),(1661,8486321992267675230262),(1664,15704367134),(1665,15100805201),(1666,115460935975058),(1667,15100805213),(1668,6494042137350181625991),(1669,788223404620783751),(1670,1026944424327389329),(1671,74962366987671961165291689),(1672,990912328102027403),(1673,1058466873409249419),(1677,1657391190574424112),(1678,1657391190574424111),(1680,12064621012759039246370),(1681,1896078671618916402),(1684,12765628834750780792858),(1686,990912328639144093),(1687,73148498570860252624437448),(1688,1630361895557357615),(1689,119853277749278),(1690,9150679559526484951190),(1693,981896331680506002),(1694,127555697836062),(1697,134704335896755),(1701,128108541395150),(1702,599232499111769452597506064552),(1703,828755250907390087),(1704,136903292166328),(1705,123709756276893),(1706,6789217058629136621704),(1707,927841582420713487),(1708,134706416558269),(1709,28723388447),(1710,1582191371073917348503010435743750),(1711,1117026313418735794),(1712,8412728728488221343889),(1713,13208386729564038815782),(1717,14020070494802264154141),(1718,100615447625752),(1720,1117021365884239977),(1721,1116991675178483832),(1722,13355924648408021327914),(1725,101167352135833),(1726,9150679559526753444023),(1727,409871001766641678),(1728,8634067138824910782668),(1732,8412557571359201657000),(1735,247606446115881703097323814922),(1736,8043694750228364476572),(1738,1693419988130259000),(1739,100067303071798),(1740,16309248135),(1741,990912328102273181),(1742,1058466323049701515),(1743,481935743032721456),(1745,101167352037511),(1746,1094478076094898346),(1748,1094477526137757831),(1749,68915671629080378624761991),(1751,6457018031068129869854),(1752,85222285762590),(1754,136903225057464),(1755,7674777890850203615367),(1757,102816686727315),(1758,6936818046012461760659),(1759,79168125919262),(1760,120410617364555),(1761,1040432681274720431),(1765,15503015966),(1766,11437499272096421175318),(1768,9187568546273367056551),(1769,133605361016971),(1773,1053941280395296874),(1774,846779546028318867),(1775,1026919682631098536),(1776,927840490828922958),(1777,8486430115490425069607),(1778,981870484633411611),(1779,8486484121854260568154),(1780,8265123242997524987979),(1781,1008905284121591904),(1785,69518842685763405895426071),(1787,6862837345655286128655),(1788,1035926881885814886),(1789,9150620988537844391975),(1791,133605361328329),(1792,133606300934298),(1793,3367548648892260790728930442054176270729756678),(1794,175925887361056),(1796,94018513068170),(1797,1121498024188764299),(1798,8265069139324829949967),(1799,23878056036510077672480790),(1801,2040037),(1803,101716705263788),(1804,62870562861605474578579596),(1807,56825417187140971892138077),(1808,14942313113000029519938),(1810,297140974715023048830978760738),(1811,747805852612901954708832616486),(1812,15052993577442286829634),(1813,123626685103568789487026210),(1814,1040432681274515591),(1815,222109000056931),(1816,123314898185690955624579138),(1818,1914089222441812010),(1819,299614436314715732124461498402),(1820,117570471193471488694116358),(1823,123708950970513),(1824,1026944420837302417),(1825,767576023550124882096065527823),(1826,117570471175457090184601610),(1827,29319808793396580555415574),(1828,2028481146123219314910669719347234),(1830,108211921663782136115421222),(1831,16616688732437931716369072554770653190),(1834,122406174417886809864421391),(1836,1053939631262097546),(1838,103916131229862),(1840,86441553765684210439553055),(1841,8929061902373466005673),(1842,101167352037399),(1843,123709823328401),(1845,1116992773615460380),(1847,113260167282749),(1849,14955417426364607916704153666395979791),(1850,5756032695184325312527),(1853,128657893728352),(1857,1116992772810154000),(1858,828762946549137542),(1868,91276150149420264703877134),(1869,129357276573792385525563407),(1870,101167351930931),(1871,119857237680263),(1872,8080601748622762098766),(1873,247617327739620402908436430882),(1875,8707655931444491026493),(1876,6863008500583537827867),(1877,66498483964537087903039633),(1878,39216688545572550453213186462837874828),(1879,66196547657538609962229900),(1880,55617266144289887205113992),(1883,62870046285209169762017416),(1889,1116994424628740273),(1890,851283145185796126),(1891,128656685768782),(1892,1117005969499996217),(1893,1053962166686457949),(1894,1026919682966642856),(1895,108203104088588605979025455),(1897,113648177664765879021682744),(1898,94909827478753528008081455),(1899,927843781712404495),(1901,10551974491763392094230),(1902,6862891436128740794384),(1903,10201341985),(1904,981883686357368922),(1909,927827291655610446),(1910,14020579451587936239676),(1913,66800715464475091397607563),(1914,1008927827197329617),(1916,124806851911818),(1917,8117553796212875042955),(1923,8043618171433854951451),(1924,824251651280019601),(1930,1026944420635943057),(1932,842273747645841542),(1935,123314898239734150616121410),(1938,34714767381633774185717547384786136761868587696162),(1939,1035923583082487958),(1940,1414162721943052317),(1941,15975362285431414972430),(1944,14698340499),(1948,8486344547653704114310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b5475083331b51 0x248c38f87011196 0x20dc0cf81910d6a 0x2dcc09883851032) (w 0x16d60f582e30742 0x2c442ff855714e9 0x11d423b896f02ba 0x1a403084dd136e)) (q (w 0x21ac08781e102aa 0x35f4199864106ae 0x2cdc567863916fe 0x180c30384150b0e) (w 0x3cc52d85b50c16 0x4c40f681e5070a 0x7ac17183a116e6 0x338c3b682188aaf))) (q (q (w 0x16d60f3830d1cba 0xe922ffcaf31c09 0xb8c2da8557029a 0x17fc20a471f8456) (w 0x21643f7860b034a 0x4c4085871f0e42 0xe1411580f314b6 0xd540818a768bff)) (q (w 0x294c32d81f31856 0x25bc0ae82ab034e 0x377c08584dd08ea 0x2b3c31c8b7f0b3a) (w 0x96c2c384150c1a 0x75c031806b15f2 0x296c2ff8abd047a 0x16d41158557070a)))) (q (q (q (w 0x1b3c10345ff85c6 0x4c455e823d178e 0x250c24181910126 0x1fe438081a51246) (w 0x30ac1998353075e 0x2164155821d041e 0x181c20a8de1106e 0x16d42ff859f0c12)) (q (w 0x3cc52d82e3061e 0x43c1158557070a 0x43c5e642078456 0x81e115820702de) (w 0x19a2107c03b0175 0x2e9c194421d8ba6 0x120e4ac8e848457 0x155e10683550455))) (q (q (w 0x16d668684971b01 0x2f322ffc00b1e71 0x27cc3a4465b82de 0x54e00781528cd3) (w 0x2e8a367c1c51c7d 0xf14237471f9c26 0x1d261e287b688df 0x8723b6c1cf1869)) (q (w 0xeec387421d8b9a 0x1c3e44e89468b9b 0x2c23d0ce131471 0xe9c22040b19c26) (w 0x1ede32c81028883 0x32c2237c3cd08dd 0x434202494381b2 0x251e08589d4880b))))) (q (q (q (q (w 0x312a4acc2a91305 0xcf4418498382aa 0x275610581d4936f 0x16c24f9c1f30455) (w 0x16bc33945b187fa 0x10c622384308b5f 0x23b44788a0b1705 0x28e63288a3c888f)) (q (w 0xf0a51ec33b1485 0x3e444b4a458946 0x16c0c24a538ff6 0x5fa02dc15f02b6) (w 0xd2c45c415b84fe 0x504454427f8fea 0x2c8a52dc8371196 0x2db44564a758282))) (q (q (w 0x20ec46d88990ffa 0x12e4173863e94ef 0x25c62038970954f 0x64a56ac06102bd) (w 0x13943d94af393ea 0x23bc73d8aa4962b 0xb52591c8db119a 0x2cde18e831b05e2)) (q (w 0x2db60cc81810369 0x2dbe479892916dd 0x22425c1c9b7108d 0x36544234b419682) (w 0xd040374ba39082 0x20c442387eb0f92 0x2d3a037c83b1082 0x2ea64738ba7867a)))) (q (q (q (w 0x1f225e3c3331485 0x26540c94bcd856a 0x3b7c0208a9e932b 0x383441d4bcf8332) (w 0x38e08280e297a3 0x232a02dc05b02fd 0xd1c1da4bd38a4a 0x1c5438b81dd177e)) (q (w 0x10ac32e4bd58d16 0x11d41e885a68cbb 0x25d40fe80850c2a 0x18fa5f1c4770dba) (w 0x145c24880d703b6 0x12d4592842f09c6 0x1d745a2449192d6 0x2454497475d9a36))) (q (q (w 0xb9423e8e2897db 0x99c3b64bef8612 0xdbc1b6805317e7 0x1b8c001876c97f7) (w 0x1fac1a588468007 0x2ffe1998d7b0dc7 0x300615b82b919ad 0x15945df8e310f81)) (q (w 0x1c0454083af0a5e 0x1574326864b13b6 0x20d44218b0b0e86 0x211c302883d1056) (w 0x1c82326c33306b6 0x20ec04f809b179e 0xeac3824bcf836a 0x39c4ea464d8c9a)))))) (q (q (q (q (q (w 0xf14326812f1566 0x1144039860b093a 0x2f3c05f80b708ee 0x20ec0da86051086) (w 0x6646008041107e 0x202c5148258893b 0x399c78a88430a3e 0x127624e883f0c0a)) (q (w 0x3902326caa51071 0x193441b49d5907e 0x6644ea464d9a02 0x2a024eac86b172e) (w 0x258c2da4a299452 0x16d624c883f0936 0x16d441c852b1451 0x15dc3028843073a))) (q (q (w 0x16d60cc81b51016 0x12764ea81e70939 0xbf439080391aa9 0x20da17ec19905ba) (w 0x20e44218aa50c16 0xdf41bf823d02a2 0x30643028d0105fa 0x27542da849d1d8a)) (q (w 0x37746d7828285fb 0x335c128807d050a 0x66460c82fd1802 0x16d424e8ec50c0a) (w 0xbf60738b76850b 0x1e5a24ec6410f69 0xd5c5ed4395872a 0xe7436945b58216)))) (q (q (q (w 0x20dc3c0852693ab 0x1d0c32087710c0e 0x147c6e586010f6a 0x1e0641f89631072) (w 0x20dc2938621144d 0x12f2293c8431072 0x149c5aa84cf0d86 0x210c3da87430ee2)) (q (w 0x1e0442289630a3e 0x2752293c601107e 0x211c63a880b0a3e 0x1be2310c845107e) (w 0x202c1ce851f0c82 0x19ba361c83f18ea 0x180c44046f986ae 0x1ed23c0c83f0a4e))) (q (q (w 0x147c3c08843144a 0x18863108527107e 0xe04318823d17c5 0x211c20a81310b7a) (w 0x94550860b028a 0xe142518a971062 0x161c540863715de 0x149c420851f1086)) (q (w 0x1534370855d0f52 0x20cc361856912be 0x202c4b18839026e 0x4de310883f18ea) (w 0x258c09b86030049 0x243209bc621107e 0x1192293c8a114ce 0xc1c09346c38822))))) (q (q (q (q (w 0x37947834307825a 0x2756123874e8f03 0x24c2512c06508ad 0x6a43e849318352) (w 0x2a86754889694cf 0x2ace41486ad1045 0x186a5bbc4851711 0x6b43c24b898556)) (q (w 0x8e01185a28f0b 0x1fa25e7ca870049 0x8842d24bdb8696 0x15f44594be38452) (w 0x33ec4504c01916a 0x303e12389749813 0x3162609c6d5049d 0x29cc4b14c15932e))) (q (q (w 0x299e5338830983b 0x1872611c1410899 0x2244b94c2f95a6 0x231c42287e5186b) (w 0x30d61548c349873 0x30ee4778a0b0e79 0x208a13cce5904f1 0x293c5d14c47873a)) (q (w 0x243c0d1890a9897 0x245454d41a3920e 0x20240d28846989f 0x7b41e5808298a3) (w 0x1e0c5cc892898a7 0x315605482ab185e 0x27743718afd0701 0x1e542b38a9b070a)))) (q (q (q (w 0x30d42a64afd8556 0x319638888ac98bb 0x24965a789251265 0x390243dc00b10f5) (w 0xa7c7534c718386 0x3ac263bc3b50762 0xfc203434f869e 0x43c547403f87be)) (q (w 0x2a3e0cf882087bf 0x15dc2ba8aaf026e 0x21ac043819914e6 0x2a3c41f4aaf836a) (w 0x21ac0858aae951f 0x138653984e09903 0x166c3d986130d01 0xe140b78a90991b))) (q (q (w 0x325e5488a429923 0xd141a4865f1e49 0x10cc3078b308cbf 0x38aa64cc55d0e96) (w 0x8a4406881f0c1e 0x186c17b826e993b 0xbc4322426f8cfa 0x9bc2f785f918ce)) (q (w 0x171c7148e21193a 0x207c35686610452 0x14b43218817101a 0x15743d4879d0efa) (w 0x197a137c0310f1e 0x1df43d4826f09e2 0x205c406881f0aba 0x20a2137c52d0c86))))))) (q (q (q (q (q (q (w 0x2e1458545098a12 0xc43c78bf90afe 0x1e743318d950b92 0x1b7c3ac87330aba) (w 0x14242788e291c42 0x1494296852f04de 0x190c40b880d103e 0x1912137c81d1052)) (q (w 0x36542e48c6705e6 0x197c2fc86430cc6 0x1ea43c785f70e2a 0xc43698b310efa) (w 0x205c406881f0aba 0x1e74284c6430f6a 0x20a427584f10aba 0x20ba2e4c26f103a))) (q (q (w 0x9bc2e4855d1932 0x9be4148643103a 0x129440d8b5117ed 0x1d6c2bf86830946) (w 0x17e46338697097e 0x20843698b3105ee 0x209440b880d103e 0x198411486430f6a)) (q (w 0x72432186ad0cca 0x20a4321826f1566 0x198c1d3861c8393 0x15fa2e3c5c707ea) (w 0x206434786c514da 0x11dc0ae87c717be 0x20842bb8cf909c2 0x20422bfc80d103e)))) (q (q (q (w 0x202c3e38c350c0a 0xbcc2bf8199038a 0x13043f48ae30d06 0x171c28484bf09de) (w 0x2cc43be879d0bf2 0x7242ae854d0da6 0x203440f87b5104a 0x9bc4148643102e)) (q (w 0x21dc30488228393 0xad4408892f0cf2 0x71440587c7186a 0x205c406881f0332) (w 0x15743ce877d0a9a 0x190c13781c91a0e 0x182440844c19052 0x208c2ba819912f6))) (q (q (w 0x1e742608bdb1b2a 0x20a4321855d0e02 0x7260e4851f04de 0x26444ba8e551c5d) (w 0x1b740f8426f848e 0x1a3c0ee86c51caa 0x34c413782a3054e 0x224c52541f1848e)) (q (w 0x73c06383131136 0x1b5c2e882b105e2 0xe342cd8a430e9e 0x11dc2b88aa284df) (w 0x13061e284d68563 0x118a26bc4e91639 0x1f12274c74b13d2 0x28e426f44ef931e))))) (q (q (q (q (w 0x35d44364509879e 0x1eca2bfc1cf03a6 0x212c20545c78a4a 0x17e63cc8b648b93) (w 0x17843178bbf0c46 0x15a43ba85ef0722 0xe34585854d0d3e 0x17e65df85f88c8b)) (q (w 0x2d3c36b81870631 0x1bc438583350586 0x14d2332c38d0a9a 0x1d8c2458f290282) (w 0x17e43a387170596 0xe342a6869f177e 0x14d63328681087e 0x191431186a90c31))) (q (q (w 0x28841c885e10c5e 0x153434f85690eea 0x10fc1c68b0b0992 0x2e7a1c8c5ef0d02) (w 0xce421f839107ee 0x28844ce87050c32 0x13242a6870b0ad2 0x17bc340838d1616)) (q (w 0x118c30388d88723 0x12a21fbc72f0bba 0x18b439e84ff019a 0xfcc2df890907ee) (w 0x159c48088c90e2e 0x1d0c3c685690eea 0x1a041c68b0b0992 0x33639b88b90bde)))) (q (q (q (w 0xefc21e857d0b95 0x15a43ba8615019a 0x17bc2fc8bbf0d02 0xacc43a82af1172) (w 0x14d442340cd9202 0xb2c3b180cd0c62 0x21d41c886450bf2 0x153434f89011192)) (q (w 0x1a041c68b0b0992 0x33645c890d0bde 0x22e40668665108d 0x6a415a8a9a819b) (w 0xefe78a87e68723 0x18443098e370d31 0x10fe63c8e4e87ef 0xd2c0dd80a51119))) (q (q (w 0xe6c5ea44a9900e 0x13b427987010886 0x1e5449b855d0686 0x231c43882ab014a) (w 0x201c0dd888d11fa 0x6ec61f44ff8952 0x120a29ac54d0e16 0x1cb4612823d1b7a)) (q (w 0x8ac59781f311ae 0xe14155851f0cf2 0x120e44685691442 0x228c2418535116d) (w 0x2943ca86a50666 0x201c0dd888d0556 0x120e27f84a9121e 0x2234254c33b0149)))))) (q (q (q (q (q (w 0x239227fc8070376 0x27cc508453595c2 0x2f541c48269116e 0xd0c4e687010886) (w 0x1e542b4855d0666 0x231c43882ab014a 0x13b40dd888d11fa 0x14d427a890f09e6)) (q (w 0x13fc4518483100e 0xa941a38a9a8907 0x2eb4638897c89db 0x15344228c350fca) (w 0x21c424188f11272 0x223447f88fd118e 0x13fe155888c8907 0x25cc04b86cf11ad))) (q (q (w 0x21c427f88451872 0x120c44688fd118e 0xe0227fc9390a9a 0x6fc0a88181081e) (w 0x2e40ba812e881f 0x14f4618896f0086 0x25f40df8603081e 0xe14199848311fe)) (q (w 0x235c04280a50f2a 0x231c2a68973012e 0x23f443889390556 0x24e43ca8a0f111a) (w 0x324226440f911a 0x251c08145358ba2 0x3ec4518ba107ca 0x23c409d85d101e6)))) (q (q (q (w 0x239424184ff1272 0xfc07382ba8b97 0xf3c021812f017e 0x1c5c03f8073097e) (w 0x6fc24585bb1c32 0x9c44138b890c32 0x23f446382650732 0x28843ca848311fe)) (q (w 0xaac2ae84430ad2 0x2234052833311e2 0x2f8201fc4ff1272 0x389c1fa8bd5098e) (w 0x2b943c2852512a2 0xfc0ee82210692 0x15a44e68567135a 0x110c380874313b6))) (q (q (w 0x1e5417b88f10aba 0x23c34a88e5014a 0x172c72a86d50126 0x21404b88d7081e) (w 0xaac463854d12e6 0x223447e84ff1272 0xfe436f403f90e2 0x25bc61785f1097e)) (q (w 0x172c342803f08ee 0x23c04988d7081e 0x15342218973012e 0x231c43882ab0aba) (w 0x23c444688ff11fa 0x14d201fc4ff1272 0x8862b387530276 0x102428f89b508c9))))) (q (q (q (q (w 0x144a132c51d0a2e 0x248c204874b15a2 0x99409881931506 0x231c4388c5c84cb) (w 0xfc3f2893911fa 0x8a4144403f911a 0x28846178b8907f2 0xfc42242718ad2)) (q (w 0x141c2628270807f 0xaa42468443162e 0x9c62ae874b10ca 0x199a144c605007d) (w 0x1204298439989ea 0x120e11e829c881f 0x2e1458582f91485 0xfe4714848d977e))) (q (q (w 0x231c3d985f109eb 0x1df45448631044e 0x23f449c890b0aba 0x290a113c28910e2) (w 0xd43db4289867a 0x13fe2738a01065e 0xfc240860b11ad 0x144e5da848e8a0f)) (q (w 0x33a2113c507044d 0x182401f45079636 0x222c045893a8a6b 0x68c2f789648b97) (w 0x2a6c19986051216 0x15743be8939007e 0x96441341a38a6a 0x15c42bb851f0386)))) (q (q (q (w 0x15743d4822711e2 0x242c0d182b50fca 0x9622eec03f0c0a 0x16fc41387170a66) (w 0x343431884bf155a 0x242c24685dd08ee 0xacc302860b0fca 0x15743d481a3056a)) (q (w 0x89c4788535120e 0x23f447f803f1272 0x65a01fc871118e 0x25a41c041a38282) (w 0x1784204823d0a32 0x1f12113c5ef0e7a 0x190c585453398e2 0x17766878b4a8a6b))) (q (q (w 0x1fa230ac2c11b85 0x1f1426c8c710266 0x1fac40083b3056a 0xad40d4859a8c47) (w 0x1e5c31187f28c8b 0x21ac59a81330666 0x19143e28c710fd2 0x20041c6855d0e02)) (q (w 0x1872311c03f0fd6 0x1fd2332c663075a 0x6a429946238c46 0x14ce3f5880110d6) (w 0x398401b8cd10ff5 0x12d449987fa8d33 0x1fe41f28b5501e6 0x30fc38089230d32)))))))) (q (q (q (q (q (q (q (w 0x1fac30487f10556 0x1a6631185330fea 0x1a9629987110fe9 0x1a94354c60b0829) (w 0xe345e58b4e8d4b 0x13ba399c51f0d8b 0x11bc2b884771a1a 0x14cc31187f51002)) (q (w 0x2efc78f44ef8d32 0xe34636847f1616 0x16f42cd87c3184e 0x1fdc3f684ef1012) (w 0x200c29987f50ffe 0x1fe43be87010d32 0xdc223fc55d0d4a 0x1bdc15780910eda))) (q (q (w 0x8e41c68c6d1842 0x202438887430b36 0x1fe438085330ffe 0x1fec0a0855d0d4a) (w 0x188c23f88050922 0x1f121b8c7f50fd6 0x15c4686838d1262 0x1fec0a0837108de)) (q (w 0x200423f88050922 0x1a6431187f50fd6 0x38921b8c6a50ff2 0x4cc0b28b8d099a) (w 0x2a4461f8b4f0cfe 0x941f6853b0fd2 0x1a941b8851f1102 0x157438086af0f52)))) (q (q (q (w 0x188c30f85330d32 0x1ffc3fb87ed0fea 0x10520b2c7eb1002 0x11fe40283718c0a) (w 0x276c3808a811c0a 0x21ac0c886b51246 0x1fac561853b01e6 0x128c24f44cd8a3e)) (q (w 0x116410381450db2 0x59426687fb004a 0x180440244cd8a3e 0x147c30387f9138e) (w 0xff405844ef8ff6 0x202425184df0e3e 0x1fec27786d3028a 0x13be266803f0a3e))) (q (q (w 0x202407983331955 0x1fac36985d11486 0x14ec4b1886b007e 0x147c40084cd09de) (w 0x2a043028804899b 0x1d0c3ca89db082a 0x13be28f853b10d6 0xff43698ab11011)) (q (w 0x1fa463a854117ca 0xfc27787fb026a 0x133428f87eb1002 0x1d4c4438db689df) (w 0x4442518567005e 0x2bb4542820709be 0x9422c83dd0926 0x200429d8c750ff6))))) (q (q (q (q (w 0x1fba299c51f02ca 0x366460f82e31306 0x127c62c81528c47 0x16b420a86231a0a) (w 0xf7407984090ff2 0x2b0c4b18a8707a2 0x4d43fd8911096a 0x1fac40087e910d6)) (q (w 0x13bc299813102ca 0x14cc3f44153899a 0x289a0b2c153073a 0x31cc25344cd8afa) (w 0xa540fb81ff03ba 0x18143f882ab012e 0x1b843b884cd100a 0x159c2a687430ea6))) (q (q (w 0x6e45d588030ff2 0x1fec1f68165007e 0xe5c3f4853b18ea 0x1fb40a9839d0736) (w 0x1fac40087ff0fee 0x1c1423f41538a3e 0x1fdc3f682b518ba 0x36043fd41658ffe)) (q (w 0x105430288050f46 0x12643fc87e91376 0x1f1424b8c711a1a 0x20042a6870b02ca) (w 0x6642b884770fd6 0x920a9c1530aea 0x32c31641658ab2 0x148429186de83ef)))) (q (q (q (w 0x11fe76f87fc83ff 0x7c21c9c2470725 0x1dd416582c30592 0x15342b483930dc2) (w 0x14fc29e8c9a83e3 0xb26430803e8587 0x22521c9c1530ff9 0x236224cc7d10116)) (q (w 0x37da253c7e70116 0x39d42e8848f0266 0x3e40a944ef891e 0x14ce1e88a6e8a43) (w 0xfa2acc63f007d 0x252c1b646239bfe 0xe3c163836e8c7f 0x68e04b81a2871f))) (q (q (w 0xfa34ccd5f007d 0x42c1b046398c72 0x24343d688e686c3 0x331c59387a48d4b) (w 0x23cc63888288db3 0x2b5c22681ff026a 0xf4c34284df0946 0x141c253809507a2)) (q (w 0x21d448088c90d4a 0x104411089091206 0x1d4c47388d9121a 0x2c22352c6050ace) (w 0x23cc3f38e6718e2 0x27743528481090a 0x1b6447380250ace 0x182c2c588d91206)))))) (q (q (q (q (q (w 0xe0455e8c7d0706 0xefa352c8470096 0x240c5ab80a90352 0xefe3528c51108e) (w 0x15343788e43091d 0xa7404f891c8d4b 0x1a940798a8d053e 0x211c1c2892f053e)) (q (w 0xe041c182c1114a 0x342c6b946a5957a 0x2d5c0d483a10fce 0x211c1c08c7d0d4a) (w 0xefe1c183bf132e 0x1a962b487750999 0x236435286051219 0x242401f88e70c16))) (q (q (w 0x146c39e46a5877e 0x1dd431684a31502 0x15742b4878f0f52 0x1814486857d0062) (w 0xb041c083850d4a 0xefe1df803f1212 0x177c56b86750d05 0x146e20885690eea)) (q (w 0x11a21dfc3bf0705 0x203c01f46758822 0x1b665e68a9a8d4b 0x9473347379706) (w 0x2a3c0cc8e3f09c2 0x13860da886b010e 0x2bca3a3c1371ccd 0x6943e24759812e)))) (q (q (q (w 0x6a43f547638f92 0x337a0dbc763036e 0x2d1445947638282 0xb2c19a8bfa8f0b) (w 0x26c57b47a5844a 0x10ac6188efa8f5b 0xb2c1478b2a8f8f 0x12d401f45738ae6)) (q (w 0xbb630f82ec896b 0xfa16fc2df007d 0x18ec01f46378c6e 0x16162c2803e8c77) (w 0xfa32ac61f0ca9 0x18d401f47e5932e 0xbae30f82ea8c6b 0xfa25ec61f0979))) (q (q (w 0x12cc01f44af895e 0x12e625c803e8967 0xfa319c633007d 0x194401f42e385c6) (w 0xb9e173803e8ca3 0x16223f4ca87007d 0x187c55845898c3e 0x1ffe567803e8fe3)) (q (w 0xfa403cac7007d 0x2be401f480996b2 0x204655b803e901f 0x2f9240cc86f007d) (w 0x2b1401f48278c3e 0x21165bf803e905f 0xfa425c61f17cd 0x187c62248619222))))) (q (q (q (q (w 0x21c630f8c2c90df 0xfa43bcc1f007d 0x187c5d548819696 0x2126424803e910f) (w 0xfa174c2e9007d 0x187c61b488d92da 0x1e8630f87a09147 0x25e245bcc8b007d)) (q (w 0x322401f48c78c3e 0x1c7e30f871e91af 0x32fa472c61f1ab1 0x321401f48f18c3e) (w 0x23fe66d803e91fb 0x33da483cce3007d 0x35f401f490b8c3e 0x24466cc803e921f))) (q (q (w 0xfa48eccc7007d 0x187c66749399b52 0x2596577803e92a3 0xfa4b4cda5007d) (w 0x374c01f496d9856 0x25f6700803e92f3 0x310a4c8cac3007d 0x2d1c01f49978c3e)) (q (w 0x271e30f8dd0936b 0xfa4f9cd35007d 0x187c6a642db85b6 0x283e30f8e629403) (w 0xfa237c46f007d 0x47c01f44bb8976 0x154630f8550823f 0xfa51cc61f15d1)))) (q (q (q (w 0x187c20d4a6d9572 0x15562aa803e8837 0xfa4f0c9e1007d 0x9401f475f8ebe) (w 0x12ae255803e804b 0xfa2a4c549007d 0x5bc01f496b92d6 0x1226244803e82df)) (q (w 0xfa541cc9b007d 0x187c05843018602 0x194e329803e8163 0xfa0d9c61f0365) (w 0x187c5604a87957a 0x1dae30f876a9513 0xfa546c61f1a5d 0x81c01f4aa398be))) (q (q (w 0x173e30f85ce840f 0xfa364c6c9007d 0x187c4ff465b8cb6 0xaf630f82bc93ff) (w 0x111a558c61f1821 0x187c50444478c3e 0xb6016803e9413 0xfa192c61f0649)) (q (w 0x124401f4ab39882 0x2ade5e7803e8923 0xfa310c61f0c41 0x2a9c01f4ab9980a) (w 0x2af6648803e954f 0x21ea284c509007d 0x305401f487b8c3e 0x2b0e601803e9583))))))) (q (q (q (q (q (q (w 0x2c3a531ca63007d 0x130401f4ac58c3e 0x6e630f81b88983 0xfa2eec5dd007d) (w 0xb0c01f416582ca 0x1386270803e8587 0x29fa01fc359007d 0x30747334359922a)) (q (w 0x24565e484bc8c3f 0x23f647e81790701 0x33b2295c52b0f5d 0x12c43f847af896a) (w 0x42563c4e314ff 0x152a15cc2b9056e 0x2a9444a4acf8596 0x15a42be8e3495a3))) (q (q (w 0x2ba646988d515c3 0x1dd45528de70bc1 0x297c33e45e18ad2 0x2bb65468b1c94bf) (w 0x2282391c6430e45 0x256c30d4ad195a2 0x57c0c04aef9076 0x16f46b140d181a2)) (q (w 0x186c4cc861882bf 0x22cc76788909333 0x122c7244af3916a 0x6ee0dd847e95ef) (w 0x11fe45688731151 0x2be641281a11085 0x2efa584c2cb146d 0x67c4184b0f98f2)))) (q (q (q (w 0x37431d4b279026 0x227472040dd81be 0xe8a593cb270332 0x2c9c08a4b3184f6) (w 0x31d40768d60822b 0x10443944b278086 0x45453347298bde 0x299e44e8c70822b)) (q (w 0x2d1e08a8a59169d 0x2d2e44881150b05 0x45452c88650d51 0x92432ca670fa2) (w 0x31d4249853b10e2 0x2d462bb889d0aea 0x119c5abc3d1104d 0x32dc3878499090a))) (q (q (w 0x15d43e8853b0a82 0x1c3e418889d14ce 0x1f425acccb70ae9 0x1cbc3874b6594ce) (w 0x17bc586470f8ace 0xe6c30288a11812 0xd1c1a188790766 0x317415a8645076a)) (q (w 0x7040e187f30fa2 0x15a438087750e1e 0x224c426889b0aba 0x172a387c831022a) (w 0x1f440dc857108ee 0x20c408a889d14ce 0x1cbc4ee88950e1e 0x1c3e38786070ace))))) (q (q (q (q (w 0x19bc33582b504c1 0x22745aa8baf09a2 0x9862b88477022a 0x172e49189e90b95) (w 0xf7444b8bb51265 0x248c5d78c750a76 0xad461f870108de 0x1c3c4188115113a)) (q (w 0x22443038a670fa2 0x119429d8b42961b 0x4c40a089e9112e 0xe3461f89310e02) (w 0xad42428831022a 0x299c24c8a670fa2 0x925a1c8951062 0x2c345a14b7f8a76))) (q (q (w 0x7045ac4b0d9122 0x2c34432c89d10ca 0x262c53384989687 0x2d0c4488831022a) (w 0x4c43dd8b64971b 0x20c408a84b50a2e 0x2e3444b870f0a76 0x15d25b2cb43112a)) (q (w 0x2d1c5c6c1c116fe 0x1c3c5b289230e02 0x2c364488b43161a 0x1c025a1c1c10ae9) (w 0x11bc5d74b478b96 0x21943e8889d04c2 0x2562130ca670e1e 0x5a41ee8bb512ee)))) (q (q (q (w 0x22741308c7502e6 0x299c3e88831022a 0x2c34305887916a2 0x4545a38b4882d3) (w 0x2d4415a81c11062 0x1f440b48895090a 0x2a741f3426194ce 0x172c380877d076a)) (q (w 0xad4418811504c2 0x1f440b48895090a 0x8a4751416994ce 0x9864388aec8453) (w 0xec21f3c0890e89 0x172e19e8663127e 0x4d60cf81350eb1 0x81618c8205062d))) (q (q (w 0x21964e481ab0029 0x27ea49fc1091391 0x6c441049598ae6 0x68446d49779002) (w 0xa9c14a41a19036 0x62c722868f03ea 0xb2406c8990854f 0x13a420540d985d2)) (q (w 0x28ca174c1150902 0x204c40486730666 0x2254174889902d2 0x1024430884907a2) (w 0x1fa422283cf0a3e 0x4544be88070a2e 0x161c48e8641096a 0x2a0c4278d9d113a)))))) (q (q (q (q (q (w 0xb9c25a84451222 0xb9e44e80d90592 0xba60aa891111ad 0x20bc17344e981b2) (w 0xba428b42e789d2 0xb9e25a80d905ce 0x244442780d71321 0x12d44b5851700d2)) (q (w 0x2d54301858685d3 0x1f42274c2e7096a 0x22644d9861f1226 0x355c2a189490d72) (w 0x224440988311a0a 0x35c4278d9d1572 0x21e42c385e7156e 0x13a444a858b0b66))) (q (q (w 0x21844c883d101e6 0xb9c174851f1222 0x35e44e8115096a 0xb9e2f78ae1113d) (w 0x45444a88731131 0x13a64e1840a85d3 0x23ca2d9c0f3139d 0xcf41d845e790aa)) (q (w 0x212620888e6900f 0x2082362c7a90d89 0x21e60cc81c115b6 0x2b8246bc40908c5) (w 0xccc58349138bde 0x157420a8a010e02 0x7bc0f486050c02 0x25f61998a0492d7)))) (q (q (q (w 0x18e24e1c26d049d 0x165c36b89cf8582 0x23ea500c1410b3a 0xe344b58a338a6a) (w 0xe344818a011162 0x384c66b88df1162 0x25ae0f781e903da 0x200412f81a515f9)) (q (w 0x3cc087810b13a6 0x10542ff84bd09c6 0xf341e583c70c0a 0x7a40f68e1319ae) (w 0x16744b5896503de 0x2d5c5a245ff8b2e 0xf342ff88fb0afa 0xc43b08e131206))) (q (q (w 0x165c2ce896b12ca 0x7bc0f481ed1bf2 0x23ec2088b7a8bff 0x7cc2dc860107a2) (w 0x16642cb8097052a 0x280630388d092d7 0x15a44e689b312d6 0x17fc30484150556)) (q (w 0x7b40f781e919ae 0x25c50045ff91be 0x31fa4b5c609082a 0x7a40f78333143a) (w 0x19d44684a0183da 0x237c47b8c5b12d6 0x19d430088fa8ceb 0x11c24b80248ceb))))) (q (q (q (q (w 0x4b42bb85750052 0x3cc35d84e710f2 0x1574380835f078e 0x7bc0f48a011c26) (w 0x273c18c46bb8bfe 0x28042ce85970d76 0x19d235dc5ff113a 0x365441388f707a2)) (q (w 0x28041e686bb12a2 0x24f40f681ef03d2 0x240c2b489b30062 0xc44dc85ff1c26) (w 0x160c45845ff907e 0x19d67098903067a 0x145c6bd84b705d9 0xccc1a5851f1002))) (q (q (w 0x384c4818a430da6 0xe342cb859d123a 0xbb60f785ff1162 0x4c426cc33309b1) (w 0xe3466b82ed1486 0x7b40f781e91162 0x10543028a3285db 0x384c481892f0556)) (q (w 0x165c2ff859d123a 0x128c1608ae28d77 0x14ec0a88d2d06fe 0x1aec1c2839d1042) (w 0x7bc0f482ed12a2 0x167448e8e1303da 0x366a176c5970bfe 0x306462d853b086a)))) (q (q (q (w 0x10546ca88210c0a 0xaac1c2839d127a 0xf2c0228a430062 0x384c4a88a011206) (w 0x2474176889d0cea 0x7bc2cb85ff0b3a 0x335a176c1ed03d2 0x7a40f78801034a)) (q (w 0x11dc2bc467583da 0x2a3c29d85bd0cca 0x254448186091bf2 0x24f4510891d1c26) (w 0x16742cb80310ad2 0x6640f681ef03d2 0x10d235dc5ff05da 0x10d61e586010c0e))) (q (q (w 0x7f43a2818b0635 0x335c02f84351bf2 0x54429d85190302 0xe341ce88b11042) (w 0xc450289b9070a 0xbb40cc889d1402 0x1aec20a82ab0bfe 0x10d60f681ef03d2)) (q (w 0xb040858f270661 0x7a42cb896514ae 0x4b2410c4a30b3a 0xccc4e98039020e) (w 0x22c40ad899d01aa 0xf1c0d288011042 0xbb40cc83cd0796 0x7bc35d84150556))))))))) (q (q (q (q (q (q (q (q (w 0x1c04018878f086a 0x27944c985170aba 0x20fc0f685ff0a32 0x5f206ace131206) (w 0xf340f7897701de 0xe8c0c0483f8332 0x2cec4818a8f1042 0xbb40cc8599107e)) (q (w 0x352410c1ef03da 0x145c28c882100be 0x1e3c21a86bb0bfe 0xe409240d58062) (w 0x6944ce88010666 0x52c66b88b113a6 0x314c0b5808102a2 0x7b40f483c703de))) (q (q (w 0x2060cc83cd0796 0x8fc34788890c71 0xbc41a482c1048a 0x267436b874f002e) (w 0x52c45889d3071a 0x16741e3859702a2 0x218c2c683cd0796 0x2a3c09882ab1182)) (q (w 0x105417685ff1206 0x4962ae87010d76 0x25dc5e281510745 0x167404081250df2) (w 0x17fc1768199079a 0x7bc35d84150556 0x1574380843503da 0x2040a78a8e8103)))) (q (q (q (w 0x20617685ff01aa 0x20206aca8f05d9 0x2062ff80d50a76 0x165c10a83e90b71) (w 0x25f450f41258b32 0x39c0bf815b070a 0x200409288670296 0xbb40cc8cd7034a)) (q (w 0x7bc0f484150556 0x10d406a853b03da 0x20635d80810bfe 0xe141d1853512c9) (w 0x6a43ef80730302 0x23ec59d890319ae 0x165c0a78d130cea 0xbb40cc85990b3a))) (q (q (w 0x14ec0f781ed03d2 0x10d404085ff01aa 0x356087887a8103 0x2044ab41258206) (w 0x318415984f482d7 0x16345ca88730d6e 0x20447588c110c6 0x2342176c55d0efa)) (q (w 0x356c4d682ed0c16 0x7a430288fb19ae 0x20447581ed03de 0x30943db42ed82d6) (w 0x181c4818c7f0747 0x167435b88d10ce2 0xccc04088eb0b32 0x7b40f781e9014a))))) (q (q (q (q (w 0x10542ae874b02d6 0x122c11441e985da 0x163433c8b890c32 0x20447588c110c6) (w 0x5ac05287950556 0xbb420a855d0efa 0xab41f3408183d2 0x3cc4f68db082d7)) (q (w 0x32040ca41e9810a 0x3cc30f80a10222 0x20406d802b010a 0x7b64dd880a8143) (w 0x14ec0508087032a 0x146420a808501e6 0x7be5ee89c88143 0x1b12114c1bd013a))) (q (q (w 0x15dc0cc855d0e02 0x280a156c5710a3e 0x20ac41a883d0a3e 0x1b8c3d584f70ae2) (w 0x81c41982ad108e 0x21046b6810b08b2 0xab6040815d0c0e 0x182c23a8db10141)) (q (w 0x159c215870113ba 0x57415688270aba 0x36c612872109ba 0x19bc37140a18102) (w 0x6dc5e68a9b0666 0x13442678571092e 0x28ea050c10b0142 0x1b8c1cc42ad8c0e)))) (q (q (q (w 0x20ec6b682ad108e 0xf14268810b172e 0xaac35442ad8142 0xe66388841485db) (w 0x2a1c41983c78c16 0x10ac0358069097a 0xab408580a1172e 0xf2e06d8c250e42)) (q (w 0x210c54d834304e1 0x20d441e87c90c06 0x2e5c41d8d6d1056 0x1054176810b0142) (w 0x25bc23a40a18c16 0xf2c0508271813a 0x309426e8721055a 0x1c12050c08101b6))) (q (q (w 0x28ec08188ef0556 0x1254301841509a2 0x182c23b849712de 0x20461284750c0e) (w 0x1fbc0d2848e855b 0x3cc1568085013a 0xab60858c2501b6 0x2040cc88830379)) (q (w 0x28415680f3091e 0x3cc24742ed810a 0x21a1e5c0850142 0x1641e5819902fa) (w 0x134c05082ad00c2 0x29a030c2ed099e 0xab461280610c16 0xccc3b240618142)))))) (q (q (q (q (q (w 0x123a176c0151d0a 0xf360db83cb8112 0x8b4194822b1a85 0x1f9c3378db50ce6) (w 0xccc1e687c50696 0x3cc0db8a9b0c0e 0x1054155810b0142 0xab403084750c16)) (q (w 0x50453e40618142 0x1f643e987bd055b 0xf9e5e08380879b 0x1a40db83cb079a) (w 0xaac176842b00d6 0x1024251860b082a 0xf361a58a4285db 0xbb2156c2ad1265))) (q (q (w 0x309405080db01e6 0x1052176c0610216 0x1fbc0d2860b014a 0x42c61280a101b6) (w 0x17bc76543e98666 0xe14518867d1cf6 0x1ee452085450306 0x1c04381892313b6)) (q (w 0x3bc2fd864118ee 0x28ea077c4af0c72 0x440778887064a 0xe0c199896106aa) (w 0x3be04086070b0e 0x8d4024888711fd 0x60e54a8e170176 0x10d60cc8577172d)))) (q (q (q (w 0x11b42c3818301de 0x274612860b0c0e 0x17c216842b0842 0x28406d80f300d2) (w 0xbb419083230216 0xfa4035806107d2 0x39ec3b940ef80c2 0x15c447988ed0ffa)) (q (w 0x209c2e784cf0206 0xd2c0524183984a 0xfa608188f30ffa 0x19bc33986330439) (w 0x31c43c085d0843b 0x12bc1e7821d07d2 0x10546128183040e 0x11b421a808108b2))) (q (q (w 0x10ac216860b0c0e 0x28406d80f30842 0x3bc17680610216 0x36c61280ef1d0a) (w 0x17c034817c80c3 0x286040827080d3 0x3be2e881310a31 0x1820c1c1bf1299)) (q (w 0x3a0c54d406189ba 0x87624b82ab0112 0x1f443f08ecf0fc5 0x98c0f582ea84e3) (w 0x1f8a131cab116ea 0xb5a175c843124e 0x36fc57742d7996a 0x27245ee819485db))))) (q (q (q (q (w 0x3cc042802b0e42 0x5ac00a43e981b6 0x10b6390884f0e4a 0xb5c077851f0f65) (w 0x16ec37540ef882a 0x30bc2be81fd05af 0x20c40378dbf1082 0x4240d382eb01de)) (q (w 0x11dc4b78415085a 0x27741f484750c16 0x128c07986070ace 0x180c25a806101b6) (w 0x1be04084dd095a 0x15f40fe82d7108d 0x36fc4208a69185e 0x210c3e4883b12b6))) (q (q (w 0x19b43f340ef9062 0x15f40af85bb0d06 0x1d840b587e304e2 0x27440b5c1fd0062) (w 0xb5e2a686f103fa 0x1f8447681ab0795 0xf2e565848e8357 0x3bc0d582d7022a)) (q (w 0x1054303855d0efa 0x3cc03780a10c16 0x12b426e80610946 0xf2a037c603096a) (w 0x6ac08482d7034e 0x128c0798415085a 0x32c57540ef81b6 0x18b456f804d05ea)))) (q (q (q (w 0x5c24785d10d06 0x213c08a88a11812 0xc43c7884d1126 0x3ba1e5c7430ee2) (w 0x1bc21586070c16 0x3be25a80610c06 0x214c2be8adf1611 0x37ea1f4c79b0e4a)) (q (w 0x1904401866f0682 0xc74315833303fa 0x16ec57982cb1b9a 0xfa40138109080e) (w 0x1dc43058263082a 0xf2c37887610f1e 0x25bc2a680310e86 0x36c25180f301de))) (q (q (w 0xf3c288840909ba 0x10ac30384ad083e 0x12d4030860300de 0x2ac441940ef8102) (w 0x18b42f282cb047a 0x1d0c503878f0ee2 0x20c442188410062 0x1024288860701de)) (q (w 0x36c25184b500de 0x1ed2037c60300c2 0x211c33786411a66 0x7f418d83330682) (w 0x42430587eb082a 0x210c06d80f30e42 0x21042a686f11076 0x180c03780611062))))))) (q (q (q (q (q (q (w 0x211c4db8ba281df 0x28417684148683 0x10042f784090c16 0x210c26e84a31a66) (w 0x15743be88391076 0x180c03785670ea6 0x211a077c4af01de 0x57c2dd83330ce2)) (q (w 0x10540fe8ecf0636 0x3cc07783250c16 0x1534378884301b6 0x20c442080310ec2) (w 0x181c301806f00c2 0x66403481b481df 0x1ef40c187b885db 0x16425084748797))) (q (q (w 0x1660be818300d2 0x65c1e185730f3d 0x45402c87810342 0x21520d0c3cb0332) (w 0x2bcc51d81450b7a 0x15cc45588b3115a 0x4c40c88197022a 0x27743a987610342)) (q (w 0x182c20a85670062 0x128c07980090222 0x36c192888701de 0x137441384cf09a6) (w 0x184301860700de 0xc41658d22832f 0x1e6c39288530afa 0xf0e0848b968343)))) (q (q (q (w 0x181c25181150342 0x36c0cb860300c2 0x17c42e38ce487d3 0x11d423b8a771476) (w 0x213a203c02b0212 0x10dc1f484070342 0xc9444384a3032e 0x137441383c901b6)) (q (w 0x184301860700de 0x17440988262832f 0x3bc06d80f30c16 0x686301819700c2) (w 0x36c0d083c303dd 0x2b6c22085048343 0x237444b881b07ea 0x2b2449b88bd10b6))) (q (q (w 0x1ea43808a230802 0x284c2b387530aba 0x102a131c4090ba2 0x98c23a84771446) (w 0x17442ae874b1426 0x3a0a131c48f010a 0x48418d85bb0ce2 0x164565819d04e2)) (q (w 0x4c404482630306 0x1d844de85d1091e 0x10542a680310de2 0x684004860b0222) (w 0x134c2678607032e 0x3cc4138325097e 0x137403080db0946 0x166077860300de))))) (q (q (q (q (w 0x24c3ea819d166d 0x182c20a8acb0112 0x181c0cbc3630096 0x15342e8848f0de2) (w 0x3cc0a68183033b 0x184004811101de 0x65a0d0c05901b6 0x15342e8848f0de2)) (q (w 0x2ec2388c16832f 0x17c1e78d910086 0x274050842100d6 0x98e0ce808112de) (w 0x3bc03780f30342 0x44426e8059095e 0x68606d80610012 0x2fb2131c4af04c5))) (q (q (w 0x1740c04271870a 0x1760a6860b04e2 0x98c02e896f142d 0x3cc0d0811b023a) (w 0x12bc077806f09ba 0x184004811100b2 0x2a5a02ec08101b6 0x28403981bf17ea)) (q (w 0x686040896f013a 0x182c03582710701 0x12bc77a814d08ea 0x1ae25781a1167a) (w 0x151c21080a10339 0x1bc079805d00d6 0x137402c84af01de 0x36c03080090222)))) (q (q (q (w 0x27743de86a880bb 0x1e040d0806b8ace 0x285a0cec4af0ba2 0xf2c3de811b023a) (w 0x4c43c0860b082a 0x3cc2b385d113ba 0x12bc4b7806a8237 0x1740ce811b0102)) (q (w 0x164077806f01e6 0x184004811109ba 0x7c43f1405d81b6 0x1f4c3ea87dd0f96) (w 0x12bc4b781bc8237 0x676040805d00b2 0x108402f8bf5079d 0x6f402fc09d0142))) (q (q (w 0x137402c84af033a 0x66406d80090222 0x176040806100ba 0x17e040896f00bd) (w 0x2764328109034d 0x27403780f300d5 0x1ae06d80ef00ba 0x5424780890d51)) (q (w 0xc7419b831a802b 0x2240fe87d50f8a 0x123c378804d1596 0x10540d5854d0ba2) (w 0x5400b81090c16 0x3cc04e806b06c6 0x181c077806101b6 0x226200ac05900ba)))))) (q (q (q (q (q (w 0xb52035c897148e 0xafc1b582f1114e 0x7f44ba831d0636 0x1bc4098804d00d6) (w 0x174424787530dc2 0x5c25185670a9a 0x27614f83e680d7 0x2740988a7d0321)) (q (w 0x1ac47082ad1166 0x105422580bb053e 0x182c13c8409086e 0x3cc013802b0ac2) (w 0x180c03780610946 0x25bc02e860701de 0x20402c84af002a 0x214c305865280d7))) (q (q (w 0x21742e8887f0262 0x1bc06d80f300d6 0x16402e80ef0c06 0x2f401382ba80d7) (w 0x11d421b844b16d6 0x17403784dd01b6 0x12bc00a896f0c06 0x204035819900b2)) (q (w 0x540158228802b 0x56305806b01b6 0x12b40ae818f08e9 0x1e9c21b40598102) (w 0xb5c565405d88ea 0xbac382848f170e 0x1ae20a856713ba 0x21046df8783108d)))) (q (q (q (w 0x28ec2ba819900d6 0x12bc26884cf0c0e 0x11dc249849702ba 0x1054251805900ba) (w 0x1b3c053405d8102 0x182c02e802b0222 0x137403080db01e6 0x123a015c603002a)) (q (w 0x125c20a8737043a 0x57426785750332 0x65c277405d8102 0x2a42035c4bd0e6e) (w 0x143403187951562 0x133c03584b500b2 0x15c40cc81c50382 0x3cc02e86070aee))) (q (q (w 0x24088841509ba 0x5406d80610056 0x1640428a7080bb 0x1374301801501e6) (w 0x1e041d28b2080b3 0x4dc2eb85d103ca 0x12f4129803f0c66 0x19bc33985bb00b2)) (q (w 0x70409084cf0556 0x15dc2b886030332 0x44420a80f30c0e 0x36c030802b0012) (w 0x15d202cc05d002a 0x12bc26785cf0242 0x17402c815d095a 0xac0048111002a))))) (q (q (q (q (w 0x182c04080db00c2 0x137a015c7bf002b 0x12f40124059802a 0x1ec779818080bb) (w 0x1ae0408c7080c3 0x1be1e4853f00b9 0x57203dc081079d 0x204573409d8102)) (q (w 0x4e0408012814f 0x32008c0810021 0x204618400d8102 0x36e040850e8177) (w 0x3432077c0811491 0x2046c4415d8102 0x65e0408daa831f 0x2e4a0cec0811bbd))) (q (q (w 0x20453641a18102 0x6ae0408488834f 0x258a0f8c0811505 0x20463a421d8102) (w 0x98e040898c84a7 0x25ba138c0811d99 0x2040d742798102 0xaee0408b32835f)) (q (w 0x390215fc08112e1 0x20432e42d78102 0xcde040850885d7 0xb0a1b5c0810c3d) (w 0x2040dc42c38102 0x59604081648373 0xae21e1c0810f8d 0x20459342b98102)))) (q (q (q (w 0x2060408b588797 0x290c49784c91c49 0xeca1e7cb0b1452 0x65c11543e7979a) (w 0x2a6a0cbc1eb06a2 0x190c34141eb862a 0x2c021f4c3bb077a 0xef41dc8415048e)) (q (w 0x541f24401914e 0x2dec41a43e596aa 0xee41db85670e5e 0x30fa20fc415080f) (w 0x10861c68b4f0f4a 0x308a216cb1b16f5 0x10b221bc3bb0772 0x291a216c3b9076e))) (q (q (w 0x15a2220c3bb0772 0x7f42d4844b92be 0x11b646183bd076e 0x6b43ea82d7117d) (w 0x66441a84e10352 0xb5e07989908353 0x11b2238c26917ad 0x107c45d887d07ca)) (q (w 0x2d72236c60b083f 0x168c231860f0c0a 0x15a43b089b30eea 0xef41dc83b70062) (w 0x230c23688bb083e 0x1226566862c88db 0x11b2249c73d1189 0x20d220fc41f0c12)))))))) (q (q (q (q (q (q (w 0x1244334446d886e 0x3cc41f086ff043a 0x224c25a8aff10c2 0xe2c4d244a1883e) (w 0x13844538817048e 0x23140988155029e 0xedc34e8b448993 0x1cf2269c3bd0772)) (q (w 0x137646283bd0772 0xaec27183211aa1 0x118c23b84b50592 0x22ec26e87770e5e) (w 0x161c26988c90c16 0x224c1dc83b7118a 0x181425088c3083e 0xedc2258b4489a7))) (q (q (w 0x16b2277c8c3077a 0x14ec45d883509c2 0x138c248811f01e6 0x232425a846f1032) (w 0x21f41dc83b709de 0x100208fc4a109a6 0x107c44984b50ffe 0x47c2c388c509a6)) (q (w 0x3b6c40b411f8942 0x2b0c55c8835114e 0x22fc27186ff01e6 0x224c79884b5023e) (w 0x1af41de8493083e 0x245c39587710e62 0xedc1dc811f117e 0x180c45d411f9222)))) (q (q (q (w 0x1322249c11f0803 0x1fa4305887d0556 0x21dc1ef86ff0856 0x12d408f88bb0926) (w 0x13a208fc41f1126 0x118a1efc4410a4a 0xedc2b884770f9e 0x116401283bd0772)) (q (w 0x6ec1ef4441823e 0x28bc22088bf0902 0x231410382e3117a 0x6ee08f841f1126) (w 0x7cc41a81a91c1d 0xb8c195832901e6 0x181443e82ab040e 0xf7e20f88930376))) (q (q (w 0x86401a832309cd 0xd540dd86050c02 0xd620f889307be 0x3cc41a81a90b59) (w 0x181443e80350662 0xee41db82070376 0xd620f889305c6 0x1cf446185851189)) (q (w 0x1d044af8775168a 0x1b244f98131089a 0xeec1de83b9076e 0x232420f889305c6) (w 0x6a608f88bd006a 0xe141a581a51485 0x43c32d87f7106a 0x107c44981a90216))))) (q (q (q (q (w 0x11b201ac0351192 0x91c2f287770ea6 0xef41dc8401118a 0x47c45e8035114e) (w 0x1dd430284dc8353 0x229c41a84370e82 0x21f408f88bd006a 0x942b841a98352)) (q (w 0x245c23188bf08ee 0xedc21b87411366 0x229c08f88bd0772 0x20d40d48459006a) (w 0xeec1de8488806b 0x1d844c3411f806a 0x6a608f80310582 0xd9c199822b114d))) (q (q (w 0x20d40d6892f1536 0x16a40f9811f117e 0x107c44980310ec2 0x6ee46183b7077a) (w 0x181411e8b011189 0xa7c146887d053a 0x7cc3db88c90376 0x1d8404285a9021e)) (q (w 0xedc018848f0ba2 0x20d40d683bd0772 0x230c45f841f1126 0xedc46181a901e6) (w 0x6a620f8893077a 0x29e21180a70a2d 0x22ea0ddc42d1175 0xf940d443df87ca)))) (q (q (q (w 0x6a20ddc8350376 0x6a60dd887d0c12 0x32020ddc40707bd 0x224c01a85750372) (w 0x6a60d48199083e 0x23220dcc1bb10f9 0x24642dd8b450cd6 0x1a0c01886410ec2)) (q (w 0xd41dd83bd076e 0xd20dcc1b91186 0x25720ddc8c907d2 0x1cf43bc870b0352) (w 0x18041de83b9118a 0x19aa0d4c8a7071a 0x19043b089190b76 0x6a446186830062))) (q (q (w 0x6ec01a83bb077a 0x246411182028353 0x41de83b70b52 0x60dc8287083e) (w 0x1b3400086091185 0xbd43b082d10dca 0xef408f86830062 0xd420f83bb000a)) (q (w 0x60d483630372 0x160cb85570339 0x64a01ac54f0825 0x3da08fc091027e) (w 0x15c207bc00101ea 0x1541ed41a982ba 0x2654062802107e6 0x25c64189a713d6)))))) (q (q (q (q (q (w 0x1742010c0010902 0x3163fe883b01f2 0x20420dcc5570019 0x34487820d1df2) (w 0x2ce20ddc9390372 0x278c0d28abb01e6 0x155451787ef03aa 0x5340a481310e42)) (q (w 0xe7c1d081bb05c6 0x6960a68969070a 0x1f820ddc2b71a11 0x18b2101c8d304ae) (w 0x17aa106c5a31762 0x10bc6528381194e 0xa9434b425784be 0x1d2428b42b78542))) (q (q (w 0x27bc6f142d1895a 0xee621487e8876f 0xeee435806b036d 0x12c407443bd972e) (w 0xf6e4e2819081d3 0xf7e1c285491985 0x2c121f4cadd1131 0x3b2405241b18362)) (q (w 0x7ac44d89728803 0x2aac04b8295039a 0x42b489cd0a9a 0x2941558b83080f) (w 0xfc433044138802 0x36220fc5c30b46 0x65c0dc44238b0e 0x6e626c8a42832f)))) (q (q (q (w 0x11f408f8e4503fd 0x159c2f8893713ba 0xfc428344298002 0x10b6000856303fe) (w 0x259a21bc4a315b1 0x8d409444419636 0x8d607381c1153e 0x1a92236c10509c5)) (q (w 0x704040447d820a 0x462e84148913 0x11c20185768927 0x38a023ca9f046a) (w 0x452642358972 0x9ce00082728807 0x1a250c0010d19 0x434940078002))) (q (q (w 0x12e600086948963 0x1b7a264c0010e29 0x438b44d38002 0xf0600083c089b3) (w 0x1a2226ec0010d09 0x42b744e98002 0x13d60008bfc89df 0x31aa27bc00118e5)) (q (w 0x466645098002 0x14460008a2a8a1f 0x380a29fc0010b89 0x471445458002) (w 0x1076000841c8a8f 0x39122a4c0011ca9 0x44a545558002 0x15860008e388aaf))))) (q (q (q (w 0x39ca16ac00105a9 0x44b945638002 0x15ce000894e8adf 0x26ba2c2c0011405) (w 0x4525458d8002 0x16660008b688b2f 0x1a2a2cec00116cd 0x423d45ad8002)) (q (w 0x16e60008d5c88f7 0x2fba2e1c00115ed 0x462e45c58002 0x17ee000865e8baf) (w 0x10fa2ffc0011869 0x41fb443f8002 0x183e0008ea287ef 0x7fa30fc0010c7d))) (q (q (w 0x415341ff8002 0x6960d28a868003 0x1b840c98e990765 0x159c2a689dd0e16) (w 0x18ae21587e8854f 0xb0453085811169 0x105431b85590c82 0x4c4301860b0b0e)) (w 0x3c0ab851f09c2 0x116410384b51522 0x55e303862b029e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,411077715706102263483597223322428429754378),(1,18943649122957368540276134029824450600),(2,9187320822454533054599),(3,1805962143481282566),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,14161666199),(16,2129905577471137720512482541568031),(17,7261360160768999016160686343028808),(18,121510666289266),(21,13893181591),(22,842273745229897842),(23,1171591),(24,420),(25,109413756493959),(26,579423646312085170754906849436),(27,10551893420373096783894),(31,136901345615986),(34,66524144861216),(35,557121380504172481232619307142),(44,13893157015),(45,544759510679549847462585991314),(46,8154442781860782784658),(47,64080706283422559432220811),(48,507612241893141447603477659787),(52,8117481711128026448011),(53,15100780689),(55,8154411253364453253266),(56,8633567165039774171176),(58,15101198369),(59,8634062628074497925258),(60,1121499123834839191),(61,14228750536),(64,123708950970525),(67,10470162465),(78,123709286916303),(80,7822351843439678726283),(82,3758481440),(83,581898317464809291229072408714),(84,136354475212833),(85,1504255607157899278),(87,115462211027079),(88,1121522765885145203),(89,71334740848004539675189385),(93,121510733349021),(98,8264825944945488822298),(102,1117021362931564599),(103,282280555164973319511150526504),(104,544759510679549847462585925770),(105,116560246309013),(106,837770147750010995),(107,120408737988662),(108,1017933924792713330),(109,986403230916870298),(110,134150821666930),(113,7748434236364347834515),(114,10183021592041931055122),(116,7859114700806605160595),(119,98968060395688),(123,15089589791725851959306),(128,14462490561363849658374),(129,1117019163707097185),(138,12214255649),(140,927827290380279867),(141,70729023284799812738998288),(143,10551947481160811274251),(146,74961887156151062975373409),(154,409870999954382877),(155,123709890822174),(162,50583642456090),(163,1053962164874338334),(169,15100739608),(171,986402130129674354),(173,66497783078335928956305556),(174,123709286916241),(175,13208413755560050876454),(178,1013431426220671090),(180,123707273224246),(181,318542514475291238904844574614924397240351),(183,846779546564911218),(184,1035949424961503432),(187,111230326043575214477525039),(188,842269349062525062),(193,66496713050082214595928203),(199,842273747646120104),(200,1288047087694594070),(201,1288047087694594062),(202,1288047087694561294),(203,1121499123834781831),(205,7859263322892843270280),(206,98967590625448),(208,986399382491603098),(209,86441553765684210439544854),(210,842273747042017394),(211,1013424829016227954),(212,123709823811729),(213,6936818041063652671602),(215,1121499123834839212),(216,1441184320109912089),(217,1117005965138223182),(218,15033663521),(219,10201727009),(220,6751778579393078878234),(221,6457139642003507781767),(222,15033565217),(228,136349911769116),(229,80273610948643),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(238,14905419600110310195234),(239,92918531571846),(240,95117554827398),(241,99515601338502),(244,157240565883023),(245,247724370401951767),(246,1441237645819904030),(247,1008886590141939745),(248,1040451924674576498),(251,13651108582383788711955),(255,14315123814493904920648),(257,86446682532540587306115098),(258,767611684168065468537604784168),(259,102816619053134),(262,916183833466578105988018880562),(263,62871559003791606865297543),(265,571983612963129055019895357466),(267,6752310067930112245898),(268,1035923583082487942),(269,1035927981128999046),(270,123709890977992),(272,409868250168680467),(275,114861309292490270379434082),(276,8265073670418691309601),(277,1121499123901980838),(278,128108541313191),(282,6567734528705788272754),(283,16712106153),(284,409860003831472142),(293,10994520702001000833034),(294,10994736874783114616842),(295,10994736881380184383498),(297,123709890822301),(299,8670987648568348852363),(300,208914390679581),(304,8486484175187420495987),(305,8080516178031825715357),(306,542281209391555010140188172302),(311,55010072661427373574668305),(312,98967926169768),(313,1020099166066955370942114816029),(316,116562259992721),(319,1116994972370288697),(321,1067481765285863566),(322,842269347316768798),(324,66524480462880),(328,7600900817820719300686),(333,1022419930287661190),(339,2176931999320511864846),(342,27506087995559712257204246),(344,120960104661073),(347,15089887040847741313058),(348,810745251450986635),(349,1035951623313670344),(350,8707921661414691922035),(351,4787223137138765071650748412035208),(353,1040453024655581298),(356,124259512238194),(360,1035948325114331290),(361,11289920813158069854226),(362,34456525915544701768908806),(363,14697775127),(364,101167352160403),(365,100617461899378),(367,102816485367922),(369,102816619585650),(370,1585320401054597152),(371,8486321992267674861610),(372,1008919578443186230),(373,986402131270672523),(374,8265132248550264102945),(382,56826413324833400894414988),(384,127243907139973097386860582),(385,108210298381827194577412143),(387,815239503753166984),(388,1585320401323098144),(389,121508719665298),(402,1103501769634365555),(406,824256598410469415),(411,9187518995683692052594),(415,11437526317883373985814),(416,13873068562593222656030),(423,55315034689386229911437448),(428,1360182754641494030),(430,777497073694674804761036185626),(432,9150418327108396056727),(436,1558296054712582170),(437,123709756219537),(440,1925166),(441,94907281256061970101428255),(443,15101296673),(455,11585073224685896048666),(456,3758350353),(457,10201333784),(458,517946396431851546),(460,11677425696),(465,1035941726030602337),(475,69520835506110756309753871),(476,1058466322848104562),(477,15100739617),(478,1245217),(479,74961887160650264221007992),(480,1769969634775760968),(481,8080619774019407945867),(483,13892018208),(485,68007981018575742270840969),(486,66524480274457),(487,36271980928027820755796000),(492,1468216364308684806),(493,18136064199188913963876374),(495,67706745768906410875945021),(498,1892559),(499,1441231049622552606),(500,8264961050187745640480),(503,202317387866183),(507,2454458797077773816584460008964128),(512,9150512902143968927776),(513,264949393471234821048244518918),(514,126456119541907),(515,6714970653592272502815),(517,1585320401323032608),(519,53331615809565),(521,1117005969499742240),(522,1425454),(523,12765628834200420605963),(524,936862535504150543),(525,69521278336081311319507059),(526,555396320233986056471815510634630555992074),(527,113652235457531251960594505),(528,6491148534273734228532374280716320),(529,8634112174819372351602),(532,16617317566374689056132723329823137815),(534,960673812940915499691307376719),(536,1053962173599563979),(537,1585320401323098192),(538,13959888929),(539,116004987035722),(541,203417369329699),(542,1630361895557636173),(543,435578046205519662110949182453532078579718),(544,360331405596942367),(545,1855536377958367264),(546,120410617782426),(547,70730646958599258543751206),(549,359),(550,1558295504352788506),(554,15200662105623265411104),(561,1504246261309063238),(562,1504246261309063182),(563,1504246261309030414),(564,1504245711217672206),(565,199018785882154),(566,14094114963),(567,136904634441842),(568,2150183024433192946639856491315210),(573,1837523629186359375),(574,10268860530),(575,8265069188805604884512),(577,792729752825872427),(580,123708950945945),(582,123616613109214510414315552),(583,17594266599438),(584,129207382007922),(585,6419917316307506421777),(588,7600878292668978028559),(590,16442548316),(591,115460936196248),(592,1787947744971800582),(595,9150512881256066441231),(596,30239724142617),(597,1040434330541809778),(599,14295916658),(600,1823976541990764550),(601,120410819158130),(602,14698569842),(604,1841990940500246534),(605,1017933924591100018),(606,981901281160478835),(608,126458133069938),(612,1824012830304206920),(613,1666466566462398514),(614,13355960682153648021583),(617,1747451636638908488),(619,126457931768014),(620,1837523629186318408),(621,9003002016999626956948),(622,1751918947952836614),(624,10469916705),(626,123159932805150),(628,1769933346462318598),(630,25841274978329),(631,1012735900393213761052850970642),(634,7707612789455434058513330266013768),(635,14942272545964605792262),(639,6789226074074258546785),(641,2066251526631850164238),(642,3221487645),(643,481935193277063238),(644,15089702383366206349318),(645,1053957225595887754),(647,17531121683048928624328710),(648,255045873156951779398740230154),(649,108853798887438),(653,4243233075995502854223),(656,1013393482733314071),(659,96723216208173269390852128),(661,481935193209544730),(664,53331682918429),(665,936862531476611143),(666,66528171876412),(671,299613227610234533879222730786),(673,10551803340134145040406),(674,411077715827796721407849408258558233034758),(675,1837523630058872904),(676,14942074387581001416719),(677,30790016974870),(678,432),(680,569516195771272647961903939699),(681,63778184716348),(682,14351814606019314769930),(683,247605841542286926641138581510),(684,124258908258418),(685,64078972100324597892792456),(686,413),(688,14351832620417824284678),(689,1825612476385536330874805383479311),(691,428),(692,424),(693,827043686533867342118183862342),(694,100957333674368742474727496),(695,1072086298937728802744458010638),(697,15052993577442018426905),(703,1630431714076123171),(704,481935741690437664),(705,3959881760),(706,4464562476382815739938),(707,15705358563),(708,15436898419),(709,1859759),(710,1022662088029581465168818470943),(715,145657469609199642671983077534381105168402),(716,136122750940485778154724214206602305159174),(717,3959816224),(718,247611886318976968973818789919),(726,36271464338120168576712728),(727,136904701313191),(728,15637995687),(729,130872971697813208642543630),(730,1121524415823536281),(732,193132550029904561722414415878),(737,30226724537062931430776866),(738,123323420558933362301591584),(739,53332421509152),(740,3837359667078345654304),(741,4464634540573118095392),(742,2028471242300489109506482273075206),(743,9187460449436949430387),(744,17594266632214),(746,136355080093896),(747,3689560502618242146321),(750,614088990132340620360750055538),(752,69521277926230652866912298),(755,1117015867520909405),(756,114860719424482289627127837),(760,53332220182560),(764,297140067799297395230352220194),(765,63145794026134199823227380016511131682),(766,15906717868),(767,130869909533786226404089873),(775,30226724577590380878692386),(778,1040432681274695731),(783,52174227224088951577941800193437548550),(784,1013431425615945758),(785,120410550640754),(786,63145347798261896322271409214503411743),(787,7416487435122425118868),(791,3959832618),(792,7181500496),(793,134704335839346),(794,124808731189362),(795,134155586912370),(796,134155586650226),(797,134154512908402),(798,126039150752886889338339354),(802,3959676945),(806,8634058124471715577886),(807,13724918087124272185396),(808,136905641074802),(810,134704402956403),(811,136355885252788),(813,6936818045460558168178),(818,113652604392412726218588193),(819,544988887131815968),(820,1053963273782313099),(829,517972787932479526),(832,7248511035),(833,63779392733266),(835,1116992767172804638),(839,14315123789751604543522),(840,2312442301262406305528384630046738),(843,15089887040847405711394),(844,1117016964482875506),(845,3984933612519854301216),(847,3547451),(848,3948017612972844769340),(850,10067533938),(852,1695790),(854,66528238952536),(856,10551785325185745502233),(857,1612371138091737126),(859,1585320401323024416),(862,3547423),(863,24181431311148993462222862),(864,7785513052),(865,12322906976431257542670),(867,3187015),(868,842273745968218226),(869,10884029392041627942946),(871,123708950913169),(872,3186987),(873,66528171753532),(875,32989308665882),(876,79168595558430),(877,12765561280206010277919),(878,463901001343385614),(880,3547439),(881,136349642858526),(884,3383607),(886,7181451306),(887,557129238669591904271804588063),(888,3547447),(890,3383611),(891,3416379),(893,129361814882669232803545114),(894,13208332681418425950255),(898,7181303856),(899,123157785034785),(901,3547457),(902,3219787),(903,1013409982253522998),(904,3959808032),(905,1504255607157866510),(908,80273610948709),(910,1837511533753065478),(911,136904768725107),(912,80273610948638),(913,1711434386572673083),(914,1035908187906162790),(916,3948013103325701865486),(918,26391433527334),(919,3514703),(921,14020966784804046987296),(922,1801502528748806162),(926,199018786078794),(927,1720343),(929,416),(930,463901001410535438),(931,1013419877589983262),(932,126458669998286),(934,1873550777474736160),(935,32989308600346),(936,3984933619667954950176),(937,3514715),(939,123159127375905),(940,355810211233259546),(942,4464598511228893577264),(943,124255217016946),(944,3449191),(945,1414180314733232159),(946,252227419736555537),(947,297137347494770285183347638311),(948,927841585306673206),(949,6936818044912748806259),(950,262473513392659557448776220682),(951,355801964828868625),(952,3416427),(954,3481963),(957,1116972981198831736),(960,981886983817388059),(961,66527366348848),(962,108207347195519275251580986),(965,66524144853024),(966,3416435),(967,3449203),(968,10403102867),(969,128657893703713),(970,4026916896),(971,517946946456313882),(973,1053922586415644778),(976,1121522765281165427),(977,481935193209561117),(978,52174531574135881641439197620817240110),(982,61057211016662830317445259),(983,8634062628074497851506),(984,1711431637256331309),(985,53332488618016),(986,7785504860),(987,1035928528602734689),(988,86446239720617418101612566),(989,10551893412126692425745),(991,14094557385),(992,66527433523256),(993,202317321011280),(998,101711335620639),(1010,842271545871089778),(1012,120410080493682),(1016,136904768651379),(1023,1017928977057505394),(1027,1441218405239021600),(1028,1117016966630621298),(1031,8670811988389457387634),(1032,842273746773524594),(1036,123709756645490),(1043,119860996128883),(1046,102266997989527),(1047,124259646742642),(1058,124259109585010),(1060,9150566911256583331915),(1061,127008224387187),(1065,837749804301860922),(1068,927821796849270862),(1072,14698463346),(1077,10470228001),(1079,136903225057395),(1080,119860794826867),(1081,53332220174368),(1083,12282126450),(1088,69520134538887693346340978),(1090,30789479899153),(1091,119860660609139),(1093,10551893412126692392977),(1094,124259512262770),(1095,7674566194725924208775),(1105,6863013045421294633075),(1115,1121520564580032626),(1123,6899902034917157068915),(1131,1504313881341321286),(1138,134705007009907),(1144,9187514477788802637939),(1150,6936818041062712983666),(1151,1117016964818419826),(1155,134152365400178),(1157,648584874647511056),(1159,9150602976892477169778),(1160,14697947250),(1161,63229100089386),(1162,68010121084111809313636467),(1165,196819561537571),(1166,134155586986098),(1167,679959),(1168,3383655),(1169,3383583),(1170,3357573164581626568726),(1172,1117019166458323040),(1173,9150621011629736509529),(1174,569508639874179046496250413171),(1175,4026925088),(1176,355817357991690257),(1177,10551947470165694996502),(1178,109412029908202684592807978),(1179,53332488683552),(1180,842274297670066290),(1181,1504246261308645390),(1183,8264830478787793731680),(1184,8264979067335235330075),(1185,1466515),(1186,1585320401054597151),(1187,136904634196121),(1188,29319845682374531277381654),(1193,1504284744283185166),(1194,1892398),(1196,34758794277445106609111062),(1198,175937363083296),(1199,3481959),(1202,1099002566443196530),(1203,12322785372643577421855),(1204,846779546565165170),(1206,842274297670320242),(1210,11142297321521979711530),(1212,120407999996018),(1213,175925618925600),(1215,128108541051030),(1216,355801964828901393),(1217,986391134678147211),(1218,101167352135703),(1220,10551803340134145040398),(1221,10551947470165694996494),(1223,481929144553439249),(1224,14698070130),(1227,1062978718233084019),(1228,7464223872398003729398358012690466),(1229,1396182408629731366),(1231,136355885252793),(1232,14027399318),(1233,202317388120111),(1236,4464548965583128100895),(1237,6752269527285920596103),(1238,3514721),(1240,3579078221850168655904),(1241,3481935),(1242,1121520564311597170),(1243,100063678767134),(1244,3449143),(1245,175925014822941),(1246,8265132239754171080737),(1247,707150362641645626),(1248,3383643),(1249,10994750418568285085706),(1251,9187514477788735529075),(1252,1008886590141939808),(1253,123159932780577),(1254,3481903),(1258,481918149437284378),(1259,321),(1260,1040432131183337622),(1261,3416445),(1262,3514655),(1263,1117015865104793657),(1264,120408805367922),(1265,824241204979908742),(1267,2213825487468333629454),(1268,3383631),(1272,16712106041),(1274,287),(1275,97019654687312215718232095),(1276,128653330300989),(1277,17044175241230),(1278,1612355193964904486),(1279,1058460825155879027),(1282,4026990640),(1283,1053905541636317214),(1284,8634112118189757710366),(1285,8634112177563386011744),(1286,128652524994609),(1287,6863017558368448749683),(1288,166029410254886),(1290,981897974974726225),(1291,62871780292669494613074056),(1292,14295441555),(1293,1035930179346415643),(1295,842274297670213779),(1296,3481969),(1297,123159933321309),(1298,71334740861516985543000203),(1299,1630361895557619791),(1300,7181402172),(1302,6494024117452704669832),(1303,136901480038553),(1306,123313975794438577060413468),(1307,481917599077490714),(1308,7785363769252576936051),(1309,136905574105288),(1310,32989040082969),(1311,7674750867052342616200),(1312,123708950945937),(1313,4026990624),(1314,1558361475721682970),(1319,136347294523422),(1320,1117021357562339383),(1321,8043600154838469697559),(1322,828762946816860199),(1323,1666398390298755122),(1324,136351656902713),(1325,981897980947316763),(1326,6899911046515867697290),(1327,173180866887740),(1328,4280058989255642726426),(1329,14295416946),(1330,9150638968851158327395),(1333,1049465170840576134),(1335,936862535235256395),(1337,123708548259985),(1338,104576031409769848825667615),(1340,13490135175),(1341,11031603344631304355874),(1343,1121523864725250163),(1344,208914390679612),(1346,13893181590),(1347,842273747041992818),(1348,886420078496357821750065020975),(1349,166029410222094),(1350,69521278363136448215449715),(1352,12483526717),(1353,119857236893723),(1356,1121530463070601422),(1357,3758489632),(1358,16710967353),(1359,720662262310920328),(1360,8043618185727237677083),(1361,846779546565034098),(1362,486447589735653418),(1363,124257364500594),(1364,8486326530506415587462),(1365,355810211233259542),(1366,123709354000541),(1367,10470211617),(1368,6899902032168378056819),(1369,1121520566325100658),(1370,747786514375157185341655736334),(1371,995408780903792754),(1372,1058466319492538482),(1374,824244503044833341),(1375,113256207884318),(1376,71031291772857637833588850),(1378,950359589014364275),(1379,1121523860631609459),(1383,517946396499173398),(1384,70729761325728686972256298),(1385,369),(1386,981886983751221391),(1387,481935743771099215),(1389,175925618802717),(1390,53332421574688),(1392,517973337956999210),(1393,63779392602162),(1394,1585320401255989280),(1396,70730646877534465519370282),(1400,1657384043413250121),(1401,7261682063565781206096727329161263),(1402,1657384043480358991),(1404,1053928081825996833),(1405,12987052816778052313120),(1408,58830449360938),(1409,7785513020),(1411,175925887434799),(1412,4243233054552609906714),(1413,7785504828),(1415,1012731669890624789261702135833),(1416,1008909131271200861),(1417,136905573933257),(1418,8265123183072328810526),(1419,1585320401322639377),(1420,2312442300355490579888528234397719),(1422,126457931743432),(1423,103366643605651),(1425,8634085152673193787434),(1426,1720455),(1428,56825306493165181198278796),(1429,30239925518358),(1430,136904768413865),(1431,1657384043010449455),(1432,103916332548273),(1434,1441184320109928477),(1439,1414189110826254383),(1440,1116994974383554617),(1441,123709823361177),(1442,1612355193965133894),(1443,11843170026724578811921),(1444,11807033199947459985440),(1445,102266795655222),(1446,136901479940249),(1447,175925820325920),(1449,12766074726298262585422),(1453,11476099122),(1455,986403780672577675),(1456,1612416766616289350),(1457,136905574113490),(1461,7564079388915934544008),(1462,8265132240304329556001),(1463,113648177664786774172270688),(1464,7416298266895443984529),(1465,842272098311438490),(1467,202317387915281),(1468,932356183070220359),(1470,486432744248049696),(1471,1013431426018943090),(1472,8117288054694178029595),(1473,136351656124446),(1474,1842027227269890082),(1477,828762948696621190),(1478,1013423176393367666),(1479,468418345671458848),(1480,12765628834200219279389),(1482,58830382293040),(1483,15033630753),(1484,126450683093025),(1485,13577857593819712462878),(1486,202317320814639),(1490,1657453312712507422),(1491,1441218405171912736),(1492,96723216136065094663987232),(1497,16711065657),(1499,121510733373638),(1500,455617246170844980279215652895),(1501,1666466560019808338),(1502,1035948325114331336),(1503,1842027226665984034),(1504,12683968544),(1505,11437499272096421175334),(1507,12415631392),(1510,9664077854),(1512,1008919572671488015),(1513,981897974974750798),(1516,1711434386572664924),(1521,1612345298024603689),(1524,175933739171872),(1525,15503401095),(1526,95667175784480),(1528,13289054361),(1529,262473513392673069347169959946),(1533,52174349017582079009859655311515041832),(1535,1116993324847669278),(1536,8634112156672665083962),(1539,468418345671450656),(1540,8634112154473641828406),(1541,7822248250200070234248),(1542,136355885252797),(1543,91277847448039477437923375),(1545,14905446625006609326090),(1549,1058449279075721355),(1554,13893034119),(1556,202317119479825),(1559,6979977264),(1561,136904767873081),(1565,109416420787301503696896074),(1566,136904701304985),(1567,175925820260384),(1571,126454307012669),(1572,247605539200129040543652315146),(1573,13873068562588725870622),(1574,102816619479187),(1575,95667175751712),(1578,9150621011624904220705),(1579,6752269527285920612497),(1584,1657383493724545103),(1585,1711427238203187229),(1586,1008908577555210272),(1588,29922832695026112912244742),(1590,175929981050912),(1591,1711543786435682336),(1596,1441184319908610073),(1597,14905419600110645796898),(1598,102816485294234),(1600,12282200097),(1603,7637771781922016583734),(1606,53332488445984),(1607,103366643761299),(1609,1396146123604959254),(1610,3948040131520535953440),(1611,102265050824736),(1615,14698111123),(1616,1035941177415876742),(1622,1693419988063158328),(1623,1666430276538884178),(1626,8486511180284925698087),(1628,113259361722383),(1630,581655),(1636,927843788289327131),(1646,7416311777694326096007),(1648,55919534564749182701256838),(1654,8634062630277010899082),(1655,100617260753031),(1660,1013429777154179228),(1664,15704367134),(1665,15100805201),(1666,115460935975058),(1669,788223404620783751),(1672,990912328102027403),(1673,1058466873409249419),(1677,1657391190574424112),(1678,1657391190574424111),(1680,12064621012759039246370),(1684,12765628834750780792858),(1693,981896331680506002),(1694,127555697836062),(1701,128108541395150),(1703,828755250907390087),(1704,136903292166328),(1705,123709756276893),(1706,6789217058629136621704),(1707,927841582420713487),(1713,13208386729564038815782),(1717,14020070494802264154141),(1718,100615447625752),(1720,1117021365884239977),(1722,13355924648408021327914),(1725,101167352135833),(1727,409871001766641678),(1735,247606446115881703097323814922),(1738,1693419988130259000),(1739,100067303071798),(1741,990912328102273181),(1742,1058466323049701515),(1743,481935743032721456),(1745,101167352037511),(1757,102816686727315),(1760,120410617364555),(1766,11437499272096421175318),(1773,1053941280395296874),(1776,927840490828922958),(1777,8486430115490425069607),(1780,8265123242997524987979),(1781,1008905284121591904),(1785,69518842685763405895426071),(1788,1035926881885814886),(1789,9150620988537844391975),(1794,175925887361056),(1796,94018513068170),(1797,1121498024188764299),(1807,56825417187140971892138077),(1811,747805852612901954708832616486),(1814,1040432681274515591),(1823,123708950970513),(1827,29319808793396580555415574),(1830,108211921663782136115421222),(1838,103916131229862),(1840,86441553765684210439553055),(1842,101167352037399),(1843,123709823328401),(1845,1116992773615460380),(1847,113260167282749),(1853,128657893728352),(1857,1116992772810154000),(1858,828762946549137542),(1869,129357276573792385525563407),(1870,101167351930931),(1871,119857237680263),(1877,66498483964537087903039633),(1878,39216688545572550453213186462837874828),(1879,66196547657538609962229900),(1883,62870046285209169762017416),(1889,1116994424628740273),(1891,128656685768782),(1892,1117005969499996217),(1893,1053962166686457949),(1895,108203104088588605979025455),(1897,113648177664765879021682744),(1898,94909827478753528008081455),(1899,927843781712404495),(1902,6862891436128740794384),(1904,981883686357368922),(1909,927827291655610446),(1910,14020579451587936239676),(1916,124806851911818),(1924,824251651280019601),(1932,842273747645841542),(1940,1414162721943052317),(1941,15975362285431414972430),(1944,14698340499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563740 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a4430587950829 0x21c367886a8c57 0x1d3a315c62b036a 0x1efc1e1463f8266) (w 0xf0c00a85508787 0x182c1f281570012 0x6f45f643c38c56 0x217c47484928aa3)) (q (w 0x6bc08187db1076 0x15441c2838104aa 0x1d720d7c009037a 0x23cc50588ed0556) (w 0xf7405881031cf6 0x10540d780a107a2 0xf9400a80091552 0x124e542821c835f))) (q (q (w 0x162412b84ad035d 0x2d7c00a849307ca 0xf0c0aa842b0a32 0x21a0abc60b02ae) (w 0xad474141af9c7e 0x1c2c12bc92f0762 0x5424943c38a9a 0x124e215851d0a32)) (q (w 0x154644c8b170fa1 0x20ec476833302d5 0x154420a8b17189e 0x89a0b5c567135a) (w 0x1f8c3f0811b0afa 0x147c2a8816b0f92 0x105428e85190946 0x15743d48567135a)))) (q (q (q (w 0x181c3f487430ee2 0x124c0de81570856 0x243208dc60b0c06 0x5ae45088b5174e) (w 0x39ec40e8c631159 0x1546215851c8927 0x2be40588bd91da9 0x147c05d84930c0e)) (q (w 0x1ea42a6869f082a 0x1464301860b0aba 0x10ac28c44938856 0x2ec54887948b13) (w 0x182c20a84930b12 0x10ac10e85188927 0x37ec2de8a888b13 0x1e544fc8a11188e))) (q (q (w 0x1b840078ab1047a 0x2abc01887610a9a 0x181c23a80b107a2 0x124c28c82eb01b6) (w 0x10ac2a880150b12 0x182c301841502ae 0xf141ee80a081b7 0x1fa408d842b01b6)) (q (w 0x11cc27340a18856 0x10ac28e80150142 0x20ec298880a8143 0x554301842281b7) (w 0xd7208dc1570142 0x153434f814f0262 0x180c0ab80a102aa 0x19ea175c60b082a))))) (q (q (q (q (w 0x7f425c85bf0e3a 0x2c24459885115e6 0x22d41ca882486bb 0x6417580fb06ba) (w 0x17444ee87610326 0x116408d85670062 0x10540a781310096 0x2840aa86030c16)) (q (w 0x2c2406c42eb82ae 0x161c41888431066 0xd74166831c872b 0x22cc45a809303fa) (w 0x1534378895913f6 0x2211c0310ec2 0x22d441282a3071e 0xd7455a886d11f2))) (q (q (w 0x108c07d80fd0316 0xc4370869f0ec2 0xbac08a811b0a9a 0x12c22c8603072a) (w 0x4c4305841502ae 0x181c0508155029e 0x28625a85168003 0x36208dc4dd09a5)) (q (w 0x9b42874157954e 0x62e2088d750bbe 0xa8e154808d0525 0xcaa175c44b1ac5) (w 0xd7617189390cb6 0x2a6c1cd83490d1d 0x15743808c6d125e 0xdb4029836e871f)))) (q (q (q (w 0x1b5c18985d0872b 0xae40758b288627 0x10ae027876c8847 0x4a2225c35b025d) (w 0x992239c10b06ae 0x1b8a132c0970902 0xfe42d644938216 0xccc2dd8d3c8aa3)) (q (w 0x157454d8c2f08aa 0x3d607a84b088ab 0x11a604a83d708d1 0x741f884dd03fd) (w 0x4ec280846308ca 0x13a408041ff823e 0x47c4c58933012a 0x10a427584d28203))) (q (q (w 0x159c4ee811f0aaa 0x14062b7854c8853 0xc1a2c4c105127d 0x2a22efc1090072) (w 0x190433e462b8da6 0x197665a8b2a8ca7 0x2dfa274c4e90e35 0x236a32fc25310e2)) (q (w 0x10cc41d88ad0db6 0x19862aa89fa8867 0x19b62ad819b09c5 0x7ec34785610cc1) (w 0xa54122823f03ea 0x7d62a686e10526 0x153211fc10919b9 0x91647788ad1e56)))))) (q (q (q (q (q (w 0x19860ed81d90d31 0x3fe00386ab01fd 0x2fe05f8451016d 0x28fa33ac5871011) (w 0x1f403d800d07c6 0xbc05c467980fe 0x1a260cc888e8d0b 0x6f42bc8a7904a5)) (q (w 0x1a12344c1990d12 0x6dc2bc82530076 0xee0cc8689172e 0x15e41298175047d) (w 0x49c076867882eb 0x6f401c85df025a 0xec21a810902ea 0xe4336403b8332))) (q (q (w 0xec43580870212 0x23b201dc00b0332 0x9c27341759732 0x17405740278052) (w 0x2742ba853b04a6 0x49c01d800b01da 0x9c0cc83bb0212 0x6641dd81090cda)) (q (w 0x34204ec0270016 0x17ac488863506fa 0x24382879313fe 0x11445b58b2508ee) (w 0x9ec138829f089e 0x177c096822f001a 0xbc53c807b017e 0x9c084812701da)))) (q (q (q (w 0x6f401d81b5172e 0x1ec037809d0332 0x9e40058a79164a 0x664084812701da) (w 0x6f40da8b97004e 0x14d2006c03b013a 0x53c3c98181070a 0x6d40cc80731a26)) (q (w 0x52c28a4027837a 0x34440f7402f896e 0xbe0da800d005e 0xbe41d681f50829) (w 0x8f433f8acf0f5a 0x18bc3d48189030e 0xe34165855d0dae 0x6d442f88e91076))) (q (q (w 0x1e4a01dc1bd0e0e 0x2e540ba806f8c02 0x2d6c036409d8e8a 0x1cc155809d010a) (w 0x2763ab81bd036a 0x28b41b683850845 0x27420a87ad047a 0xb2c01d854d0d3e)) (q (w 0x7bc03987070332 0x2e5c02181b5001a 0x91420a403b837a 0x26c14f89970206) (w 0x30413a827d010a 0x441f083570172 0x315c273812d1342 0xec08a810b069e))))) (q (q (q (q (w 0x10c039851f0332 0x2adc0de8b970176 0x7bc0a7802f0002 0x2ea01dc1b5001a) (w 0xec08280e716e2 0x6f40da8b97005e 0x6040758b30805f 0x2edc01dc0730306)) (q (w 0x10c05c80b707f6 0x1942128eaf00f6 0x6d45cb819900e6 0x10c54f409d837a) (w 0xbfc0ad40af8176 0x12dc07180af02fe 0x66404e81ef01ce 0x6f40da8b97001a))) (q (q (w 0x53c0a581ee813b 0x340da802f013a 0xbc29d8376805f 0x21ac1b58086813b) (w 0x122017c02f013a 0x12605c80bd0462 0x206040865f0ae9 0x1e5a04ec06b10d5)) (q (w 0x67c41940af9526 0x320408a80af102a 0xbc03584e11522 0x1e5c1d48ace815f) (w 0xbc0cc8080817f 0xfaa057c0af010e 0x3461fd800d0c02 0x11dc06885070f25)))) (q (q (q (w 0x2bc3ab802f1396 0x12bc26f40d187a2 0x133c5c080be81c7 0x66427384df01e6) (w 0x10520a5c0ed01c6 0x2c1c14f814f853a 0xe1456a8067140a 0x1574380805b02fa)) (q (w 0xe240fd855682b7 0xebc20a85910446 0x12c14f82b9185e 0x1e4c3008c5482ff) (w 0x21404d86c3082a 0x3ac08e817f016e 0x1c1c5cb819902b6 0x6f40da80731396))) (q (q (w 0x159c397855d0e02 0xcf418d81f30a96 0x1bc408a80f30152 0x56e3ab84770a9a) (w 0xae405a8e0b1aa9 0x1044037821a816b 0x4c4033844d053a 0x2dc020811d02fa)) (q (w 0x2e5c0cc809b016a 0x6f40da80730eae 0x17dc263855080cf 0x154c1558c2f0866) (w 0x20f441d84e5165e 0xe3403384150346 0x27743a9815b0cb2 0x15742b3874b0efa))))))) (q (q (q (q (q (q (w 0x44c3ab89cb08ee 0x340f78b9717e2 0x128c27380f30e0e 0x34405784df00ba) (w 0x7bc039814b005e 0x1c1c0de81b5001a 0x2e5c0688bf1022a 0x414273405d815e)) (q (w 0x2bc5cb80d100ba 0x1594278858480bb 0x40c5c185bd0f82 0x6b4415883d0152) (w 0x190451d406782ea 0x34033838d0aa6 0x18ea033c3e51396 0x452037c4af0ca2))) (q (q (w 0xb04037879708e6 0x3b40cc838d0ec6 0x1d0c37b8141036a 0xfc44fe406f972e) (w 0xa7439d81f309f2 0x1f0417a823d177e 0xeac1d686d70e9e 0x187433280a3053e)) (q (w 0x2a462a8929082a 0x1df43ce876100de 0x20ec0a0855d0062 0x5d4033885f11d2) (w 0x125413c84bf07ca 0x6f438389cb0226 0x17423b802f172e 0x6dc244808680cf)))) (q (q (q (w 0x17602e8067092e 0x94c015c02b1509 0x6f404380678af2 0x67c0e4406f8332) (w 0xac09b825309c2 0xae02e81990af2 0x26e1998d7b13bd 0x452051c9431551)) (q (w 0x4a419980a30606 0x664114810501ce 0x153437881b5001a 0x5d405480310ec2) (w 0x2f0c35240af882a 0x4a408a833303fa 0x66408280e70146 0x20ea051c415001a))) (q (q (w 0x42c3db8aa906e6 0x1e4c14f8c0f022a 0x7bc0398603017a 0x182c20a80af0146) (w 0x153437b86e10de2 0x1bc00681990e86 0x272c38381b500ba 0xac0ba80a9005e)) (q (w 0xac04e8b968057 0x1d2015c05d00de 0x1014496406f80ba 0x181419e81150216) (w 0x1e741de8d95001a 0x2a432181750aba 0x26c331407580de 0xb1c1b2853f0aa6))))) (q (q (q (q (w 0x146c31484a50582 0x15f42f985f5126a 0x1e343b887930afe 0x1d405486430e86) (w 0x1e7405487a90e46 0xac3ab81750aba 0x1bc383802f1396 0x1a5c26c4075877a)) (q (w 0x2e456a803a8137 0xfac1ff809d8182 0x1740cc80a389ce 0x7bc039802f004a) (w 0x3401583bd08fa 0x2be0de807509c2 0xae404287450829 0x47406080b9053e))) (q (q (w 0x185a05ac07301d6 0x27ec2f6892908ba 0x1ec27284570a4a 0x128c257844d028a) (w 0x1df42b387531396 0x2e40218b1d0aba 0x5f4034813115aa 0x3cc0858115016a)) (q (w 0x5d40f78073015e 0x340cc81bd0eae 0xbc01284e100ba 0xac1de807508fa) (w 0xac03a80250af2 0xae02e802f0332 0x1e4c021849d1475 0x2e5c0cc8603142e)))) (q (q (q (w 0x1a628f81bd036a 0x94034847d03dd 0x6642bb8b97001a 0x1a444380b080d3) (w 0xccc567811480eb 0x106c33980f30216 0x10c4138a9f14d6 0x1a403a81710e92)) (q (w 0x2e5c0de81b5001a 0x19ca034c1990aee 0xccc2e780759a96 0x3cc0858115159e) (w 0x2a32057c00d0836 0x39c50c84e316e2 0x6f40da80af020a 0x37c75540af972e))) (q (q (w 0x39c50c84e300f6 0x2d8433540d1820a 0x138c273832507a2 0x16c1868b30826f) (w 0x4dc091811d0cde 0x1e4c2be80310ec2 0x1cc3018a17017a 0x221c06881ef0452)) (q (w 0x6f40da800d015e 0x1c1c0348b9702ea 0x17401581990aee 0x2cc03d40af805e) (w 0x61469d827d01da 0x10c598803b0022 0x1cc50b80bd0082 0x2e5c0cc81ef0452)))))) (q (q (q (q (q (w 0x2f201dc1bd036a 0x16c0c18b3115aa 0x2d408a40b380e6 0x2cc05181990216) (w 0x11f40f7803b00e6 0x3403480af007e 0x1c1c0de81b5005e 0x1742bb8b9702ea)) (q (w 0x272015c02b0332 0x16ac563403b80e6 0xd7c56b87930bd6 0x9dc05e80ad13b2) (w 0x5ec18280131662 0x10425180df01c2 0x2a7c27184e70252 0xac02e800d0332))) (q (q (w 0x272c0738105001e 0xf940128757005e 0x1ec03f84530892 0xac50c802f04a6) (w 0x1e5c08a403f8a3e 0x2dc401f80d080d3 0xfe07381050332 0x66401f80470379)) (q (w 0x4145578105001a 0x19cc2d888a2807f 0x11e0858bf106ae 0x18ac38f85b500d1) (w 0xe3428f89cb0282 0xbc1f280250e0e 0x1db2034c06f0056 0x9b432482ab0566)))) (q (q (q (w 0x154c5148c2f0c5e 0x16d408a82cb0d02 0xe3428f871f0b76 0x1b4c0548abf107a) (w 0x1c1c1c680691076 0xfc0f7804b1396 0xf94012851f001a 0x1a6037802b005e)) (q (w 0x61427180ed0979 0x1e5c05f838501e6 0x474271409d8332 0x60c07684bd0076) (w 0x30f408a809d0262 0x1c1c02e802f0332 0x3401f81ef00e6 0x1bc03481bd036a))) (q (q (w 0x7c07f40a38056 0x37340a08143039a 0xb2c19e809d1336 0x12c3838113022a) (w 0x3401f81ef00e6 0x1bc403481bd036a 0x1bc01789cb0a9a 0x16c18280b2803f)) (q (w 0x138c25e80ed0252 0x17401781990216 0x1bc0f781bd036a 0x276034800d007e) (w 0x1bc051801f0151 0x136c071401f813a 0x1ec1418456813b 0xc341828129013a))))) (q (q (q (q (w 0x104021827b0022 0x2b5405c80bd0c02 0x6640be82ed00b6 0x1cc015802f00ba) (w 0x6d4006803f03de 0x7c034806f037a 0x66408e803a803f 0xfc0f7802f00ba)) (q (w 0x7c03481bd001a 0x4b201dc06f036a 0x16e02080c1045e 0x2cc41408a250179) (w 0xf8403d805b0022 0x1740cc803b09ce 0xfc0f780730056 0x3ac03481bd001a))) (q (q (w 0x1bc0da801f01da 0x1ec13e8eac8057 0x2f402080430022 0xac5b68ad50172) (w 0x1a400f80eb01da 0x6d40de81ef00e6 0xbc006819900de 0x7e1de803f00ba)) (q (w 0x10c31180651d6d 0x1fa423680bb03de 0x6640a884b50142 0x6f40da8b97001a) (w 0x940c0402b803e 0x6640a6860300e6 0x39c11a402f803e 0x340f787e50292)))) (q (q (q (w 0xee0da8b97003e 0xec0a6825f0705 0xc5a01fc01f036a 0x1d142a686f1075a) (w 0x1054042817503fa 0x1cc3d6806d0c02 0x1972021c1bd036a 0x3cc30084df086e)) (q (w 0x2e420a89a107f6 0x109c032807b0c0a 0xfc16080430812 0xe841cf80110082) (w 0x272c5cb8199005e 0x97c0de80730056 0xec0a6880f022a 0x92017c01f036a))) (q (q (w 0xbc07689bd0c06 0xec00f802b172e 0xf840ba402f836a 0x8cc03d8745057e) (w 0x6640608457053e 0x1eb420a81a5022a 0x1044de80ed010a 0x2db41d0839f0022)) (q (w 0x340368229004a 0x1cc0a6802b001e 0x2e5c00f81b50076 0xaac394403f837a) (w 0x272c2fe803f08ee 0x1eb420a802f0f26 0x2db41d08757010a 0x340368229004a)))))))) (q (q (q (q (q (q (q (w 0x1cc0a6802b001e 0x6d400f81bd0076 0x3ac1cf817a807f 0xe142728d9e8087) (w 0x104435f8b6d012e 0x3b413c8757004a 0xa7c1178477025e 0x440208a2d0172)) (q (w 0x95412d8063082a 0x1e4c01589cb047a 0x6f40398043005e 0x2e5c0da803b029a) (w 0x4ba02dc199003e 0x10c4117827901da 0x17602080b9016e 0x3b402f83dd00f5))) (q (q (w 0x6040bd8061004a 0x19402e80110742 0xbc021805b007e 0xac01d814d00e6) (w 0x6d45cb801f0332 0x9541c0402b837a 0xe8417e81ef029a 0x7c006819900fa)) (q (w 0xbe0de81b5172e 0x2c0a01dc381003d 0x14d43c982bd0bda 0x8dc054403f8c86) (w 0xbc008802b007e 0xfe01583c90caa 0x239432a80ed1379 0x18aa02dc1b5172e)))) (q (q (q (w 0x6644de844b0a3e 0x1760de8b970082 0x272c425852516dd 0x196432180270da6) (w 0x174c33840278056 0x1e7401380a906b6 0x3b4185807b0aba 0x3c2401f805b00ba)) (q (w 0xac0de803b070a 0x5340218011001e 0x66400f8b97036a 0x11dc382400f805e) (w 0x28b43c980b9053e 0x104007825f00c6 0x6640a680430022 0x6f40da8b97003e))) (q (q (w 0x104093400f805e 0x41407380430026 0x66400781ef0292 0x6d45cb801f001a) (w 0x3a2007c02f037a 0x10403d801305ba 0x52408280e716e2 0x1cc03f81ef153e)) (q (w 0x6d40de802f001e 0x7c0068199172e 0x3e6a98080801b 0x6641de8489035d) (w 0x2d8c51d4011801a 0x133c26a819f0392 0x21c539815d0c42 0xef42bb857502ca))))) (q (q (q (q (w 0x3c008800d0332 0x3600681990aee 0x512007c2ab0a01 0x1742008c5d1123e) (w 0x1cbc29181ff0852 0x159c27887b313ba 0x21b446a88730902 0x1422009c00d11f2)) (q (w 0xf140f8401f812a 0x4ec2e84027866e 0x6c00e867a8057 0xbe27b8c7a8037) (w 0x105201dc0f30df5 0x2ddc3e4403f84a2 0x10e1c68a3c8083 0x28f202dc4b31565))) (q (q (w 0x250446d405d8c1e 0x1861d387a480bf 0x17c2031c87311a5 0x191445540658916) (w 0x31ea034c8390fb2 0x1c04210406d8962 0x1be3a186f70aba 0x73414b407d8e22)) (q (w 0xe341e74081839e 0x27655f80da810f 0x1052051c6cb0409 0x11741b440ad8426) (w 0xd2c0d840af8f66 0x64c29280ae8167 0x1f4a057c56713ba 0x226c5f940b580d6)))) (q (q (q (w 0x2e60798212816f 0x1852003c0070e69 0x1bdc49287630666 0xe3405c89330d6a) (w 0x2e9c44a40b98282 0x1b9a05fc8a911b2 0x2552060c2d30a92 0x2f4c64640d18eb2)) (q (w 0x159c3a980ae81b7 0x2aac4aa40af8282 0x634007895481bf 0x214445480d101be) (w 0xe344ae40d1915e 0x186206fc54d0e16 0x102a070c5910b26 0x1712071c4790a5e))) (q (q (w 0xd0c34b80e78ae6 0x12c436a40e981c6 0x29c0d040eb849a 0xacc05140a79a26) (w 0x1662076c389070e 0xabc1598091012a 0x296207fc59d091e 0xe2c1e18a431cce)) (q (w 0xa9a08ec70f1026 0x3a091c0970556 0x49e42f88e917a2 0x4be2c8859315e9) (w 0x1712076c0ed100d 0x38c57d84d909d6 0xe2c1898b34826f 0x50e2ae87010266)))))) (q (q (q (q (q (w 0x15ba0a2ced712a9 0x52e20a80970556 0x56e0ec81db0591 0x28420b8c0fd0329) (w 0x7c2e84175839a 0x25c007401f891e 0x240443a88d902f7 0x214476b800e82fb)) (q (w 0x1054388817f915e 0x14e40f841818c12 0x340c041838a6e 0xcf406641818c0e) (w 0x105406a87b6819b 0x61e2f08ae8830b 0x1aca0c4c38b0c7d 0x6862718a3903e6))) (q (q (w 0x5042b088dd0d1d 0x158404881928347 0x290c1c3868f0aaa 0x18415782b301fa) (w 0x494452859d01fe 0x240446c817d082a 0x159c4ee88b910ea 0x185a030c54d0d3e)) (q (w 0x34841ec412588f6 0xcf43c580ec82fb 0x21a444f82cb008a 0x26e42ae870111ea) (w 0xa7c24140ed8062 0x118420a861d0bca 0x1df4466812708be 0x1d8a0d6c0850aba)))) (q (q (q (w 0x1bd44e089db0c4a 0x6be1c687010e06 0x13ac27885fb0cc5 0x1ab43be879d0f52) (w 0x22cc2de86430aba 0x6c645788511172 0x1c4420a860b00c1 0x184388818480c3)) (q (w 0x6d62ec81810362 0x226c42684f10bf5 0x1ea4296833d0d5a 0x26a452180ed0efa) (w 0x6d4321838d0aba 0x17640c081b100c2 0x2fec74e87fc80c3 0xacc19983450696))) (q (q (w 0x166c52188990d3e 0x16f41c685cb0a9a 0x23cc4768c650c86 0x176403088ad11d2) (w 0x2bc42a340618302 0x2a040dac48d0bde 0x240443a8909121a 0x6f62ae87a90efa)) (q (w 0x19f429a886d07ed 0x8940de864318da 0x1ea41c6859b169e 0x6040d8855d0e02) (w 0x130c04d41b180c2 0x107c3d88225087a 0x1dc452186d318da 0x1c043ce87a90ec2))))) (q (q (q (q (w 0x1d0c1c6859b0d06 0x23b4321855d0062 0x22b442f88e911e6 0x1840d88a0b11de) (w 0x1ac3f040618302 0x62421589888137 0x3aa0d8c56713ba 0x99c0278019059e)) (q (w 0x262479481cf0516 0x159c4ee81890a86 0xdc2075c54d0d3e 0x168a0dec8b90e22) (w 0x191c26c85bf07de 0x28a4585848d087a 0x6f448685ef0afa 0x28844af8775044a))) (q (q (w 0xe342b4859b1486 0x240443a89091172 0x27f452a8a56837b 0x2fc427183d10946) (w 0xccc5a0827f0216 0x1e743b0878f0cc6 0x22cc2ae80310b7a 0x3a745fd41ef8c86)) (q (w 0x3ac0e481690e22 0xccc112854d0d3e 0x164c5218345067a 0xe342ae87a90cfa) (w 0x17bc2cd81bd0c86 0x1ea41a5867d02a6 0xe34321855d1486 0x60403081bd03de)))) (q (q (q (w 0x31c163859680c3 0x266a075c5d10dae 0x43c3db41bd83f2 0x16620f8c99103df) (w 0x167404882b3055e 0x156433481d883eb 0x7e6079819083b3 0x7ee35b851f0921)) (q (w 0xbc415782b30005 0x1c043b18c3f1c0a 0xf6c35a89230dee 0x5041c689251266) (w 0x8164ee86fa8007 0x3cc1028e6106e1 0x24042ec830f0006 0x22e44738141071a))) (q (q (w 0xc4c521400380c2 0x180c46c4205914a 0x239c0a082050006 0x12e2001c8b9071a) (w 0x8163db8137002e 0x86e22c817f06e1 0x7042bc815d00d1 0x1fec02f810b14c6)) (q (w 0x290c3a5834b040a 0x4e442d88dd0aba 0x86c1c68141027a 0x8163c08459004a) (w 0x81410dc60314b5 0x88e3ac8370840b 0x88a04fc09f0829 0x6040308003040a))))))) (q (q (q (q (q (q (w 0x8a630188a88447 0x8a4119c38d0371 0xc0c082050446 0x19dc092420580c2) (w 0x3b4c2de8bbf0c96 0x114636879d0efa 0x21444578807067a 0x1c045508ba71166)) (q (w 0x1a3a092c21b0aba 0x201c2aa839b0566 0x22bc4288891008a 0x86e2ae870118da) (w 0x2e9c3a78349016d 0x86c1c6859b169e 0x31b42ec87590122 0x64c2e8855d0e02))) (q (q (w 0x159c4ee8003024a 0x2fa001c181040a 0x157438080030c06 0xe6c4974003840a) (w 0xabc1598c48816f 0x5fc2f78d1b154a 0x22d445988af08b2 0x15743808c6d0efa)) (q (w 0x496455813f1172 0x17bc68d82b50169 0x49452d83a300be 0x22d445988b90f02) (w 0x1a092c55d0efa 0x34a4110844d0a52 0x643a980910822 0x17442b389dd0326)))) (q (q (q (w 0x182c68e8414800f 0x49400388a90bde 0x22ac45a855d0efa 0x60442888b91166) (w 0x1a2092c0610006 0x704094812d0796 0x1b420a40698f02 0x17c3db84ff002e)) (q (w 0xd2c3fd810b00d2 0x166c5218333068a 0x4e4473885b11ba 0x6e41c68141027a) (w 0x1a60c08125071a 0x1b619f86910631 0x155416a81bd0d1d 0x4fc09d806d01fa))) (q (q (w 0x46292801080db 0x22b40e081a700cd 0x3e405f87f50022 0x1b42e8800701e6) (w 0x31b44038a910736 0x22cc45588911682 0x26e445788511172 0x1574380816b0062)) (q (w 0x18403480030302 0x2a840a08ba8800f 0x16e4080889680cf 0x744063804f0032) (w 0x1d3c0c989d50626 0x19c13785d10dae 0xe345a78a590226 0x5ac2b389dd000e))))) (q (q (q (q (w 0x1a4001855d0e02 0x9fc29d8c968007 0x26440f8810b115a 0xc09888b90142) (w 0xe3a003c18100c2 0x23c2a484dd18f6 0x19e2ae870118da 0x18400382d70ba1)) (q (w 0x10bc33a40078006 0x1a6414877b0a7a 0x1a40f883cd0725 0x1fa4050810b021e) (w 0x4c425a89e11322 0x16542c9867c80d3 0x604099806880db 0x1c1c6800300c2))) (q (q (w 0x124428f867e80d3 0xb2431d85870c82 0x1bdc4ed836f0582 0xb5c0c840bf896a) (w 0x1a41c680bf0d6a 0xc0308181000e 0x123c0658562800f 0x21442a781610a96)) (q (w 0x1a645480f31122 0xf4438089210f09 0x14ec5488861100e 0x161c1dc82d100d2) (w 0x264405084450af6 0x13f40c084b501b2 0x224445c80610006 0x174409880071682)))) (q (q (q (w 0x1a6001806105ae 0x264408481050ef5 0x2e9c2c38e6b1572 0x290c06b80d90286) (w 0x29642ae8701071a 0x1c034838d1486 0xe0c080610006 0xa003ca8500f5)) (q (w 0xe345854003801a 0x1f6428387d680c3 0x1df430e82b5141a 0x2042b740698aba) (w 0x640fa40818dc2 0x236c44c80ff0472 0x22b442f88e9119a 0x32e569812e817f))) (q (q (w 0x2f4c1c681af12b9 0x285424080f99152 0x25744fb84148203 0x233446d838d0172) (w 0xacc1da4105915a 0x1d54304814a8213 0x214445585250816 0xaac4d84113915e)) (q (w 0x65205cc0b9082a 0x4f428480f7012a 0x4940fc8212824b 0x216c61e87fb0ae6) (w 0xfcc2a3412591ba 0xaac2c68967171e 0x102c0718125082a 0x248c4f489ad128a)))))) (q (q (q (q (q (w 0xe344ae87010e12 0x44c05c885b11ba 0x2e407c88ca8173 0x1d8a05cc1050202) (w 0x120434f88a90596 0x3e63b48a150a9a 0x2912080c5c71155 0x3cc3a584e31382)) (q (w 0x5042928e470816 0x3f419a81a2820b 0x3fc52182b3055e 0x216c44b87970b3a) (w 0x404065838d020a 0x44c08288ca8227 0x2e405f80f90202 0x120445440b98006))) (q (q (w 0xfe43e1856a81f3 0x41638683c107e2 0x285407c80af01b5 0x36e19c8108815f) (w 0x171a084c09502e1 0x21c47140af815e 0x216c00186590c02 0x2e405788ab11ba)) (q (w 0x49604388ee8227 0x22b442f88e90c02 0xc32c80b90226 0x44e1a882d88173) (w 0x4a609e81390a21 0x42096c0f90b8d 0x7a096c12d0282 0x13ec20e83f109de)))) (q (q (q (w 0x1ce409e813901d2 0x4140dc82b3055e 0xe342cd8b4f01c6 0x131446e885b0cb2) (w 0x159c39785f10f66 0x1df43a587010bb2 0x16ec619401f8aba 0xe343188b0b169e)) (q (w 0x1c0400f88e3027b 0x238450a88cb0aba 0xc05c812d1156 0x1af449d8194803f) (w 0x2e63a589e90eaa 0x7c02f82331159 0x1d8c15980ce803f 0xccc12186f71772))) (q (q (w 0x24941ed82ad0d6a 0x17e1c6830f1266 0x254a067c0f90201 0x3f439780f303ea) (w 0x232c44b856701fe 0x2bc42d88dd142a 0x7c05f801f019e 0x2e742b78788803f)) (q (w 0x22bc30484150556 0x180445a814510a2 0x12e2057c0df01f2 0x174404a85cd03ee) (w 0x10f42b980f7032a 0x181427988b51802 0x11c42987f50096 0x21444578f3101aa))))) (q (q (q (q (w 0x277407c85f10f66 0x1dc4018878f0ace 0xc0bf8743082a 0x33e1aa8a0e817f) (w 0x37e2ae874b0d6d 0x13cc2cd8bbf0a8d 0x4f4436880518f2 0x1204439812f008e)) (q (w 0x37c2ae877d0e02 0x2bc05f8f310c0a 0x1052023c003003e 0x2bc05f80470246) (w 0x2f1c1954047803e 0x128c31682c106ce 0x123c0c980f309c6 0xc43c7856713ba))) (q (q (w 0x6e409c85b8817f 0x2fc00d838d0c8a 0x12c30288d50afa 0x234c14380d510b2) (w 0x12e79888571152 0x10fc0ee80f50ba1 0x23c1a383870712 0x2943ca87f90126)) (q (w 0x12c20a8947001e 0x215c467801f0006 0x11c454855d0e02 0x24440ec4047815e) (w 0xb244168d50817f 0x153c05d86050b0e 0x130428b8991088a 0x297c1b740bb896a)))) (q (q (q (w 0x145c16086410262 0x2fa06fc5590c6e 0x1adc0fd851f0b0e 0x11c0578877096a) (w 0x2fe2ae874b003e 0x3bb207ac73f0321 0x216435a8ab913b6 0x3cc087851f032a)) (q (w 0x4c466489910142 0x10542c582c881ef 0x1c041b78e050582 0x64c35a89230dee) (w 0x3de454838d01ee 0x22a409880bb0731 0xb0428f8a608177 0x24742ac80df0c82))) (q (q (w 0x3e625a85871d8e 0x105474d89dd01e9 0x3dc05d80f90c0a 0xc25a8877071a) (w 0x2bc02380bf1152 0x2ecc33e4047803e 0x181473d838d169e 0x23a442f817b082a)) (q (w 0x15743d48701119a 0x11e0018047115a 0x64a037c8f900dd 0x277408481f50a12) (w 0x128c5dd40af8ace 0x1d9a05dcb1d1476 0x17dc35b83f90a5a 0x1a6c05c802113ce))))))))) (q (q (q (q (q (q (q (q (w 0xe3404b8c070556 0x2244426876912aa 0x11c2cf8659112a 0x4f403740218006) (w 0x12042ae870102f6 0x1bb443640b98196 0x2e405fc1cf03a6 0xc01080d10c02)) (q (w 0xcd42e1813c8173 0x32342cd8b4f0a5a 0x233c454885700fa 0x842ae87010172) (w 0x4c405340218006 0x13ec16383ed0dae 0x1ce407488a1069a 0x204c28f82af0de6))) (q (q (w 0x14b40828225027a 0x103c646859b01c6 0xba45a58769071a 0x225444d8891109a) (w 0x1d2c38084fd0cb2 0x159c397855d0efa 0x131402e85ac814f 0xfb45de87a080bb)) (q (w 0x38c06d86b700ba 0x1964457885108fe 0x29c2ae874b0e02 0x1c0409e807c8173) (w 0x2e424080cb0aba 0x36c0da40b9814e 0x215c03e8c8d0b36 0x2e446988cf1152)))) (q (q (q (w 0x15743be8701014e 0x7c0018021014f 0x20640134021808e 0x2b9450a4027896a) (w 0x121c27a40b985ca 0x34600888e08197 0x151c35b8b170131 0x26625084b90d46)) (q (w 0x264028804f0bc5 0x17bc0088af111ba 0x1dc42ae877d0e96 0x159c4ee81930e86) (w 0x123c00e89fc80a3 0xc43b080fd0402 0x3d600888ca803b 0x64a032c4f100c9))) (q (q (w 0x277406382f30182 0x159c51b89d50ba2 0x3ec27483d88183 0xb1420140f781fa) (w 0x123c18e8093059a 0xb5207cc0311372 0x24c18e831b05e2 0x304a026c04d03fa)) (q (w 0x1d1402982670962 0x3ec07e818d0dba 0x64c02a80aa80a7 0x16400340558122) (w 0x652003c07b07ba 0x1af43788191009a 0x33244458edc809b 0x1662b389dd0ba2))))) (q (q (q (q (w 0x2c52048c4b30a2d 0x12dc23640ab957e 0x19042518a9881ff 0x281c080c6290c5a) (w 0x1e3c41988410596 0x1b1c2b641058062 0x26b40fd4123885a 0x4e62e38896825b)) (q (w 0x18b42518dc11601 0x83209ec0310f1e 0x281c1658dcd01e6 0x1e3c3b0854d0de2) (w 0x121431841458062 0x118a0a5c8a90fa6 0x104451385a1090a 0x22a445a814b0fa6))) (q (q (w 0x82420a414b9156 0x5ae12e841482c3 0x10520b8c2110829 0x96c20a41918416) (w 0x69e143860c8347 0x8620d7c2990829 0x162c20a41b5850e 0x6f614388808373)) (q (w 0x10520e9c8c70829 0x342c20a41f199c2 0x7de483841483eb 0x10520fcccef0829) (w 0x6ac20a41fb9b2e 0x81610b84148357 0x1052104c2870809 0x260c20a420b94ba)))) (q (q (q (w 0x84e14284148423 0x105210bcac10829 0xa1c2ee4219877e 0x88e14383588437) (w 0x10520bcc1790829 0x6ec20a422591fa 0x8a61ef84148377 0x1052067c0cf0829)) (q (w 0x12c20a40d581aa 0x1e53180068097 0x19cc33784cb1a95 0x25d402784708467) (w 0x8d642888b30e8a 0x8de2ca858f0c51 0x1e5406d83350469 0x1c0445780a50556))) (q (q (w 0x8d62a686e10aba 0x2c2119c3330465 0x2c62bb857510de 0x1fd415a81c50fa5) (w 0x1bbc5488a3d125e 0x8fe51e81528473 0x17641b887110469 0x2ac41d4235801a)) (q (w 0x91638888328487 0xe1c10f81cd0145 0x290c54d8bc30712 0x1e3c11b854d0de2) (w 0x8d2051c2cb0062 0x84419421f8c02 0x9363838235915a 0x1c9c26c83f10ad5)))))) (q (q (q (q (q (w 0x2e0c2de814484a3 0xc42388411066 0x4120a2c21f061e 0x28d2082c145043e) (w 0x2bc316840d0986 0x23345058c3b0d02 0x29c0a1885f1cf6 0x13f43a18771061e)) (q (w 0xc43c782cb046e 0x16fc02e40a7843e 0x323443980db01c6 0x20ec41588371736) (w 0x1d2c38080a71082 0x51432c855d0efa 0xc43c782cb046e 0x934037821f049a))) (q (q (w 0x412053c21f0d52 0x3405386a9003e 0x2be0768908814f 0x3122076c3971b1d) (w 0x290c4978335055e 0x244c39e805701da 0x22cc60088b501b6 0x1dc42ae8701115e)) (q (w 0x208a082c21f0e86 0xcec0a188030912 0x54a0a2c0a31082 0x27c412b424d8086) (w 0x12241b58a911486 0x94e2ae8701061e 0x93212ac003149d 0x15f4314864104a6)))) (q (q (q (w 0x51416580310f1e 0x41410f806f014e 0x28c11980ae849b 0x1e3c165830f0afa) (w 0xe341f340af8062 0x1bc05781008467 0x95416580310f1e 0x1e3c03780af0c52)) (q (w 0x414165821f0062 0x221c51d4101849a 0x18a412a86290c82 0xc43c781450afa) (w 0x29c08082cb00de 0x952053c105043e 0x18a425186411532 0xc43c780af0c5a))) (q (q (w 0x87c053806f0596 0x22a2053c00d020a 0x118423b808508ea 0x2e7454583d10812) (w 0x22d40fe86fd0e7a 0x15743be88b31802 0xc43b0854d0dc2 0x29c10f87430ee2)) (q (w 0x2bc38880a6815f 0xf9411a40a7801a 0x6045c140af814e 0x4062cf80a3061e) (w 0x147c2a08a911451 0x15dc2ba87d302ba 0xf94454823916ee 0x22d42f7855d0efa))))) (q (q (q (q (w 0x2a443294105843e 0xcec3fa84890cde 0x41405741458666 0x182057c0a71066) (w 0x28c199866f0c82 0x167c057806f0202 0x186006821f014e 0x2662037c1cf02e9)) (q (w 0x149a051c5ef0736 0x8dc03e40a78556 0x2cfc018878f0596 0x153434f80af0596) (w 0x20ca030c00d00c2 0x131c327407d8006 0x18c2057c7b5126e 0x183c24585f107f2))) (q (q (w 0xe5c5c28799015e 0x22b403e8659079e 0x2a4203ec8af10a2 0x11440382b5016a) (w 0x1c0406d807d1172 0x2be10f88b50aba 0x1f4c0a581450721 0x17bc187806b01b2)) (q (w 0x1ea445a85670e5e 0x1843a187710aba 0x1f4459821f0b0e 0x2a442ae870101b6) (w 0x21440578659079e 0x87c45a8061115e 0x1f441981051066 0x1c0406d88b500c2)))) (q (q (q (w 0x151203ec21f0aba 0x1df44cc40af81f6 0x1e542ae83350736 0x2d63c582ab014a) (w 0x1ea430784f5126d 0x157424584870672 0xaac38280a50f2a 0x119206cc5ef0f16)) (q (w 0x2ddc04684850bb6 0x3403e408d8546 0x1c040668b4e80fb 0x33603e821f0aba) (w 0xf542d34101801a 0x1c430889050402 0x21c296876d0c3e 0x2fc64682af0bf2))) (q (q (w 0xc43b0854d0d3e 0x1ea41c6806d0b36 0x1c045a78339066a 0xc4472640718aba) (w 0xe54308875b120a 0x1c42fc8bbf010e 0x1d842a6869f017e 0xe34036859b0062)) (q (w 0x1c045a783350f52 0x87c03e80610aba 0x3b1a038c1010cb2 0x184c2f8860704a2) (w 0x21c29685250a5e 0x2fc64685f9177e 0x159c397859b0cb2 0xe342ae87a900da))))))) (q (q (q (q (q (q (w 0x87c0308a43066a 0x1f41c680710202 0x217c474812480e3 0x87c03e806100e2) (w 0x1f2038c1010cb2 0x1c600680710e22 0x21a05fc4891719 0x2fc412881f101a)) (q (w 0x1c403e80610286 0x1c610f80cd0cb2 0x210c415883d010d 0x20143f68086817f) (w 0x1c41c6804300da 0x196405f855d0f52 0x87c030807d019a 0xa844ba4043801a))) (q (q (w 0xa9458c40618482 0x2a6c18b831b072e 0x1bc42ae87010762 0x2f8c075406d8a9a) (w 0x2b7457880ca80e3 0x22ac2f785250b8e 0x22bc45a88b3115a 0x1f62ae87a90efa)) (q (w 0x99c15982f10361 0x62449786d71486 0x202a043c1330716 0x2f345d240bf8912) (w 0x45438840cb8b7a 0x33635480431122 0x3435480030489 0x40623b853281d7)))) (q (q (q (w 0x416052832d1421 0x24bc3e98a411521 0x20cc155854d0bfe 0x4963548851115e) (w 0x244c06180930805 0x3004429800f17c6 0x1d8445788b51166 0x2943ca82f70062)) (q (w 0x1b8403787110d52 0x1aa412286a90a9a 0x40668c250c06 0x77432384c88287) (w 0x9043608af1090e 0x1e5417b8be30a4a 0x22ac48985ef173a 0x22d44598c01014a))) (q (q (w 0x1d84388806f115e 0xc4632877d0dc2 0x1aa4301855d0a9a 0xe2409441438286) (w 0x91c060872d070e 0x72c38c82ab0f2a 0x12ec3cd88530e4a 0x1aa461280430002)) (q (w 0x196403e40c18b0e 0x1aa4060871101d6 0x30627a830880fb 0x122c24389ad13b6) (w 0x18642e487870efe 0x1ea422180c081d7 0x1f406640c18e96 0x1aa412281430c06))))) (q (q (q (q (w 0x28e17b80a280fb 0x49203ec3e500f9 0x1f6006807d078e 0x7a066c7330ae1) (w 0x226200fc83101ae 0x1f402188310042 0x1f4021801e8043 0x49665e8440803f)) (q (w 0x1204094c2ab08a9 0xdc4023883b106e 0x20e20a1c02100fa 0x30fc4d88709025a) (w 0x20dc41d84810556 0x50c00f80471066 0x612096c07d06e2 0x13620a1c84712aa))) (q (q (w 0x2ec1f685ad161e 0x20ac4208a07087a 0x1c0432c8843107a 0x1e344aa84c50aba) (w 0x21cc3d984550ee2 0x1f441b84810e86 0x11c41d82350286 0x4a4096802100fa)) (q (w 0x11c41b883b0902 0x11a010c07d0042 0x11e010801f00fa 0x4c477c80ad0b0d) (w 0x12d4050866901be 0x325428f84e5071a 0x20ec4218d01071a 0x4b40238833106e)))) (q (q (q (w 0x7e010801f00fa 0x7e00f80470489 0xaac0528a9d185d 0xce01984e68043) (w 0x204c3d4851f1ad5 0x5a4452855d023a 0x11e00f80431122 0x11c2b4895f0341)) (q (w 0x2b60018841108e 0x2cc06fc06b1015 0x30a43e480ad1ada 0x15742de87010efa) (w 0x21044238833106e 0x11c001807d003e 0x257c2be8070808f 0x21c0998b350716))) (q (q (w 0x157440985690e02 0x226c4188169113e 0x1c60218891109a 0x138c4bf84ad0fe1) (w 0x15c428f8258815b 0x1ac05d88150936 0xdc43e988b51802 0x1af441988a91116)) (q (w 0x1e3c2ae87a90a9a 0x33c05680f30062 0x7c03e804700e2 0x1f40258836823b) (w 0x210c04388248097 0x126c066408791f2 0x1ac043857d0176 0x15743d4854d0e16)))))) (q (q (q (q (q (w 0x1f8a043c0310f1e 0x15c2066c8431116 0xc43c780bb10de 0x14ec02c82328253) (w 0x21c066857d0252 0x1c2c35e811d0096 0x33c05680f30a9a 0x7c03e807106e2)) (q (w 0x26c50d404b808e 0x234c42085d10ede 0x3cc025801f00fa 0x11c03880cf015a) (w 0x29fc20d404b803e 0x35406784e312fe 0x7c03e804700e2 0x17a441c40598096))) (q (q (w 0x21e3dc88331016 0x2ab448a8d4b0fe1 0x1f400f808700d6 0x1d4c02c80f3021a) (w 0x159c3d486bd0d3e 0x11c038855d0a9a 0x1fc2023c04b003e 0x10c06b404b92fe)) (q (w 0x42c371858280b3 0x16400188331322 0xc843394071808e 0x264425a82c91a96) (w 0x11c02c80710372 0x940d4405980fa 0x24c43e8807188de 0xc55088130716)))) (q (q (q (w 0x22444188169112a 0x11c03e801f0086 0x2cc0a9404380b2 0x940358e671016) (w 0x1534385883300fa 0x26e5398746810f 0x288461480870f91 0x211c41b85690b7a)) (q (w 0x11c03e801f0006 0x22c394408780b2 0x22ac3e988b5056a 0x22e03e88331152) (w 0x2b63eb898f11a9 0x10443a9803b00bd 0x1f743f1814114ea 0xee1c687c90fb2))) (q (q (w 0x263c61f8b471085 0x22c056803b056a 0x15c415884d70946 0xdc403e802500e2) (w 0x10c02c8047003e 0xa021c0870077 0xe02188410076 0xee03e817f1065)) (q (w 0x32e401d82a70465 0xc00f806b0556 0x7e03e855d0e02 0x4641c5817b1015) (w 0xec155879501c2 0x28844e6801f00de 0xe001807d0ad2 0x7e25a84d70ae1))))) (q (q (q (q (w 0xea001c9550005 0xe00182ab0b36 0xee0838171065d 0x39a001c00d0005) (w 0x1edc4e4404381c6 0x1661b18002808f 0x32b202fc9131211 0x22844868d7114a2)) (q (w 0x234a03ec55d0f3a 0x183a043c913081e 0x14d444f88f501b6 0x1c04032891317b2) (w 0x128c21d855d0f52 0x21c0e4815119da 0x1f402f80310f1e 0x39ec57040878006))) (q (q (w 0x34043408b91da 0x68c354807d0116 0x722043c003047a 0xe141c08151073a) (w 0xc03e80870a6a 0x54420781c8815b 0x86405488d911e6 0x1aa40018087015a)) (q (w 0x103c411408786e2 0x33b2054c91311a6 0x31f41c181d3158a 0x22c47740ad8006) (w 0x2ce16f80028117 0xa066c39f0005 0x1f9400140cf82d6 0x41e0aa800281ab)))) (q (q (q (w 0xa08cc1510005 0x534001411d86f2 0x4b60a480028253 0xa099c37d0005) (w 0xdfc00141418702 0x5161c180028287 0x93a0a4c37b0005 0x164125414b80b2)) (q (w 0x5461718002829b 0xa01fc03f0005 0xb8400141558346 0x5d61ba800282d7) (w 0x26fa0bfc3a10005 0x287c001418180b2 0x6263ff8002830b 0xa0d0c8110005))) (q (q (w 0x6f400141a39836 0x6c664780028353 0xa0decb5f0005 0x74c00141cb916e) (w 0x80602c850e83a7 0xa10fc90f0005 0x3674001418f831e 0x8d64b280028467)) (q (w 0xa11bc0591891 0x25b4001423992d2 0x91e02c8e26848b 0xa125cdbb0005) (w 0x12ac001424d8522 0x94614d8002849f 0xa0b7c16f0005 0x2dcc00141ab8356)))))))) (q (q (q (q (q (w 0x9566cd800284a7 0xa12bcc4d0005 0x82c0014259950e 0x96e3b580028417) (w 0xa12ec2630005 0x2c7c001425f9546 0x81e103800284c7 0xa108c2110005)) (q (w 0x1e4001422b8456 0x9be364800280f3 0xa138c65b0005 0x2c4400142759562) (w 0xb6016800284ef 0xa109c2130005 0x85c0014279954e 0x89e1138002842f))) (q (q (w 0xa10cc2190005 0x5e4001421b8436 0x9f602c89c282f3 0xa112c2250005) (w 0x14001427f9e32 0x65e0cb8002800b 0xa0d2c1a50005 0x1640c542298452)) (q (w 0xe1ae80028317 0x1a42029c05900a5 0x164026428180b2 0x3b602c80ec809b) (w 0x235a02cc05900d9 0x209402e825507a6 0x120428f853101c6 0x23e406d88730d6e)))) (q (q (q (w 0x23bc43688d5120a 0x15743a587011142 0x19641b885691366 0x952036c6a9010e) (w 0x178c35b84090a3e 0x1d2c05485ef15d2 0x2a62b487750aba 0x8f41b8806d0116)) (q (w 0x24ba036c00d0d52 0x18b2045c26704d2 0x3ec06380c91812 0x13c045820084ab) (w 0x31453c80ba8117 0x1e3c44c8a0b1392 0x103c46a40bb8062 0x22c05440c5904a))) (q (q (w 0x41c08c80bb018a 0x1af40c98019193e 0x4c42e882550a9a 0x22e018878f015a) (w 0x464045809d1075 0x21c03686a9015a 0x2432036c00d06e2 0x4743d7408788d6)) (q (w 0x554354808b8592 0x27603683710b0e 0x55c4468b250cc1 0x20bc33440a9896a) (w 0x247425a80a90cae 0xffc22540a9911a 0x5fc0b9886101de 0x444185803500f6))))) (q (q (q (q (w 0x264405084450012 0x2625a81410f5e 0x24083891101a9 0xb2444680a900b6) (w 0x1b41b8858702ae 0xc9a01ac6a9013a 0x290c28e8333002a 0x2c040f983850812)) (q (w 0x24a450584470286 0x40c13f8c9f11de 0x11641038c2502f2 0x18a00ac155047a) (w 0x18b41a9857d1256 0x128c19782c1031e 0xfc67681f9021e 0x1e3c081817102aa))) (q (q (w 0x4740fc406d8062 0x128c657890c813b 0x554676806d03f2 0x274018878f0206) (w 0x5542c3808b0206 0xb0408e813c80db 0x282c22381f3040a 0x22c4778155047a)) (q (w 0x161c00a806d1252 0x560aa803506e2 0xe140f78bc7065d 0x1b62036c2190282) (w 0x1af4042809f0326 0x2fa40a7408b8a9a 0x1574380808b8116 0x2741998da2813b)))) (q (q (q (w 0x40c0b8806d0262 0xf440d6851280db 0x282c0af8b4503e6 0x23cc47688ef1252) (w 0x257c3ba806d1076 0x544164406d8ad2 0x161c00a86a900da 0x8aa00ac371006a)) (q (w 0x672036c35502c2 0xfc00281790226 0xd400a809f80da 0x1c843e68e848177) (w 0x84464f838503f2 0xd405d8133028a 0x3be4e3822a818b 0x5041c28a430666))) (q (q (w 0x5c4199808a8223 0x4c4083827f0416 0x2ec2ae87010222 0xd400a80c500f2) (w 0x3160b881ba8117 0x26044e487db032e 0x5141088131193e 0x9fc06287da8223)) (q (w 0x89c09881071302 0x1ea43ba8111031e 0x23bc505855d0ad2 0xdc4045883b119a) (w 0x5405d86a900da 0x8b806a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14698537099),(1,103366442541170),(2,1121496924073320583),(3,113813144911986),(4,22747228723079797425378802506495577448871864975474),(6,33),(7,3689560502618242146318),(8,436899193781739546),(9,579418202529857622785921572895),(10,9150621011634232344608),(13,517972787932028935),(14,4464575966838048153607),(15,8486515704783529689202),(16,136894566752288),(17,7261360160768999016160686343028808),(18,121510666289266),(19,1121523315909550194),(21,409845160357314579),(22,100614911615090),(23,2028466281170160629202035841130502),(24,420),(25,101167351906439),(26,1035951074295857198),(27,10551893420373096783894),(29,828762947018874926),(31,11611234350),(32,1657403834957946910),(33,123323420558933361697226777),(34,66524144861216),(35,69521499593425204844478585),(36,515043508537341656271311437958),(37,9187514493181159981171),(38,1072090532207275337998464704534),(40,296744004468830326837507611837310452252678),(41,262474420197709230964178378775),(42,100955857912324294663462923),(44,2312442299751138332531257260654624),(45,1121520566727778418),(46,163352153439621789213753936823632271786016),(47,9150620954452648878122),(48,11142315362309238022189),(49,8486430071511235362848),(50,66526963638304),(51,2454419164255842100553733996929030),(52,70730204155692639140315206),(53,15100780689),(54,136901479964718),(55,20267261987),(56,75264118786714349270605938),(58,1121522765146996920),(59,8634062628074497925258),(60,136901480046743),(61,14228750536),(62,9150639029328794247274),(64,130869909538296972857040910),(67,13356559730724217372714),(69,8486511200627165872160),(70,111233499189733038693408785),(72,990912328840200306),(76,479134189942200676828613319024984440520710),(77,123705326968862),(78,51385472260670950604013594),(79,136901479981102),(80,120960977158258),(81,911160140636690953675762696226),(82,3758481440),(83,96723216208173269390843936),(84,9150639027132254568562),(85,8265123242996853375006),(86,579422134675060176569446064174),(87,27586958524918756138235790225135642005888464773126),(88,1121522766153252979),(89,12148170866),(90,3984956117322979098656),(91,3221594144),(92,12987489725866499047456),(93,8486511200630923968544),(95,1013423725879738396),(96,68457675954358579298978949427441827872),(101,13577857559735992901662),(102,12685058205),(103,15771983918),(104,69521277867677805363585050),(105,116560246309013),(106,98415552807026),(107,120408737988662),(108,282282671412527088152913133600),(109,175925551767584),(110,134150821666930),(111,123704789155868),(112,24696889392),(113,1585320400450592800),(114,10183021592041931055122),(115,1010265461218782099026634604569),(116,58488060295680909584238072413102014489),(117,2434171435411992020351961683853344),(118,3689623559610833371146),(119,9187514477789004062835),(122,65894057664447705312911386),(123,193140409412957761349448032266),(124,156547669236452464418905822690118446866454),(127,14698094739),(128,932323193627697223),(129,1117019163707097185),(130,91280651690958680584699936),(131,14698111115),(132,10551893424771143294983),(138,12214255649),(140,14698127515),(141,247613398103517339262421909510),(142,12013887643),(143,10551947481160811274251),(145,3724370105957341653705348326808291138479931464),(146,360331404053307415),(147,8265069139324829958175),(148,10537361547),(150,10537361555),(151,202316918300751),(153,12617924778),(154,409870999954382877),(155,123323420653510604347793440),(156,8043600124601229033504),(160,12617859226),(161,12617924762),(162,11946770586),(163,1053962164874338334),(164,103366039781530),(165,1342130966025822218),(166,1342097980676988938),(167,792727004046802990),(168,12282388594),(169,15100739608),(170,11476754478),(173,986368592005087346),(174,123709286916241),(175,13208413755560050876454),(176,100616656707630),(178,1013431426220671090),(180,123707273224246),(181,12282388627),(183,103366375071858),(184,100616522227758),(186,12685041835),(187,111230326043575214477525039),(188,94018043166766),(189,3689704624953277808671),(190,2028434100774579986650773856731142),(191,12684992669),(192,86322065752154),(193,1040455223813562482),(194,101167351931027),(195,579425459663894030720105799722),(196,124258908299378),(197,7342497225312352008637223834566662),(199,100617327837352),(200,92919940833326),(201,1288047087694594062),(202,1288047087694561294),(205,7859263322892843270280),(206,98967590625448),(208,100616455241842),(209,129205234016395),(210,100616723734642),(211,128658297176111),(212,8486331036854419079215),(213,846769099258085422),(215,11879669806),(216,12617859219),(217,1117005965138223182),(218,1035920284480225327),(219,10201727009),(220,1859630),(221,6383339152709354840110),(222,120410617757835),(228,136349911769116),(229,136904365744242),(233,819739803905843246),(234,91819019944070),(235,94018043199622),(236,579424250811919991410277793906),(237,124804368777350),(238,14905419600110310195234),(239,92918531571846),(240,95117554827398),(241,99515601338502),(244,157240565883023),(245,247724370401951767),(246,1441237645819904030),(247,1035928529743585377),(248,55919534564746432043073582),(250,765704855117422638),(251,134152364900398),(252,100617260425262),(253,100062873436206),(255,30512035821975053840924863109280808301809214152731),(256,1697298636805591089158),(257,86446682532540587306115098),(258,6752310065730753216558),(259,12281856078),(260,126456119320623),(261,828762946817572910),(262,916183833466578105988018880562),(263,62871559003791606865297543),(264,120408469757998),(265,79717680291870),(267,8670663344861400154158),(268,9150620981943056924718),(269,74962034928262586548764719),(270,123709890977992),(271,1117016964818460786),(272,409868250168680467),(273,1360166255457517582),(274,846761401334513710),(276,8264744890050552504366),(277,136901547188390),(278,128108541313191),(281,129207314825355),(282,134155586691186),(283,30225064158939170161885194),(284,103366375325810),(287,1013393483069055008),(289,1008926177123106846),(290,101167352037490),(291,91284894117780385517895718),(293,12349530259),(294,927827845304074318),(295,127005875036274),(296,124805107114118),(297,98967993155738),(298,916146359717950851494646571027),(299,12282282131),(300,100616723710066),(301,846776797584769139),(302,986388935117963421),(303,103366375194738),(304,8486484175187420495987),(305,12617703571),(306,66196436693304503045455903),(311,100615649935474),(312,846777345394131058),(313,1020099166066955370942114816029),(314,819748601005752435),(315,123155705323613),(316,15167807602),(318,1342132619454013450),(319,100617327558790),(320,282280554353289553171869614098),(324,66524480462880),(347,15089887040847741313058),(349,1035951623313670344),(353,1040453024655581298),(356,124259512238194),(360,1035948325114331290),(365,100617461899378),(371,8486321992267674861610),(373,517972787999858726),(384,127243907139973097386860582),(387,815239503753166984),(416,13873068562593222656030),(432,9150418327108396056727),(437,123709756219537),(440,1925166),(456,3758350353),(457,10201333784),(475,69520835506110756309753871),(487,36271980928027820755796000),(498,1892559),(500,8264961050187745640480),(512,9150512902143968927776),(513,264949393471234821048244518918),(515,6714970653592272502815),(521,1117005969499742240),(523,12765628834200420605963),(524,936862535504150543),(525,69521278336081311319507059),(545,1855536377958367264),(550,1558295504352788506),(563,1504246261309030414),(564,12322888955435275247623),(574,10268860530),(583,17594266599438),(584,129207382007922),(585,1116993323035729950),(588,7600878292668978028559),(591,115460936196248),(595,9150512881256066441231),(596,30239724142617),(599,14295916658),(602,14698569842),(605,1017933924591100018),(614,13355960682153648021583),(617,1747451636638908488),(619,126457931768014),(620,1837523629186318408),(622,1751918947952836614),(630,25841274978329),(634,7707612789455434058513330266013768),(635,14942272545964605792262),(641,2066251526631850164238),(642,3221487645),(645,1053957225595887754),(648,255045873156951779398740230154),(656,1013393482733314071),(661,481935193209544730),(666,66528171876412),(674,411077715827796721407849408258558233034758),(677,30790016974870),(678,432),(684,124258908258418),(685,64078972100324597892792456),(686,413),(691,428),(692,424),(703,1630431714076123171),(704,481935741690437664),(707,15705358563),(708,1008890439305085024),(727,136904701313191),(729,130872971697813208642543630),(739,53332421509152),(744,17594266632214),(746,136355080093896),(747,3689560502618242146321),(755,1117015867520909405),(775,30226724577590380878692386),(787,7416487435122425118868),(793,134704335839346),(795,134155586912370),(796,134155586650226),(798,126039150752886889338339354),(806,8634058124471715577886),(819,544988887131815968),(829,517972787932479526),(835,1116992767172804638),(839,14315123789751604543522),(844,1117016964482875506),(848,3948017612972844769340),(852,1695790),(856,10551785325185745502233),(857,1612371138091737126),(859,1585320401323024416),(862,3547423),(864,7785513052),(871,123708950913169),(872,3186987),(880,3547439),(881,136349642858526),(884,3383607),(888,3547447),(898,7181303856),(901,3547457),(905,1504255607157866510),(911,136904768725107),(912,80273610948638),(919,3514703),(926,199018786078794),(929,416),(930,463901001410535438),(934,1873550777474736160),(936,3984933619667954950176),(937,3514715),(940,355810211233259546),(943,124255217016946),(944,3449191),(946,252227419736555537),(948,927841585306673206),(952,3416427),(954,3481963),(957,1116972981198831736),(961,66527366348848),(965,66524144853024),(967,3449203),(968,10403102867),(970,4026916896),(976,1121522765281165427),(977,481935193209561117),(986,7785504860),(989,10551893412126692425745),(1027,1441218405239021600),(1028,1117016966630621298),(1043,119860996128883),(1058,124259109585010),(1060,9150566911256583331915),(1068,927821796849270862),(1079,136903225057395),(1080,119860794826867),(1081,53332220174368),(1083,12282126450),(1090,30789479899153),(1091,119860660609139),(1093,10551893412126692392977),(1144,9187514477788802637939),(1151,1117016964818419826),(1157,648584874647511056),(1160,14697947250),(1161,63229100089386),(1162,68010121084111809313636467),(1165,196819561537571),(1169,3383583),(1175,4026925088),(1178,109412029908202684592807978),(1188,29319845682374531277381654),(1194,1892398),(1199,3481959),(1210,11142297321521979711530),(1212,120407999996018),(1213,175925618925600),(1218,101167352135703),(1224,14698070130),(1229,1396182408629731366),(1231,136355885252793),(1232,14027399318),(1233,202317388120111),(1237,6752269527285920596103),(1238,3514721),(1242,1121520564311597170),(1243,100063678767134),(1244,3449143),(1245,175925014822941),(1254,3481903),(1259,321),(1261,3416445),(1262,3514655),(1263,1117015865104793657),(1265,824241204979908742),(1274,287),(1276,128653330300989),(1283,1053905541636317214),(1284,8634112118189757710366),(1285,8634112177563386011744),(1288,166029410254886),(1297,123159933321309),(1303,136901480038553),(1309,136905574105288),(1310,32989040082969),(1313,4026990624),(1319,136347294523422),(1321,8043600154838469697559),(1324,136351656902713),(1329,14295416946),(1330,9150638968851158327395),(1335,936862535235256395),(1337,123708548259985),(1340,13490135175),(1341,11031603344631304355874),(1357,3758489632),(1365,355810211233259542),(1374,824244503044833341),(1375,113256207884318),(1384,70729761325728686972256298),(1389,175925618802717),(1390,53332421574688),(1393,63779392602162),(1394,1585320401255989280),(1396,70730646877534465519370282),(1400,1657384043413250121),(1408,58830449360938),(1417,136905573933257),(1425,8634085152673193787434),(1426,1720455),(1430,136904768413865),(1441,123709823361177),(1442,1612355193965133894),(1444,11807033199947459985440),(1446,136901479940249),(1449,12766074726298262585422),(1463,113648177664786774172270688),(1468,932356183070220359),(1470,486432744248049696),(1473,136351656124446),(1474,1842027227269890082),(1477,828762948696621190),(1480,12765628834200219279389),(1482,58830382293040),(1483,15033630753),(1486,202317320814639),(1504,12683968544),(1521,1612345298024603689),(1525,15503401095),(1528,13289054361),(1535,1116993324847669278),(1540,8634112154473641828406),(1541,7822248250200070234248),(1542,136355885252797),(1554,13893034119),(1571,126454307012669),(1573,13873068562588725870622),(1584,1657383493724545103),(1588,29922832695026112912244742),(1590,175929981050912),(1591,1711543786435682336),(1603,7637771781922016583734),(1609,1396146123604959254),(1615,14698111123),(1616,1035941177415876742),(1623,1666430276538884178),(1628,113259361722383),(1654,8634062630277010899082),(1660,1013429777154179228),(1664,15704367134),(1665,15100805201),(1666,115460935975058),(1703,828755250907390087),(1707,927841582420713487),(1725,101167352135833),(1727,409871001766641678),(1773,1053941280395296874),(1776,927840490828922958),(1777,8486430115490425069607),(1780,8265123242997524987979),(1781,1008905284121591904),(1785,69518842685763405895426071),(1788,1035926881885814886),(1789,9150620988537844391975),(1794,175925887361056),(1796,94018513068170),(1807,56825417187140971892138077),(1814,1040432681274515591),(1838,103916131229862),(1842,101167352037399),(1843,123709823328401),(1847,113260167282749),(1853,128657893728352),(1857,1116992772810154000),(1858,828762946549137542),(1871,119857237680263),(1889,1116994424628740273),(1891,128656685768782),(1892,1117005969499996217),(1893,1053962166686457949),(1895,108203104088588605979025455),(1904,981883686357368922),(1909,927827291655610446),(1910,14020579451587936239676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563740 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x9ec0b8802d029d 0x8441d2802d83c2 0x54425d8239136a 0x1b405d825d0116) (w 0xd41b88587002a 0x277c5214015801a 0x22e5328908806b 0x11c3bd40bb8c86)) (q (w 0x1f42f78186808f 0x3161b8823d0d52 0xe140a04111802a 0x1f410c85350227) (w 0x446088813d86e2 0x88406d82fb18d1 0x226401a801d023e 0x1af438588ed11e6))) (q (q (w 0x9e40bc41578a9a 0x5d460681f682e7 0x15404c8712830f 0x233a04cc8cb11ba) (w 0x10e408d412f825e 0x26403d8013082e 0x3ec27383d107c6 0x152c0e684eb01e6)) (q (w 0x1af419e899b0cce 0x1cbc3a5854d0de2 0x4bc00b85670ea6 0x1ee032855d0efa) (w 0x243204cc7690271 0x1ec04388d91092 0x61c0a182c10132 0x5e459284a3095e)))) (q (q (q (w 0x8f408880ab04f2 0x33c2b487750b0e 0x1ee00686a9002a 0x1aa400a82890131) (w 0x1ec0a083850432 0x33c591407b801a 0xe1401a4087847a 0x1ec043800d0282)) (q (w 0x225201ac0150d52 0x1ee44f8897126a 0x257c2de891b00a1 0x174407e80fb0ad2) (w 0x21c43a8050810f 0x1462e880fd01f6 0x144486801311c5 0xdc4055809901a2))) (q (q (w 0x1aa401a8131002a 0x55c0c54013801a 0xed408f8b6f055e 0x1c2c35e879d0eea) (w 0x15a400e89df0442 0x23bc6f4854d0aba 0x236c47688f31132 0x1aa40068371119a)) (q (w 0x4e00a80131076 0x21cc35b857f03fd 0x1d2c2a686bd0902 0x1dd42b3872f0aba) (w 0x15743be812f0ad2 0xd6110818a803b 0x99c26986d10299 0x17bc5ca852d15e2))))) (q (q (q (q (w 0x38c35b80551226 0x232c46e88e111c6 0x1df43a5854d0d7a 0x1462b3872f0aba) (w 0x1204043cec715d1 0x8dc2e080228223 0x15f413482fb0c8e 0x3b1c46a8eed0d82)) (q (w 0x4bc00e848711a6 0x15743d4877d06e2 0x14942e3856912be 0xfd40888011027e) (w 0x1d2c05c80510b8e 0x2ac1b8801d8aba 0x2bc42e0805c8047 0x1adc07185ef18c2))) (q (q (w 0x216c47088e310e6 0x4bc3a586591196 0x13d2028c55d0efa 0xfd424084871d8e) (w 0x14457285c70a4a 0x1df43a58659025e 0xdc404c855d0f52 0x4c00a86a90046)) (q (w 0x3b41e74023801a 0x8840c58a0b1646 0x23346f4811f0212 0x1af43ba80db0d52) (w 0x23bc2a685690e16 0x2264009865906e2 0x236c42f88e91076 0x4e00680150046)))) (q (q (q (w 0x7bc0fc82c10419 0x239c470857d0b7a 0xc43c7856912be 0x7bc27340238206) (w 0x257c2be8b4507a2 0x120409140518ad2 0x234c03184110d6e 0x1cbc3a5806500a2)) (q (w 0x15743be812f0ace 0x104402a803480a3 0x1af402888d90116 0x1dd42b3872f0a9a) (w 0x8c08180170ad2 0x235476586b6802f 0x15743a580ab002e 0xdc40098015001a))) (q (q (w 0xf5c6bf40178d52 0x88408f818b012a 0x282c6f488cd001a 0x20ec47688db11de) (w 0x15a435e8775002e 0x541b886a90a9a 0x11c606816e802f 0x8d442281f910ee)) (q (w 0xdc42c3801702a2 0x140bc40178026 0x740554005807e 0x761b886a9002a) (w 0x10442be84690315 0x1cbc3ba811f0047 0x159c110856913ba 0x236c4778de9119a)))))) (q (q (q (q (q (w 0x3400e883b11da 0x7600a83710d52 0xe14511863d0e99 0x96411c81a50262) (w 0x62443b84a3000a 0x81c00a83710b0e 0x160098017003a 0x8a412c82770d41)) (q (w 0x7e4251803f03c2 0x72c0c48deb10ee 0x236c1b8858711de 0x5440368015000a) (w 0x4c00b801d040e 0x5fc0ce4005801a 0x312a009c25d019a 0x1dc0bc4015936e))) (q (q (w 0xdc40564017819e 0x7635481d3002e 0x14d41c28caf0285 0xc43c7807d00be) (w 0x8f40678ced0946 0x1aa400e800b04ea 0x14dc048400b83a6 0x161c1198216803b)) (q (w 0x7425a8b251012 0x142c2b8401d800a 0x2c00e40358a32 0x210448988428017) (w 0x238448988e2808f 0x20dc49a883880a3 0x31202ac8411086 0x2b4202ec13d0016)))) (q (q (q (w 0xe741d9406383f6 0x225a03bc1691026 0x303431c406380c6 0x232a048c1750117) (w 0x11dc0e0846716a6 0x139c2b8857507a2 0x1cbc24780f30a42 0x1a204ac5670ea6)) (q (w 0x152c0c682030b7a 0xf4411d84770666 0xf42ea8571094e 0x29e47338e0909ce) (w 0x152a01ec56713ba 0x25401e8a590a42 0x6440678155000a 0x6ac0a182c100c6))) (q (q (w 0x2c9425184af0122 0x1aa40b9823d004a 0x2c02e80cf0b0e 0x18e3268842807b) (w 0x34a034cbc10449 0x38246a7812b0382 0x50c118822f1692 0x2c9425780910356)) (q (w 0xa7c034829f02aa 0x1c043548063007a 0x17400580050aba 0xf60678587047a) (w 0x22844098b911129 0xa2402ec89702d2 0x5041c285670ea6 0xdc434386a9000a))))) (q (q (q (q (w 0x5041c282190016 0xb9c450400b807a 0x1f8c48987e0807b 0x156c0cd8b2480c7) (w 0x14840318039038a 0x27742e887bb01e6 0xf404380470ace 0x46464f81790073)) (q (w 0x2c11e8131000a 0x2282034c0cf0d52 0x3a7c650407b80f6 0x18c04ac06b14e6) (w 0x159c4ee80870f76 0x174403d852101e6 0x15a43ba80550262 0x8f406786a900d2))) (q (q (w 0x129a02ac00b000a 0xdac034c385100e 0x228203dc1930a42 0x1ec055c8a50a6a) (w 0x1ac4072407b870a 0x9ac055816702c6 0x137410086a704d2 0x78c01c81cf009e)) (q (w 0x6403d825b05de 0x140c985d104aa 0x1c0464f81070262 0x159c4ee855d0d5e) (w 0xdc435480310f1e 0x2c08c81c900aa 0x5600a88468073 0xe62ae879d0072)))) (q (q (q (w 0x1a40d8891509c5 0x64c0798521012a 0x4c4002805d0ba2 0x157438080550016) (w 0xdc42b3875313ba 0x1e7400a80390d52 0x275c03b40158aba 0xdc42c380a88073)) (q (w 0xc1c34c4055802a 0x148427381c10052 0x1132014c5d101e6 0xa441b8839028e) (w 0x5640bc84a302d2 0x159c3a982790ab2 0x1408e81550262 0x2c02a8587002a))) (q (q (w 0x4ca014c6a906e2 0x3b0c0f840698116 0x3a7c07883eb0c4e 0x298c03480b31686) (w 0x21402e852109ce 0x142e8819301e6 0x4c42b3875313ba 0x15401280290016)) (q (w 0xdc42c382790d52 0x19041a04029802a 0x51c22684a30c6e 0x5401488371072) (w 0x1e742b387530b0e 0x2c09880550aba 0x32a005c6a906e2 0x5642088470426))))))) (q (q (q (q (q (q (w 0x1d2005c00d0015 0x148424c4029896a 0x159c4ee85d10326 0x29e400b405580e2) (w 0x2b40e98035043a 0x83a02ec00506e2 0x18c0ae8017035e 0x14840ca888b010a)) (q (w 0x14dc10e89dd00ba 0x20c11e8087007a 0x14e4056803f0a76 0xdc40e98567006a) (w 0x8f402380050d52 0xd61b886a9015a 0x12b42b8886f0f41 0x174407984e30a1a))) (q (q (w 0x15c11b403f8262 0x141439e8335055e 0x202c50380db15b6 0x21044188843008e) (w 0x1dc4385803f107a 0x141b887430a9a 0xd601a81190016 0x135c13084d11475)) (q (w 0xff4413403f90e2 0xaec2b883c50e3e 0x14354803f807e 0x127a01ac0350016) (w 0xa40b285770242 0x7c25a89910592 0x2c01a81b90d52 0x70411f401f800a)))) (q (q (q (w 0xa60a18253070a 0x5a202bcb131475 0x15c31982530052 0x942ba857109ae) (w 0x7c0dc81cb0d52 0xa6002800b006a 0x26840e08e9f07d5 0x3cc2ba857109ce)) (q (w 0x4c402a85d1004a 0x1df4035804080ab 0x17bc295855d1016 0x15442188371072) (w 0xdc400f80290262 0x1400580350d52 0x28f43fc400b801a 0x13346f0401f9cde))) (q (q (w 0xa67708df91bb6 0xccc1a58d7b0725 0xd60a483851486 0xb0431680bb15c5) (w 0x5c67681f90946 0x74018878f02aa 0x4c60540178016 0xcbc1f5816107fe)) (q (w 0xe4c01d810b09ce 0xe1452183330696 0xb4400b82190282 0x2c002855f001a) (w 0x18a009c3710d52 0x2b6c1c881c900d6 0x14087820b0666 0x15343858047001a))))) (q (q (q (q (w 0x1f8200bc00b06e2 0x311a00ec7e70d66 0x7403589f90046 0x7cc1998a430722) (w 0x30c12b824b021a 0x1dd408f801702f2 0x15a44ee872f12be 0x14402380870ace)) (q (w 0x4c1b886a9000a 0x2c0068155047a 0x97c4228090802f 0x161c005801702a2) (w 0x5c40ea401786e2 0xec085841a803b 0x8e199834b0726 0x5ac01181131485))) (q (q (w 0x96410c800d006a 0x142af8013002e 0x2a009c00b0d52 0xb440254017813e) (w 0x964036814500f2 0x4c00b8259007e 0x4e354800b000a 0xca41988e5d06c1)) (q (w 0x8e0fc8b8a802f 0x27740c980190ba1 0xc8c3c840198ace 0x7e4102802302f2) (w 0x4c08e81550016 0x7540ef80168047 0x2c011813303f2 0x5e0098107193e)))) (q (q (q (w 0xccc5ff89850ba1 0xd62a6870b0762 0x4c401a83850265 0xd600580230026) (w 0x77c0fa89ab036d 0x5b4066817f0052 0x4b40cc83710016 0x72409980130252)) (q (w 0x1aa401a8015033e 0x15743be8023002e 0x561b885690eea 0x282200bce650ba1) (w 0xccc00b4029949e 0x106a00bc171013a 0x3cc00b827f020e 0x5ac01181310ba2))) (q (q (w 0xb0401486a90026 0x340058371002a 0x5444228068802b 0xdc42c3800b002a) (w 0x9ec0a740158046 0x397419883a503d2 0x46464f8107003a 0x540118013007e)) (q (w 0x2c2b389dd000a 0x5e01181330d52 0x33e200ec02d0471 0x8445178071038e) (w 0x1d7c35483a5003a 0x8e40e58845034a 0x4c1b88587002e 0x8c0058015000a)))))) (q (q (q (q (q (w 0x6ec0e380b0802f 0x8c08c810704fe 0x3bc18f83570026 0x540a8806d031e) (w 0xfc00b800b000a 0x1400b81510d52 0x204a002c00b002a 0x228444a88970f46)) (q (w 0x2554002400b9062 0xeda009c413000b 0xaac508829312ea 0x4c4e68115002b) (w 0x8f400286030ad2 0x17c3c5803c802f 0x1400b800d00fa 0x14c0c94017847a))) (q (q (w 0x44c3ca401d891e 0x5e0068017000a 0x91a011c23d0281 0x9f2014c26914f6) (w 0x52016c26d14f6 0x562b489cd0c06 0xd63ca83850046 0xee00786031aad)) (q (w 0xd601a884d1136 0x13c01fc6d10295 0xa541cd83970d1e 0xaac3ca80db1422) (w 0x20f4420883103fa 0x1c044e680351056 0xd62ec855d0ad2 0x25d2020c0a31209)))) (q (q (q (w 0x1bc1c280410046 0x1df41558795014a 0x8e2b489cd0aba 0x19ec04281011aad) (w 0x3c5ce873d051e 0x227c604803d1142 0x1dc4011884d1136 0x8e2ae877d0e86)) (q (w 0x1024023c419106d 0xf4423b845b052a 0x19ec5ce82ab0e7a 0x20c442181fd140e) (w 0x1df44e680231082 0x1d0c2ae85690ee2 0xc5a011c659006a 0x1201ac2c5066a))) (q (q (w 0x5e00680170046 0xa9417585910805 0x1d1400e825501fa 0x1e3c2b389dd091e) (w 0x73c01889b9006a 0x8e01f868e803b 0x25ec19c80291421 0x20c2014c2ab0f2a)) (q (w 0xee426889b0076 0x17040bd80f701f1 0xfcc2c88249039e 0x19ec2b4895f1d9e) (w 0x23c011403f83fa 0x740708269007e 0x25ec03783391422 0x1df438082ab0f2a))))) (q (q (q (q (w 0x7f42b489cd0aba 0x11dc5378b00803b 0x2d143c1828f07a2 0x2142b4895f02be) (w 0x1f7403387e68047 0xb201fc0890f96 0x2d400a80db072e 0x176443488f50f2a)) (q (w 0x151200ac55d0e02 0xd470282ab01b6 0x7f430188cf10ae 0x64c07d808f002a) (w 0x4c43ac85d10032 0x1c042b389dd002e 0x26e42b489cd0aba 0xa200ac0050062))) (q (q (w 0x20f442081fd006a 0x1c042ec80151056 0x26e42b489cd0aba 0x1401d80050062) (w 0xcd418a8544802b 0x25ec70282ab01b6 0x1574380886911ea 0x1400c8569139a)) (q (w 0x7200cc1310ba2 0x95400c81fd006a 0x26e400b81310ba2 0x1400a80310f1e) (w 0x118423b80468033 0x1cf45ce87450812 0x7f433d83d10556 0x644208843140e)))) (q (q (q (w 0x15a43ba855d0efa 0x16a200cc005002a 0xa2c30d840916f2 0xf42f7873d051e) (w 0xc43b0855d0efa 0x227c60487430ee2 0x64c44a80851142 0x1af400c88310eb2)) (q (w 0x5c00a81310a9a 0xa3418d4015800a 0x660f58294802f 0x6200ec6010029) (w 0x1534370848f0556 0x3b1c05a4019800a 0x167c00c809710ae 0x6600e8005002a))) (q (q (w 0x542cf8d010169 0x6400e882b000a 0x77407e84f68033 0x543038018803b) (w 0x213400780048033 0x31b415b402d9136 0xd62a6870b080e 0x20c40028d570059)) (q (w 0x5600a83e50032 0x6624081251555 0xb61c281a31cdd 0x25c2a685b31555) (w 0xbe636802e8077 0x8b201ecb8501cd 0xd54596822b0ba6 0x21640878032808f)))))))) (q (q (q (q (q (q (q (w 0xaac199803b005a 0x15343858e0512f6 0x180400280150412 0xaac070817a805b) (w 0x211a019c55d0efa 0x180442087830042 0xb455f80050556 0x7cc65c82228097)) (q (w 0x13e002822b00d6 0x1b8c3c181c11a05 0x1b84199804f108e 0x14142a680a51016) (w 0x2104155804b1076 0x1400a8601005a 0xee155803a805b 0x2943ca877d0145))) (q (q (w 0xaac46a804b8aba 0x1432c859f10ae 0xb400280150076 0x1ed432384d8809f) (w 0x122c5f1860f170a 0x1c142be84430ec2 0x157401880a50f2a 0x233c42b88cd11aa)) (q (w 0x13c155803b11a6 0x1460168005002a 0x1943da83490c1d 0x6cc46a80a50f2a) (w 0x233c42b88cd11b2 0x1400a80510076 0x13c0d34051805a 0x387a027c02d000a)))) (q (q (q (w 0x39bc42c87b5049a 0x6140e28e2d0c86 0xccc1a583850ff2 0x175c05287950fae) (w 0x233c42b88d911aa 0xb400280150076 0x5da01dc04f00a2 0x1b843be806f0066)) (q (w 0x13c01d854d0aba 0x20ea019c02d000a 0xaac0f68b9500d6 0x1df404687c9000a) (w 0x1574397870b0dc2 0x20dc42185670a9a 0xb6002802d0066 0x38c074803d1485))) (q (q (w 0xec2019c567135a 0xa8415280e9170a 0xee380874b0086 0xf606380c915c5) (w 0xb2021c09300cd 0x164c4d1404f8c06 0xf9401640518b22 0x6d40f388f080ab)) (q (w 0x1405283330456 0x540168055184a 0x75c131810480af 0x1e541c28133047a) (w 0x176000827f000a 0x282c00782ab0045 0x14447688ef11e6 0x122011c55d0efa))))) (q (q (q (q (w 0x125c0e180730d9e 0x242c01e802a8093 0x12401f87e70fb2 0xccc74289bb0392) (w 0x3c05280850126 0x1442eb82090e16 0x8c443855d0efa 0x174002806f0206)) (q (w 0x1542a686e10c06 0x309400a802d00ae 0x5f2007c015005a 0xa542df82410036) (w 0xaac2d285a91422 0x8ac249832e8037 0x20f4415801b03e6 0x1e5417b8be30666))) (q (q (w 0x1b845038459014a 0x210401887610a9a 0x3c027884300aa 0x3400a802d000a) (w 0x378c64987f8801f 0x2a6c0468e82802b 0x1cbc15580a70802 0x1534370870b0ace)) (q (w 0x5200dc55d0efa 0x140c3748d57012e 0x564bd82ab0e02 0x64c079813104dd) (w 0x3c1038005006e 0x3c1038005012e 0x1fe419d88948047 0xde5558004805b)))) (q (q (q (w 0x2e5c01ec0a50009 0x141558406807f 0xcec4184049805a 0xfc024804f8fd6) (w 0x4d444b403f972e 0x14840b480d71026 0x3c00280150093 0x156026854c802b)) (q (w 0x5444a88d30a42 0x180401f8005001e 0x2a6c1508058802b 0x20c442081fd00af) (w 0x3c00a882b107a 0xda00ac601000a 0xb400780050092 0x54027803f002a))) (q (q (w 0x8f40d24015801a 0x7940f983a5052e 0x6a4122800303ce 0x9c2016c005001e) (w 0xa5c0f981a1021e 0xec41c28239047a 0x2734380802d0666 0x25c01186b91246)) (q (w 0xb6002800f040e 0x11c0d440378c02 0xb401e83330dc6 0x3c00a8601000a) (w 0x14845554015801a 0x35c0b4800a805b 0x1f5c035801e8017 0x148419d802d0eca)))))) (q (q (q (q (q (w 0x1400a800f0016 0x7e006803f02a6 0x28f43e4839d01bd 0x1fac19d8005110a) (w 0xfc00f800d1062 0xec05b8032803f 0x20f43f5883b09da 0x15744ee80231056)) (q (w 0x3c10380050ace 0xa016cb97003e 0x8a001c333070a 0x2ffc052402393ea) (w 0x11dc1c28b7c8067 0x94390857102de 0x21dc0d38027049e 0x8c42185ef0556))) (q (q (w 0xcc002800d001e 0x544002800d0046 0xb400a801f001e 0x3c0c180a0802b) (w 0x1df40288080803f 0x52011c55d0a9a 0x180c00a402d87ca 0x12d413c8d048067)) (q (w 0x161c0078459040e 0xce01680150066 0x1425480551005 0x14442a2403b801e) (w 0x24c04783430736 0x2943ca802b0dc2 0x225c2a6848f09da 0x213444d87f3113e)))) (q (q (q (w 0xae00282ab0076 0xee3f584a91061 0x37cc07d83390a89 0x45c1f4403f85ee) (w 0x1bc01f87f30072 0x1df4370809300a2 0x2943ca802314a6 0x81c015855d0a9a)) (q (w 0xaac007801508b2 0x81c002803b000a 0xb4007801508b2 0x15a00ac00d0066) (w 0x1448088751bf6 0x134469402b801e 0x14007854d1556 0xce00780a8805b))) (q (q (w 0xe600780550009 0x147c390894910b1 0x56a01dc0f30b12 0x244425a80ff0466) (w 0x124201fc00f002a 0x144c889110076 0x3c25a8233002a 0x180c00a800f08fa)) (q (w 0xb402980f48077 0x1400c885711a6 0x90c00281270132 0x180c300803b0bb2) (w 0x5445178014805b 0xdc1214047801e 0x3c016820708b2 0x744140402d8076))))) (q (q (q (q (w 0x7f4180899b0b22 0xd44d68136806f 0x226445288950ace 0x8a01ac84d1136) (w 0x3c15580711972 0xfc3008603000a 0x52009c013005a 0x4a016c00f08fa)) (q (w 0x1b3c3e840138c06 0x273419a80288077 0x15742b480570e02 0x20c4300884103fa) (w 0x14009882b107a 0x2a6a009c5d9001e 0x4c155892f0006 0xe006800f000a))) (q (q (w 0x46400782c30141 0xa613280048027 0x23547378eeb0b01 0x3c1f284b50052) (w 0x39ec05a4029800a 0x14014803f90be 0x153a009c0130b3e 0x3540ec81bd0892)) (q (w 0x244425a80ff0592 0xa6007805b002a 0x35400089790011 0x3fc16480290302) (w 0x72c27e80151222 0x4c007858700b6 0x600780d70006 0x1df446a88570145)))) (q (q (q (w 0x157405280190f2a 0x167c32c83e50556 0x1401f8003000a 0xe2004c59f0006) (w 0x1bc02081fd015e 0x1df44e6809300a2 0x15a40118339066a 0xaac05287950aba)) (q (w 0x2432c8013800a 0xf9444a40098006 0x225c29285ef0ea2 0x6600280031142) (w 0x3ac2df855d0181 0x3c15585250bde 0x1444b889b0cb2 0x226400c88a1113e))) (q (q (w 0x600180010012 0x1441e882b01b1 0xc421883b001e 0x104a000c0011062) (w 0x26000800507ca 0x236476480170089 0xc44dc8aab091e 0xc2c380328033)) (q (w 0x72011c0010012 0x1840088c6f0672 0x239c2f3802b0072 0x242443a88f3121a) (w 0x27342ae87011202 0x123a00ec0050ad2 0xbc0684017802e 0x1c0447a886911c2))))))) (q (q (q (q (w 0xdc00240298aba 0x23b2015c9b9001e 0x3ec07e802b0052 0x201c15082a5002e) (w 0x276c00e833d008a 0x26e42ae87010e86 0xc00280230062 0x1a004c0010012)) (q (w 0xa7c07980bd00fe 0x6fc0218081091e 0x321c00888130276 0x13c423b802d04e6) (w 0x175c56e85c70fa2 0x22644528897006a 0x1534004884d1136 0x3c00280230aba))) (q (q (w 0xf2003c001002a 0x400380099706 0xec455e89e28003 0x161c10a825101ba) (w 0x9bc5318333133e 0x42c6bd86990342 0x3c0a8801505b6 0x4023855d0e02)) (q (w 0x9a000c00d0006 0x12003c001001e 0x942b884770042 0x1c000800f07ca) (w 0x7c08381da800f 0x3c0548beb005a 0x1c0008003002a 0x1400c800a8023)))) (q (q (q (w 0x3cc0008003001e 0x7142bc815d14c6 0x541f28025000e 0x4600780110002) (w 0x4400180070035 0x4a003c3e5000a 0x1c00180050f16 0x2c2eb803a800f)) (q (w 0x3c003884d1136 0x40018005002a 0x20ac2cf804a800f 0x26c3e482a90cb2) (w 0x2fa005c005002a 0x1d144978cb9073a 0x1f24154800b1082 0x20c442180090136))) (q (q (w 0xc00a8005000e 0x69a000c00d0002 0x141ab8b4d0b5e 0x3c1038459002a) (w 0x6842db821e800f 0x540858d7b17e2 0x4003800f02a2 0x23fc10d40098006)) (w 0x54400380090b0e 0x3c00280030002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h62 h79 h95 h96 h97 h107 h108 h111 h119 h123 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u64 := (R u63 (R u62 (R u56 Z3266 56) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563740 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3933,(R u1 Z11 1),(R u1 Z11 1)⟩,Z937,(R u98 Z1837 98),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨(R Z296 u66 66),Z4024,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1120 82),(R u56 Z2019 56),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨(R Z536 u43 43),Z4149,(R Z536 u43 43),(R Z536 u43 43)⟩,(R u82 Z1322 82),Z2285,Z3614⟩,⟨Z721,(R (R Z1497 u95 95) u125 125),Z2512,Z3828⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3954,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z972 18),Z1882,Z2920⟩,⟨⟨Z333,Z4045,Z333,Z333⟩,(R u32 Z1184 32),(R Z2063 u120 120),Z3341⟩,⟨Z597,Z1370,Z2330,Z3663⟩,⟨Z781,Z1534,Z2597,Z3861⟩⟩,⟨⟨⟨Z184,(R Z3975 u79 79),Z184,Z184⟩,Z1027,(R u34 Z1917 34),Z2965⟩,⟨⟨Z405,Z4088,Z405,Z405⟩,Z1235,(R u34 Z2119 34),Z3489⟩,⟨Z634,Z1404,Z2368,Z3738⟩,⟨Z816,(R u34 (R Z1729 u2 2) 34),(R u56 Z2654 56),Z3885⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4000,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1070,Z1971,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4127,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1273,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3543⟩,⟨Z671,(R Z1446 u96 96),Z2440,Z3787⟩,⟨(R u82 Z902 82),(R u107 Z1780 107),(R (R Z2722 u55 55) u61 61),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3938,(R u65 Z24 65),(R u65 Z24 65)⟩,Z948,Z1852,(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z308,Z4028,Z308,Z308⟩,Z1130,Z2026,Z3319⟩,⟨⟨(R u107 Z547 107),Z4156,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u82 Z1329 82),(R Z2302 u61 61),Z3618⟩,⟨Z726,(R u32 Z1502 32),(R Z2538 u97 97),Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3959,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z985 18),Z1892,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z350 u79 79),Z4053,(R Z350 u79 79),(R Z350 u79 79)⟩,(R u32 Z1190 32),(R Z2086 u43 43),Z3424⟩,⟨(R Z614 u108 108),(R (R Z1389 u95 95) u123 123),(R u62 Z2335 62),Z3680⟩,⟨(R u32 Z785 32),(R u32 Z1618 32),(R (R Z2620 u55 55) u59 59),Z3873⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3981,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1039,(R u98 Z1936 98),(R u62 Z2972 62)⟩,⟨⟨(R u1 Z421 1),Z4099,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1247,(R u34 Z2134 34),Z3496⟩,⟨Z650,(R u32 Z1412 32),(R Z2378 u126 126),Z3756⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1739 98),(R u56 Z2665 56),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4005,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1081 18),(R Z1984 u55 55),Z3112⟩,⟨⟨Z489,Z4133,Z489,Z489⟩,Z1282,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3572⟩,⟨Z701,Z1455,(R Z2456 u64 64),Z3794⟩,⟨(R u82 Z909 82),(R u107 Z1792 107),(R u119 Z2739 119),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3943,(R u65 Z29 65),(R u65 Z29 65)⟩,Z960,Z1866,(R u56 Z2872 56)⟩,⟨⟨Z315,Z4034,Z315,Z315⟩,(R (R Z1151 u31 31) u55 55),Z2041,Z3324⟩,⟨(R Z559 u79 79),Z1343,Z2320,Z3633⟩,⟨(R Z747 u31 31),(R u62 Z1507 62),(R u34 (R u18 Z2557 18) 34),Z3839⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3964 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1008 82),(R Z1899 u97 97),Z2947⟩,⟨⟨Z378,Z4058,Z378,Z378⟩,(R u32 Z1199 32),(R u107 Z2094 107),Z3458⟩,⟨Z618,(R (R Z1393 u95 95) u123 123),(R u62 Z2345 62),Z3688⟩,⟨(R u32 Z789 32),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2630,Z3877⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3985,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1051,(R u98 Z1944 98),Z2994⟩,⟨⟨(R u65 Z437 65),Z4107,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1256,(R u98 Z2151 98),Z3517⟩,⟨Z654,Z1424,Z2384,Z3762⟩,⟨(R u18 (R u1 Z838 1) 18),Z1746,Z2683,Z3901⟩⟩,⟨⟨⟨Z261,Z4011,Z261,Z261⟩,(R u18 Z1094 18),(R u119 Z1996 119),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R Z510 u66 66),Z4138,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1290 18),Z2240,Z3579⟩,⟨Z710,(R (R Z1471 u31 31) u61 61),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3803⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1801 34),(R u56 Z2757 56),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3949,(R u1 Z99 1),(R u1 Z99 1)⟩,Z966,Z1874,(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨Z323,Z4041,Z323,Z323⟩,(R u119 Z1159 119),Z2052,Z3333⟩,⟨Z585,(R (R Z1364 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3642⟩,⟨Z777,(R u32 Z1514 32),(R u98 (R u82 Z2583 82) 98),Z3849⟩⟩,⟨⟨⟨Z172,(R Z3971 u79 79),Z172,Z172⟩,(R u82 Z1012 82),Z1905,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z401,Z4063,Z401,Z401⟩,Z1214,(R u107 Z2106 107),Z3464⟩,⟨Z630,(R u32 Z1399 32),Z2357,Z3726⟩,⟨Z795,(R u34 (R u1 Z1666 1) 34),(R Z2644 u123 123),Z3881⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3994,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1059,Z1958,Z3071⟩,⟨⟨(R u65 Z446 65),Z4112,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1264,(R u98 Z2163 98),Z3536⟩,⟨(R Z666 u79 79),Z1436,(R u63 Z2396 63),Z3773⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1768 u43 43),Z2700,Z3908⟩⟩,⟨⟨⟨Z281,Z4017,Z281,Z281⟩,(R u82 Z1108 82),Z2013,(R u62 Z3197 62)⟩,⟨⟨Z518,Z4143,Z518,Z518⟩,(R u18 Z1303 18),(R Z2245 u43 43),Z3594⟩,⟨Z717,Z1490,(R (R Z2487 u108 108) u128 128),Z3809⟩,⟨Z926,(R u34 Z1813 34),(R u62 (R u56 Z2768 56) 62),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3934,(R u1 Z12 1),(R u1 Z12 1)⟩,Z938,(R u98 Z1838 98),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨(R Z298 u66 66),Z4025,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1121 82),Z2020,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z541,Z4150,Z541,Z541⟩,(R u82 Z1323 82),(R Z2297 u61 61),Z3615⟩,⟨Z722,(R (R Z1499 u95 95) u125 125),Z2513,Z3829⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3955,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z974 18),Z1886,Z2921⟩,⟨⟨Z336,Z4047,Z336,Z336⟩,(R u56 Z1186 56),Z2064,Z3385⟩,⟨Z599,Z1375,Z2331,Z3665⟩,⟨Z782,(R (R Z1548 u96 96) u126 126),(R (R Z2615 u55 55) u59 59),Z3864⟩⟩,⟨⟨⟨Z185,(R Z3976 u79 79),Z185,Z185⟩,Z1032,(R u34 Z1922 34),(R u62 Z2966 62)⟩,⟨⟨Z406,Z4091,Z406,Z406⟩,Z1236,(R u34 Z2122 34),Z3491⟩,⟨Z637,(R u32 Z1406 32),Z2370,Z3739⟩,⟨Z818,(R u98 Z1735 98),Z2655,Z3886⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4002,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1072,(R Z1979 u55 55),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z455,Z4128,Z455,Z455⟩,Z1274,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3553⟩,⟨Z692,Z1447,Z2446,Z3789⟩,⟨(R u82 Z903 82),(R u107 Z1781 107),(R (R Z2724 u55 55) u61 61),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3940 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z949,Z1854,(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z309,Z4029,Z309,Z309⟩,Z1132,(R u56 Z2028 56),Z3320⟩,⟨⟨(R u107 Z548 107),Z4159,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u82 Z1331 82),Z2307,Z3619⟩,⟨Z729,(R u32 Z1503 32),(R Z2539 u97 97),Z3833⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3961 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z998 82),Z1893,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z351 u79 79),Z4055,(R Z351 u79 79),(R Z351 u79 79)⟩,(R u56 (R u32 Z1191 32) 56),(R Z2088 u43 43),Z3427⟩,⟨(R Z615 u108 108),(R (R Z1390 u95 95) u123 123),(R u62 Z2339 62),Z3682⟩,⟨Z786,(R u32 Z1620 32),Z2623,Z3874⟩⟩,⟨⟨⟨Z194,Z3982,Z194,Z194⟩,Z1044,(R u98 Z1938 98),(R u62 Z2977 62)⟩,⟨⟨(R u1 Z423 1),Z4104,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1248,(R u34 Z2135 34),Z3498⟩,⟨Z651,(R u32 Z1413 32),(R Z2379 u126 126),Z3758⟩,⟨Z830,(R u98 Z1740 98),Z2671,Z3898⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4006,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1082 18),Z1985,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z497,Z4134,Z497,Z497⟩,Z1285,Z2235,Z3574⟩,⟨Z702,Z1464,(R Z2458 u64 64),Z3799⟩,⟨(R u82 Z910 82),(R Z1795 u97 97),(R Z2751 u125 125),(R Z3919 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3944,(R u65 Z31 65),(R u65 Z31 65)⟩,Z961,Z1867,(R u56 Z2875 56)⟩,⟨⟨Z317,Z4036,Z317,Z317⟩,(R (R Z1153 u31 31) u55 55),Z2042,Z3325⟩,⟨Z565,Z1344,(R (R Z2323 u111 111) u125 125),Z3635⟩,⟨(R Z748 u31 31),(R u62 Z1509 62),(R u34 (R u18 Z2560 18) 34),Z3841⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3965 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1009 82),(R Z1900 u97 97),Z2948⟩,⟨⟨Z391,Z4059,Z391,Z391⟩,(R u56 (R u32 Z1200 32) 56),Z2096,Z3460⟩,⟨Z621,Z1394,(R u62 Z2349 62),Z3697⟩,⟨(R u32 Z791 32),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u119 Z2632 119),Z3878⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3986,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1052,(R u98 Z1948 98),Z2995⟩,⟨⟨(R u65 Z440 65),Z4108,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1259,(R u98 Z2152 98),Z3521⟩,⟨Z663,Z1428,(R u63 Z2385 63),Z3763⟩,⟨(R u18 (R u1 Z840 1) 18),Z1752,Z2693,Z3902⟩⟩,⟨⟨⟨Z275,Z4012,Z275,Z275⟩,(R u18 Z1095 18),(R u119 Z2003 119),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z512,Z4139,Z512,Z512⟩,(R u18 Z1293 18),Z2241,Z3582⟩,⟨Z713,(R (R Z1473 u31 31) u61 61),(R (R Z2483 u108 108) u111 111),Z3805⟩,⟨Z917,(R u34 Z1802 34),(R u62 Z2761 62),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3951,(R u1 Z100 1),(R u1 Z100 1)⟩,Z967,Z1875,(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨Z329,Z4042,Z329,Z329⟩,(R u119 Z1168 119),Z2055,Z3335⟩,⟨Z592,(R (R Z1366 u31 31) u59 59),(R Z2327 u125 125),Z3644⟩,⟨Z778,(R u62 (R u32 Z1515 32) 62),(R u98 (R u82 Z2586 82) 98),Z3854⟩⟩,⟨⟨⟨Z174,(R Z3972 u79 79),Z174,Z174⟩,Z1021,(R u34 Z1906 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z402,Z4079,Z402,Z402⟩,(R (R Z1230 u96 96) u120 120),Z2109,Z3465⟩,⟨Z631,(R u32 Z1400 32),Z2359,Z3732⟩,⟨(R u32 Z796 32),(R u34 (R u1 Z1668 1) 34),Z2647,Z3882⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3997,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1063,Z1959,Z3085⟩,⟨⟨(R u65 Z447 65),Z4124,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1265,(R Z2166 u108 108),Z3539⟩,⟨(R Z667 u79 79),Z1440,(R u63 Z2398 63),Z3774⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1770 u43 43),Z2710,Z3909⟩⟩,⟨⟨⟨Z282,Z4018,Z282,Z282⟩,(R u82 Z1113 82),(R u56 Z2014 56),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z524,Z4144,Z524,Z524⟩,(R u18 Z1306 18),(R Z2247 u43 43),Z3595⟩,⟨Z718,(R Z1494 u95 95),Z2488,Z3823⟩,⟨Z934,(R u98 Z1826 98),(R (R Z2800 u120 120) u126 126),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3935,(R u1 Z16 1),(R u1 Z16 1)⟩,Z940,(R u98 Z1841 98),(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z300,Z4026,Z300,Z300⟩,Z1126,(R u56 Z2021 56),Z3317⟩,⟨⟨(R u107 Z542 107),Z4153,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u82 Z1325 82),(R Z2299 u61 61),Z3616⟩,⟨Z723,Z1500,Z2525,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3956,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z981 18),Z1887,Z2922⟩,⟨⟨Z342,Z4048,Z342,Z342⟩,(R u32 Z1187 32),Z2070,Z3399⟩,⟨Z612,Z1381,(R u62 Z2332 62),Z3668⟩,⟨(R u32 Z783 32),(R (R Z1552 u96 96) u126 126),(R (R Z2616 u55 55) u59 59),Z3866⟩⟩,⟨⟨⟨Z186,(R Z3978 u79 79),Z186,Z186⟩,Z1037,(R u34 Z1924 34),Z2969⟩,⟨⟨(R u1 Z417 1),Z4093,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1239,(R u34 Z2128 34),Z3493⟩,⟨Z639,(R u32 Z1407 32),(R Z2376 u126 126),Z3741⟩,⟨Z821,(R u98 Z1736 98),Z2656,Z3895⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4003,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1076,(R Z1982 u55 55),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z483 u2 2),Z4130,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1277,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3559⟩,⟨Z694,Z1452,Z2448,Z3792⟩,⟨(R u82 Z906 82),(R u107 Z1789 107),(R (R Z2726 u55 55) u61 61),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3941,(R u65 Z26 65),(R u65 Z26 65)⟩,Z951,Z1855,(R (R u119 Z2855 119) u120 120)⟩,⟨⟨Z310,Z4031,Z310,Z310⟩,Z1135,(R u56 Z2031 56),Z3321⟩,⟨⟨(R u107 Z554 107),Z4160,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u82 Z1332 82),Z2309,Z3620⟩,⟨Z735,(R u62 (R u32 Z1504 32) 62),Z2541,Z3835⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3962 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1000 82),Z1894,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z352 u79 79),Z4056,(R Z352 u79 79),(R Z352 u79 79)⟩,(R u56 Z1192 56),(R u107 Z2091 107),Z3445⟩,⟨(R Z616 u108 108),(R Z1391 u123 123),(R u62 Z2341 62),Z3684⟩,⟨(R u32 Z787 32),(R u32 Z1623 32),(R u119 Z2626 119),Z3875⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3983,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1046,(R u98 Z1942 98),(R u62 Z2978 62)⟩,⟨⟨(R u1 Z424 1),Z4105,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1251,(R u34 Z2137 34),Z3503⟩,⟨Z652,Z1418,(R Z2380 u126 126),Z3759⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1742 98),Z2681,Z3899⟩⟩,⟨⟨⟨Z244,Z4007,Z244,Z244⟩,(R u18 Z1083 18),(R u119 Z1987 119),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z498,Z4135,Z498,Z498⟩,Z1286,Z2236,Z3575⟩,⟨Z703,(R (R Z1469 u31 31) u61 61),(R Z2459 u64 64),Z3800⟩,⟨(R u82 Z912 82),Z1799,Z2753,Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3945,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z963,Z1868,(R u56 Z2878 56)⟩,⟨⟨Z318,Z4038,Z318,Z318⟩,(R (R Z1154 u31 31) u55 55),Z2044,Z3327⟩,⟨Z568,Z1349,(R Z2324 u111 111),Z3639⟩,⟨(R Z749 u31 31),(R u62 Z1510 62),(R u34 (R u18 Z2561 18) 34),Z3847⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3967 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1010 82),(R Z1901 u97 97),Z2958⟩,⟨⟨Z398,Z4060,Z398,Z398⟩,(R u56 (R u32 Z1202 32) 56),(R u107 Z2102 107),Z3462⟩,⟨Z622,(R u32 Z1395 32),Z2351,Z3703⟩,⟨(R u32 Z793 32),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u119 Z2633 119),Z3879⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3991,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1057,(R u98 Z1949 98),(R Z3016 u126 126)⟩,⟨⟨(R u65 Z441 65),Z4109,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1260,(R u98 Z2160 98),Z3524⟩,⟨Z664,Z1429,(R u63 Z2390 63),Z3764⟩,⟨(R u82 (R u65 Z859 65) 82),Z1756,(R Z2694 u120 120),Z3904⟩⟩,⟨⟨⟨Z276,Z4013,Z276,Z276⟩,(R u82 Z1103 82),(R Z2006 u111 111),(R u62 Z3194 62)⟩,⟨⟨Z513,Z4141,Z513,Z513⟩,(R u18 Z1297 18),Z2242,Z3589⟩,⟨Z715,Z1478,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3806⟩,⟨Z922,(R u34 Z1810 34),(R u62 Z2762 62),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3952,(R u1 Z101 1),(R u1 Z101 1)⟩,Z970,Z1877,(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨Z330,Z4043,Z330,Z330⟩,(R Z1176 u95 95),(R Z2058 u120 120),Z3337⟩,⟨Z593,(R (R Z1367 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3651⟩,⟨Z779,(R u62 (R u32 Z1516 32) 62),(R u98 (R u82 Z2587 82) 98),Z3858⟩⟩,⟨⟨⟨Z175,(R Z3973 u79 79),Z175,Z175⟩,Z1023,(R u34 Z1910 34),(R Z2962 u123 123)⟩,⟨⟨Z403,Z4083,Z403,Z403⟩,(R (R Z1232 u96 96) u120 120),(R Z2115 u97 97),Z3467⟩,⟨Z632,(R u32 Z1401 32),Z2362,Z3733⟩,⟨(R u32 Z797 32),(R u34 (R u1 Z1669 1) 34),(R u56 Z2652 56),Z3883⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3998,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1064,Z1962,Z3087⟩,⟨⟨(R u65 Z449 65),Z4125,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1267,(R u107 Z2211 107),Z3540⟩,⟨(R Z668 u79 79),(R Z1441 u96 96),(R u63 Z2402 63),Z3784⟩,⟨(R u18 (R Z900 u2 2) 18),(R u107 Z1777 107),Z2719,Z3910⟩⟩,⟨⟨⟨Z287,Z4020,Z287,Z287⟩,(R u82 Z1115 82),Z2016,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z529,Z4147,Z529,Z529⟩,(R u82 Z1316 82),Z2276,Z3596⟩,⟨Z719,(R (R Z1495 u95 95) u125 125),Z2499,Z3826⟩,⟨Z935,(R u98 Z1828 98),(R (R Z2801 u120 120) u126 126),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3937,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z941,(R Z1850 u108 108),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z307,Z4027,Z307,Z307⟩,Z1129,(R u56 Z2025 56),Z3318⟩,⟨⟨Z546,Z4155,Z546,Z546⟩,(R u82 Z1328 82),(R Z2300 u61 61),Z3617⟩,⟨Z725,(R u32 Z1501 32),(R Z2537 u97 97),Z3831⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3958,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z983 18),Z1888,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z347 u79 79),Z4051,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u56 Z1189 56),Z2083,Z3412⟩,⟨(R Z613 u108 108),(R Z1388 u95 95),Z2333,Z3670⟩,⟨Z784,(R u32 Z1617 32),(R (R Z2619 u55 55) u59 59),Z3868⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3979 u79 79),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1038,(R u98 Z1932 98),(R u62 Z2971 62)⟩,⟨⟨(R u1 Z420 1),Z4097,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1242,(R u34 Z2131 34),Z3495⟩,⟨Z643,(R u32 Z1411 32),Z2377,Z3749⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1737 98),(R u56 Z2664 56),Z3896⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4004,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1077 18),(R Z1983 u55 55),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z486,Z4131,Z486,Z486⟩,Z1280,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3560⟩,⟨Z695,Z1453,Z2453,Z3793⟩,⟨(R u82 Z907 82),(R u107 Z1790 107),(R u119 Z2738 119),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3942,(R u65 Z28 65),(R u65 Z28 65)⟩,Z952,Z1860,(R u56 Z2871 56)⟩,⟨⟨Z314,Z4032,Z314,Z314⟩,Z1141,Z2039,Z3323⟩,⟨⟨(R u107 Z558 107),Z4165,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1341,Z2311,Z3632⟩,⟨(R Z745 u31 31),Z1506,(R u34 (R u18 Z2551 18) 34),Z3837⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3963 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1007 82),Z1898,Z2946⟩,⟨⟨Z377,Z4057,Z377,Z377⟩,(R u56 (R u32 Z1197 32) 56),(R u107 Z2093 107),Z3451⟩,⟨(R Z617 u108 108),(R (R Z1392 u95 95) u123 123),(R u62 Z2343 62),Z3686⟩,⟨Z788,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u119 Z2627 119),Z3876⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3984,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1048,(R u98 Z1943 98),Z2989⟩,⟨⟨(R u1 Z426 1),Z4106,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1254,(R u98 Z2148 98),Z3505⟩,⟨Z653,Z1423,(R Z2381 u126 126),Z3760⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2682,Z3900⟩⟩,⟨⟨⟨Z249,Z4008,Z249,Z249⟩,(R u18 Z1087 18),(R u119 Z1990 119),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4136,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1288,Z2239,Z3577⟩,⟨Z707,(R (R Z1470 u31 31) u61 61),(R Z2460 u64 64),Z3801⟩,⟨(R u82 Z914 82),(R u34 Z1800 34),(R u62 (R u56 Z2755 56) 62),Z3921⟩⟩⟩,⟨⟨⟨⟨Z88,Z3947,Z88,Z88⟩,Z964,Z1872,(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨Z320,Z4040,Z320,Z320⟩,(R (R Z1155 u31 31) u55 55),Z2046,Z3328⟩,⟨Z575,(R (R Z1363 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3641⟩,⟨(R Z750 u31 31),(R u62 (R u32 Z1513 32) 62),(R u98 (R u82 Z2577 82) 98),Z3848⟩⟩,⟨⟨⟨Z158,(R Z3969 u79 79),Z158,Z158⟩,(R u82 Z1011 82),(R Z1903 u97 97),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z400,Z4062,Z400,Z400⟩,Z1211,(R u107 Z2103 107),Z3463⟩,⟨Z628,Z1397,Z2356,Z3706⟩,⟨(R u32 Z794 32),(R u34 (R u1 Z1663 1) 34),Z2636,Z3880⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3993,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1058,Z1955,(R Z3017 u126 126)⟩,⟨⟨(R u65 Z443 65),Z4111,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1262,(R u98 Z2161 98),Z3525⟩,⟨(R Z665 u79 79),Z1430,(R u63 Z2392 63),Z3765⟩,⟨(R u82 (R u65 Z862 65) 82),Z1765,(R Z2696 u120 120),Z3906⟩⟩,⟨⟨⟨Z277,Z4014,Z277,Z277⟩,(R u82 Z1107 82),Z2011,(R u62 Z3195 62)⟩,⟨⟨Z517,Z4142,Z517,Z517⟩,(R u18 Z1299 18),Z2243,Z3591⟩,⟨Z716,Z1479,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3808⟩,⟨Z924,(R u34 Z1811 34),(R u62 (R u56 Z2767 56) 62),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3953,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z971 18),Z1880,Z2912⟩,⟨⟨Z332,Z4044,Z332,Z332⟩,Z1182,(R Z2060 u120 120),Z3339⟩,⟨Z596,Z1369,Z2329,Z3661⟩,⟨(R u32 Z780 32),Z1532,Z2594,Z3860⟩⟩,⟨⟨⟨Z176,(R Z3974 u79 79),Z176,Z176⟩,Z1025,(R u34 Z1916 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z404,Z4085,Z404,Z404⟩,(R (R Z1233 u96 96) u120 120),Z2117,Z3488⟩,⟨Z633,Z1403,Z2364,Z3735⟩,⟨Z814,(R u34 Z1719 34),(R u56 Z2653 56),Z3884⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3999,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1069,Z1965,Z3091⟩,⟨⟨(R u65 Z450 65),Z4126,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1268,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3542⟩,⟨(R Z670 u79 79),(R Z1442 u96 96),Z2435,Z3786⟩,⟨(R u82 Z901 82),Z1779,(R (R Z2721 u55 55) u61 61),Z3911⟩⟩,⟨⟨⟨Z288,Z4022,Z288,Z288⟩,(R u82 Z1119 82),(R u56 Z2017 56),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨(R Z534 u43 43),Z4148,(R Z534 u43 43),(R Z534 u43 43)⟩,(R u82 Z1319 82),Z2281,Z3613⟩,⟨Z720,(R (R Z1496 u95 95) u125 125),Z2511,Z3827⟩,⟨Z936,(R u98 Z1829 98),(R (R Z2805 u120 120) u126 126),Z3932⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
