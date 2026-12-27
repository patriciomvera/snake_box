import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2569746 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 133602945163411) (lf 122610245066955) (lf 3309885)) (node (lf 1812127763) (lf 139100906021021) (lf 1908841) (lf 3441009)) (node (lf 50031738707987) (lf 6241787981) (lf 13577380161132188991536) (lf 119857237147676)) (node (lf 1450121) (lf 14832804051) (lf 139104597410012) (lf 131955757547606))) (node (node (lf 13356032135) (lf 1396146674501828630) (lf 68725987057741) (lf 3490127)) (node (lf 117108525703317) (lf 1679561) (lf 16175145161) (lf 3187075)) (node (lf 103914386137229) (lf 183623811153934) (lf 1666395090623021106) (lf 16107044899)) (node (lf 129205167055019) (lf 119311441748119) (lf 3293443) (lf 16241279072))) (node (node (lf 11476787339) (lf 16711622839) (lf 14967062742) (lf 3539291)) (node (lf 100615582834823) (lf 117661167575174) (lf 1071986469458493610) (lf 100065222246416)) (node (lf 794653) (lf 114912656949392) (lf 112434676543674628493180980) (lf 117659958689846)) (node (lf 1360113478899417126) (lf 53332287348809) (lf 3309861) (lf 133057014022256))) (node (node (lf 122887) (lf 103916399648923) (lf 893029) (lf 3178857)) (node (lf 828746454143238280) (lf 1663051) (lf 139104396091597) (lf 10201096216)) (node (lf 56628003266567) (lf 133605361361107) (lf 13872528070709319761976) (lf 128655343566906)) (node (lf 11879702673) (lf 136903761928345) (lf 3424565) (lf 11879702673)))) (node (node (node (lf 9799024774) (lf 133053122240658) (lf 990912328639266970) (lf 3195205)) (node (lf 5570256915) (lf 12617973936) (lf 66528037642313) (lf 3539313)) (node (lf 120407060603027) (lf 15906480331) (lf 132507057660081) (lf 128653330300956)) (node (lf 1044936280432230536) (lf 16443449557) (lf 3129472) (lf 14630518874))) (node (node (lf 110511187435657) (lf 101167352135846) (lf 121510733455517) (lf 3293523)) (node (lf 30238247673875) (lf 1630279) (lf 1630362445917470794) (lf 3416479)) (node (lf 990878240020267148) (lf 6510223437) (lf 134156727894226) (lf 117659421818926)) (node (lf 128655344124075) (lf 122609976631495) (lf 3482023) (lf 15704342629))) (node (node (lf 13624500363) (lf 16711622809) (lf 12987084341976316444752) (lf 3375457)) (node (lf 118209782145159) (lf 5973286983) (lf 68727060930667) (lf 119856431841296)) (node (lf 6509797401) (lf 50033618231379) (lf 139104664576213) (lf 126456051843126)) (node (lf 1071953480082866342) (lf 66526426882073) (lf 3244331) (lf 138554706460786))) (node (node (lf 96216999387271) (lf 103366643826842) (lf 57731273252903) (lf 3359083)) (node (lf 972878684850667656) (lf 6107521035) (lf 138554573168844) (lf 10201374744)) (node (lf 15503581351) (lf 133605092909203) (lf 136905574121656) (lf 138550948364346)) (node (lf 1974449) (lf 1794139) (lf 3473719) (lf 1974449)))) (node (node (node (lf 2617434119) (lf 4094107701) (lf 53332555817037) (lf 3342661)) (node (lf 10403111059) (lf 1507504) (lf 136905372803303) (lf 3309941)) (node (lf 120409073868939) (lf 15906611405) (lf 1085498367650955440) (lf 138548935098396)) (node (lf 58827831877675) (lf 1761367) (lf 8658067569) (lf 131956025983066))) (node (node (lf 2885804043) (lf 31339772813337) (lf 139103053717661) (lf 3424599)) (node (lf 3691175955) (lf 6912925767) (lf 131407546245347) (lf 3408255)) (node (lf 990895282651824268) (lf 6510223377) (lf 2007157) (lf 126455514972206)) (node (lf 4094009387) (lf 8191327264458147414166) (lf 3244315) (lf 131956831289446))) (node (node (lf 1171471) (lf 33539064487963) (lf 106994141352965631956762658) (lf 3162467)) (node (lf 1253401) (lf 14564270279) (lf 59930564993069) (lf 131951059927056)) (node (lf 319523) (lf 50033618214931) (lf 138555110105300) (lf 136351656640566)) (node (lf 1450033) (lf 66526963769369) (lf 3408175) (lf 1450033))) (node (node (lf 1187857) (lf 68723570860085) (lf 1612345298024710182) (lf 3539307)) (node (lf 6107144219) (lf 120410282221707) (lf 16040943847) (lf 133051108442136)) (node (lf 127005875364007) (lf 1089990970819895442) (lf 68727329366109) (lf 15435874371)) (node (lf 32439284441139) (lf 50033349713947) (lf 3359035) (lf 32439284441139)))) (node (node (node (lf 11208351879) (lf 1499191) (lf 68725718605901) (lf 3244363)) (node (lf 14161240211) (lf 680003) (lf 16712016103) (lf 3408249)) (node (lf 1286173) (lf 5436432455) (lf 64329148424243) (lf 14362001443)) (node (lf 58827831861259) (lf 1540279456911474710) (lf 8657969249) (lf 827488))) (node (node (lf 5033517067) (lf 1515703) (lf 1135028616763703452) (lf 3391835)) (node (lf 5838659591) (lf 127008023060679) (lf 130307900334251) (lf 3539327)) (node (lf 1812127759) (lf 62128917192721) (lf 68727329415221) (lf 136351119769646)) (node (lf 7315365933) (lf 999917328870719638) (lf 3522847) (lf 131957099724906))) (node (node (lf 3154255887) (lf 1414163272303001626) (lf 16242229475) (lf 3424615)) (node (lf 119307280507029) (lf 15638077641) (lf 110016824881924623227781164) (lf 85772107743256)) (node (lf 1315106070263595042) (lf 102158438002440724053245970) (lf 66528305946681) (lf 119859250413626)) (node (lf 1369121227842879504) (lf 136903762043081) (lf 3522863) (lf 1369121227842879504))) (node (node (lf 936828446616682632) (lf 11658617006051033448476) (lf 8781695141208057757862) (lf 3342701)) (node (lf 3959644179) (lf 128656552321162) (lf 70926084186217) (lf 95667980976156)) (node (lf 1515687) (lf 7852433491) (lf 14020102025498287898684) (lf 14362083414)) (node (lf 63225610002451) (lf 1558295504352788506) (lf 3506491) (lf 63225610002451))))) (node (node (node (node (lf 1138823) (lf 133603213598867) (lf 999920078253867210) (lf 3350935)) (node (lf 3422740499) (lf 16980091037) (lf 66528037642343) (lf 3457393)) (node (lf 50031738707979) (lf 7315628109) (lf 13577380161132188794928) (lf 10469769244)) (node (lf 1908913) (lf 16443416787) (lf 139104597409980) (lf 133055269191766))) (node (node (lf 84122371432583) (lf 1396146674501730326) (lf 68725987057693) (lf 3539279)) (node (lf 116558434312338) (lf 1745097) (lf 16712016073) (lf 3219847)) (node (lf 121506572181645) (lf 183623811121166) (lf 134706483716307) (lf 100067235512366)) (node (lf 129204361715851) (lf 122610110881991) (lf 3326211) (lf 16643981408))) (node (node (lf 13624270987) (lf 136901614297241) (lf 6510321753) (lf 3244381)) (node (lf 118207768879239) (lf 126457260597382) (lf 1062978719843958954) (lf 102264245534736)) (node (lf 204817) (lf 131955422757008) (lf 112434676557187076642734132) (lf 119858981978166)) (node (lf 1360113478899417102) (lf 66526963769431) (lf 3326245) (lf 136355548954736))) (node (node (lf 3154239495) (lf 103916399583387) (lf 958565) (lf 3211625)) (node (lf 972861642219094152) (lf 6107537483) (lf 138554573168874) (lf 117657945423896)) (node (lf 56628540137479) (lf 120410819158163) (lf 136905641107641) (lf 131953878499386)) (node (lf 16174686383) (lf 1117012018962530504) (lf 3359031) (lf 16174686383)))) (node (node (node (lf 1543626759) (lf 133053390676114) (lf 999919527894007962) (lf 3227973)) (node (lf 5570453523) (lf 12617973936) (lf 13282160193960349040712) (lf 3391859)) (node (lf 102814874558603) (lf 13758980237) (lf 1085498367919587536) (lf 131951865233436)) (node (lf 1400875) (lf 16443482325) (lf 1958111) (lf 14630559834))) (node (node (lf 13490069641) (lf 101167352135830) (lf 139103053766861) (lf 3342675)) (node (lf 3691192343) (lf 5839069255) (lf 1630362445917470762) (lf 3473789)) (node (lf 990895282651873428) (lf 7583965261) (lf 134156727894194) (lf 119858445107246)) (node (lf 128654538793098) (lf 122609976631447) (lf 3514795) (lf 16107044965))) (node (node (lf 7453250302387237781643) (lf 16711622809) (lf 1859683) (lf 3408225)) (node (lf 819738705199775878) (lf 7047028807) (lf 62129722712109) (lf 9664462864)) (node (lf 6509797393) (lf 63227757764691) (lf 138555110105330) (lf 128655075131446)) (node (lf 1071953480082866318) (lf 66526963769429) (lf 3309867) (lf 138555109113976))) (node (node (lf 79174434898054) (lf 103366643761306) (lf 1612345848116297798) (lf 3391851)) (node (lf 972878684850651272) (lf 7181262859) (lf 16175194347) (lf 126454038577176)) (node (lf 12282290311) (lf 133605361344659) (lf 136905573990584) (lf 14362001475)) (node (lf 16174686353) (lf 51133398278219) (lf 3506487) (lf 16174686353)))) (node (node (node (lf 4764917767) (lf 7852204085) (lf 68725987057755) (lf 3211591)) (node (lf 12013723795) (lf 12617973936) (lf 132506789404873) (lf 3342709)) (node (lf 981886983818403986) (lf 14832738445) (lf 1085497268139327664) (lf 11677319203)) (node (lf 32438747488267) (lf 48934106587207) (lf 8658067553) (lf 133055537627226))) (node (node (lf 5033287691) (lf 66524279136309) (lf 139103053652125) (lf 3473751)) (node (lf 5838659603) (lf 5839052807) (lf 131407546245323) (lf 3441023)) (node (lf 221207) (lf 7583965201) (lf 68727597867123) (lf 128654538260526)) (node (lf 7315234859) (lf 999917878962176150) (lf 3408159) (lf 133056342933606))) (node (node (lf 25839664226315) (lf 33539064422427) (lf 106994141370980030466244642) (lf 3309923)) (node (lf 3825410071) (lf 15638012103) (lf 68727060930637) (lf 133050571571216)) (node (lf 352291) (lf 63227757748243) (lf 2039929) (lf 138550679928886)) (node (lf 26941189365777) (lf 66526426767385) (lf 3440943) (lf 26941189365777))) (node (node (lf 3288473615) (lf 68723570860077) (lf 131407277777123) (lf 3178861)) (node (lf 32437539397651) (lf 129206375243915) (lf 16040943791) (lf 136349643374616)) (node (lf 127005338427527) (lf 1744981) (lf 14020102025498824900700) (lf 15704342595)) (node (lf 63225610018867) (lf 1558296054712647754) (lf 3391803) (lf 63225610018867)))) (node (node (node (lf 13355835527) (lf 31339772796967) (lf 68725718605853) (lf 3359055)) (node (lf 14161436819) (lf 811075) (lf 15638257865) (lf 3424633)) (node (lf 4093878299) (lf 5436432399) (lf 1666395641519816786) (lf 14630469667)) (node (lf 90067113590792198824411146) (lf 1540279456911376406) (lf 3162371) (lf 15435874400))) (node (node (lf 10403029131) (lf 12416639129) (lf 1135028616763637916) (lf 3440987)) (node (lf 5838921751) (lf 118210990497927) (lf 131407411962059) (lf 83572547584016)) (node (lf 157231907782670) (lf 132505178579089) (lf 68727597867093) (lf 138550143057966)) (node (lf 1433647) (lf 1777753) (lf 3277089) (lf 133056611369066))) (node (node (lf 3154239499) (lf 1414163272302936090) (lf 16242262243) (lf 3457383)) (node (lf 101715094462601) (lf 15638143177) (lf 139104396091627) (lf 95667712540696)) (node (lf 1368103) (lf 102158438020455122562727954) (lf 13872528070710125199448) (lf 12483035194)) (node (lf 1369155862660481040) (lf 119311441666201) (lf 3178801) (lf 1369155862660481040))) (node (node (lf 936845489248256140) (lf 11658900734476825231388) (lf 1044962122311188646) (lf 3285391)) (node (lf 6107127827) (lf 1679437) (lf 62129722695729) (lf 100066027552796)) (node (lf 1368201) (lf 7852466261) (lf 139104664527037) (lf 14362124374)) (node (lf 63225878437907) (lf 122610379350227) (lf 3522875) (lf 63225878437907))))) (node (node (node (node (lf 1204359) (lf 102266796662930) (lf 999920078253867162) (lf 3547567)) (node (lf 5570224147) (lf 138551150198940) (lf 62129454243913) (lf 3482023)) (node (lf 85232590957988797898440714) (lf 14027432139) (lf 13577380161131920359472) (lf 10469810204)) (node (lf 1908921) (lf 14295916693) (lf 139104597278908) (lf 136353804124246))) (node (node (lf 10268778631) (lf 1396146124410372118) (lf 105181121517887267174711324) (lf 3162451)) (node (lf 116558702747794) (lf 1745101) (lf 1925227) (lf 3375485)) (node (lf 121508719730837) (lf 183623408467982) (lf 134706483716275) (lf 102266258800686)) (node (lf 129205167022219) (lf 122610110881943) (lf 3350935) (lf 16912449632))) (node (node (lf 11476885643) (lf 1515673) (lf 6510321745) (lf 3342685)) (node (lf 118209782161559) (lf 126458200121478) (lf 1071985919098699946) (lf 9664225296)) (node (lf 794649) (lf 131955422724240) (lf 139104933028083) (lf 12214599734)) (node (lf 1360113478899384334) (lf 53332287348761) (lf 3211559) (lf 138554572243056))) (node (node (lf 385039) (lf 102816351084699) (lf 1892455) (lf 3309929)) (node (lf 972878684850667668) (lf 7181279307) (lf 131957302051020) (lf 119856968712216)) (node (lf 10846928735012479320070) (lf 133605361377491) (lf 136904835801273) (lf 133053390143546)) (node (lf 132503030849681) (lf 977398781112287384) (lf 3408183) (lf 132503030849681)))) (node (node (node (lf 2617368583) (lf 3825639475) (lf 1810525) (lf 3260741)) (node (lf 10134659219) (lf 1540280) (lf 13282196222757368004680) (lf 3424627)) (node (lf 120407060603019) (lf 14832771277) (lf 1085498367919587504) (lf 133051376877596)) (node (lf 32438747504683) (lf 14832803989) (lf 1949918) (lf 126458467762266))) (node (node (lf 1138699) (lf 101167352037526) (lf 121510733389981) (lf 3359063)) (node (lf 5838675991) (lf 6912811079) (lf 1630362445917274154) (lf 3359103)) (node (lf 990895282651873420) (lf 6510223433) (lf 134156727763122) (lf 11677728814)) (node (lf 128655344099466) (lf 118211661586583) (lf 3547567) (lf 16643981413))) (node (node (lf 86321394720907) (lf 1531963) (lf 63229100089443) (lf 3490145)) (node (lf 963853893275631750) (lf 7047094345) (lf 68726792478797) (lf 126453501706256)) (node (lf 6509764625) (lf 63228026200147) (lf 136355885498580) (lf 131953610063926)) (node (lf 1071953480082833550) (lf 66526426865689) (lf 3326251) (lf 1071953480082833550))) (node (node (lf 95667176464522) (lf 102816283967642) (lf 1612345848116297766) (lf 3457387)) (node (lf 1269787) (lf 99740291233316286277107722) (lf 16175194343) (lf 128653061865496)) (node (lf 15503646887) (lf 981902380739747986) (lf 136904768684216) (lf 14630469699)) (node (lf 16174686353) (lf 51133398278171) (lf 3522871) (lf 16174686353)))) (node (node (node (lf 13355786375) (lf 7852236853) (lf 53332555816989) (lf 3342663)) (node (lf 14161207443) (lf 581699) (lf 16175145191) (lf 3252619)) (node (lf 981886983818403978) (lf 15906480269) (lf 1990771) (lf 12214255651)) (node (lf 58827831894059) (lf 48934106587159) (lf 8658034801) (lf 136354072559706))) (node (node (lf 2885902347) (lf 66524279136281) (lf 1135028616763703500) (lf 3490135)) (node (lf 47832446984211) (lf 6912794631) (lf 131407546245291) (lf 3473791)) (node (lf 221199) (lf 62128917192781) (lf 66528306159701) (lf 131953073193006)) (node (lf 4094042157) (lf 972895731106496662) (lf 3473695) (lf 136354877866086))) (node (node (lf 3154255887) (lf 32439015923739) (lf 133606435250403) (lf 3342691)) (node (lf 84122774184073) (lf 13490512009) (lf 68727060930605) (lf 136349106503696)) (node (lf 417827) (lf 63228026183699) (lf 66528306077785) (lf 12482797626)) (node (lf 62125695688749) (lf 136903762043093) (lf 3457327) (lf 62125695688749))) (node (node (lf 5435957263) (lf 68723570860061) (lf 1071984270166999238) (lf 3244397)) (node (lf 32437539397643) (lf 129207314768011) (lf 16040911023) (lf 138548666662936)) (node (lf 1035927981531652230) (lf 5973385299) (lf 14020102025498824900668) (lf 16107044931)) (node (lf 32439284424723) (lf 1558296054712647706) (lf 3440955) (lf 32439284424723)))) (node (node (node (lf 11208417415) (lf 30239992635415) (lf 68725987057749) (lf 3440975)) (node (lf 1220629) (lf 696393) (lf 136905372803273) (lf 3449251)) (node (lf 103914386186389) (lf 5033746447) (lf 1666395641519816754) (lf 786467)) (node (lf 90068884478223274941366282) (lf 1540278906820018198) (lf 3187075) (lf 15704342624))) (node (node (lf 13624254603) (lf 16711622839) (lf 1135028616360984732) (lf 3473755)) (node (lf 100615582834835) (lf 127007083520135) (lf 1071986469458690250) (lf 85771570872336)) (node (lf 237593) (lf 132505178546321) (lf 68727597867061) (lf 102266795671606)) (node (lf 26941189349415) (lf 53332287348821) (lf 3178789) (lf 136355146301546))) (node (node (lf 122891) (lf 1414162721943142426) (lf 827491) (lf 3506535)) (node (lf 119307280507017) (lf 15638012041) (lf 132507057873101) (lf 100065759117336)) (node (lf 30239724199943) (lf 120410953392339) (lf 13872528070710125199416) (lf 12483076154)) (node (lf 1450159) (lf 136903762043033) (lf 3309873) (lf 1450159))) (node (node (lf 936845489248239752) (lf 12685107357) (lf 1071984270166769830) (lf 3375473)) (node (lf 3959644171) (lf 6241755211) (lf 70926084186193) (lf 102265050841116)) (node (lf 1908903) (lf 7852499029) (lf 139104664395965) (lf 126458199326806)) (node (lf 102816619585683) (lf 121510733439179) (lf 3244349) (lf 102816619585683))))) (node (node (node (node (lf 1204363) (lf 133053390700723) (lf 999920078253801626) (lf 3178821)) (node (lf 3422773267) (lf 12685090993) (lf 66527500755017) (lf 3506545)) (node (lf 102814874558611) (lf 14832738507) (lf 132507057856689) (lf 126454307012636)) (node (lf 1908873) (lf 14832836821) (lf 139104060407996) (lf 138552827412566))) (node (node (lf 10268844169) (lf 101717107957911) (lf 139103053766869) (lf 3277139)) (node (lf 1237015) (lf 14228750536) (lf 59930564976683) (lf 3391869)) (node (lf 846763051944411276) (lf 1712209) (lf 134706483585203) (lf 11677491246)) (node (lf 102266259726474) (lf 119311441649815) (lf 3449251) (lf 15435874405))) (node (node (lf 13624369291) (lf 2039993) (lf 6510288977) (lf 3318163)) (node (lf 118209782145171) (lf 1646665) (lf 1941613) (lf 117657408552976)) (node (lf 794641) (lf 1728595) (lf 136905641320661) (lf 12214640694)) (node (lf 1360112928808026126) (lf 66526426882121) (lf 3309863) (lf 136355683172466))) (node (node (lf 96216999387275) (lf 103366643826858) (lf 57731273482311) (lf 3342697)) (node (lf 7969822186296669536392) (lf 7181393995) (lf 138554371817676) (lf 10201333784)) (node (lf 12282355879) (lf 120410953375891) (lf 136905574121688) (lf 136351925076026)) (node (lf 1450129) (lf 1117012018828214424) (lf 3424567) (lf 1450129)))) (node (node (node (lf 4764852231) (lf 4094074931) (lf 53332555817045) (lf 3293509)) (node (lf 12013707411) (lf 1540272) (lf 13282196226605860028488) (lf 3277173)) (node (lf 120409073885339) (lf 15906513101) (lf 1085498367919390896) (lf 136349911810076)) (node (lf 58827026571307) (lf 16443416725) (lf 8658067577) (lf 128657491050586))) (node (node (lf 1812062219) (lf 1515577) (lf 139103053766813) (lf 3408215)) (node (lf 47832447000599) (lf 56630687899719) (lf 1630361895557480490) (lf 3383707)) (node (lf 8117414155484147122316) (lf 7584096337) (lf 133605831098546) (lf 11677769774)) (node (lf 3288703019) (lf 999917878962176198) (lf 3383707) (lf 128658296356966))) (node (node (lf 112710479093899) (lf 33539064487979) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 963870385950048390) (lf 14027399367) (lf 68726792478765) (lf 128652524994576)) (node (lf 1297089471120080912) (lf 63228026216531) (lf 138554908754132) (lf 133053121708086)) (node (lf 1071952929991475342) (lf 66526963769417) (lf 3359023) (lf 1071952929991475342))) (node (node (lf 95667176464518) (lf 1548349) (lf 1612345848116068390) (lf 3506539)) (node (lf 3959660571) (lf 129207314784459) (lf 16175194287) (lf 131951596797976)) (node (lf 15503515783) (lf 1089988771796639890) (lf 2072701) (lf 786499)) (node (lf 1466419) (lf 51133398212635) (lf 3277113) (lf 1466419)))) (node (node (node (lf 10134610055) (lf 93091568025198314593337364) (lf 68725718605909) (lf 3162443)) (node (lf 12013756563) (lf 614467) (lf 136904835915977) (lf 3375481)) (node (lf 981886983751221386) (lf 8707854109071898132620) (lf 64329148555347) (lf 12482723875)) (node (lf 58827026554891) (lf 1540279456911474758) (lf 8658034785) (lf 138553095848026))) (node (node (lf 5033385995) (lf 1405189058262892568) (lf 995415378645057692) (lf 3359067)) (node (lf 3691175943) (lf 98531217821732469624815622) (lf 130307900334283) (lf 3506559)) (node (lf 188431) (lf 62128917192777) (lf 66528306159669) (lf 133052584837166)) (node (lf 7315267629) (lf 999917878962077846) (lf 3490079) (lf 138553901154406))) (node (node (lf 139279) (lf 1414163272303001642) (lf 15705358563) (lf 3359079)) (node (lf 101715094462613) (lf 14564335817) (lf 110016824868412175078228012) (lf 138548129792016)) (node (lf 811043) (lf 102157552558725185994768402) (lf 66528306077753) (lf 117660227125306)) (node (lf 62125695688721) (lf 119311441764505) (lf 3506479) (lf 62125695688721))) (node (node (lf 792713258540826760) (lf 68723570810909) (lf 1071984270166999206) (lf 3309933)) (node (lf 50031738724379) (lf 119860459298954) (lf 1974385) (lf 10469269532)) (node (lf 1450151) (lf 6241820755) (lf 14020102025498824769596) (lf 119861129461846)) (node (lf 63225878470707) (lf 1558296054712582170) (lf 3473723) (lf 63225878470707)))) (node (node (node (lf 13355901063) (lf 1396146674501828646) (lf 53332555767837) (lf 3457359)) (node (lf 86321931657363) (lf 11953940565911115726914) (lf 16712081641) (lf 3506553)) (node (lf 121508719730843) (lf 183623811153990) (lf 1666395641519685682) (lf 15435874339)) (node (lf 102816082649227) (lf 122610110882003) (lf 3227907) (lf 16107044960))) (node (node (lf 10403045515) (lf 12416639129) (lf 14967070935) (lf 3490139)) (node (lf 118207768879251) (lf 127008023044231) (lf 1071986469458690218) (lf 95667175669776)) (node (lf 237585) (lf 131955422757064) (lf 112434528969722038816768052) (lf 12214362166)) (node (lf 25841409253391) (lf 66526426882133) (lf 3260709) (lf 138554169589866))) (node (node (lf 3154239495) (lf 103916399648939) (lf 860261) (lf 3539303)) (node (lf 119309428007063) (lf 8560262142083443769480) (lf 139104127639757) (lf 102264782405656)) (node (lf 56628540203047) (lf 133605092925651) (lf 13872528070710125068344) (lf 126456320278586)) (node (lf 16174686383) (lf 136903762026649) (lf 3326257) (lf 16174686383))) (node (node (lf 1204243) (lf 16980091067) (lf 1071983720075411622) (lf 3408241)) (node (lf 6107389979) (lf 7315497035) (lf 13577380161132188991568) (lf 117658213859356)) (node (lf 1515697) (lf 14564368595) (lf 139104127525053) (lf 128657222615126)) (node (lf 133603213631667) (lf 121510733439131) (lf 3277117) (lf 133603213631667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cb23e6c365075d 0x135a3e7c6cb03ae 0xcbc18f47d188c2 0xa5414d846a8fa7) (w 0x5440ab846c8fab 0x1f6616b82a68faf 0x174a3edc6af0cad 0x1f7632c85d38d3a)) (q (w 0x1f7e3cd84830f45 0x1a023f0c69d0d35 0x1d6a3f1c69b0d3a 0x115423a47e581fe) (w 0x1fa61ed82a68fcf 0x156a2e7c6af0b9d 0x3fc3af47eb8906 0x1ab42c447ed8f1a))) (q (q (w 0x1abc34b45af8b5e 0x1fc635786ac8fdf 0x1a5a3f9c5890c92 0x120c3f5846b0fb6) (w 0x17c635785f08fb7 0x11c43fac5a90cb5 0x1fc63f886968fef 0x1fbc2f147f98b12)) (q (w 0x1fee357867c8bc7 0x1ff62c485050d5a 0x19d22dcc5ad0b71 0xa7c26b860b0d2a) (w 0x20060af81c08fff 0x1c2a2e7c5cf0cf9 0x1622401c791082a 0x16dc2d588058d6e)))) (q (q (q (w 0x16242d686b8900f 0x175434285b49013 0x202e06183b68b6b 0x22406c1950385) (w 0x9c42ba480f8406 0xeda408c58f0a7a 0x195a409c2cf05ae 0xb3c16148158ff6)) (q (w 0x72c02184c0902f 0x206e26d850a9033 0x1da240ec3dd0ad9 0x3aa40fc28304fa) (w 0x193c3264821848a 0x2096342861e9047 0x209e2c483230d6a 0xa42414c2550449))) (q (q (w 0x193c310482b83d2 0x169e2d385e68c43 0x424416c10d0011 0x18de3578636905f) (w 0x17ca2fcc5ab0bf1 0x16ce2d988318d52 0xa322fcc5f90c7d 0x16943084833850a)) (q (w 0x162241ac5c3053e 0x20242f648378d66 0x1fa61eb87e89013 0x44a41cc5a90ba9) (w 0x962089c115000e 0x1a74318411583de 0x20f6357862c9077 0x1a2628285ad0d11))))) (q (q (q (q (w 0x16242ea86850d69 0x176241fc1c50bab 0x10ac15348418b5a 0x211641e86489087) (w 0x16da423c6a90d4d 0x181c14f45ab8b56 0x5642d285c28b6f 0x170e01f81ce8b4b)) (q (w 0x15b2424c5450ad5 0x114133484b82fa 0x684260484d84d2 0x214641d839a909f) (w 0x1792429c1e30515 0x151429548559062 0x216622a84be90af 0x192442dc6af0c35))) (q (q (w 0x217e354863890bb 0x21863db84910f89 0x218e3c084910ef9 0x21962c9858f0f45) (w 0x219e2ca85990f45 0x21a60b4849508f9 0x21ae3a285970ea1 0x15b22e9c5d30bcd)) (q (w 0x49405245e78306 0x236046886d871a 0x9aa437c48308dd 0x170e2c5819f0b86) (w 0x1ed2438c42d0251 0x1442439c79b0b2e 0x3bc3834817902e 0x193c35b48758ebe)))) (q (q (q (w 0x1e7c2cb87c28d6f 0x7f4115486790ce 0xb6c28840bd817a 0x16a434141fd85ae) (w 0x1ca41e187388b53 0x1e9420d878890ef 0x1abc33448798e06 0x1a3634e868c8cd3)) (q (w 0x1e3243dc4c70a19 0x71a43ec74302be 0x1a842cd45d38ba6 0x56400085bd10ff) (w 0x63e0c781971103 0x157a441c4810ab9 0xf442af48858a6a 0x2226354868a910f))) (q (q (w 0x2445c195038d 0x15d22cdc59d0b36 0x178c2b0459d8a62 0x1aa42e845e38446) (w 0x1ce2447c5f3111b 0xec2448c767032a 0x16b42fd48938552 0x17ee11a88868b5b)) (q (w 0x15ca2f8c5f10d49 0x10c26248878846 0x136c25f48958082 0x1fee3fd861a912f) (w 0x160244cc5310b01 0x7dc290489b89b6 0x210e2138842913b 0x227e3f480bf0761)))))) (q (q (q (q (q (w 0x16f2450c48105bd 0x228e0ac86250d42 0x9aa345c88d0d15 0x1a1433643ff87fe) (w 0x22960bb81ca8cdb 0x12b2453c1f704b1 0x1aa433548a9832a 0x1da456c5e51157)) (q (w 0x131c2c348af83ce 0x95a459c26f1163 0x124c28548b58b5a 0x22e62e781c2916f) (w 0x19aa23cc15b08f1 0x131c285466b911a 0x18963508624911b 0x14c42af48bb8c0e))) (q (q (w 0x22fe3508616917b 0x622460c1d10a05 0x15e2461c2d505a6 0x20f433e48c58992) (w 0x231e1b2840a907b 0x1962464c4c90a05 0xe1c15348cb8d3a 0x1fbe3f7861a919b)) (q (w 0x233e28581830a1d 0x15aa468c6a90c5d 0x73a469c567030a 0x19b425648d58346) (w 0x176634485d891af 0x1412344c1d10521 0x21fc30346818d02 0x115a43fc29f0002)))) (q (q (q (w 0x220246cc4f509e6 0x154246dc1f103ea 0x5fc146457d8afa 0x12042b448dd851e) (w 0x238611c828c91bf 0x160241ac83502b1 0xac15348e38712 0x239616882c08057)) (q (w 0x10e621c82a50875 0x101a21dc64f0d0d 0x202a343c42b05de 0xe2c294480b8fd2) (w 0x23a61b0840511cf 0x128e25183d90acd 0x2162475c5850e75 0x324004485989e2))) (q (q (w 0xc1c20240c9818e 0x1fc42af48ed8816 0x23be29987f18b12 0xfcc478c85f0d61) (w 0x164c20988f38b12 0xb8c174887e91eb 0xb64167847c91ef 0x100c02382f891f3)) (q (w 0xc4427348fb880a 0x1204298855a91fb 0x143247fc4750a52 0x2174224490183d2) (w 0x12a242ec32f0642 0xd2443f49038992 0x594238490586a2 0x242635a8588920f))))) (q (q (q (q (w 0x243632d890b8d0a 0x243e17380f107ed 0x1b62488c8fd0a15 0xfda489c6bb027e) (w 0x22940e749158826 0x229626f84bc839f 0x14aa21dc43b0c99 0xcdc27f491783fe)) (q (w 0x5f423f4919890a 0x2024110491b88ea 0x1b6a48ec1ef1013 0x51c0a286bf004e) (w 0x242c30f491f8e5a 0x1cb2491c3251243 0x1be2492c6db028a 0x249e0a080eb0142))) (q (q (w 0x1dc03c8509067d 0x14261228926867f 0x51c35f49278e5a 0xf5c48f89269253) (w 0x604148491f924a 0x249e26d873a924b 0x88248fc91f0881 0x11ac2408569045e)) (q (w 0x18d432785eb0cba 0x249c39a45eb8736 0x24ae2ca858f124f 0x10a4496c1410df1) (w 0x247c204872d125f 0x16642c98926923f 0x151c1ea88d2924f 0x24ce19784fe9263)))) (q (q (q (w 0x1afc36d8027067d 0xa943968147028a 0x17ae05785ea867f 0x504220882f0df1) (w 0xec19f49358e5a 0x11da19fc91f007e 0x79c148491f892a 0x24e61f48440926f)) (q (w 0x24e4395892f0811 0x194c229846a925f 0x24be497872c9277 0x1b6a49ec2830519) (w 0x8e4148493f828a 0x1cb24a1c1e91283 0x1ac42c44927924e 0x1a9c4a3c6a9128b))) (q (q (w 0x1be24a5c5751293 0x15d420d826f025e 0x1ab435786a50ae6 0x1ce439d892b0b12) (w 0x151c2a4838f0716 0x12dc39585290a62 0xcfc17a803d008e 0x1adc31a412f898e)) (q (w 0x1ade1cd833f8b12 0x2fc1da494d8562 0xb0c396893f07ae 0x24ba4a7c12f0012) (w 0x69a497c94f126a 0x162c29784c5101e 0x254616183b4926b 0x4bc49a8455125d))))))) (q (q (q (q (q (q (w 0x21dc05d8850925f 0x1ca415885890d66 0x8043918731129e 0x1ce4495872d0012) (w 0x12dc294852f0a8e 0x246a428c12f125e 0xbdc428843f0582 0xa94097892f096e)) (q (w 0xa0437c412f8b16 0x104c20a873b0503 0x214620988eb096f 0x53435f823d126d) (w 0x17ac39148eb8e5a 0xf7c36d82b111d6 0x112c0f788d30776 0x24c4294852d0e52))) (q (q (w 0x8b22f5c7310a8e 0x3040b588eb847e 0x24be0a286db0183 0xa32428c40d10a1) (w 0x8c284493584fa 0x51c36d86bf07ae 0x15ca284c72d028a 0x1424097494f9292)) (q (w 0x254e308829e8a13 0x255606980e50db5 0x18bc2af839b045e 0x15cc35386a90d32) (w 0x15241c7873b0826 0x8b2317c5310712 0xe6c11780a702d6 0x1a7434b86310abe)))) (q (q (q (w 0x162435686b30d5e 0x24bc39146998a62 0x1a9c468839a925f 0x104c3178573014e) (w 0x18be29885490e76 0x24bc35bc0bb0d6d 0x1cb439482b110ee 0x1cc409785eb0a12)) (q (w 0x151c34c87388a13 0x5bc48f45eb8a52 0x1154294854909d2 0x249c2844699854a) (w 0x4be2c5812f0d32 0x120c284c90d08d5 0x12c42c646998e6a 0xe24486c52911a3))) (q (q (w 0x24324abc3af125f 0x11aa4acc12f0a8e 0xcbc40ac4ff102a 0x193c31a495b8906) (w 0xac4317890c8c6b 0x694407495d898e 0x1ca443b895c92bf 0xac435b495d8e72)) (q (w 0x258e398872312c3 0x255c4ac895d0e59 0x4bc398872b0586 0x81400381a692af) (w 0x9742d686b892b3 0x914148495d8b12 0x259e16183ae92cb 0x9d412c85f10af1))))) (q (q (q (q (w 0x25c00481110e4a 0x20bc37c80ed03de 0x109c1c5873b0a5a 0x255c2058403081a) (w 0x163213ac12f098e 0x9d613a812f0966 0x120c3f587e309fd 0x17b22f8c7310e6a)) (q (w 0x7c1d945ed8c0a 0x1f8e4978605875e 0xac413a85250bd5 0x234429745eb8e62) (w 0x1ca4486812f0bd6 0x258c09782750fc6 0x4bc13a87e30e52 0x21dc2a388d28bd7))) (q (q (w 0xeec09782750fc6 0x8bc2ae42758e5a 0x9d613a85ea8fc7 0x17ae39a832f0be1) (w 0x17c61cd86850c65 0x10ee27f843b0891 0x8bc148482f865e 0x24360c2829091a3)) (q (w 0x69a497c1e9051d 0x4bc2c6495784ca 0x892097c27509e2 0x166439642758bda) (w 0x1cb24b4c73512c7 0x249c097496b8b26 0x12041dd856c825f 0x91c19784ff0892)))) (q (q (q (w 0x259e3028966924f 0x1cc0e8807b0d7d 0x9042b6407380a2 0x14a4298894e80f7) (w 0x15a24b6c73b0b22 0x25c6240896f848e 0x1cd446983bb0876 0x1a0e485868292e7)) (q (w 0x1ce4241890b89fe 0x1494197897312eb 0x1cc439a859112da 0x1374263873b0826) (w 0x25b609782a709be 0x1ce44bbc2470ad9 0x13fc1dd84810906 0x192c33f832f0892))) (q (q (w 0x14c42b986a70d52 0x131c209896d0a5a 0x137439887350b22 0x4bc15384df0e76) (w 0x25e63fc87ea92db 0x11c41dd85f10cb5 0x8ac0ad884b014e 0x1cb22f8c2410452)) (q (w 0x1144ab465b92da 0x11aa425c52f098a 0x162424086b31196 0x1c8c121856912af) (w 0x234c1dd83e50d6e 0x1ca439a85910a4a 0x2052121c44b0e62 0x92c2b688158902)))))) (q (q (q (q (q (w 0x1adc1dd83c50db6 0x1ce412185f10e46 0xcbc425844b12b6 0x10fc394872d0562) (w 0x1cac20184090b16 0xc4418484c70cb6 0x137c39d87350b22 0x4bc15384dd0e62)) (q (w 0x5b44af89588be3 0x126423a84770042 0x14a429784c50aa2 0x137c2f8845509e2) (w 0x4be09782a70612 0x1cd42cc852712e5 0x192c33f89268a4f 0x14c42b986a70d52))) (q (q (w 0x149c29545f18b32 0xcbc2f8858d0962 0x104c39a812f098e 0x234a258c4df0e76) (w 0x12c4153837f0706 0xcbc48544b1825e 0x1ce424184c70b32 0x1cc439a872d0962)) (q (w 0x13fc41e83968963 0x149e2cc832f0562 0x3b408d812b0df1 0x18ec2bc83f504de) (w 0x18c4357869d0d4a 0x21dc15883970c5a 0xe0c1c0872911a6 0x104c1af838506fe)))) (q (q (q (w 0x137439d82a70b26 0xd1c26384b109b6 0x46e3968731025e 0x1ce443b84830a4d) (w 0x149e15883968963 0x187428180730645 0x18c4357869d0cfa 0x1ce19783970c5a)) (q (w 0x194c2b684531029 0xa7c30786470496 0xf041e283bd0db6 0xac403983bb0be3) (w 0x1cbc3898727065e 0xd1c26384a50a2a 0xbec39a8731025e 0x137426f873b0b26))) (q (q (w 0xd84153830f062a 0x46c39583650e52 0x1cd4258872d025e 0xd8439482a709ba) (w 0x1cb408d872b06ca 0x1cc40978347098e 0x18763fc85608237 0x13ac2c6463b846a)) (q (w 0x14c446989748cb7 0x1cec20989490ae6 0x1cac153832f09be 0x131c21f835f073e) (w 0x166408d8731025e 0x17c443b411b8e6a 0xcbc15880730776 0x1c9c17d830f062a))))) (q (q (q (q (w 0x129428a872f0e26 0x1cc40978347098e 0x46c39487350b32 0x183c32386908be3) (w 0xcd4109829f0a82 0x246427f855b0ac2 0x120c2cc867d0d2e 0xe0c46984b08cff)) (q (w 0x1ca42f882a706fe 0x4bc1a384c70236 0x11aa08dc7350e62 0x46c39644b18906) (w 0x17c60f689648237 0x51c0a286bf0db6 0x205611c82288ff3 0xfe241ec33f072d))) (q (q (w 0x2cc47b83250272 0x18c430f839d0172 0x1aa434e86850c72 0x162435886b30d6a) (w 0x234c39c883d078e 0x1cbc38987270562 0xe0c1bf8373068e 0xd7c39483610e56)) (q (w 0x4bc08d84dd054e 0x234c39c46398e62 0xdfc1c186391256 0x4bc08d84dd054e) (w 0x11dc0bc856c8237 0x120441746398932 0x234a358c3a908ea 0x137c2a282a706fe)))) (q (q (q (w 0xce403e86be905f 0x1a9c354864b0892 0x13a2325c4130ae6 0x13c42c646a7854a) (w 0xa7a41ec11b0d53 0x5dc325460b8c16 0xc3c18a847702f6 0x14c41c182a70932)) (q (w 0x46c2788455098e 0x192e097882f0e76 0x26c35886a706d9 0x1154263864b0a56) (w 0x20f439a811b09e2 0x20bc39d841307d2 0x2ec110464b825e 0x1ac61dd86388d4f))) (q (q (w 0x46c27884550c96 0x212e24c84748c97 0x212a325c64b0e59 0xd1c26380730552) (w 0x4bc08d84f108aa 0x1cb418783150d62 0xd941b08729054e 0x1154097864b0e56)) (q (w 0x1ce39a811b09e2 0x11d423b80210581 0xcbc24084fe8c97 0x18b4357867d0c96) (w 0xea43948877072e 0x4bc1a384c7107a 0x1cc48d82a90e6a 0x1ce08d845509e2)))))))) (q (q (q (q (q (q (q (w 0x96c2f9c9470be5 0x20f612f82048d63 0x159a039c0730e59 0x1254325484b8922) (w 0xd7c27884551233 0x4bc03984dd054e 0x25ac39d40738236 0x1cc4958739105e)) (q (w 0x1fcc2244073825e 0x46a097c4130237 0x1cec2a28581081a 0x259c1dd8073025e) (w 0x1602097c735065e 0x2fc49f482f8a8a 0xb8426049278012 0xeec08d492b8316))) (q (q (w 0x10344b38947865e 0x4bc39582ef0806 0x4be3968735054e 0xa424afc0ff04b9) (w 0x51436d82490bce 0x1abc32484490776 0x179e20985890d5a 0x1cec41784331259)) (q (w 0x1cb4395832f0bce 0xa9c039812f087e 0x2d41ce412f8e6a 0x11c40b1890511ee) (w 0x183c323865308a6 0xf041de82e9053e 0x196430f84490fa6 0x1a7434286490c62)))) (q (q (q (w 0x1ab435986b50d5e 0x2d62c4832f0562 0x129439787130e4e 0x1cc439a82a705f6) (w 0x179e20987290e46 0xbbc201842d1259 0x1cb415385e70e56 0x1cd44b1812f0a2a)) (q (w 0x1cac05a872c8bcf 0x1cec417840d1086 0x1c4c39387230bce 0xbec25285150e5e) (w 0x258c0978729054e 0x2d639880730e6a 0x114c483800d08e1 0x183c32386530b8e))) (q (q (w 0xc8c1e083bd053e 0x192432c861f0892 0x1ad4357869d0d0a 0x1c4c39386ad0d66) (w 0x171e19782b10e5e 0x168424286471275 0xd440058001120a 0xc8c1cb839b05d2)) (q (w 0x197430d862d0fa6 0x1934324864f0d5e 0x179e19782b10892 0x14542e3c5c70b11) (w 0x1cd44b182fb094a 0x104c39482190e62 0x100c20685c68c63 0x1454318872b05de))))) (q (q (q (q (w 0x1ca415382fb094a 0x1cc439a8963025e 0x2d639680b50432 0xeec39585e70e59) (w 0x20bc469840d1086 0x2d410cc73b0a8a 0x145439787130e4e 0xa9c17d8731094a)) (q (w 0x1cd44b1812f0e52 0x3fc1fb40b580e6 0x258c09789388b8f 0xbb2318c0b50e6a) (w 0x1f4c19186170066 0x1a14303861f0d42 0xf041de86b5053e 0xf0619786b70b12))) (q (q (w 0x181e1cd88450891 0x129439787270781 0x1cc4158873512c6 0x185e11e82288783) (w 0x1964238824302b6 0x1c8c2c486b30d3a 0x12f422582b10782 0x18c439582ef0e5a)) (q (w 0x4bc39482a705f6 0x1cc4039873512c6 0x1ca410c80b50b16 0x1c4c3938963025e) (w 0x1cc25285150e5e 0x1cd415382fb0e62 0x4be307829e816b 0x17042358647055a)))) (q (q (q (w 0x14f429481590896 0x19743f585310a76 0x1354326864f0d3e 0x120c2ca843b0892) (w 0xbbc2014219865e 0x86420684130e56 0x1c9c39689670776 0xbec398872f0e26)) (q (w 0x2d439c8735054e 0xf0622585288487 0x19643f5846b0a62 0x1acc357869d0d2e) (w 0x18c624185950d5a 0x162232cc5510a51 0x1422318c5950c62 0x1ce424185950562))) (q (q (w 0x196422587310e6a 0x90c39480b50ade 0x1a740db86808487 0x17ac339869b09ae) (w 0x194429886a10ab6 0x1c9c22584530a52 0x129428a872f0e26 0xcbc39884830b2a)) (q (w 0x10342c044d78e6a 0x14c435786490892 0x165423587db0cae 0x1cd419787310906) (w 0x1fac20688988bd7 0x165432486970892 0xcbc1dd85af0caf 0x1654039872d12ce)))))) (q (q (q (q (q (w 0x1cc439a80b50e72 0x17aa339c2430e76 0x1cc43b82b109ae 0x1ca439c82fb0e62) (w 0x90c339872d0e76 0x762121c0b5054e 0x13fc282814709aa 0x76635686af0cfa)) (q (w 0x183c32385dd0b12 0x8641e783cb053e 0x1cbc38987270826 0xcbc39c84830b2a) (w 0xf2c0db87fe89af 0x195c27f8505079e 0x165439787270cfa 0x16222eec73b0906))) (q (q (w 0x177435786ad0b2a 0x1cc417d8735065e 0x1cb439584d7094a 0x1cd439c82fb087e) (w 0x114c28444d78e62 0xa7c30786470ca6 0xac431883c7077e 0x145439787130e4e)) (q (w 0x120c2ca82fb094a 0x1ca439887350e72 0xa9c05a824309ae 0x2fc36d40b580e6) (w 0x90e1dd83d10766 0x3fc07882810e49 0xd441a488f68503 0xc7c1cb84870022)))) (q (q (q (w 0x186c316846b08e2 0x192432786af0cba 0x165c22486070c9a 0x24a439640118562) (w 0xa9c03988cf0676 0xa7a05ac0b509d6 0xf544b344d79176 0x1abc30d87d28a13)) (q (w 0x11242f3864905c6 0xe1c417873b0826 0x234c158832f0776 0x1c9c275873512d2) (w 0x129428a872f0e26 0x181e2a3873100e6 0x183e0a381ed0d7d 0x18fa316c3df0ad5))) (q (q (w 0x181c2c646318c9e 0x2d4284872d0e52 0x234c1c384028a13 0x1424395858d0976) (w 0x142605a85470a52 0x1422303c9310169 0x234a303c6071272 0x25ac39d882f070e)) (q (w 0xf7c49f463f8a8e 0xf7c4ab856687bf 0x10fc394872d0562 0x142431f86070e56) (w 0x1cc2a385290896 0x1cd21efc0b50e62 0x134c2f3450992f2 0x196c39a45e78826))))) (q (q (q (q (w 0x21dc158862f0bce 0x1c4c39389670e52 0x1ce425285150e5e 0x1cec1c4873107be) (w 0x1cc22f3c0b50a92 0x142439846078d32 0x18be27588ce8a13 0x18fe3e987ef0fd5)) (q (w 0xe6c11780a712a9 0x1a1434b86330abe 0xc7c30d861f0d5e 0x1cd427588cf064e) (w 0x1ca443b82b10c7e 0x1cac20182e112ce 0xf7c39c80730bce 0xe3c1c485310e62))) (q (q (w 0x157e39680b50716 0x86421dc4d30875 0xcbc241872b0826 0x13ac25d87350806) (w 0x163439787130e4e 0x1cc41ef87390e5a 0x160439d83bb0a52 0x1cc2af80b5070e)) (q (w 0x1ca415886988977 0x14a422587390e62 0x157c1ef896709d6 0x109c2c044bb8976) (w 0x12ee25d858c8abf 0x12fc25e804905ed 0x17ce2f982588bcf 0x120c10c832f0875)))) (q (q (q (w 0x256c2b887da8433 0x1cb221dc2b10432 0x17ac39d461f8b2e 0x1c4c39387350876) (w 0x14a4225861f0e5e 0x1cea2f5c7310562 0x193620684130b02 0x1cbc38987270022)) (q (w 0x21dc3fc85ea8023 0xf7c39487390e5a 0xb8425e45eb80e6 0xac421d863f0896) (w 0x18fe3fc87348877 0x1cbc38987270876 0x1cb443b858b0e62 0x17ac29885490e76))) (q (q (w 0x1ce430f84bb0e52 0x10ee1ef8073016a 0x13fc30884d3053d 0x1abc2ef867d0c06) (w 0x86435681d90592 0x1c9c20985890c0e 0x1cc4241872f0e26 0x24b20ecc735065e)) (q (w 0x76439d85810862 0x1ce43fc861f06e6 0x1cec3fc81d88433 0x179c22582190a92) (w 0x10ec21f872d0e56 0x1ce430f84bb0b16 0x2d4152837307be 0x23c41fa40b580e6))))))) (q (q (q (q (q (q (w 0xac418f41d98b12 0xb2612f81a68433 0x192c43b84810ab5 0x24c00443df8e72) (w 0x10fc1d986050877 0x186c357869707be 0x1cd417082f70fa6 0x12ee024891b0552)) (q (w 0xbdc2c6843f1231 0xe242a384bb0092 0x14a4298872d054a 0x115425e88590a5e) (w 0x12ee05a84f100e6 0x11d432583a30c71 0xb242c386590932 0xc1c42c852f0092))) (q (q (w 0x115425e84bb054e 0x163405a84f100e6 0x1cea164c0b509e2 0x165c2c987390a8a) (w 0x115429482c90e5a 0x7411440b5816a 0x96c39242c98456 0x12ee11e856a8747)) (q (w 0x231a052c08f0149 0xe2c2be45df887e 0x6760a9819c8afb 0x122a2f5c5950fd5) (w 0x118c2a0448b88be 0xade14a82b68a83 0x1232176c29705d9 0x117c247448d88be)))) (q (q (q (w 0x150e2318542891f 0x59229fc4630a7d 0x118426c416582a2 0xd6e14c835a89b3) (w 0xd621abc29906ad 0x54c0cd43598532 0x11460ab84508337 0x114a227c157089d)) (q (w 0x165c2fd445382ae 0x18462cc885c8bf7 0x23da0c7c153031d 0xa64482461b852e) (w 0x16862d080008c3f 0x22d1c5a30001 0x16f40ac40018b3e 0x16f62df81588b3f))) (q (q (w 0x85a0acc5c102b1 0x182414f42178bc2 0xa7e306829e8b7f 0x85a2c4c6b90b11) (w 0x1a8432842178d3a 0x16fe35185be8b83 0x182a000c6950001 0x19ec2de45e18d2a)) (q (w 0xa7e33d829e8b7b 0x1682304c6470c51 0x191c09745a18c8e 0x173630185cc825f) (w 0x11422d1c6030b45 0xa6c22744518536 0x114e14d8452889f 0x113a228c45d08a1))))) (q (q (q (q (w 0x1174229444f88ba 0x2094173821888a7 0x89c10242199212 0x8d405588088c07) (w 0x3fc17383f88c17 0x18a642f89448c1b 0x143a323c2e711e5 0x26c295464f8622)) (q (w 0x25242bb465186da 0x99c02281aa8caf 0x1a0c28141ab84d2 0x19ee1c088e68ce7) (w 0x1a0629583830a5d 0x66a342c4ed0b19 0x19b448446958202 0x1ccc39a89030d33))) (q (q (w 0x172c34a859a8d37 0x6cc181812f0b6e 0xfe401882b30556 0xc7c25484af07e6) (w 0x209433686310642 0x1c9c3978909100a 0xfda2e5c2e70e26 0xaa448d46958c52)) (q (w 0x1a7e2a3884a8d3b 0x1a8615982ab10fd 0xf0220dc41b121d 0x112c25446a3868e) (w 0xdb604a836c8d5b 0x1abe22885a30ca9 0xa32359c5a30c55 0xd1c29646b5848a)))) (q (q (q (w 0x1f6e11a87f08d73 0x24423f5c2e70e65 0x132433947ef8922 0x1ffe15f80088ce7) (w 0x186a417c4950a15 0xb9c1f9484586aa 0x217627485e69097 0x161437c838f0255)) (q (w 0x2266076828101e2 0x1cc245dc4c71181 0x8bc14548c19236 0x12240da8834918f) (w 0x13fc28185751022 0x22473c67d0d4a 0xbc1fc40198032 0x18d41cc48f18642))) (q (q (w 0xacc155861a91ef 0x19960978664920b 0x22483c5a30ccd 0x2461d986050122) (w 0x24462018405008e 0xac4460491986ba 0x30c00448c18552 0x134c41a489f913e)) (q (w 0x9bc146483589aa 0x24c615888269253 0x100a49cc4c909fd 0x744147493b85c2) (w 0x255e494857692ab 0x13924adc54d0b01 0xa9c2a4864d00e6 0xcbc39b811b12c7)))))) (q (q (q (q (q (w 0xc430f49698e6a 0x12bc3e983210566 0x1c4c39782e70b96 0x18844a288ab065e) (w 0x13c41ef45cb900a 0x11442e5873308aa 0x1224207812f0ca6 0x1f84411855b0892)) (q (w 0x1cbc3948837100a 0xcbc39b87390e4e 0x184c15b496b88ca 0xc84244800f0b7e) (w 0x1f84310855b0fa6 0x25b61978837100a 0x1cd4393872f081e 0x1ce4284846505f6))) (q (q (w 0x25ce39582e70722 0x18ac15b829d06b1 0xbc04485a30c2a 0x1f4c1f983f7001e) (w 0x1844324885b0c6e 0x1c9c17389730892 0x25a439a832f0e26 0x1ce428484650e56)) (q (w 0xbcc3ff429d8722 0x13c41b484bd1236 0x1ccc03980b508aa 0x1ce4284896b053a) (w 0x25a417d87350e6e 0xa0c37c429d8e56 0x103420a85850fff 0x2014411844912d3)))) (q (q (q (w 0xfda4b5c735065e 0xc1c25e42818502 0xa74298896a92e7 0x1ffc2c3429d8e56) (w 0x1cac4bac40d082a 0x144192497b89c2 0xc9c307851292fb 0x208c270897b0892)) (q (w 0x1194245497b900a 0x16fc294866308ae 0xfcc1668329068e 0xdcc2a489690892) (w 0x156c240897b054e 0x20143f0885f1046 0x1ccc1738837128a 0x1cdc39587270e5e))) (q (q (w 0x69c25f496989ee 0x19342c38523096e 0xb84479497b881a 0x233c193801091e7) (w 0x112c22a85230e62 0x13ac05a80730e72 0xbcc4bd88f28023 0xd1c00885e7097a)) (q (w 0x25a403980b509d6 0x1ca439b872b0e72 0xe5c08086a092d3 0x14a40f7834704b2) (w 0xa9c0cc844b0d02 0x1c9413784ad0952 0x21442c284c709c2 0x1034208837d0c9a))))) (q (q (q (q (w 0x14c438987270e5e 0x6cc26c410185ce 0x19d40ccc4af0952 0xca429485e10896) (w 0x11241a38349065a 0x22ac411810107e6 0x20142d6883b10be 0xb9c2c48837128a)) (q (w 0x13dc39d87270e5e 0x25cc2f341018a62 0x1cc27580111136 0x25a429881010e66) (w 0x1cdc39d872b0e52 0xd2614185868023 0x105437c840d09c2 0x14a426386ac8d43))) (q (q (w 0xa9c2a4835f0c9a 0x7b428946ad8d42 0x112c2a4852892d3 0x131c27084a9054e) (w 0xc9c19886bf12d2 0x1ab41f98449068e 0x22ac411855b0902 0x251440287e110be)) (q (w 0x1612356c2e7106e 0x25a615385490506 0x103420a86f90d42 0x1604186882e8d43) (w 0xa024b9c4e109da 0x18de22486490c6e 0x13b431b8327105d 0x135c1ac46378b06)))) (q (q (q (w 0x224196832906b3 0x208c1f983f70892 0x131c254866f0c62 0x1ab6356873689af) (w 0x25ec29182f30979 0xc3444d482f8c9a 0x25ee2758523119e 0x20bc4bd88f30979)) (q (w 0x13ac1a3835f054e 0x1ab43998073016a 0x212a356c7370e72 0x217c4b38733068e) (w 0x233c4a2858b09d6 0x13844b98581061a 0x135c31b482f8d42 0x1ccc225845705ce))) (q (q (w 0xdcc1af80b50a52 0x14c4350882f054e 0xa7400883910d5a 0x1cec39587270e5e) (w 0x12dc2c340118e6e 0x13c4460429d881a 0xe5c158873108aa 0x168a25bc0b5068e)) (q (w 0x12b41fc80350102 0x23c42d144d785ce 0x113c29080830c36 0x194c1a484c709ae) (w 0x105409789530df2 0xacc2068411081e 0xe6422482b10556 0x22ac3108823072e))))))))) (q (q (q (q (q (q (q (q (w 0x201441d868d10be 0x1cd41978837128a 0xd3c38987270e5e 0x254a31bc7290107) (w 0xaac159841109ae 0x22ac1cb839907e6 0x20dc4a2883b10be 0xa9c399837305ce)) (q (w 0x1cbc26384e109b6 0xd3c4ba87130e4e 0xc6422444d78e5a 0x217c411839707e6) (w 0x20dc4a288051076 0x1ca41a7863709ae 0x3c15b43198e5a 0xcbc19087d3056f))) (q (q (w 0x9bc0d7825a89af 0x21442c281590e4a 0x1c4c39785310a6e 0xfac28d4637881a) (w 0xb9c1f7844f0c6e 0x4bc309865309ae 0x140c24184890b7e 0x1044393872f09fe)) (q (w 0x16242d6832f081e 0x201431088370d1a 0xd2231bc5af0cfa 0xe4439c8637098e) (w 0x1ab620a86f9081a 0xcb4018806110fd 0x11d4154831f064a 0xd5428b855b0902)))) (q (q (q (w 0x1cc4276889907f2 0x12a425682a7089a 0x1c9c39784c709c2 0x129422d82e70e26) (w 0x136c399882f8a2a 0x22ac31089751097 0x251440287e110be 0x10442068739106e)) (q (w 0x1cb43568735081e 0xcbc08d43198632 0x122e245855a8d5b 0x20dc3f0844d0a2e) (w 0x178433186750332 0xb9c323834d0b7e 0x143a0ccc9451156 0x1ccc26d84eb0c1e))) (q (q (w 0xc9c19683290332 0x1cbc40288230892 0x1ab439a873b0e4e 0x1cec39683190e72) (w 0x46395872d0022 0xc6600785a30c29 0xc8426b8355006a 0x191c25683f70fa6)) (q (w 0x2514455885f05ce 0x185619788050c42 0x135c1aa802f0631 0xfcc1fb87d30642) (w 0x4c09d4319865e 0xfc430d80610646 0x194c227851b06aa 0x185418c82e3025e))))) (q (q (q (q (w 0x1cbc27f85550906 0xf0c1e787130e4e 0x1a342c485b90796 0x18844a2885f106e) (w 0xcbc2d7867d100a 0x10c421982a68633 0x1be4141858706ab 0xc6426384d78282)) (q (w 0x226421886f88c2b 0xb9c33ac3f7121e 0x138426d82a70e66 0x22661a3864690a3) (w 0x185439a885109ad 0x259230ac94510be 0x120c282885183a2 0x110c30a48c1865e))) (q (q (w 0xc8230ac7390e56 0x18841fb88f1826a 0xb9c4a2880510be 0xcbc039873311e7) (w 0x12f417083f292e7 0x2d422a84f1068e 0x1cac4b984d692eb 0x19bc318867492f7)) (q (w 0xd7c294844b0952 0x1ccc15382e70a92 0x135c263807309c2 0x21dc395897b0e6a) (w 0x110c39d86150e6e 0x1cb2008c72d0022 0x19e230ac735128e 0x20c31b46758b4a)))) (q (q (q (w 0x1cd439c872d0776 0x19341c4895a8107 0x1cb428a8083098e 0x14c44b64083881a) (w 0x1cbc2d7896b0cfe 0xb9c39a873b0e4e 0x1ce426380730e66 0x216231bc7370722)) (q (w 0xfbc399825b0316 0x16244b685ad05ce 0x103c20887270e5e 0x5b447543ef88ca) (w 0x9bc1f785088cff 0x19342c387250a62 0xf8c1c88637053a 0x20c39b8963054a))) (q (q (w 0x18542068411081e 0x1cec39c872d0e6a 0xca441740838776 0x208c3f088ab0892) (w 0x20dc4a286210c62 0x1ccc1b98387100a 0x1cec27084db054e 0x143a1f1c7390776)) (q (w 0x1afc39984eb03da 0xcb419483310332 0x20144118449064e 0xfbe27b87270e5e) (w 0xfba284c38711c5 0xeec39c872d07c6 0x22ac1e084a887c7 0x15241bf82e7128a)))))) (q (q (q (q (q (w 0x1cc2708733054e 0xf8c39b84d7098e 0x44041873b0e5a 0x22ac42543c18e56) (w 0x251431086310fc2 0x256a1f1c805106e 0x1ce428a83e30a12 0x13844b443e38776)) (q (w 0xf8c1a4873b0e6e 0x104420784150df2 0x4404183c1081a 0x4639d872b0e5a) (w 0x112419683290331 0x666299894e8107 0xf0626380730e6e 0x14742ae8483089d))) (q (q (w 0x194c0ac820f0422 0x15dc26a84d3025e 0x211c1e783cb0ae6 0x2514356868d0fc2) (w 0x882107c533106e 0x56404080870466 0x135415a81650c36 0x114c27f860708da)) (q (w 0x1cc42e286530906 0x25d41fa85bf025e 0x16a41e783cb05c6 0x23d42f688cb10be) (w 0x20dc4a289090d5a 0xd1c1e0832f0b12 0x1cd41078737016a 0x1cbc39387130826)))) (q (q (q (w 0x15ca1e0c7390e66 0x14cc10783e38992 0x135e4a288470826 0x1ce426b83e90021) (w 0x142639787270e26 0x10dc141854d0b05 0x14541f4861592b6 0x131c15182a10e76)) (q (w 0x1cbc393871309ae 0x1ce435683190a12 0x18de141828e8633 0x256c263850303a2) (w 0xa8c48485a90a2a 0x1be4206832f0a12 0x135c39d8319082a 0x1cbc39387130e72))) (q (q (w 0xebc04a83708633 0xa8c30a4371876e 0x1cec00884db0542 0xa4c24087e289af) (w 0x131c137860f0a1a 0x14cc284c5730aee 0x20dc3f0851509ae 0x13ac39c8945108e)) (q (w 0x11d226bc7330e6a 0x183e15c84ed0926 0xfa426b844711e5 0x136c1f744478632) (w 0x120444643ef8e76 0xfbc299855b0ae6 0x251442388370fc2 0x20144118449064e))))) (q (q (q (q (w 0x133c0ac43ef89d6 0x4bc2b985770422 0x20c1a6853311de 0xca41f787330c8e) (w 0x211c2238449065a 0x1cbc40289451046 0x1cd439c87130e4e 0x7b414740838632)) (q (w 0x1afc37c828307df 0x14720a6c14d0292 0xa0c35a4447889e 0x1b6a30ac73b09af) (w 0x1be439d8615029a 0x1cd40418413082a 0xae423a40838632 0x185622a84f10633))) (q (q (w 0x13fc24084830e62 0x242447985a90e66 0x131c4b9864d865e 0xa3c17182808fc7) (w 0x120c28281d10bba 0x16bc39d84550e62 0x24242d4894510be 0x1cd419788f30e66)) (q (w 0x177646087308503 0xa8414085e709e2 0x23cc2d487330022 0xf4436d83e91212) (w 0x21dc39a87e3065e 0xa0639c80830e6e 0x56429e82330ab9 0x120c15a846d02ca)))) (q (q (q (w 0x1c4c39787310c0e 0x1cd441b87e11196 0x115427885e682cb 0x1714329845302ca) (w 0x135426985bf025e 0xf04150864d098e 0x1c9c39788f30e66 0x21dc1e583cf07d2)) (q (w 0xcbc39c80830e6e 0x183a0b2c2810e6a 0xb3c285428188aa 0xb6428643c185a6) (w 0x1fe40b245c58a1e 0x1936140807282cb 0xade19082b7063d 0x1ab23f1c4f10fcd))) (q (q (w 0xc920b2c63f02ca 0x1f9e159839b0016 0x12f2417c7e30e65 0x110c0b2484b88aa) (w 0x1ccc30a8072911b 0x16fc30982b705ce 0x131c27f84810912 0x1cc41c887270e5e)) (q (w 0xb8434e87d280e7 0x1fac2788455097a 0x1ce43988073056e 0x184c39a832f0722) (w 0x1ce393872f0b7e 0xade2b082130a81 0x1a3c03984830bd6 0x16a400882c7053e))))))) (q (q (q (q (q (q (w 0x201448487e10c42 0x1c9c3978735106e 0x103c20883e90e72 0x20c39b81650826) (w 0xd7c2944011911a 0x112c30786a080e7 0x193439982e70952 0xd24209873b098e)) (q (w 0x1be420689451156 0x1cdc209873b082a 0x15060b280110106 0x156a039c54900e5) (w 0xa0c14942b7856e 0x119c222831e8c27 0xb1c14f868f056e 0xb9c2548073054e))) (q (q (w 0x136c270873308ae 0x1cdc393872f098e 0x104c39d840f0822 0x251445588370fc2) (w 0xd2439888050c42 0x103439c80110a82 0x104c39d84150df2 0x46446808302ca)) (q (w 0x15061cb83eb0fa5 0x1cc422885cb105d 0x1cbc09786530e6e 0xadc24082b10e4e) (w 0xaa4155829f0d1e 0x20ec3f086210a82 0x1c9c3978837100a 0xade20784130822)))) (q (q (q (w 0x4bc163810107bd 0x12a422584510ca6 0x131c26d873305ce 0x103c20887270e5e) (w 0x13b439b84130e76 0x1ca415b87350e62 0x20c0b2888d0022 0x22ac41b87e10e72)) (q (w 0x1be42068349128a 0x594209873b082a 0x136c25687328203 0x9bc1d143df898e) (w 0xc41ef8587053a 0xc7c192832d0c3e 0xe5c1f583ed0fce 0x16b441d88ab0c42))) (q (q (w 0x162441b8945100a 0xadc39a81010562 0x1c4c39780110e52 0x1cec208840d0e72) (w 0x223404181650826 0x20e11789288023 0x40618082fd063d 0x5962c584eb11f5)) (q (w 0x142c28681eb0681 0x256c15182a502ca 0x1604298855b0902 0x2c2d141658e72) (w 0x7ae191831f0066 0xe5c1cd808506b5 0x52c2f886be853b 0x7aa0a6c14d0db6))))) (q (q (q (q (w 0xaac1cb839b06a6 0x109432186450bc2 0xd6c0f5862a856f 0x7ae1cb839b010a) (w 0x122a180c32d0556 0x256a1d1c8370fc2 0x5960b285810706 0xe8e2df86630745)) (q (w 0x189c05a82c7053d 0x1cbc1cb829d068e 0x15d214ec7370e4e 0x56426a8503036a) (w 0x194c227851d041a 0x23bc2ad8489025e 0x20dc3f0868d0a66 0x24242d48945108e))) (q (q (w 0x13fc2b8855a853f 0xa7415487e287bf 0x1cbc252829f0e6e 0x20dc41d87130e4e) (w 0x6d413c429d8e62 0x23bc2ba88e70422 0x20440cd42798a66 0x12ac17581af02b2)) (q (w 0x140c13c84510d36 0x1cbc14e87330992 0x22ac2d787130e4e 0x24242d48945108e) (w 0x17f424186530e6a 0x12242f0812f0b92 0x108420e83df0902 0x1f84393872f0846)))) (q (q (q (w 0xcbc48485a9106e 0x24dc35f419b8e6a 0x744309414b8296 0xa7618181af8a06) (w 0x8bc0a586f9056e 0xcbc38987270e5e 0x91436d43df8e76 0xadc1f6c1490296)) (q (w 0xade38987270e5e 0x884391816d08f9 0xaa409b83990a32 0x13c417e81010642) (w 0x1fc42b08481056e 0x20ec2c485ed07be 0x16a431088370fc2 0x103e19788051212))) (q (q (w 0x34c11780e90db5 0xb6c1cc8561014e 0x11d41a3848105ba 0x115415484b711fe) (w 0x13c4207873703d6 0x1f8441d87130e4e 0xcbc4028621106e 0x21dc3fc819b0e6a)) (q (w 0x34e00887390e52 0x12a409b85170731 0xadc18182fd0642 0x20dc41d83df0fe2) (w 0x16a431089451156 0xade19788051212 0xb762f086430849 0x52e0a586f9053a)))))) (q (q (q (q (q (w 0x1cec393872f045e 0x1cbc1f682dc853b 0xd1c29443df8e4e 0x4dc2258399081f) (w 0xc0c17e83210952 0xa743f8853107be 0x1ccc15b87370602 0x1c4c393873101a6)) (q (w 0x251445588371076 0x201448485a90c42 0x1fe40cd8735065e 0x4439c872910ee) (w 0xe5c28b81ea81a7 0x119415885eb0c0e 0x1ce4389872701a6 0xcbc43b87290022))) (q (q (w 0x188441b87e11076 0x34e3fc8735100a 0x1be43f8822f1279 0x1cec069841f06fa) (w 0x1ca443b87f90336 0xd5a069c0110e72 0x66e28e851b0116 0x7ae1b282810169)) (q (w 0xbd417787e90121 0xa0621f8403080a 0x246214ec43f0b19 0x136c44d895b0712) (w 0xd9c41642b7887e 0xc0621f8403080e 0xc0e477822f1055 0xafc1bec0c30771)))) (q (q (q (w 0x424048800907ce 0x101415082a505e2 0xd940f588fb0806 0x103439c83030e6e) (w 0x4439580d3087e 0xbb2048c4230df2 0x1134191831f0066 0x1894222819b08ce)) (q (w 0x121c2f085b70c32 0x1c9c39785330ab6 0x188441b87e10d1a 0x7ae20e8421100a) (w 0x514154837d0db5 0x4240048445063e 0x100c20282e1008e 0x1be421f840d06ca))) (q (q (w 0x7ac1d143038846 0x1c9c397832d065e 0xdf6299841d0842 0x1ce404881eb0e61) (w 0x188418187370722 0x4439580d3100a 0x17f413c85028123 0x122414f85e10992)) (q (w 0xdf404887350bd6 0xc0c39b85330ab6 0x1cbc2118421083a 0x1cac39c87130e4e) (w 0x16bc06983910022 0x251442388370fc2 0x24242d488050c42 0xb940a682dc8123))))) (q (q (q (q (w 0x113428d84a90a6a 0xa9c163860f0e62 0x116c47d834706ba 0x131c26d84e10e66) (w 0x1ce4393872f02ca 0x1a34069843f081a 0x251445588370fc2 0x4439580910e76)) (q (w 0x12240a5414d8a2a 0x1cbc3f8855b045e 0x16a441b87e10e4e 0x1ffa0a5c73b1212) (w 0x52c298858507da 0x52e197873b081a 0x1be411784c7035d 0xdcc20f888512b6))) (q (q (w 0x53439a832f0296 0x1f8420687390a2a 0x1cec48485a9106e 0x206a048c0110122) (w 0x30c49f414b89d6 0xaa41dc814d924e 0xb840238445063e 0x1cdc1b28403080a)) (q (w 0x103440286210122 0x4439580d3087e 0x2415c880a8123 0x10fc17782f5054e) (w 0x138430782a681a7 0x59615b895b08b6 0x2442048c4430121 0x18fa0d7c43f06ca)))) (q (q (q (w 0x10f20f5c0910d5a 0x24b213cc5df021a 0xae41d7429f885e 0xf4435a86da858f) (w 0x211c299857704de 0x9e216ec737128a 0x2d417a82a10546 0x1f8428440b586ca)) (q (w 0x13b44a28847106e 0x156448e852c84f3 0x19ec32c43038a62 0x2d4181827908ae) (w 0x29c06280090e46 0x6bc12183b30c0a 0x2442b782dd06ca 0x1cac43b843f0776))) (q (q (w 0x7ac1e886db0022 0x5dc23e40b58e72 0x210c15c84930b8a 0x9e626d84eb056e) (w 0x10142c38263034d 0xf0444f83b0856f 0xade21f82b71086 0xadc1ae83fd12b5)) (q (w 0x12f425f82ef05ea 0x13ac26d827908b2 0x210c48c816484f3 0x1aca0b2c43f0c1e) (w 0x146c28e819b0116 0x11c4016855502c6 0xaa4004872308d6 0xecc1d78605018a)))))))) (q (q (q (q (q (q (q (w 0xeec38987270486 0x1cac21f83cb0786 0x12a20b1c3d10db6 0x254c2cf82e509a2) (w 0x7e401685a30b36 0x31406187230012 0x11ac15482b5076e 0x146c29085550a6e)) (q (w 0x1cbc0b1834706ce 0xf3c1dd87130e4e 0x1b6c395843f0796 0x594398844d07a2) (w 0x2514465868d1156 0x9e4399845b106e 0x1b6c43b83bb0e6e 0x1cac39c81eb07a2))) (q (q (w 0xb605a873b0022 0x1cec016829f035d 0x1cac43b83bb016a 0x210a016c1eb0022) (w 0x10fc1d782810572 0xa9c2408318816b 0x12f426384df09fe 0xa7c4ad416389e2)) (q (w 0x146c2aa84ff098e 0xd7406981630896 0xeec05a834706ce 0x1cdc39c83d10db6) (w 0x83c39d85dd10ee 0x1c4c393872f094a 0xf4436d80110e56 0x20dc346873903d6)))) (q (q (q (w 0xcbc04889090b52 0x2d639b802d0e6a 0x24ea069c53307c5 0xaa415c87d31086) (w 0x4b20b1c43f075e 0x44413f842f009a 0x51c39286f90d7e 0x53439181f70282)) (q (w 0xc044964165818a 0xae43e9884305c2 0x147a0cdc2a9057e 0x59439188090ab2) (w 0x66c1db80a7018a 0x10fc1dd8163068e 0x1b6c008872b10ee 0x20dc34681eb07a2))) (q (q (w 0x34c39d88050c42 0x211c39b80b50e66 0x2440168735128a 0xf4436d85dd0e72) (w 0x24242d4873903d6 0x177a048c02d0e6a 0x50417086f9021a 0xebc0a682a90fa6)) (q (w 0x188404883650766 0xeec0168735100a 0x443958877087e 0x294073401183d6) (w 0x11fc1698476805b 0x212c18385e68123 0xf041d740b588aa 0xb5c16d814a81a7))))) (q (q (q (q (w 0x34e27584db01a6 0x9aa0a6c5230b05 0x5342f341638216 0x101c04c836e829b) (w 0x14b4076811482cb 0x13ec2ae419b880a 0x7ae05c861a835f 0xa34074808d01d5)) (q (w 0x83e26984fe811b 0xae41b842438656 0xd1c28f42798546 0x13844ad4281880a) (w 0xade0ff8228853f 0x21ea008c0110e59 0x62c12b42d383a2 0x10b421482a685b7))) (q (q (w 0x12f418884e885bb 0xc0e332848c8603 0xe7218cc4ed0fdd 0xa9a195c3530166) (w 0x11221a9c3d907aa 0x192a1b3c41d077a 0x24da1b7c47505a2 0x1afc36d83718492)) (q (w 0x1cb40088147028a 0xdf612482908023 0xe8e1c3830d0fb1 0xa320b2c1650805) (w 0x9242b643af8492 0x42608484048763 0xa4a1dbc2490525 0x22921e0c5871176)))) (q (q (q (w 0x25c10443d585de 0x1162104c26704d6 0x120423a43d989e2 0xf8e1a6884487bf) (w 0x149a1f6c01f11c9 0x20da19fc33f069e 0xcbc49c44038d1a 0x103e2078646883b)) (q (w 0x14a220fc1d10525 0x137415344218ca2 0x10a616e8406884b 0x15da21ec0ff0275) (w 0x8f414644678a66 0x4bc348853e890f 0x134618388cc896f 0x1a5226ac27f0d69))) (q (q (w 0xdec25b450981fe 0x151c294437b842a 0xdec2b944b786be 0x1254480437b8af2) (w 0x145e2c586388a17 0x42224bc4970acd 0xa9414f410986d6 0x146e24c83b0853f)) (q (w 0x9a229fc34f0731 0x17e412d4269901e 0x15860f782288a83 0x91c2b4857b0515) (w 0xe8c2b3457383d2 0x158c14845678b02 0x159c4bb85970e72 0x127c0f485730a26)))))) (q (q (q (q (q (w 0x164c39c87350e76 0x158e39685970b32 0x88a2b3c6210cdd 0x158c00845738bda) (w 0x158e0c182908023 0x17264bb85bf848e 0x153e2b483890a9d 0x172e29e853b1069)) (q (w 0x13122eec0f707e9 0xb9c1fb45e188aa 0x122624488348bd7 0x17c607c80fd0b45) (w 0xf7a2fcc10f04d5 0xdfc29443df8896 0x5a423b45fd8712 0xdb61bf836c8c0f))) (q (q (w 0xbda309c2e7095d 0x185626284bf0612 0x1f230cc1e712c9 0x1a8c4814187830e) (w 0x189e0b481c88c4b 0x99e135809704cd 0x63a31fc1d70385 0x9bc12d4087810e)) (q (w 0x191642184048c87 0x712326c1f70a39 0x65445c45d98bb2 0xc141a046519192) (w 0x19be102852e8cc7 0x2202347c3650a5d 0xd9433741b18362 0x1a560b8822c8d23)))) (q (q (q (w 0x1d6c34dc1950f39 0x1a8e44782568d43 0x1b0a359c1611101 0x21040e046bf83ae) (w 0x1c4e0fb821e8df3 0x1c8e14d845d1101 0x1402351c6a3038d 0x56c2b047258902)) (q (w 0x21042d681c104ae 0x1cb60af879a8ac3 0x191615383610c89 0x1cbe0f8827104ad) (w 0x130a398c1fd0849 0x16042c18307107a 0x97c26144df89be 0xff62c0858307fa))) (q (q (w 0x101a1ffc57f07fd 0x16322c0c4c50b16 0x1602259c4b30802 0x9861ff858504c2) (w 0x97c2c683fb0b09 0xff42598261096a 0x137c1a98421040a 0x151429585290136)) (q (w 0x9862a288d30bfa 0xc2625f83090989 0xfee3cf81410e15 0x14121fec2b10645) (w 0x17540e343ff8666 0x12ce0af883e8843 0x1b2a26fc72d0e89 0x159414845818666))))) (q (q (q (q (w 0x2ec1cc45658306 0x1cce03283208e5b 0x1bd239ac1450dc9 0x15944b74737828a) (w 0x1d8c077870a8acb 0x1cee19783208e73 0x234a3ecc5991265 0x13a425f45658aca)) (q (w 0x22d42c447e78612 0x1fbe27988d48fd7 0x72c0e4803f0031 0x153200cc26b04ce) (w 0x99e2c385830716 0x153629586810aa1 0x139a3fcc4ef0391 0xc3e2868511061e))) (q (q (w 0x11da273c0910581 0x5e40e447ff88aa 0xaa423f481b82fe 0x102c47682f8905b) (w 0x20be279858c85f3 0x20f620984150e21 0x1bf241fc2a50681 0x1432422c75b082a)) (q (w 0x1954228484b89b6 0xc7a43dc5a510ef 0xb9c190488585ce 0x223e2798614911b) (w 0x1e5a44fc4f108f9 0x229641e87010846 0x22d627584ed08ad 0x187a45cc5450b05)))) (q (q (q (w 0x139245dc2e905c6 0x68444748c18622 0x1ae629886b8911f 0xa4243cc8a510f1) (w 0x181406548c9848e 0x740e646058766 0x210c21b4017802e 0x761c58355061a)) (q (w 0x101a21bc17d0ad1 0x20fa46ac2f5021a 0xa841a2483f8546 0x1040d643438686) (w 0x5e440d8345839a 0x120c280481b82fe 0x239e292845891c7 0xa4a475c27f0515))) (q (q (w 0x22da149c17902ee 0x742c348b789da 0x13b4286401d8b06 0x217c2f548f38922) (w 0xcf415348ff928a 0x1644264890a9223 0x24660ca84aa9217 0x21943d285970f95)) (q (w 0x11343fb8908923b 0xf0c1e486e68fef 0x1bcc1e287a2924f 0xf443714927924e) (w 0x7744a0492d8ef2 0x24e6158846e9267 0x24b6493892d0f09 0x13fa49dc2e70f7d))))))) (q (q (q (q (w 0x1040e4493f8cfa 0x8a4049820a8083 0x30c074420b845a 0x68c40c4947804a) (w 0x10602081cc9033 0xc3c2b483890e61 0x127c18747318ada 0x258e0b4845692b7)) (q (w 0x24824b4c4f50b19 0xe40e1496b8b32 0x22fc48482ed1072 0xd9c22485b70826) (w 0x117c26987f3052e 0x1a0c2cc85050a06 0x25ac19083230556 0xc0a01cc32f0b32))) (q (q (w 0xbb622f82950556 0x812181c2491269 0x1a0e04780a504fa 0x1fce19786730071) (w 0xdb245fc0650275 0x10fc3e6436d8742 0x213e279884e8f9b 0x157a285c4ed0a15)) (q (w 0x13b4434455f8a92 0x119e2c7846690d3 0x189a462c5911189 0x13ac425462789ea) (w 0x1c8e0ab87229097 0xd6240cc4f31031 0x166420e43598532 0xbb615882ec883b)))) (w 0x23ba4b5c59512f1 0x8ef8b1e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(8,1425454),(11,1071953480082710663),(12,8781496958631842013354),(14,1139540462124204220),(21,116561923940489),(22,534854176828931903333271257224),(28,2535581006945450583438105581576206),(32,1071953480082833547),(57,1139544311555875029),(61,136904768684215),(65,499769),(67,2170465435547780526151805293518854),(70,995414277253963912),(72,1071983720075436198),(82,116560246309013),(90,73451025254746528289628378),(94,842274297670213779),(96,12282175623),(100,118209782145162),(105,76473450479736795956920521),(128,183624683593798),(132,8966117539901095518355),(137,119859250954395),(138,1414228693312036890),(141,576514084792107088),(151,14942313105852063088706),(165,1139543212648366288),(166,5132051340522759500811255714250940),(172,1819509228529090594),(177,846779545692643467),(178,73148203431966121018425546),(195,1049453074198962316),(199,264949393987766175309473398790),(204,4722929499351238410332),(205,6369280803736230665563365718851643),(206,10994736874783114616842),(213,1053945679448522926),(215,930969599633468180381940777009),(216,2028404386888390116771249403281414),(231,130853629149326),(236,576511335945879578),(245,2028466291749552949036881277018130),(254,1085498366644265136),(260,1089974476467519658),(261,1089973376754573478),(263,111225898334040836526440525),(267,127243722429311588778786836),(268,4722848424660730306640),(289,13577380167729594302541),(304,9335174031210683580598),(307,1139547061408858300),(308,8965964399367460831366),(314,1950088878576943126),(316,73148535482366097423524041),(320,916142732571723780765325877298),(329,1540263),(334,15973703895),(335,9335169527061703000269),(347,1094477526137757862),(355,8523395679932775022793),(356,101167352135815),(361,1085498367650144305),(365,1414224295265525810),(366,121510733349021),(374,4427691503485559865415),(380,8634076146023963771018),(384,76171182144862937690120394),(385,136901748301977),(388,1071985919098724522),(391,9298244511517399384240),(396,76171514199766513923891408),(405,1540294300318351379),(415,4722884453457749278807),(417,16107839632),(418,71939720181063231424782502),(420,139104060407965),(425,136903762043084),(426,139103053611165),(427,12470404365078758055954),(428,282280555275775397087943393298),(429,12470512453668838203410),(435,106390195055573522593783888),(438,119861331779735),(439,8781695141208057913558),(440,16711360657),(445,4237315833064303522959802078134545244209348674),(446,16711549081),(465,14832836817),(471,16711647385),(472,136904768684185),(475,136901815566489),(480,911200341589544677946864574544),(490,9335124487216131956941),(492,133056947904739),(495,1071983718195601507),(497,284756435538809090376894529542),(502,119311374540951),(503,16174776465),(509,16107405424),(510,1504258906229702670),(511,13577380161131920097297),(513,3039360),(519,73753441131996094210474075),(525,1558314197728321565),(526,13577366650333239771233),(527,12617973809),(528,576486593645559822),(530,1085497818096500936),(532,8191340768109532520602),(539,136905573728423),(540,138553297944732),(541,98416425255046),(542,1288079525166628878),(547,111838699131638170830815282),(551,194620672491619),(552,194621209362531),(553,194621209395299),(563,14020088512500852293692),(572,8781695141208057757735),(579,16711647415),(580,20771641885508748347590385332159676450),(581,7627077366491404415415201427030088),(582,1621361843598311496),(583,1621361844068098120),(587,1121530463137759433),(593,136905573982409),(600,13208413754460270772294),(601,4722830383871055749134),(603,1121529913046393045),(605,136905573990583),(616,121510599155912),(618,16980074649),(619,16979828889),(620,13429788193594314162220),(623,1035927976296177703),(627,71939609680763666593792134),(644,576511335945814075),(645,16175169767),(651,1121523315976691928),(653,136904701575321),(659,1540287703315832914),(671,12618090910408166268950),(672,1562782060006162458),(673,13724936103172250435636),(678,1135043461848514738),(679,9298280542513307263160),(687,1139544312226996437),(688,1072111691360620170398830813226),(689,1908920),(690,2040052),(691,2974031),(697,1950089428668301334),(702,136355885326525),(704,79172421288017),(708,3539072),(717,14351864145614343323654),(718,14020628948305098670140),(719,1747451634491162658),(720,14942159955973048975366),(721,15089733908562725388294),(722,1842027226665943074),(723,3449143),(724,3481969),(725,3514655),(726,3547451),(727,3383424),(729,2580767),(730,2482463),(731,14315123807345938333762),(732,3547423),(734,1805998429646979106),(735,2040041),(736,3187043),(737,8228094636420488282251),(738,1085498367919333552),(739,1558296054712582203),(740,2040024),(741,2535600817311215543855833514786850),(742,3350827),(743,3023151),(745,1400645325454360590),(746,2482304),(748,316946806048744545341571121166),(750,12765561280206010277917),(751,1094495120404332698),(752,8966189605742276329642),(753,316949223900419807795522879510),(755,8781713157805590659276),(757,1558304301117038618),(758,3547447),(760,15089733922307694616582),(761,576493741612089370),(764,986391685037899933),(765,13872496542762679066649),(766,133605831155925),(769,837771247530205330),(770,67103352950441142543122578),(771,1071984270166999215),(772,3318099),(773,576527276448301081),(774,1558304301049856059),(775,1085494518957662409),(776,4169401060405654667278),(777,1630361895557619754),(778,8781708649257623699594),(779,136901480038566),(780,1253521),(781,247615514018863101733507317766),(782,576527279736946744),(783,2028466291749516060052333485178886),(784,3514703),(786,896342341883292443312474710090),(787,127005405601962),(788,2842752),(790,1121530461929537689),(791,132506990764240),(792,3514715),(794,3514711),(795,16979984541),(796,1121527164602958040),(797,4722911475605067718681),(799,11142342353119804006414),(801,1414234190802927642),(802,76473524208164645633589402),(803,576519582350270546),(805,8781695141208057888968),(806,13651113095330338922551),(807,8892402621749313249456),(808,2596457948433337526999429979430926),(811,576529479565541436),(812,9298276039463033012434),(813,16175161566),(817,114912589840528),(818,13318999627365622546498),(820,3383659),(821,2973999),(822,3481963),(823,8966135548799832473746),(825,4722929494952654798896),(826,1643868843061641250),(829,133605831188693),(831,127005875183766),(832,133605831123122),(833,954867037066649749),(834,16175128798),(835,9335110969269954388122),(836,1507377),(837,3039535),(838,3449203),(839,1094498968963571890),(840,73450582456316567458594962),(842,1040432681274695830),(844,2973824),(845,1053895093322637355),(846,130857387704391),(847,9187573055923462799573),(848,1053944573828915243),(849,18136064235225958058344462),(851,1396163716999209010),(852,15772475614),(854,576522881220706392),(855,282281160218219458583758716934),(856,576493741612023834),(857,17115838850114959986196219847254360074),(858,1540249),(859,576509136654090295),(860,133602609111123),(863,6862837375892594237487),(892,1950085030084952102),(905,11437499272096421175334),(913,3652689537965578338310),(914,13577853047339735679024),(918,1540279456911474743),(919,11585118260682304167978),(920,623997044324505299762300780720),(921,183623811153967),(922,119856968769626),(923,138548666663009),(924,1080966175620202523),(925,1504264404458881038),(998,1094495120471548102),(999,783705507583754289),(1000,13429788191944845393964),(1001,1504264404458881094),(1002,196819561537603),(1003,196819561537571),(1004,1657386792527921249),(1005,4722911482202137485337),(1006,2941231),(1007,1117019159009239136),(1008,3449209),(1009,1094503917638443206),(1010,102261024579611),(1011,9298240007917839073450),(1012,119311441690777),(1013,576493741612089386),(1014,1035947773545725979),(1015,1058442130840731787),(1016,576527280542253112),(1017,2596457948432968628162145970151438),(1018,3481959),(1019,4722884455657577693222),(1020,1085464278964977830),(1021,3023183),(1022,576522881690370096),(1023,8966189605742343676070),(1024,11142297321521979711530),(1025,8855419025868775497821),(1026,3506304),(1027,2351232),(1028,576491542320398358),(1029,8191322754810400415879),(1030,11142315338119512449038),(1031,1094477525801844870),(1032,14020088512500382261301),(1033,999917328803635350),(1034,12282380454),(1035,72846562326922064265871494),(1036,1062978716488294539),(1037,1071985366658392239),(1038,1121523864993988761),(1039,103914385932346),(1040,118757524668552),(1041,3514721),(1042,3481935),(1043,70374113460238),(1044,93693927983656080322551830),(1045,1974456),(1046,1071983720075149383),(1047,15772401839),(1048,3416379),(1049,138550948855964),(1050,2535581007852255610590876081225762),(1051,3440768),(1052,3481903),(1053,3449175),(1054,1134992874514653275),(1055,14295900304),(1056,3547439),(1057,139103053766856),(1058,837755298839748666),(1059,3416445),(1060,1139547611231617208),(1061,1139543212648366256),(1062,103366643826827),(1063,1062978718233223343),(1064,1253425),(1065,132503769120943),(1066,2580791),(1067,1139547611231699122),(1068,1094504467595583658),(1069,3383631),(1070,76171182144862937690095820),(1071,3416411),(1072,9298280537558256320614),(1073,9187528005075795230806),(1074,16644055165),(1075,16644964481),(1076,132506654916783),(1077,136351656714294),(1078,121508719665298),(1079,13208413754460270542886),(1080,8080597228530393317516),(1081,136354877939814),(1082,1035930179346415643),(1083,224308023312483),(1084,138553096110173),(1085,34458149445222360280301602),(1086,8486484158686758821927),(1087,2028448957264014187361744988487686),(1088,247607957051759257103510880262),(1089,13873000952519625441336),(1090,1504261105521393734),(1091,114852675792886373586575389),(1092,3416435),(1093,11142315338119445266446),(1094,1504261105521393678),(1095,8670987648018593210506),(1096,9150422825756194070571),(1097,8191327264458147020871),(1098,1071985919098216587),(1099,9335137999664885547178),(1100,950329897300754523),(1101,1139544862318485724),(1102,13651108582383788974135),(1103,1058473471284658342),(1104,7969930299079226622057),(1105,1526775252750008354),(1106,1135026963334570077),(1107,11585073225236054728730),(1108,13355929156954310008879),(1109,3416427),(1110,2974007),(1111,79724123619464),(1112,139102986403949),(1113,139102985756733),(1114,16175194339),(1115,1085497268072218825),(1116,1139547611231781052),(1117,247615514129579596624601300998),(1118,13873054995715153657912),(1119,157233317101590),(1120,131957302051037),(1121,905332938857906342),(1122,14020088508102268911676),(1123,12617908281),(1124,2039984),(1125,3449191),(1126,121510599164104),(1127,132507124990160),(1128,1441849),(1129,16712106200),(1130,8670969634721742692491),(1131,1914089222441615402),(1132,16040878255),(1133,2028404386284037923462672724082694),(1134,188),(1135,136905573728361),(1136,1540279),(1137,111225898316026438285582384),(1138,119311374540934),(1139,134705611301043),(1140,8966135555399117086874),(1141,139100771778736),(1142,999919527894032538),(1143,563016481593032760),(1144,183623811153947),(1145,1121528814205984944),(1146,563003285842837578),(1147,1932092624492707862),(1148,1071983718934585510),(1149,8634076146574324023500),(1150,138554371817693),(1151,576519582350270490),(1152,132507124990184),(1153,13356005721448725102666),(1154,247615514129584100224161562642),(1155,13318846477486608433158),(1156,3473536),(1157,563012083009781840),(1158,1908912),(1159,1558304301117038621),(1160,1085484072456257681),(1161,85772108693528),(1162,12765709902292852490266),(1163,1099011914909311159),(1164,13355929156955920621615),(1165,130857387704518),(1166,16913465473),(1167,1085498367583994022),(1168,2744448),(1169,70373710807054),(1170,1507465),(1171,136349643120727),(1172,1507389),(1173,1071986469457453099),(1174,136353804386393),(1175,1974460),(1176,576517382991380494),(1177,1499311),(1178,12550865053),(1179,1507473),(1180,1612345848116207654),(1181,1135035757280059467),(1182,16980050077),(1183,15200693639618629533776),(1184,1499312),(1185,1974455),(1186,3408000),(1187,972895729361297543),(1188,3121280),(1189,576529479565672508),(1190,576517383058546710),(1191,576529479565672540),(1192,69521204589670402100478086),(1193,15052993570294320398402),(1194,1540145),(1195,14020354228727829135452),(1196,837769598262952107),(1197,9298280541963954241712),(1198,576493191252230170),(1199,1414180314733232170),(1200,576517383058546743),(1201,128658095595687),(1202,1441945),(1203,8486502191785355919560),(1204,15503966383),(1205,544999334170386520),(1207,16712106216),(1208,16712106089),(1214,183628039012422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569746,get4 s2569746 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569746 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d2356c5990d59 0x117c244483588c2 0x172e23085ca8913 0x1fca359c1510d65) (w 0xc03747f38b22 0x164c1b3406d80da 0x90e2c8824280df 0x18ea05ac4f10169)) (q (w 0x164432843678b1e 0xcc402c83228c77 0x50438846518562 0x1134236496d8f4a) (w 0x25d619886d692e7 0x114a4bbc3450391 0xc1417b49798caa 0x25ee15887b685ef))) (q (q (w 0x8b204cc0990a5d 0xb8439d497f886e 0x12f402481a69303 0x5dc1054049897e) (w 0x139e273847e9307 0x26163c185330f0d 0x115a4c3c0c50455 0xada4c4c54d02da)) (q (w 0x120c2ae498b82ee 0x6842798018931b 0x264631a839c931f 0xf6626083d90985) (w 0xecc1dc82d11199 0xb6416b856c8773 0xb6627984c485af 0x8b2063c0c70455)))) (q (q (q (w 0x5b427344c382da 0x163c4a4846689cf 0xfd435c857688cf 0x16bc31886a50d73) (w 0x153c03d48cd900a 0x264e15884709293 0x20d424483c70ab5 0x2bc2f144898b1e)) (q (w 0x8822f1c2350792 0x10fc160499583ee 0x100e201851e8583 0x8fe11f81670459) (w 0x7024cbc0ef0e01 0x15a2345c51d0d16 0xb9c3c449998a8a 0x267619d82a69337))) (q (q (w 0x23224cbc0ff132d 0x22b410f499f83d2 0x7dc226815f1232 0xbfc1bc8664915b) (w 0x148428e82cb091e 0x22b42368471095e 0x19b43fa844d032a 0x87c2f288890bd2)) (q (w 0x1b8a2f2c15f03ee 0x1d02332c0bb0156 0x2b633286dd015a 0x1b2a332c88d0e95) (w 0x1c4a456c143028a 0xb8425649a182be 0x1be42c449a3898e 0x1ed24d2c15f0df3))))) (q (q (q (q (w 0x10124d3c75102be 0x10fc1b288ed0772 0x26a62c8890891db 0xac44d5c0650649) (w 0x70401881b0935b 0x1940e24031838a 0x2040fa82248363 0x26c618a84e8935f)) (q (w 0x26ce231821302b1 0x16824dac0650879 0x2ec3bc49b780b6 0x57c3d749b9887e) (w 0x26ee0e2880d0e96 0xa3a4dec4c91231 0x7fc29649bf83c2 0x164419986729383))) (q (q (w 0x15062a083f68ce7 0x1f42107c335041d 0x141428083350366 0xcd611985a48367) (w 0x19323e8c2f50011 0xd5a326c783130a 0x3fc3bb49c381fe 0x228e4518356938b)) (q (w 0x166a4e3c33512a5 0x3bc37f49c981fa 0x17cc09988089397 0x27164e285f28267) (w 0x1ae6423885f0d71 0x189a4e6c4ef0b19 0x7744b24345868a 0x27460a286e3139f)))) (q (q (q (w 0x1de22d9c5b30275 0x2dc2cd49d193a2 0x27560ee828e93a7 0x220a4ebc9650dc5) (w 0x171442148838a62 0x276e49687f093b3 0x17724eec2511011 0xde42a145dd882a)) (q (w 0x222407682808a87 0xa064e289450be6 0x16124efc10312b9 0x7dc2f949e18a8a) (w 0x13bc425881a93c7 0x16544c649e5830a 0x4f437149e78a62 0x23cc276873093d3))) (q (q (w 0x218e3be878110c6 0x6c62c488410361 0x21642b284c70b39 0x11c4165848e8acb) (w 0x26bc2f9459d88da 0x23ce2c485ed03ea 0x143c0fe8311054d 0x113c29c851c83fb)) (q (w 0x168c2d0865502b2 0x1c4c4ca815d0102 0x2dc440453983ee 0x15324f5c0b1135f) (w 0x7bc0af877d08aa 0x4ea4f6c257038e 0x26be0f88255135e 0x87c05b82331101)))))) (q (q (q (q (q (w 0x57c47989af044a 0x16242f688050b56 0x15e24d7c18d0326 0xb842638321088a) (w 0x1df427885e110b2 0x1944f6818b135e 0x1d0438c877b0ed6 0x201431087850e52)) (q (w 0x1a942c485ad1082 0x1e1c3bc85930b5e 0x1ca442881c2935f 0x27ac09d49ed93a2) (w 0x27b40c9825313d7 0x9c403281450dc6 0x1dec3b589af04e6 0x274439487410e32))) (q (q (w 0x162442088050b56 0x1d5c3c387790b26 0x4e44688222935f 0x57c0e081c703a2) (w 0x6dc48c49ed8efa 0x166c32a859f08a2 0x20340e3815d0be2 0x3f44f6846500ca)) (q (w 0x1dec3b5825b01f2 0x65439785150e32 0x25720dbc7870efe 0x275a4f6c0f903ea) (w 0x2104406814503a2 0x22024ebc5930b12 0x27b44eb805b00be 0x65439781b704e6)))) (q (q (q (w 0x1dec3b589af0efe 0x274439487410e32 0x16242d685ed1082 0x1de42c989451156) (w 0x8920dbc7570f0e 0x275e0e389af8272 0x9cc4eb815d0e45 0x27b44ae825701fa)) (q (w 0x16b42f688410e5e 0x162c25f49ef8b12 0x15d420684c70502 0xa062d786a508ce) (w 0x89405880b70e45 0x7dc2c485ed02be 0x113c2d2865493e3 0x1294140827113e2))) (q (q (w 0x62c22587190ef6 0x7dc4f7818d0326 0xa040ca877e8503 0x261432681f713de) (w 0x20dc34681b70f06 0x274439487410f0a 0x1e1c3bc85930eae 0x167c0ea8862836f)) (q (w 0x57c0ae82490b36 0x70c0e386e303a2 0x1dac07e8065028a 0x4ea140c7190ef6) (w 0x257403281c7043a 0x27b44e887290502 0x1cbc42088050b56 0x1d042c985890b5a))))) (q (q (q (q (w 0x272210ec7570f0e 0x16cc12e428181f2 0x4ec05b88da8b67 0x1c643bd876b04aa) (w 0x11b427d859c8c9b 0x194c10984530aea 0x166c2d086610b3e 0x1934112821f016e)) (q (w 0x1c643bd876b038a 0x6340c981950aa6 0x17b442088050b56 0x232c2d786a50b12) (w 0x164c0af88f3106e 0x15943be80650ef2 0x1dfc0c585150e82 0x164c2d786a5032a))) (q (q (w 0x1dac4f545658ef2 0x94c03287190ef6 0x16ac2b2859d84e2 0x1e1c2c98741100a) (w 0x1de410e818d0326 0x8764e887290eae 0x9cc0ae82810b3d 0x257412b872f13ae)) (q (w 0x16242d685ed1082 0x210442881c48acb 0x26cc223464d8b12 0x14e42f885a10caa) (w 0x1b8c326815f02ba 0x229c07c8065028a 0x1a342c485ad0bda 0x6540c68193106e)))) (q (q (q (w 0x1c642c981f70aca 0x6342ce876b0ef6 0x20142d585650326 0x6dc10e878303ee) (w 0x1dec3b587790b26 0x274439487410e32 0x274a0dbc7570f0e 0x114c23640b18162)) (q (w 0x64c0ae88da843b 0xf3c2244447831a 0x14e60ca87ea879f 0x14e213ac2750b11) (w 0x215c3bf859d83de 0x1204236844b04c2 0x232c0af85450ad2 0x1e02326c741106e))) (q (q (w 0x150c290472f9096 0x1a4c22785438a3a 0x167c2d285c10fd7 0x218e22a826090a3) (w 0x11da4e4c05b11b5 0x13c422a852b1106 0x16840c989de9107 0x148429a808506ae)) (q (w 0x18244a288890a3a 0x12b421788b086af 0x40e08180370eee 0x14d614582831395) (w 0x74409c8223045e 0x182612d81c1038e 0x120c39748b182be 0x71423781d10902))))))) (q (q (q (q (q (q (w 0x212a237c00b0026 0x3c3c081c503a2 0x11b423884810906 0x88c19a865508a6) (w 0x64c0c688db08de 0x1dec3b5877f1162 0x1822007c15f0e32 0x11bc4404453832a)) (q (w 0x8940c9818d0466 0x1dec3b58257043e 0x3a237c15f0e32 0x114c3bf846f03ee) (w 0x20c442085ed1196 0x25142c4883711e6 0xdac3e8400f82be 0xfe4048877702de))) (q (q (w 0x178418482e1054e 0xd1c304818b04aa 0x18c40f7852f0d02 0x1dfc22a84f1100a) (w 0x2514418884108a6 0x3c3be85890bda 0x74429a416f8b2e 0x8941178139038a)) (q (w 0x5bc2f9821f06d7 0x165c2c485ed1082 0x13b447c88b682df 0x132c2c3878106aa) (w 0x194c2288919098e 0xa0c08185a111b6 0x220c12d877f1396 0x7bc0fa821b088e)))) (q (q (q (w 0x145438c877b0ed6 0x114e0ae815b0efa 0x131c24085010f01 0x115442c8477112e) (w 0x62c0de846f89e2 0x114c29c82570efe 0x3c3be816f02b6 0x1f844a288ab1062)) (q (w 0x165c2d7867d106e 0x7dc1b5871282df 0x113c29b851c86d7 0x1682229c65302b2) (w 0xdac0ae845301f2 0x14e412b8193031a 0x5bc3c181f7114e 0x20c444488410bda))) (q (q (w 0x1dac00789450b12 0x1d043ab87190ef6 0x165c0db89d10e52 0x2672007c7790f0a) (w 0x13ac28785c50abe 0x74c3c086c709b6 0x212a0b7c1d103aa 0x1204241878103d2)) (q (w 0x14d60e881c486d7 0x88c02d800b11b5 0x157e38c877b0ed6 0x5bc4e480630e51) (w 0x1dec3b581c70382 0x1ca43a087570e32 0x1932031c1b713a2 0x15fc145416f848e))))) (q (q (q (q (w 0xf64262858b080e 0x7140e889c51302 0x4e4117877f0316 0x14e412b822501da) (w 0x11640fb88a70e26 0x21042f6816f0f06 0x25142c486211062 0x1d04232815f100a)) (q (w 0x5be4cf87810b32 0x15141ecc49912dd 0x182604d82048b0f 0x1de40b785870ef9) (w 0x1d5c4e88729036e 0xde4451464d801e 0x112c28e85210426 0x27141f48981098a))) (q (q (w 0x1c4c47982250272 0x18842f987190ef6 0x16242f68889100a 0x6340c585390efe) (w 0x16644a2883104ae 0x25c40d9472f83ee 0x14c404485a10cee 0x1dac225851d0a42)) (q (w 0x1e042cc856f0e32 0x131c39241b3933e 0x6f40d984bf08ee 0x64c397815b02ba) (w 0x1dfc12b84f10316 0x17cc41888890cfa 0x7dc4a285af0a72 0x5bc3be864d0f06)))) (q (q (q (w 0x274439487410eae 0x3c4cf87810b32 0x26da007c779036e 0x6340e0416f80be) (w 0x231c2af41b3836a 0x93c0e381c103a2 0x157e0af81b304de 0x1454252836b0439)) (q (w 0x257409c81c6843b 0x8743bf819506d7 0x87c11283350caa 0x17b446581b30abe) (w 0x165c2c488371082 0x1de438c877b0f0a 0x91c4cc421d82be 0x984225846d0902))) (q (q (w 0x166441b88cb09ca 0x22e44f087810622 0x6dc3ab821d133e 0x57c007826f0ef2) (w 0x8764e887290e82 0xcd62c4884106d5 0x167c19a81930161 0x1c4c1b5c2250466)) (q (w 0x162442085ed0366 0x1dec3b587850b2e 0x8da272c1f70e32 0x16f401885ef0152) (w 0x8440af81c50016 0x1c4c112822f083e 0x162442085ed0366 0x154c4cf87810b32)))))) (q (q (q (q (q (w 0x8743c181f709ca 0x1c643bd876b02be 0x274439487410eae 0xc6007826f0ef2) (w 0x236c3bb803307f1 0x1154297834700c6 0x18c438c877b0ed6 0x88c00581ef100a)) (q (w 0x1ca40e387410bda 0x1d5c2c4884113a2 0x12bc01988da80c7 0x11440b78652843b) (w 0x18c3bf821d046f 0x74446382230016 0x94412781c70382 0x1c643bd876b03ea))) (q (q (w 0x17b44a288ab04de 0x165c2c488410366 0x1df427287830f0a 0x1ca43bc800f0062) (w 0x18e3ab874113a2 0x6cc031836b043d 0x1d0438c877b0ed6 0x210400789d10e52)) (q (w 0x1e142cb85890bda 0x1aba031c7570ef2 0x203425689190066 0x6ba10ec1b50372) (w 0x160c26c880d0a62 0x12bc26382ff0066 0x170433c84511232 0x87446d859f0b4a)))) (q (q (q (w 0x93c10d88830efe 0x1dac0f781f103ea 0x9bc2b787190ef6 0x14540ae815b0efa) (w 0xa9c2a485848067 0x3fc3bb83d51086 0x6be27884550122 0x19e42ae84fb09b1)) (q (w 0xdc2c185a30a62 0x246425784c705fe 0x40c37f421b8ade 0x21dc10d40f581ea) (w 0x204406821d0b46 0x1c643b582210272 0x9ea081c26f01ea 0x40a079c5ff01e6))) (q (q (w 0x25740d7877f0106 0x2514455877d04de 0x1f842c485ed1082 0x1dfa081c515106e) (w 0x62c0ca81bd08de 0x22ac3be80330206 0x1f842c48841128a 0x56c2d7867d106e)) (q (w 0x3f42d0403382ba 0x2040e181b508a6 0x1c643bd876b0272 0x162442089451112) (w 0x40e2cb81f712ba 0x1294081808313b9 0x40e2cb81f712ba 0x1fc428f83cb1385))))) (q (q (q (q (w 0x6d4315859f042a 0x20440685a30b36 0x1dec3b589950272 0x21044a288890e32) (w 0x7dc2cb85890bda 0x40c3bf80f50106 0x2514455826f12ba 0x2063c181f70b2e)) (q (w 0x147c32a85370b49 0x114c1ab8085089e 0x168409d89451112 0x63412981bf08a6) (w 0x7dc04081950326 0x18c0ae80330f06 0x20144a285ab1112 0x1dec3b587850b2e))) (q (q (w 0x1ca43a087570e32 0x3c3bc81b713a2 0x161c3c140338062 0x2782031c74103ee) (w 0x218c040c8b91182 0x6dc4cf800f04de 0x20e018877d0066 0x2142081c6550fd5)) (q (w 0x8941088335032a 0x1c643bd81b3043e 0x17b442089451112 0x2b20d7c5990b12) (w 0x4e40e181d1076e 0x1c643b585f08273 0x1404166848c8367 0x6e60da81b90a06)))) (q (q (q (w 0x6e42de80f30e45 0x1a4c081854301ea 0x277410881b30cce 0x1c643bd895d0272) (w 0x154c137856f0e82 0x2104444899f0f02 0x18c2d7867d0b12 0x3ce3be89451156)) (q (w 0x168c10880851329 0x147428f844f0caa 0x64c0c68851042a 0x6bc0ae80f3032a) (w 0x17b403180830f06 0x1dac4a285891112 0x1d043ab87190ef6 0x154c3be800f0ade))) (q (q (w 0x16644e887290062 0x6dc019899f0f02 0x13ac287400f8ef2 0x1940e3403189b6) (w 0x18e1c381fc8067 0x2592041c8070275 0x7dc09940f383d2 0x227c22d847a81eb)) (q (w 0x104c07f86b88207 0x171a08ac0ff022a 0xcec488413385ce 0x6be0ca82568273) (w 0x8a402080170875 0x279200bc1710d2a 0x60c4cc417183be 0x96c49583f68367)))))))) (q (q (q (q (q (q (q (w 0x7f633a84d88373 0x856249833d0a21 0x12ba10dc4830ff9 0x22a210ec9451156) (w 0x1cc4286422185ce 0x24dc11c800e849f 0x58e0cf816284a3 0x600085b10209)) (q (w 0x41614a82990739 0xcd6198832f0da1 0x195a19dc5910f3d 0x20e401943578826) (w 0x1fda1b5c2250bd2 0x14421dbc15f0562 0xbd4260441f8942 0x19419142f58b16))) (q (q (w 0x1b5c20986c888a7 0x2961c780a488df 0xa643b686470ee5 0x12360f785f288f7) (w 0x156a249c1950d61 0x70a26cc46308be 0x12442b644e584a6 0x147e0c581c689f7)) (q (w 0x15b4424817d0415 0x150e44887bc8a6f 0xb2642682c90011 0x4ea2afc5d30449) (w 0x1154273458381da 0x112c41644e78b16 0x162c4cd84af064a 0x6140bc84768b0f)))) (q (q (q (w 0xdbc28b45a58b16 0x16c601380e086df 0x26922e9c58b0c29 0xcb41e745e98316) (w 0xfdc1f183f4879f 0x17be0af893887c7 0x10da2ffc1950c25 0x162c024443791ce)) (q (w 0x14a4304852a8c27 0x12442c5836e8c13 0xb6e13782da86df 0x18560af81950065) (w 0x1022326c5891082 0xc8422482e1081a 0xdbc1ee85168caf 0x584483848e86df))) (q (q (w 0x1fdc23582eb065a 0xac44d683fd0656 0x24243fa8825089a 0x21fa247c8371076) (w 0xb9419681610696 0xcac3fb839705d6 0xac41e189ad07fa 0x20dc41d8909104a)) (q (w 0xcae0ca895e82c3 0x243a196c255038d 0x158c40e434b882a 0xcaa28bc3e90882) (w 0x18543dd466783ee 0x18563b2874f0f66 0x19944dd84b30ebd 0x7a40f3833500ca))))) (q (q (q (q (w 0x2104148866583a2 0x19d648488250b12 0x19d433bc27f0519 0x1d6c13f82668ceb) (w 0x12bc2548195098e 0x1e843cd899b089a 0x22ac28b86750f3a 0x99e00883e9128a)) (q (w 0x1bf228bc0651375 0x1944dd86758282 0xa34148828303a2 0x19e600885891082) (w 0x19e2349c15f12e5 0x10fc3bc46798cee 0x1e843cd8789076e 0x99c33c879d0e8a))) (q (q (w 0x16b419542678022 0x113417384af0ce2 0x1a560fb81950cf3 0xdaa357c5990e9a) (w 0x10fc00786b98176 0x7dc35787910e33 0x1d340af8763032a 0x1ec43dc86770b32)) (q (w 0x1abe2cc899f0f82 0x19e643581f70cf1 0x7dc33c87190f29 0x165c43587671122) (w 0x269c3de87c70cee 0x442cb86af10e6 0x26e41b5426784ce 0x19dc3ad436b8f12)))) (q (q (q (w 0xdac34a87448cf3 0x1d140af819503ee 0x1e743d0879b0cf2 0x1eba133c01104ce) (w 0xdae3b0874b1342 0x4c173818f095d 0xa540fc81f30eba 0x1fdc10f87130446)) (q (w 0x22ac41b85a702be 0x1cf2009c44d128a 0x22ac22680130bfe 0x199c3a44013928a) (w 0x18541b580130ebe 0x251441888370b4e 0x3a009c5891082 0x1d640f9c0bb087e))) (q (q (w 0x87e0af87130446 0x19421f8161001d 0x1d1c38a873f0ea2 0x26520b0c21f0e86) (w 0x1d7c3a4878d03e6 0x4c30a836b02c2 0x20dc2c485a71082 0x1d6c2d389a08027)) (q (w 0x20dc3a287a10f36 0x91413340138026 0x7ce03284b282c3 0x6da10fc29103a2) (w 0x7dc21f82250176 0x6da133c7610f1e 0x1d0c032843f091e 0x11344de84af05ce)))))) (q (q (q (q (q (w 0x1cfc3a58753032a 0x22ac10f873d0e2a 0x210430a8553128a 0x24a429c421f8b12) (w 0x1d243d787b303ee 0x24a41ab436b8ebe 0x1ef43df853304ce 0x1482133c8370b4e)) (q (w 0x7dc4ae84af07e2 0x22ac41b868d032a 0x21c28e43f1928a 0x155c20983e3095e) (w 0x1da415a82e70466 0x1a341f887170ece 0xa544a288ab10be 0x11b422f87f70596))) (q (q (w 0x57c41b88cb089a 0x71c4d7895c810f 0x20dc2d3819503ee 0x6da1f1c5891082) (w 0xf8c3ac83b7087e 0x21e0af8267010e 0x8340fd86b30065 0x12bc28e84cf05d6)) (q (w 0x65422685330956 0x1cfc3a587510ea6 0x1a34043873d0e8e 0x21044a288ab106e) (w 0x87c00986150b12 0x4e2c4884106d6 0xec2019c1410e11 0x25cc01940878a9e)))) (q (q (q (w 0x7ee41b88cb02be 0x1d0421f841b0e85 0x1bec226846b0562 0x232c0fd874b0ea6) (w 0x7ee4a2885f106e 0x7ec106c1410e0d 0x10fc20d879283f7 0x232c42f85ef0f06)) (q (w 0x1f243868837128a 0x7ec3a787b30f76 0x4418180870902 0x13341a58710843f) (w 0x54c0cb85a312a6 0x12bc2548089069a 0xad4173864707ee 0x11344a288ab10be))) (q (q (w 0x1fdc49a883d052a 0xb4c259419782be 0x120c03288870f02 0x1e1437f89850f0e) (w 0x63a133c4810b16 0x147413b81c703f2 0x2294299857700ca 0x10fc3ca87970e02)) (q (w 0x117c1db82b504ce 0x20dc34685af0d4a 0xa5422685891082 0xb2c0cb815f0fee) (w 0x117c49a815f0fee 0x7bc13781aa831f 0x14cc211851d0aee 0x63c3a887530df6))))) (q (q (q (q (w 0x1a940fd821f089a 0xcc41b868d0b5e 0x440b08013126a 0x14cc2118956831f) (w 0x63c3da87b70e0e 0x24d410f85af0d4a 0x63e00881610026 0x217c49a841b0e19)) (q (w 0xf0c4b04197928a 0x65c3c9843f0f06 0x1f1c3d987bb0f92 0x4c10f818f0e9e) (w 0x4e12281610022 0x1c0c0c5827d0411 0xfc420d84af0eb6 0x217c45587891336))) (q (q (w 0x11343bc8945087e 0x1e843cd87a5076e 0x44009879d0e8a 0x1a543b4401382c2) (w 0x1ae40db418f8ea6 0x7dc0c78797087e 0x1d4c0af8769032a 0x63c181896c831f)) (q (w 0x164c3db87c90f7e 0x14d4148418f923a 0x11b432f884100ca 0x57c22680870902) (w 0x1e743a287a10f36 0x4c48e8249031e 0xa3a009c01102c2 0x24f4384408783ce)))) (q (q (q (w 0x56c0c1847682c3 0x25942c581d1038a 0x1624420801100ca 0xd2a0c7c01308b6) (w 0x1ef20cbc94510be 0x15020dbc7b9133e 0x200c3b180f7032a 0x15020fdc3e90e16)) (q (w 0x1c3c44880f7082a 0x440fd899f0ece 0x19042d6825c83f7 0x224407f834b03ee) (w 0xebc3a887670e1e 0xb9c26b81fb04de 0x63c2cc8597036e 0x87e124881c83f7))) (q (q (w 0x11040fd891d10c2 0x164c009846507d2 0x16ca0fdc18f0b32 0x3c05d893d0e72) (w 0x10fc032819503ee 0x267c3a687910ec6 0x56c48f42678492 0x3c05d82778abe)) (q (w 0x224403281f7087e 0x1d443b3879510ce 0x6dc008858b04ce 0x63c0fd85990b2e) (w 0x1f120fdc45b0026 0x164c2cc891d06de 0x1f044cf87c684cf 0x16642cb826703f6))))))) (q (q (q (q (q (q (w 0x7ee0c7801308b6 0x19b411084fd0e65 0x3dc12e85f7104a 0x16ca12ec19505ce) (w 0x1e244dc806501de 0x24f43cf870304ba 0x7dc0ca8249133e 0x71c0ad858684bb)) (q (w 0x17dc41c88250cda 0x6541f480650656 0x26e403282768597 0x97443382cb0f12) (w 0x1e840fb81950b16 0x16441b7879e84bb 0x97413bc7a5123a 0x7ec3ce87450eb6))) (q (q (w 0x63c009845b0022 0x63c26a826683f7 0x97622d801303f6 0x7ec12e84d504ed) (w 0x4e22d8013031e 0x1c020c7c5450c11 0x26343de41fb8282 0x1d9a12ec7af0f72)) (q (w 0x99e3af8763131a 0x8bc29881d10a2e 0xa0c49e8609051e 0x162442085af0d2e) (w 0x9de22b818f0022 0x1941a5873b0e15 0x20944a2885f05ce 0x22f430442cb9212)))) (q (q (q (w 0x269c14883c3045e 0x1944dd81c703a2 0x115c0088675032a 0x162442085af0d2e) (w 0xb2c0fd843f001e 0x115c0c782770066 0x3e008801301e6 0x135c0fdc1410e1d)) (q (w 0x115c0c7800f0b2e 0x12644cc400f8026 0x203433a418f8492 0x91414881d100ca) (w 0x162442082830066 0x11da019c6b50022 0x914148818302ee 0x51c35e42778b16))) (q (q (w 0x63c43342cb8282 0x4c007803301e6 0x51c361400f89aa 0x162442089bb0067) (w 0x7440f3801100ca 0x19244128656831f 0x4403285af1212 0x7c070811d066a)) (q (w 0x15a423e85230582 0x6040bb83bb07c2 0x186413b851b0932 0xdf42c58441031e) (w 0x4c0798249051a 0x63c0c1881c831f 0xa34142824906fa 0x1f120c7c00f0492))))) (q (q (q (q (w 0x3aa142c5990b26 0xb062a8838f0712 0xb4e07583ed01c1 0x12c15382bd0011) (w 0x1a0c2968401062e 0x27c08e886d0242 0x115c23e82d30142 0xb04146858b0c12)) (q (w 0x60c0bb834300da 0x6a427181e70302 0xaf612289650882 0xaf4160c6190595) (w 0x3cc142818f0026 0x26ec3ac418f801e 0xc8c154847d0cca 0x16244848841104a))) (q (q (w 0x60c0e8843f0b16 0x79c19a806502ee 0x1ee215ec965050a 0x1eba169c763032a) (w 0x129c240846908fa 0xaa416985030a0a 0x70c0ad83210646 0x19f44208825038a)) (q (w 0x162c2d785891212 0x63a195c06505d7 0x3c0798011057a 0x63e13e892e801f) (w 0x91449a81e70595 0x3e00782bd92ca 0x164175c86705d5 0x60c36585811332)))) (q (q (q (w 0x7443cf824503ce 0x16431d434d92ca 0x18641b5c6cb0b02 0xd343d2896503a2) (w 0x443ad80f30f3e 0x4e007879d0026 0x186436587cf0ce5 0x3cc3cf84d50f4a)) (q (w 0x3e009800f0f3a 0xbaa009c23b1055 0xcd4105899900ca 0x4c30c818302ee) (w 0xbae11d829103a2 0xb6062802d130d 0xbae00782eb0021 0x3c1a6c23b0521))) (q (q (w 0x744195436f83d2 0xa1411d80110522 0x5dc116432b866a 0x1a8a1dbc291075f) (w 0x1afc3b143e3832a 0x1864195800e87db 0xb2a175c2eb06de 0x24d4160432b926a)) (q (w 0xbae007823b05d6 0xa3441880ef0c85 0x203449e85d10e06 0x1b2c1b580590f4a) (w 0x6541a681d10c32 0x1e7c3ce823b0eb6 0xbac008800f0026 0xdbe09f86ca869b)))))) (q (q (q (q (q (w 0x24d41f8c7030c32 0x3c11d82eb069a 0xfc449e82c0801f 0x140c3d842c1927a) (w 0x62c260889f098e 0xc8c0e182e10552 0x21042d486510642 0x20142c489090c42)) (q (w 0xbb2175c0590b16 0x14143f984d30786 0x1b44191806f0a06 0x188441185a90dae) (w 0xa14402890905d6 0x1d3425987b080df 0x227c26084c70a06 0x70c17082a90316))) (q (q (w 0x21042d483210646 0x20142c489090c42 0x5dc19a80650b16 0x74400786190306) (w 0x20ac14280110522 0x14743d042eb8582 0x1f9c4d9844b08aa 0x6340ae85a11012)) (q (w 0x3f407c82550316 0x1a3409d81c3038a 0x162441b85ab1082 0x162c22089b9100a) (w 0x12cc3cd876f0e3a 0x1d143cf859100ca 0x9da12ac7a50eb6 0x3fc4f187a108aa)))) (q (q (q (w 0x1e6c12a843f0f12 0x1e7c2c880650966 0xbac3a2875b0f4a 0x9bc0e8882b0582) (w 0x44007828d0522 0xdbc3814255848a 0xb0613e828e84ef 0x91449a82bd04ed)) (q (w 0xffa12ac2550c32 0x16d409d42bd8fbe 0xbb60bb829085d7 0x11041a6c0c5076d) (w 0x1b1a1b7c2550476 0x19419a814700de 0x16042c8893080df 0x1e7c3bc87a50f36))) (q (q (w 0x82c273806f076f 0x7440f4818302ee 0x30411d82830522 0x1be21f861900ca) (w 0x1bc13bc2cb04ed 0x4430c800f06de 0x95411d828d04aa 0x198c151802c80df)) (q (w 0x131418485110fd2 0x23ac145825f0fce 0x5dc0be817b08b2 0x261c116867f03fe) (w 0x24d430c858b018a 0x26c4025402d8476 0x2408881a505ea 0x11043e8827f0026))))) (q (q (q (q (w 0x30411d80bd005a 0x1864036806f051a 0x3e00782550476 0x4e0a281410db1) (w 0x1ec2016c4db0a15 0xf443b3406f8562 0x79c46440bd8dbe 0x60c15b89488223)) (q (w 0x1aea12ac23902ee 0x24dc145c147028a 0xade0dd800f0472 0x71217ac0590d91) (w 0x1e4436482f503ae 0x4b41c680a285eb 0x136c0244309824e 0xc1c025404989d6))) (q (q (w 0x1da407f879686df 0xf461868434871b 0x196a1ffc9891029 0x6543df4401856e) (w 0x8bc47744158ed2 0x21241b685288847 0x120c30e44698a8a 0x129e4228758891f)) (q (w 0x1ab42d78571127d 0x1316197848312d6 0x7a4269c495061d 0x7c1d388e489ab) (w 0xe9e49b86ba803f 0x8a4367859d0d85 0xa44137816d03ce 0xadc3548147051a)))) (q (q (q (w 0x1bf4078875889cf 0x1b5c01c86c681e3 0x60c40e81470da2 0xe6032837d03a2) (w 0xeec03d818306f9 0x129415b865b0072 0x1c41d340398516 0xe60a2803906e2)) (q (w 0x120c19c81d70a09 0x1c432d86ee80e3 0x1aec37585af0cfa 0x1ee0a282b70de6) (w 0x1b4436b87f30d8d 0x5dc11680c5028e 0x1ec148806503a2 0xce620084e70072))) (q (q (w 0xbcc18b84b50095 0x47416282df054e 0x31421d80a10242 0x8b4114808d01d6) (w 0x3040c181770302 0xa34148834300da 0xadc19c83bb0b1a 0x6ec273840100f6)) (q (w 0xa4201cc2cb0072 0x24dc01c407b9306 0x1b0c29c86ce8073 0x5dc11481ef028e) (w 0x24dc146829104de 0x31426140398072 0x24f411c8038811b 0x30600980398472))))))))) (q (q (q (q (q (q (q (q (w 0x8ec01c89370595 0x13244a740398182 0x8e449a80388183 0x9f414442c58026) (w 0xb1411d832a8673 0xb1411d89370072 0xb1602c863e8073 0x1782195c1511365)) (q (w 0x13b410a437189e2 0x83e2c8820e842b 0x238a00bc4f5002d 0x165c1e7437d8b2a) (w 0x1c62ca8070874f 0x14da1e7c155088d 0x11840fe44018482 0x10ee0aa88da83fb))) (q (q (w 0x25221abc59306ad 0x164c08a4447847a 0x12d61988320822b 0x2502261c6c300b2) (w 0x1c43c844e783ce 0x1c63c686c90f2a 0x1e7227ec4c90f39 0x1fec1fe436b86d6)) (q (w 0x1e6a281c0590a0a 0xeda28bc79d0d52 0x1b2c32d86a900b2 0xb4c0eb86ce876f) (w 0x50c379451b832a 0x50c37a45218daa 0x14d60a186bc8a47 0x1e843d2887908cd)))) (q (q (q (w 0x148c36b44678f46 0x4f449a87028a47 0x1e8c37389db045e 0x1aa415e45378072) (w 0x1324273879d0d96 0xa4413781d10aea 0x1a9429b823b051a 0x1e7c29985af0cfa)) (q (w 0xe43d187a10f4a 0x14ce13e85f8857b 0x4fc0e187030316 0x6ec36587cf00aa) (w 0x4fe48488390072 0xaf611c82bd00f5 0x14d6489813d0a69 0x111a15ec9430579))) (q (q (w 0x8f414884478306 0x9fc03d42bd857a 0xaf611c82bd051a 0x26f4408845d10f5) (w 0xccc1fe445d8992 0x1e7429c875a8667 0x14de0bb881503de 0xa1c4c5826f0072)) (q (w 0x1daa143c2bd11c2 0x139c1db4105820a 0xa1e4a082870072 0x9bc13f85370521) (w 0xe41438239051a 0x160428186ca850f 0x1de43cf85170fbe 0x8e4273829103a2))))) (q (q (q (q (w 0xa1c35484a50072 0x77400842879286 0x1d5c1e1875a857b 0x12fe27984be876f) (w 0x1c3a281c2870579 0x250228bc6f3027a 0x77414845038a06 0x150639b87a48a6f)) (q (w 0x1c0a1ffc1ff07fd 0xe42a7c6e7027a 0x4411c828d04fa 0xd322abc2390a6e) (w 0x8ee28185570476 0x1ea1a6c0c5075d 0xdf203dc2390476 0x15821bec4c90d12))) (q (q (w 0x1da420a86891252 0xdf401c879c875f 0x16bc33e8589075e 0xdf429b801086fb) (w 0x9cc2b0437d8476 0x74415e819508ba 0x1a94148871f0a2a 0x26a42c485af0cda)) (q (w 0xdf43db875f0f5e 0x158203dc07b0476 0xebe008837d832a 0x105636881430ddd) (w 0x774008892906f9 0x1d8c2c487b903a2 0x1ee11d807b0522 0x1ea1bec0570dad)))) (q (q (q (w 0x7441d7407b8472 0xa34148853704de 0x1ef411c87670b12 0x13fa03dc23b00f6) (w 0x1f543eb855d0b96 0x79c2c0423b8906 0x120c4d485a90a0a 0xebe14881d10072)) (q (w 0x1bac0f381430d99 0x50e1488011075e 0xd340a181e70829 0x20bc28182390522) (w 0x79c291407b80f6 0x1ec11c8291069a 0x79c290407b8a06 0x1ec11c8291069a))) (q (q (w 0x1aa41ff407b8a06 0xdae1b5875a8287 0xe423381e7027d 0x9bc00880390f3e) (w 0x4209fc28d0522 0x4fc105815b0362 0x4fe11c829103a2 0x4fc0a182391065)) (q (w 0x4fe03d896900f6 0x4fe09f827d11c1 0x234291836b0829 0x44354829103a2) (w 0x50e16382a6811b 0x140c01c82390119 0x4fc273801100f6 0x8e40ee8016811b)))))) (q (q (q (q (q (w 0x1ec4b4808c802f 0x9fc470407b9286 0xd340f38534811b 0x1ec14682910506) (w 0x1ee11c8011050e 0x1ea09fc3b70ecd 0x31411f407b9266 0x1b9c27388ac818b)) (q (w 0x31e10080c68363 0x2014310832f1109 0xa1e1af852c847f 0x27620b3c1670391) (w 0xb5407342c78afe 0xac16f42d185a2 0x25c04c402b8942 0x2661c38966812f))) (q (q (w 0x73216ac67b0869 0x1524143434d82fe 0x8041b4852e850f 0xeb61d6840a8403) (w 0xebe0c9818d0875 0x179a1dbc2470519 0x215445343ff89b6 0x163c3e24415932a)) (q (w 0x17ac3cb445d8b2a 0x16443e144678f7e 0x3fc1fa45038b1e 0x148e07f88fe8a43) (w 0x1b9a1bec37d0641 0x2312145c28b115a 0x1a9425685eb04a6 0x20142d7866d0c62)))) (q (q (q (w 0xb9c26485911352 0x4ce099879084a7 0x10d2246c48d1199 0x12322abc2a10546) (w 0x57c210456181fe 0x115418882d48843 0xc3432740b5816a 0xc6434f83d085ab)) (q (w 0x161e47f879c87a3 0x9bc2f583ef0d9d 0x10344a2848d10be 0x10342c3814701fe) (w 0xc44317458781fe 0x2434286458d861a 0x1234137892e8b3b 0x21922d9c0ff081a))) (q (q (w 0x25422d9c5b3133e 0x13522dac0050126 0x19343a145e189da 0x162c277807b0022) (w 0x10d41868311119e 0x178422b878d0cf6 0x61c28945ef8f1e 0xc4c188830d03da)) (q (w 0x61c0a386c8830f 0xf4422b867b086a 0x8122f7c7890bde 0x17fe29685f98b6a) (w 0x163421a83810716 0x2d42ab858d9286 0x16cc3c485930bde 0x18a423345b3849a))))) (q (q (q (q (w 0x16322f7c91d081a 0x3fc2ab85ef016a 0x163612685b30f2e 0x10d40c3897506f9) (w 0x18f422b88250cf6 0x1efc23383d105ce 0xdf63cb87a5081a 0xe2c29684bb0bf1)) (q (w 0x51c36b45ef8702 0x17bc21a81870bf3 0x3fc2c6837d016a 0x155c2d987a50f2e) (w 0x94c099437d849a 0x4ec032819c84a7 0x22c04285cd12ba 0xb8c139835912a6))) (q (q (w 0x148408a83cb05d2 0x1ab41d380ff0b8e 0x1e743d487b90f7a 0x217c411847b04a6) (w 0x251440285b90b5a 0x140c28a83910b12 0x242a042c37d081a 0xcbc35680c10aaa)) (q (w 0x1e543c787890117 0x1034042819d8f22 0x2372042c37d0a06 0x140c206848d04de) (w 0x1572171c37d01fe 0x172c41a85770422 0x13143ec83a70796 0x208c33e86970f12)))) (q (q (q (w 0x251440285af108e 0x120c38d876d081a 0x140c04280b50f1a 0xb8c3ca837d0f22) (w 0x107415483de810b 0x19a42d488850952 0xcbc35286ab10b6 0xb8e17388c50992)) (q (w 0x4521bec0930c05 0x51437643df9062 0x11ee0a386ce883b 0x1efa042c5c90109) (w 0x11743e5448d8a46 0x1b5c30c86f488bb 0x2143d28147028a 0x13f627e879e810b))) (q (q (w 0x1422290c1dd1191 0x14263ce82e7081a 0xf74291c1870515 0x14242c888650f3e) (w 0x14261c384350f12 0x21428485930b0d 0x217c12987b88aab 0x94e2c989450d5a)) (q (w 0x2141dd85090aaa 0x9c03e4555881a 0x1e440a386c903da 0x10341f385550d5a) (w 0xc4c18685570776 0x2142848387086a 0x10342918252804f 0x14241c384350776))))))) (q (q (q (q (q (q (w 0x9c1ee873507ba 0x53a013c0850a12 0x16ec058813b00ae 0x9cc17485bd0b3e) (w 0x158407f85c704e2 0x2514402885f0b56 0x1e643b7871d0e8a 0x247403d80d10f12)) (q (w 0x53e197879081a3 0x9cc174831b13d5 0x3fc08a85c704e2 0x1eac39087750e9a) (w 0x251442f88310d5a 0x201441184490b56 0x4543568790822b 0x247403d80d10c5e))) (q (q (w 0x34608c83bb07ce 0xf7408ac1110515 0xc4401380d10233 0x10e42ab8435061a) (w 0x9e2068085070e 0x34635681450ddd 0xf9c129c9cf001d 0x2141c380270aae)) (q (w 0x4ce09987b8804f 0x9a139c2e71205 0x8aa013c0850232 0x46611e822d086e) (w 0x1f1221bc8990cb1 0x1e5a284c6ad0c5e 0x103448e8509091a 0x9c3d283a30776)))) (q (q (q (w 0x2141c384350622 0x12341ee8736891b 0x9e04280270f4a 0x14ba042c2bb1015) (w 0xecc15dc66f0126 0x27c05f80e28767 0x136c27585c4813f 0x1ef42ca87b881c7)) (q (w 0xecc0a18456891b 0x150c2cb879c8287 0xece1268011032a 0x14263ca85970f11) (w 0x13c422a82b91235 0x1c42e782f48a47 0x53406982a680e3 0x2372069c4db09d6))) (q (q (w 0x4c2a7414d8506 0x153c30c82768a9f 0x15864df828a8aab 0x9c2aac14d0aa9) (w 0x161e24087d8804f 0x1bca2c6c00f0e69 0xf6422b45a9828a 0x22ac298862487b3)) (q (w 0xb9c4a280c10c8e 0x144e48685128183 0x1efa22ec50308b9 0x1082281c711121e) (w 0x57c36045b380ca 0x16421045bb8d9a 0xe1c18c83e68b7b 0x13b426943198aae))))) (q (q (q (q (w 0x9a60b1826887cf 0xf7421a830d0631 0x1d1218cc3d1070e 0x115a0f9c79b03e6) (w 0xb5421a867b09aa 0x12a21e8c1e309de 0x19ec1ac844b099a 0x7b416a843506e6)) (q (w 0x17ac1d384c30112 0x217c4558649104a 0x23d44a285af1212 0x10341c884ed0eb6) (w 0xf44008875d0a2a 0x1da42c7876105ce 0x19ec21b4373804e 0x1d9c2c7837308ae))) (q (q (w 0x9c20687610ed2 0x130a1b9c439031e 0x10d42c981871242 0x1da400882e70eb6) (w 0xc0c14544c38ec2 0x19ec2618435030e 0x9c1e8831908ae 0x1d6218cc43906e6)) (q (w 0x10e40138319031e 0xafc0b9847e831f 0x41c004417389ea 0x1e92083c16304d2) (w 0x3043b1416389fa 0x9a622e87610ed2 0x9a418cc27d11b9 0x10e42068027031e)))) (q (q (q (w 0x9a40ce879684d3 0x6760c7840d08ba 0xb8c13789bf0065 0x19f42c3426989ea) (w 0x1b7c42d83bb0762 0x1940a2873b0c22 0xb9c26482690022 0x1d843b487630eb6)) (q (w 0xb8e13e83b684d3 0x1cd2134c40d04d2 0x1d641b9c7890606 0x10e4013819d04d2) (w 0x91419c4269831e 0x1d8420680c08673 0xb8c3b487630b22 0x6740c78439004e))) (q (q (w 0x211c242837a8183 0x1db44a286ad1216 0xcbc26485910f16 0x103421a878905f6) (w 0x1e5c2a9867b0a2a 0x1e340c787910f1e 0x9a422b819d0182 0xe1c4a185fe8183)) (q (w 0x155c05a83810716 0x13cc0f182d5086a 0x2f4262418f8182 0x2d43ad875f139e) (w 0x163c060818f0ec6 0x2f601387690ece 0x3c0c7c1450dbd 0xe041c38967033b)))))) (q (q (q (q (q (w 0x7544e342698eb6 0x1ab410d823b0796 0xc443178763065e 0x9a421a82fb061a) (w 0x19f434b88cb074e 0x20142d788371046 0x1d6c3af80390e7a 0x2f40088557016a)) (q (w 0x1d543b487670b1e 0x9c20687170eba 0xc1c42740bd8182 0xc6405e421b8622) (w 0xe0404c40bd8872 0xe041c589c08133 0x1ec40af874c8477 0x440e885e884d3))) (q (q (w 0x13ac4e682d50982 0xc22171c3070622 0x3b4137828d0492 0xda429883f50aee) (w 0x211c4b388d3068e 0x1ab44a283bb10be 0x1d6c2c982e30ec6 0x10343b4875f0e7a)) (q (w 0x10d41898439004e 0x2f42ab80b50132 0x25540f940998182 0x1e92068c27d01a2) (w 0x3440f9c2850676 0x196c00885c90776 0x103441780990606 0x30405a80bd0872)))) (q (q (q (w 0xa161c588d28133 0x17ba171c43506a6 0x155c05e843506a6 0x4217dc0c1016a) (w 0x61c0f186c30b7a 0xeec2e4418785aa 0x61c3b186ad0613 0xc4418384c10316)) (q (w 0x1cf43ad859305f6 0x9c20687690ebe 0x162c06080b5017a 0x7a416a41878132) (w 0xb54142843485ab 0xe8c0f48062850b 0x342031c58b050a 0xb8c10d80110612))) (q (q (w 0x61c181806303e6 0x2f421c840d0132 0x322031c0c1016a 0x12f426081190346) (w 0x13cc1718311060e 0x1d6c2c980390022 0x9f416440998ed2 0x8f4063809903fe)) (q (w 0x9c05e80b500c6 0x1b92031c0c10872 0x57c0a280710c32 0x1e34417865b0e56) (w 0x163413e89d480e3 0x10e405a878900e2 0x1d0c01387590182 0x1d6421c837300c6))))) (q (q (q (q (w 0xe2038c02700c6 0x10d410d872b0b26 0x1d64038823b0f12 0x9c06080630f2e) (w 0x1d8422b840e80c7 0x1d640cb86fc80e3 0x1d6c3b385970ec2 0x1fa40c74099804e)) (q (w 0x1d8432383470286 0x67205ac7670b2e 0x2f60a386c3137e 0x10cc2188283016a) (w 0x1d643ad840d0132 0x19d204cc063004e 0x125c03840b5804e 0x2d4219835506a6))) (q (q (w 0x15144cf87630b32 0x1d64031840d0132 0x1d6a038c0270eb6 0x26601386fd0282) (w 0xfc05ac0d7024d 0xa2403e80771026 0x2402685d903a2 0x51c3618029013e)) (q (w 0x51436f83db010a 0x1d7c0af848300ca 0x443b1832f0a46 0x1c439e882f01a6) (w 0x10cc3ad87670b2e 0xa0c01383550862 0xa0c05e80630132 0x9c3ad80630132)))) (q (q (q (w 0xf740a486de809b 0x1d6c2a286fd11a6 0x1c4251835480e3 0x18c013804d0a8a) (w 0x1c613f88dc809b 0x62026c063009a 0x5fc0d9408583ba 0x27e2cb875a8133)) (q (w 0x63a05ec76700f6 0x1d6c15b8011018a 0x2f6013804d017a 0x13405e808d00c5) (w 0x21241b6822a811b 0x15140ff89c10482 0x32440c8456817b 0x25fc00b81dd08d2))) (q (q (w 0xc442cc80390022 0x12ec3b183530eb6 0x151405e823d133e 0x9c031804d011a) (w 0x9e0af855e802f 0xcca026c17d0ff1 0x22443f406380ae 0xf0c08d408986ee)) (q (w 0x914144408d8b2e 0xe8c07540bd83ce 0x186436940c18252 0x3160a281470de2) (w 0x1e82063c2450b61 0x6840e740c5818a 0x6544ae40c989e6 0x57c0fb868a81a3)))))))) (q (q (q (q (q (q (w 0x466239845681a7 0x11e208dc1f70449 0x124432541438552 0x1d7c259873c8293) (w 0xd3c1ce417d9376 0x7626d801c830f 0x65e25e83050bcd 0x12ba0cec2af08d5)) (q (w 0xe720d1c15302ae 0x6ce1fc813b063a 0x27a20e7c27d137d 0xa4413e86ff048a) (w 0x86e12881e7051e 0x1de2115c8d71211 0x86e10d86c7028e 0x8ee24a84ed0a21))) (q (q (w 0x252a120c27d04d5 0x242a128c4c90b22 0xb9c11542858906 0xabe09c85108457) (w 0x7140e3851b07d9 0xb2622a85d2856f 0x1d8a0fec2ff03f9 0x23f216ac79101fe)) (q (w 0x7dc4ae42e38afe 0x8f412a829085f7 0xe741ba835a84ab 0x60c0a542ff8736) (w 0x126c16f414b8062 0x10e02182f68607 0x19da17bc73b0f49 0x1baa113c255044e)))) (q (q (q (w 0xa2a12ac79b028a 0xac40c34305926e 0x3c21f80cc830f 0xc1e0078304819b) (w 0xc3619a85810f3d 0x6962c581a50fcd 0xc1c2c581dd02cd 0x12fa0b3c28d04be)) (q (w 0x8e40b343078342 0x59c176822882cf 0xa7400b41678472 0x14e43ce42298b16) (w 0x1d6c15084e90c26 0x7bc1d2852507ca 0x8b42b485470072 0x111c13781f3102a))) (q (q (w 0x121c4a181770306 0x59c00885c91192 0x8e611e8933001e 0x2660bb80990415) (w 0x8f40b382390522 0x24cc00781b082cf 0x165c00785a88363 0x24cc00881b10072)) (q (w 0xecc04f41b182ce 0x2bc1cd409f8a86 0x1b5211cc3c50417 0x8b214ec6cb0b2e) (w 0x89e11e8617044e 0x1442116c4ef0a21 0x127c11642a183ca 0x5ae0b58226845b))))) (q (q (q (q (w 0x14b2066c0cd080d 0x14a2188c54906c2 0x13c43ff43138a8a 0xa7e215829e863b) (w 0x16d219dc4f50c0d 0xa8c01543698136 0x22614c80888057 0x1172045c5970115)) (q (w 0x1654247436d848e 0xdd627583fe86e7 0x9720ccc58f0331 0xcf4015425d891a) (w 0x219c0d8807a8057 0x8f404c407b9286 0x1ec11e829100f6 0x6c602c86d08133))) (q (q (w 0xcf603d823d05d9 0x7ca1bdc2270131 0x1ec19e82270132 0x1ec19e837a8133) (w 0xcce4908332867b 0xccc14583dd0ef1 0x1e7c365879b00b2 0x77400885c90072)) (q (w 0x1ec11e829109ce 0x59c354423d8132 0x1e9427387cf06d6 0x26400880390f3e) (w 0x1ec113823d067a 0xe611e816d1266 0xe203dc06507c5 0x188419040399286)))) (q (q (q (w 0x59e20986e48133 0x5b644788950191 0xcea113c9cf04a9 0xa1c153423d892a) (w 0x25dc02084e1101e 0x14341f382b9057e 0x12540ef886902d2 0x69444742878b16)) (q (w 0x13740cb88ce857f 0x10c01e8076832f 0x71c0c583710592 0x19419186231082) (w 0xaa411d83270682 0x1f8c0ad817b02ee 0x8f40088495063a 0x13a4152843f0546))) (q (q (w 0xa9421f85e700e6 0x1cc27440438b16 0x162c152843f0bce 0xb0c06583b480ef) (w 0x24bc12f85d30006 0xe4337816d001e 0x162c021836900ee 0x1a042fe82a3087e)) (q (w 0x17ec3a9404386be 0x1de3d287cb0dea 0x8f6373860b0f45 0xd3407342c38e8a) (w 0xed400a801b0042 0x5dc00c40158186 0x660cf858b0b86 0x21e42bb85030f2d)))))) (q (q (q (q (q (w 0x2400c826f04fa 0xda42c5800f002a 0x201431885af0d4a 0x21e200ac91d087e) (w 0x2474137857704fa 0x1a9400a88dd00ee 0x247433785af0d2e 0x14a41c78531096e)) (q (w 0x1cc21f804306be 0x17f4151868106d2 0xe3423340158072 0x44c01d81308037) (w 0x16941824021822e 0x6b4313403b802a 0x1c01d800f03ba 0x10c1af80390cde))) (q (q (w 0x9443cf403b802a 0x1c0c083826f050e 0x3c31881730836 0x1e243a2823d100a) (w 0x24740f787a50f3a 0xd7c2948531096e 0x7fc00a843f0086 0x1de03986810076)) (q (w 0x162c1ab826f0109 0x41a042c80f033e 0x1efc1a58711103e 0x24744028631010a) (w 0xa1c3c84085849a 0x1e5c00c826f04a2 0x5cc40780850f1e 0xd7c2948531096e)))) (q (q (q (w 0xec00a843f0086 0x5603b80730d02 0x3c00cc3190025 0x5601d8077002a) (w 0x1b94376823f0ddd 0x10e09480128077 0x11dc0c2856308ed 0x169417640738b16)) (q (w 0x16cc3a2407380e6 0xc2c25e40778f36 0x2322042c58b062a 0x28c02140e782fe) (w 0x14bc4ac820304ca 0x1dc073856d073e 0x1f9c42e818b010a 0x54114843f0b16))) (q (q (w 0x4400781f300e6 0x1da021c5bf0a42 0x440c580778032 0x69415f85d3001e) (w 0x10fc02185510c12 0xe40f98073002a 0x240b585508087 0x10a042c201122e)) (q (w 0x247403b40a3933e 0x69c0c580850146 0x10fc03980150ba6 0xa2a03bc011001e) (w 0x3c1cf83a90056 0x10fc0cb8015054e 0x205a015c58b0086 0xd4c2b683b502fe))))) (q (q (q (w 0xe4065802b0cb2 0xc00382a70942 0x1cc00a800f00ee 0x10fc021858b032e) (w 0x182446485508057 0xac0b681df002a 0xe42c5843f0086 0x1e3414287908057)) (q (w 0x1c03540438826 0x24ec3cb4005800a 0x5fc0c080e880ef 0x5432c839f0756) (w 0x2140c1821e810b 0xf741258946810b 0x1e740b1822a8147 0xbda073c1f30f12))) (q (w 0x22a083c7c500ee 0xb9c3ca87910086 0xcd4083847b0642 0x28c402862101ce) (w 0x104028818b00d6 0x7cc04281cd0392 0x10fc01580730b16 0x43801e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(2,9866182799),(7,14966702233),(8,1425454),(9,10470228065),(10,1094498969232007381),(11,133605495619799),(12,12550602849),(13,104581381609640745281486940),(14,9335137998013873062076),(15,14564253847),(16,66498963705999736903467154),(19,31131869222130632009891854),(21,9298253517066849738967),(22,139104396075239),(24,1139543212648169648),(25,102264245854266),(28,183),(29,594281949060895021414279069720),(32,1071953480082833547),(33,5111768931523201751268301043081360),(36,9335137998015013798062),(38,1085495615113519274),(49,1504264404861640721),(54,11678122127),(55,1080990361923018823),(56,2072763),(57,15503999199),(59,1135035763588563019),(61,3947873480190435123238),(64,9335174031211019190460),(65,70370489188366),(67,1540241),(68,2028471242300489109506482273075206),(70,544988887400505424),(72,1071983720075436198),(75,133605830647955),(76,235850613473294),(79,9150639005139001679915),(82,134702188167317),(86,117659959230487),(88,14351864157160289263626),(90,56826339524344657906688140),(94,12617719953),(96,517514552801962505459857457288),(98,1982578),(99,84122707067025),(100,129205167054990),(102,544759813427459538689281114246),(104,4722848400468722704410),(105,2353044271366085089298874074783786),(113,1139543212648112304),(115,9298240005717673902122),(120,981886983817609243),(121,1974425),(122,4722884429816101535799),(128,183624683593798),(129,1089998668676251814),(130,188030850195478),(132,8966117539901095518355),(136,2039953),(138,2039960),(140,131407344902371),(141,11437499272096353927190),(151,14942313105852063088706),(153,104580938887782971285930043),(156,132505379938449),(159,1117010367815032890),(161,8781695141208056717351),(164,75264524673637914204881096),(165,139104396075216),(166,2072733),(167,1080983763846643793),(172,1819509228529090594),(176,1139539360934084636),(178,73148203431966121018425546),(179,8043465032006711877656),(183,14942159963120948363279),(184,1139543209359646895),(190,6125867125761287662362824324538382),(195,12618090917005437362198),(199,102264782725178),(203,8892402629447102709965),(204,563016481593196636),(205,6369280803736230665563365718851643),(206,13208337187768711700553),(209,199018785882147),(213,1053945679448522926),(215,11585037196439035723823),(216,1080943082922696719),(217,856757880895007686586844528662),(219,128650914431082),(220,57495480083643952121185144608332931098),(231,102816082534545),(236,576511335945879578),(245,2028466291749552949036881277018130),(249,16913399937),(253,136349911810145),(254,37480832969659609914900514),(260,1089974476467519658),(261,12617969311017995788313),(262,126454307012705),(263,13577366650333038387277),(266,1085494517279621265),(267,127243722429311588778786836),(268,4722848424660730306640),(269,1753174),(270,576519582752784426),(272,13355929156955450859567),(275,15436472422),(276,133605629862103),(277,576520133112717354),(278,1121528812326486191),(283,282281160218219465731658104847),(284,12618009843414642122777),(285,132506654998704),(288,102815746990234),(289,1657393389933232205),(295,76171514199768713013952688),(297,1826969),(298,15436284006),(302,931005871798913197877985361976),(304,9335174031210683580598),(307,7626800101776549144912080545464376),(308,8855473083357954695207),(313,13356005721448725102683),(314,576490992228941846),(315,1278096),(316,73148535482366097423524041),(320,14351864159359312551942),(323,73451135926201571732021423),(325,1245328),(329,1540263),(334,136349106577424),(335,9335169527061702992077),(336,8892402627796626956433),(343,8892402627796895400081),(347,747788327911460538984306098190),(349,8966135548799832473751),(350,1450030),(352,12550799517),(353,9150404799263593463858),(354,1360149213027319825),(355,76473450493247045351481520),(357,10470162529),(360,7416487435122425118868),(361,8855491099955487432747),(362,1080983769819512859),(363,136903225057464),(364,1058470170803429546),(365,1414234198319259698),(366,121510733349021),(369,130307833176253),(373,166577756618766),(374,1507495),(378,91282754799923772919242790),(380,8634076146023963771018),(381,4722884429266077171738),(383,846853145309220564801958363154),(384,76171182144862937690120394),(385,8523368653936024666248),(386,1507480),(387,1062978719843836079),(388,2039897),(390,16107307089),(391,9298244511517399384240),(392,1139544311086096562),(393,1139547611231699154),(396,1532061),(398,1094503917638443174),(405,1819518574713471015),(406,91276076326414622486913038),(412,102816149643417),(415,4722884453457749278807),(417,16107839632),(418,71939720383730712281735334),(420,139104060407965),(426,139103053611165),(428,282280555275775397087943393298),(429,12470512453668838203410),(435,4612231011162810408985),(436,8486475169636828995731),(438,138554572742785),(439,66800715464475091397607563),(441,544997684231733304),(442,9335137998015014060236),(446,102266997989527),(454,1135026965348057115),(470,67103463630901187894788247),(471,247607957310063223079140941830),(476,8191349782456284315798),(480,911200341589544677946864574544),(487,247607957310063223079140941863),(490,9335124487216131956941),(492,136905574138083),(495,126039482375448200147861563),(497,32340979549720044529565710),(499,1135039612953878704),(502,8855274904080005603375),(503,16174776465),(504,10470236256),(509,16107405424),(510,1504258906229702670),(512,1139547609419432119),(513,576524531696025650),(522,34758831188952601950634006),(526,128653061865569),(527,1085498366040285360),(528,4722830383870988599310),(529,833234658661392472),(530,1085497818096500936),(532,8191340768109532520602),(539,5111781311830288920194593298546779),(541,247607957310063223078939344902),(542,1288079525166628878),(551,194620672491619),(552,194621209362531),(553,183623811121199),(567,9298140877039728304144),(573,128652524994657),(580,511805451490984386646572047264784639754274),(581,7627077366491404415415201427030088),(585,4722848401019082498074),(595,981886983817895994),(600,13208413754460270772294),(601,4722830383871055749134),(602,1504255606821888014),(616,121510599155912),(619,16979828889),(620,1693423836756484184),(623,1035927976296177703),(626,91276150149420264703877134),(637,1121528813870317752),(638,1080992561818869856),(644,136354072633434),(645,16175169767),(649,132506990543024),(651,136349912072312),(655,1360181098864492558),(656,2039983),(659,1540287703315832914),(665,120409073991837),(666,10470228112),(667,1507503),(671,12618090910408166268950),(672,16912679036),(678,1135043461848514738),(679,1278104),(682,253),(687,16624574905800796888285198),(688,12617900184),(690,21270183481367067735327128900281384994),(691,2974031),(697,1950089428668301334),(702,136355885326525),(705,157240564826126),(708,3539072),(717,14351864145614343323654),(718,132507124990128),(719,1747451634491162658),(720,14942159955973048975366),(721,15089733908562725388294),(723,3449143),(724,136349643374689),(725,3514655),(726,3547451),(727,3383424),(731,14315123807345938333762),(732,3547423),(733,8486322008206566809616),(736,3187043),(741,309521584144435491191459954722),(746,2482304),(750,12765583798204147130397),(751,1094495120404332698),(752,138554640253159),(753,38690090808156164995727385),(754,163354646046384696539016463816118745096239),(757,1558304301117038618),(758,3547447),(760,15089733922307694616582),(761,576493741612089370),(764,138548129792097),(765,13872496542762679066649),(770,67103352950441142543122578),(772,1099011914909302966),(774,1558304301049856059),(775,1085494518957662409),(780,1253521),(781,247615514018863101733507317766),(782,576527279736946744),(783,2028466291749516060052333485178886),(784,3514703),(790,1121530461929537689),(792,3514715),(794,3514711),(795,16979984541),(796,1121527164602958040),(802,76473524208164645633589402),(803,576519582350270546),(805,8781695141208057888968),(812,9298276039463033012434),(813,16175161566),(817,114912589840528),(821,2973999),(822,3481963),(823,8966135548799832473746),(826,102265051160634),(832,133605831123122),(834,16175128798),(835,9335110969269954388122),(836,1507377),(838,3449203),(839,1094498968963571890),(840,73450582456316567458594962),(841,108203104088588605979025455),(844,2973824),(845,1053895093322637355),(846,130857387704391),(848,1053944573828915243),(851,1396163716999209010),(852,15772475614),(854,62128917282904),(856,576493741612023834),(858,1540249),(859,576509136654090295),(892,576487143736950822),(905,11437499272096421175334),(913,3652689537965578338310),(918,1540279456911474743),(922,119856968769626),(923,138548666663009),(925,1504264404458881038),(998,1094495120471548102),(999,783705507583754289),(1001,1504264404458881094),(1003,196819561537571),(1005,4722911482202137485337),(1006,2941231),(1007,1117019159009239136),(1008,3449209),(1010,102261024579611),(1012,119311441690777),(1014,1035947773545725979),(1015,1058442130840731787),(1016,576527280542253112),(1018,3481959),(1020,1085464278964977830),(1024,11142297321521979711530),(1025,8855419025868775497821),(1026,3506304),(1028,576491542320398358),(1030,11142315338119512449038),(1037,1071985366658392239),(1038,1121523864993988761),(1040,118757524668552),(1041,3514721),(1042,3481935),(1043,70374113460238),(1044,93693927983656080322551830),(1047,15772401839),(1048,3416379),(1051,3440768),(1052,3481903),(1053,3449175),(1055,14295900304),(1056,3547439),(1059,3416445),(1061,1139543212648366256),(1065,132503769120943),(1067,1139547611231699122),(1071,3416411),(1075,16644964481),(1077,136351656714294),(1079,13208413754460270542886),(1080,8080597228530393317516),(1081,136354877939814),(1082,1035930179346415643),(1083,224308023312483),(1086,8486484158686758821927),(1087,2028448957264014187361744988487686),(1090,1504261105521393734),(1093,11142315338119445266446),(1094,1504261105521393678),(1097,8191327264458147020871),(1101,1139544862318485724),(1102,13651108582383788974135),(1104,7969930299079226622057),(1109,3416427),(1110,1179673),(1111,79724123619464),(1113,139102985756733),(1114,16175194339),(1117,247615514129579596624601300998),(1119,157233317101590),(1121,905332938857906342),(1123,12617908281),(1124,2039984),(1125,3449191),(1128,1441849),(1130,8670969634721742692491),(1132,16040878255),(1134,188),(1135,136905573728361),(1140,8966135555399117086874),(1142,1094495120403939478),(1143,563016481593032760),(1144,183623811153947),(1147,1932092624492707862),(1148,1071983718934585510),(1149,8634076146574324023500),(1152,132507124990184),(1154,247615514129584100224161562642),(1156,3473536),(1158,1908912),(1162,12765709902292852490266),(1164,13355929156955920621615),(1165,130857387704518),(1166,16913465473),(1168,2744448),(1169,70373710807054),(1170,1507465),(1171,136349643120727),(1174,136353804386393),(1175,1974460),(1178,12550865053),(1179,1507473),(1182,16980050077),(1186,3408000),(1190,576517383058546710),(1197,9298280541963954241712),(1201,128658095595687),(1204,15503966383),(1205,544999334170386520),(1206,16912711804),(1212,224308023345251),(1213,1135033558256771143),(1214,183628039012422),(1222,113643749955257346237980728),(1223,1058449279075877039),(1224,1932092074401251350),(1225,1612345298024849446),(1227,119857236893723),(1228,1139547611231748280),(1229,119853948862539),(1231,2040049),(1233,1630433370859986986),(1237,183623408468015),(1242,1288079525166833686),(1246,109412398870107956040917039),(1247,12617900177),(1254,16175055023),(1255,1433753),(1258,1540271),(1259,767614100285683728870908674075),(1265,4722884429816101527578),(1267,13873054991866326212664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569746 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b242f582e711e1 0x251442f814708de 0x11ec2c988050c42 0x209448e890880d7) (w 0x15c0ef84b512b6 0x10da03bc0770dae 0x11bc36481df045a 0x164c03583270662)) (q (w 0x1ae2c5847b00ee 0x191c3f085710ab9 0x97c1a38837118e 0x196448e87a30456) (w 0x256c240818b0a9a 0x1e740ef830f0392 0x10c03587890f4a 0x10fc01580150b16))) (q (q (w 0x2472015c619001e 0x1ae0f98043933e 0xae01583190a9d 0xae015817905d9) (w 0x60c0bf881d0609 0x18242a880779192 0xae00a80390056 0x1b7c007881b1279)) (q (w 0x1cf43b384a70bf6 0x217c3f083f901fe 0x162c4a288370c8e 0x94c2d4408585ce) (w 0x72a042c0850b2e 0x1bcc0078619000a 0x162c2cb81e9028a 0x13415780048117)))) (q (q (q (w 0x882051c1df0396 0x1d9a083c1af1166 0x41c36f873d0bf6 0x1f84051800f0022) (w 0x251441b88311156 0x7bc00381ad0116 0x2141a3852f0cde 0x17740b040858b16)) (q (w 0x1c0d680a28117 0x22c1a3866f0147 0x17ec376800f1036 0x251441b885f0fc2) (w 0x1d2c3b087bd0b2e 0x3a2042c58b010a 0x6b4020808b82f6 0x1fe2020c1df1036))) (q (q (w 0xe7c1d580410116 0x206c0ef80a30cde 0x1f842fd86e5001e 0x1d0c3ca8597106e) (w 0x10fc114858b010a 0x14340c5804c8083 0x214c137857b04b6 0xd1c1fc86410b5a)) (q (w 0x206c0ef80a30cde 0x2ac17581c6810b 0x1b9c26f819500ca 0xb9c042800f0022) (w 0x1e743a2875b01fe 0x542c580410f12 0xac3048545087e 0x4e420f401580e6))))) (q (q (q (q (w 0x52020c58b054e 0xe430440158072 0x100200ac0150a62 0xeac15d4085873e) (w 0x263422181328117 0x251442f82670fe2 0x19ba051c8370fc2 0x1e8a03fc35900fe)) (q (w 0x17aa083c79b131a 0x26343c680ff0886 0x1f844a2885f0fe2 0x104403f4113906e) (w 0x17ac1a38377055a 0x1e5407f860d110a 0xcbc08987b50f5a 0x251442f8515020e))) (q (q (w 0x20dc3f088050c42 0x1ec405187c280ff 0x974133807f0f3e 0x1fe43388370fc2) (w 0x1d8c099893d1005 0x120c10640a38f3e 0xf0414186890a0a 0x219c2d7867d065e)) (q (w 0xb441b44107845e 0x19bc1da893d014a 0xd1c1dd86e70a5e 0x1d6c306896b046a) (w 0x1e243cd879d0e8a 0x28c0458229020e 0x217c1c8807f045e 0x14c42a28867128a)))) (q (q (q (w 0xa0c28b408b887e 0x1e8c19782530782 0x16bc33e82290116 0xe4403f822f0146) (w 0x219c039894510be 0xe430485310a8a 0x5621f802b002a 0xac49e82530025)) (q (w 0x9140a6801280ff 0xfc203fc02b00fe 0x8bc11a86e7127a 0x1e8c41b87e1131a) (w 0x1fc3cd87450f3e 0x14c4039802b10ce 0x65c1ba40738c12 0x1fc01c807280ff))) (q (q (w 0x162c21f802b002a 0xc4c042826080e7 0x56015801500e6 0x138409c82cf0681) (w 0xa3a039c50d0a22 0x1c4015407f8af6 0x159c1904015802a 0x872042c4a90057)) (q (w 0x4a045c79d1336 0x266c04240a38c6e 0x131c03280a30f3a 0x8ec00783270022) (w 0x115c1f3850b050e 0x540f4844b087e 0xb0c0a281668147 0x15e4298852d03de)))))) (q (q (q (q (q (w 0x1041af85410aea 0x1a940f4843f0516 0xe44cf806b0b5e 0x167405184dd098e) (w 0xa3c137858b03d2 0x243442540a583d2 0x94c05181e9014a 0x115c4b183448147)) (q (w 0xa0c2a740a58b16 0x2960ee80a4820f 0x94c083c10711b9 0xee0a2803a8227) (w 0xec3ad869b0115 0x5e40c2847d0552 0x294008828b126e 0x94c051844b0b16))) (q (q (w 0x10fc00a845700d6 0x1a64139403b8226 0x1e243ce879f0f4a 0x28c00c806b0896) (w 0x44c21f801504a6 0xf7c36f403b8076 0xa3c00c894504de 0x94c145814503ce)) (q (w 0x1cd439b811300d6 0x22e0898253087e 0x7d430d835907f1 0xf4c1e682b501fe) (w 0xd9c25882430eb6 0x1e8c16187df04fa 0x22b40f38111051e 0x18c4465813d0e06)))) (q (q (q (w 0x16bc40288370cfa 0x1e6c3cf86e70f4a 0x1e6438e87890e8a 0x1ac01d84550116) (w 0xe405182530226 0x14541c880150896 0x840954015887e 0xee05d87488043)) (q (w 0xea035c32f0ec5 0xee1cc83970562 0x25a045c99701e1 0x65440040a388aa) (w 0x3c600a882e814b 0x44e2f983cf0d61 0x6da08bc4130119 0x200411b412b8b2e))) (q (q (w 0x1142098c195101a 0x5642e0816f0842 0x26f409881d50b3e 0x178c3d14131832a) (w 0x12aa099c7450dce 0x3820a6c15302ae 0x9f41f74161924a 0x8bc089822282c7)) (q (w 0x17b4147829104de 0xde41ad41138b12 0xac41e1839a82cf 0x5b61e4820a82d7) (w 0x6ca00ec0e30039 0xc2059c3510166 0x141c026401d803a 0x1361b2819a8063))))) (q (q (q (q (w 0x5ce20883290891 0x4c20bdc1950ac9 0x19b40fb81f103ea 0x1624484817b1082) (w 0x60634780c48263 0x1664379899f0ddd 0xa0c04341978b2e 0xe2408486048337)) (q (w 0x4442a8854b06be 0x42621f819b0072 0x42404381110af9 0x10b41be83b8810f) (w 0x3141b2804d0a5a 0x8bc2c480f50b5a 0x9f436f826f087e 0x79c14880390dba))) (q (q (w 0x1bd42c9808711ba 0x4c14586e70336 0x4c373404d8dce 0x29c44984528027) (w 0x20c1a386210776 0xcbc0ec88050d5a 0x167a043c19700ca 0x21c37340f58422)) (q (w 0x21e02686e501fe 0x2dc2f983af0d61 0x7b41f7811304de 0x1ba437080870dde) (w 0xe436e86e7032e 0x21e02686e501fe 0x278c37a83df0189 0x3fc2b0826f0506)))) (q (q (q (w 0x4c02686e5128a 0xe437381970dba 0x66c37a40b78db6 0x1b9c05b80870826) (w 0x4e009804d0dca 0x1363a685990e89 0x1e8a043c1970dcd 0x4ca05bc6d5028e)) (q (w 0x137c3cd879f0906 0x1a82084c8670f46 0x27c4cf82d30b32 0x1664095409f8022) (w 0x27e0dd809e8227 0x4ae4cf80711239 0x219c13f80810411 0xe404f812b03e6))) (q (q (w 0x164c3db40818316 0xa5c4d5409f8f36 0x127c40e412b852a 0x247437a81338492) (w 0x164c09986e6832f 0x1e72099c91d032e 0x1f7434941138226 0x164c3a941979002)) (q (w 0x65a0cdc0390e8a 0x165c3b341a591be 0x31c13b41a78eb6 0x814049808f0a9e) (w 0x237401c827f0506 0x2ec099821a811f 0x178404f80270156 0x23c0cd81ef0102))))))) (q (q (q (q (q (q (w 0xf64189402780ca 0x814103809b0a8a 0xe443381f304fe 0x312013c8dd004e) (w 0x14bc062408f8a9a 0xb842ef85088137 0xc8444680ed0436 0x20c4310825b07fa)) (q (w 0x1640e385d10bae 0x57c1938139053a 0x1a04289803910d6 0x21cc22b81e9004e) (w 0x9fc0d3826f0a16 0x267c0408113125e 0x7dc03d409f8086 0x1ee01c886b02be))) (q (q (w 0x21cc03d809f0189 0x9fc0d3826f0a16 0x10c4cf8113125e 0x9c03f852a80f7) (w 0x115c021807b03d2 0x10429a407f88ca 0x14242038311001e 0x267c0dd82e105ce)) (q (w 0x194042404183d2 0x16b412d80ed0082 0x14ac22584ab0ce2 0x20417182830af6) (w 0x13842638113004e 0x7a411d832700f6 0x1fc4398071034e 0x12b2020c043133e)))) (q (q (q (w 0xa4c47c402b8056 0xb9c2848311054e 0x9c04080650056 0x1ec27084c70226) (w 0x21cc11d832709da 0x7a4021899f00fe 0x1fc137804080ff 0xf8c0a183228083)) (q (w 0x125411d832700ca 0x12ac226887309da 0x95c2fb88250cda 0x9bc13f81a703ee) (w 0x7a401c899f10d6 0x2ac2c1840880ff 0x16142dc80870706 0x20fc2138623017a))) (q (q (w 0x21ac15480730646 0x1ce0f48039133e 0x11340e3866b0955 0x1cc284408582be) (w 0x267c01582e105ce 0x125411d8475064e 0x194042887309da 0x104062845b00fe)) (q (w 0x2040f4807b098e 0x10c4cf886b0226 0x16643ad402b8072 0x166438140418ec6) (w 0x10ec12b40438e16 0x1ee1b6829080e7 0x70a03fc02b03e5 0x2042fb88390d12))))) (q (q (q (q (w 0x27e0158866810b 0x31442b81191331 0x104042825703ee 0xe404f8249009a) (w 0x9bc01580270102 0x21646e807f04fe 0xac021813d010d 0x21446e807f0506)) (q (w 0x16ec0eb826880ff 0x20401c81c70386 0x19403f40858056 0x1b2c2cc81b080ff) (w 0x14c40d240c780aa 0x13e42f280d3045e 0x22ac25784ab052e 0x11340cb85d108be))) (q (q (w 0x1ec2069c5531002 0x13208cc79b0b32 0xf62026c02b0072 0x1c8a099c8570a8a) (w 0x8c400580a900a6 0x8940e3851d03a6 0x56c29881c10e26 0x20424c84770ad2)) (q (w 0x2e12381f700fe 0x12ac0e9823103f9 0x113406985e5095e 0x1dd4368800b0232) (w 0xac04087210f56 0x462029c1130aa6 0x1f3c36580d30016 0x2040dd80530b32)))) (q (q (q (w 0x212005c1130056 0x192a029c02b018e 0x18e424c83e107ba 0x1a34005808700a6) (w 0x17d441c866d0b4e 0x1040fb82570bee 0x20409980c508b6 0x15bc03f802b004e)) (q (w 0x13446e827f04de 0x4f430c80868017 0x2374141802b0086 0xac0f9809f0016) (w 0x9e1a388f68017 0xa4414181e704ed 0x267c0f98247051a 0x2c016891c8057))) (q (q (w 0x72016c02b10ce 0x2474433801d83d2 0x122020c00b0056 0x2c0dd804104fe) (w 0x106015891d10ce 0xac38185970e1d 0x142407b81b88087 0x1c40d3840d058e)) (q (w 0x197c2d681e904de 0x1204236865d0c62 0x2c26d84eb1202 0xe4435815f10ce) (w 0xb443980410896 0xac48e82830086 0x16428f84c08087 0x152409c829d0cc6)))))) (q (q (q (q (q (w 0x197c42080431136 0x2404071848108da 0x136c27581e90296 0x57c433800b123a) (w 0xe4015886b10e6 0xb402084590896 0xac433891d003a 0x2754008400b8016)) (q (w 0x5c4148401d8016 0x2c008827f10ce 0x2c15e401d803a 0xac464801d0057) (w 0xae2908010803b 0x2472016c90d061d 0x14ac0624041803a 0x440f188c88087))) (q (q (w 0x7403d80410016 0x2e005801103ba 0x7ec3d1401d929a 0x22002c005039e) (w 0x1405b806900ce 0x1060058804800b 0x157a016c1e30059 0x1260a9815502a2)) (q (w 0x194026c00b104d 0x16607d80b280a7 0x9d2033c9050641 0x2c17d81f7037e) (w 0x1c629680c480d3 0x116a03dc4550189 0x2c2ad407f8a2a 0x2161b080c48103)))) (q (q (q (w 0x15e2043c00b09fd 0x2c280409f8016 0x2ce00585748153 0x312063c00b0891) (w 0x2c28240d38a8e 0x44e28a845881ef 0x202208cc8e90189 0x2c35b41338016)) (q (w 0x50e00585ae827b 0x122a0a5c00b0fe1 0x2c2c441718016 0x66e0058836832f) (w 0x24220d2c00b1289 0x145413c41a78016 0x6c63e680c4835b 0xcfa0b2c51502c9))) (q (q (w 0x1a4406241b38016 0x6e632280c4836f 0x3120dfc66f0189 0x2c49141c191da) (w 0x73600586f8838f 0x12ca0e7c00b09b1 0x2c4f141d38016 0x77e005861c83af)) (q (w 0x3120f9c515053d 0x5c0624097812e 0x7ee0058420802f 0x40a0ecc00b03b1) (w 0x2c0be41038a2a 0x7f600585d482fb 0x8720ffc31d0189 0x2c10c42018016))))) (q (q (q (q (w 0x20e00580828407 0x342103c00b0805 0x2c3ed40d18016 0x82e00582c28413) (w 0x124a00ac0150189 0x28c062420d8016 0x31607880c48147 0x5ca078c00b1241)) (q (w 0x2c0bd41738016 0x2e005813082f7 0x66a098c065056d 0x86611282118b4e) (w 0x4ca016c4ef0059 0x18d4020421d83ee 0x8860fb80d0843f 0x1d12114c21f0a7d))) (q (q (w 0x1d12115c6dd028a 0x1f2116c6c1028e 0x194041423183ce 0x8b630c822c846f) (w 0x8aa11dc1ef00e1 0x1fd40d3422b845a 0x91401180ea845b 0x8fe1e18372847b)) (q (w 0x1472034c0690105 0x702125c44f0656 0x6dc0c080970126 0x25e298823a8127) (w 0x66a0c0c2cd0339 0x94070419d8d1a 0x38607f81d6804b 0x1b3a0dbc9910081)))) (q (q (q (w 0x70636086cd0d26 0x1e6a11dc43d07d9 0xa32126c6cd028e 0xcc3ad40b5816a) (w 0x8ac0af822503ee 0xce0cd85a7049a 0x1e343af80ff00d1 0x154403842518e92)) (q (w 0x5c0108283040a 0x13c45740718072 0xa0c2714205807e 0x1e8a010c021062e) (w 0x6c06384fd0332 0xb64010840d06aa 0x18c441180330022 0xd0c01c81130082))) (q (q (w 0x5dc081401b861a 0xce08f82890306 0x8dc00881690fdd 0x1c400d80330042) (w 0xfc076804f0776 0x42c022810d008e 0xf5c1ee82050686 0x1e2200dc7e907b6)) (q (w 0x21040e180c70476 0x65c0c585ab1046 0x1b4032804b0082 0xeec4e7830d0022) (w 0x4a41ed84d1081a 0x13c093827d10e2 0x6c06082310fd2 0x37c06e87e9009e)))))))) (q (q (q (q (q (q (q (w 0x29c00f83a101b2 0xe400180cb019e 0x7e49280ea8037 0xc06580db1249) (w 0xc06588210072 0x8aa010c01b0072 0xce0d6825103a6 0x33201ec03d0169)) (q (w 0xb7a01fc0030246 0x4b416e8343075a 0x2f406a803d007e 0xa240ee800f0306) (w 0xdbc096403d81ae 0xcc153403f809e 0x70c0c5826b007e 0x29c01c81971082))) (q (q (w 0xb7c154804c8067 0xd0c18682a7007f 0xcc00b812d009e 0x1b40078065007a) (w 0x2f40c181dd0022 0x6c067828903a2 0x8405080d501ae 0x5e01c80030196)) (q (w 0xb12019c183007d 0x5f40e08269037a 0x19446a81b10262 0x65c420819b1196) (w 0x57c11d82f4807b 0xf4115824d03a6 0x1040cb85ab1082 0xcc46181890902)))) (q (q (q (w 0xc053803902ea 0xd0c13e801100ca 0xc0a019c00f061a 0xce1a180330572) (w 0x235417881a90095 0xb8404c8040807b 0x19403681a90096 0x14a01fc30d0022)) (q (w 0xc5c25c891b0552 0xfc17984f10096 0xc341a1806d0022 0x21044da82f4807f) (w 0x1040cb83ed0b56 0xfc12681d302be 0xcc153803d0456 0x44036800f00ca))) (q (q (w 0x273c13e80a70072 0x35406b801b019e 0xe400180cb0142 0x8400b8121024a) (w 0x32c01080d7126e 0x7a00bc0390006 0x5c35a811d048a 0xe400180cb0036)) (q (w 0xe400180cb01e6 0xa9417781648007 0x6e40d8290802f 0x1d6c00fc2c10a9d) (w 0x5fc290820b03ee 0x8601c8745048a 0x7e122817f003d 0x7bc3cd89e70085))))) (q (q (q (q (w 0x82c27a88d90fc2 0x8400f881b0336 0xe43cf822f048a 0x7e29b85210f46) (w 0x78c147827f0059 0x78c148881b0043 0xc8a00fc01f09de 0x1884095402d80ce)) (q (w 0x8439340338082 0x802010c4a50066 0xa6c14b8011032a 0x25f40e540338eaa) (w 0x10410086210316 0xa54010803303c6 0x13b4010c29b052e 0xc9403a831e8067))) (q (q (w 0xa5c14a80410c42 0x1b8201ec1e50d8a 0xfe3b78145139e 0xfc00781450dc1) (w 0x196c3b9400f8ede 0x2272007c00f0066 0xce0ce82990536 0xc9c24082a10d89)) (q (w 0xc9418f846b00ae 0x41431988250fea 0xa6c14b82950176 0xfe00787710ed6) (w 0xfa021c0f1063d 0x544e6403f89d6 0xce019803f807e 0xc1c018803d0a21)))) (q (q (q (w 0x13ac01987550342 0xc6007803f0226 0xc9c14b82950085 0x8b423840318062) (w 0xc4019c72702be 0x3c3b8829b052a 0xc401087728063 0x3c3b8803309de)) (q (w 0x1dba007c29b052a 0x1dd414b82950fa6 0x3e0208621001e 0x3e00780390e7d) (w 0x1102010c1390a1d 0xd741534015802a 0xbc080887e8063 0x186c0e383f307f2))) (q (q (w 0x3c1a783c7077e 0x55c4c9871e805f 0x7f4406403382a2 0xfe4e78010807b) (w 0xa22021c26f04ad 0xa9a022c1c905b6 0xb74202801706c6 0x104310802c808f)) (q (w 0x12e00785a0805b 0x4ba026c00f0b45 0x3c2db404f801e 0x15e007859a80a7) (w 0x17c2033c00f0b95 0x3c244406d801e 0x1d6007816e80e3 0x10ea04cc00f0161)))))) (q (q (q (q (q (w 0x3c14040a1801e 0x2c600783ce814f 0x2a000c00f0001 0x3c039400b801e) (w 0x3e007817a80e7 0x4ca05ac573032d 0xa04bc14b012e 0x13b40a44003800e)) (q (w 0x10428c88f6800f 0x8d405782090266 0x95c01a8258817b 0x30603d81be806b) (w 0x5b2063c2b1038d 0x1052037c6ef00de 0x9bc3ad822f01fe 0x79c14782c10522))) (q (q (w 0xa2c01c822b0156 0x1e24129854f0dce 0x1b7a065c43f002a 0x2374137827d01c2) (w 0xe411587350a9e 0x32c0a2843f002a 0x22d4047401584a6 0x51400a8012811f)) (q (w 0x51414580190dbe 0x15c231859e8027 0x7dc0c681930a3a 0x9f44c7401982a6) (w 0x316062801e80af 0x32e10e822f0a6d 0x2ac02b875b018a 0xa2c2a7801f03c2)))) (q (q (q (w 0x4c37380390456 0x1e7c047830e80af 0x874007800b03de 0x9f4141875b0f4a) (w 0x8bc0c2824711ba 0x2ac3cc871d0022 0x8ac148879d0dce 0x23e02b80130072)) (q (w 0x2d2062c4df0431 0xe410e81ff09be 0x2d4160875a816b 0xa44117818502f2) (w 0xe411580ab011e 0x15c00880130dce 0x4e145854f03ce 0x4a02bc0990105))) (q (q (w 0x29c02b408f8c32 0x64c0c6815d0b3e 0x65c42081c3038a 0x30c122802480af) (w 0x2fc0018008804b 0xe04782770026 0x94001824502c1 0x17e43d240258026)) (q (w 0x4c06180028133 0xc49280e88007 0x9c410b40038026 0x8cc0f880ab8a7a) (w 0x1e643ad80570336 0x15636580550e3a 0x15c05882330155 0x54c0e2819b0d86))))) (q (q (q (q (w 0x51c0cb88410386 0x1a5c0e7805500ca 0xeec05b81d10286 0xc01c822b0522) (w 0x24d4012809d00ee 0x273c008808f04ee 0xe00982450026 0x963ce803d0eb5)) (q (w 0xc04c84d704ed 0x2282001c013011e 0x74419180f70552 0x4e03c807d00a2) (w 0x56422281b5013d 0x19c02780870152 0x21a01ec53b041e 0xf419b808d0ae2))) (q (q (w 0x19f434b82330102 0x6940a181df108e 0x186420e403d8786 0x5dc0c1847c809f) (w 0x13e027847a80a3 0x24b202ac24909f5 0x1e8a02bc0150612 0x8ac05e80678b52)) (q (w 0x5402b821b0072 0x104013809680ef 0x15c0338235004f 0x86c11580af00ee) (w 0x60203bc0150072 0x1e645d804d12f2 0xa2c37a8423126d 0x1dc3798057020e)))) (q (q (q (w 0x1bbc03186ea80fb 0x79c0f480510d76 0x1884154822f0522 0x162c020813d004e) (w 0x1b7437186f300ae 0xe4056807700fa 0x13c3ce4015802a 0x5608a8014804f)) (q (w 0x46a028c7e50f11 0x94c00a40578176 0xf6241803c802b 0x1ed43de832f0405) (w 0x1eb2031c7950f86 0x2c3c74077839e 0x20600a868480fb 0x2732043c015105d))) (q (q (w 0xc6c08b408d802a 0x234008408f922a 0x8c04a80ce812f 0x1aa2011c0eb01ca) (w 0x21c0084095802a 0x21405180c08133 0x21600a807b0232 0x540f9803111f5)) (q (w 0x1cb2018c07f0c1e 0x23ec10d83470786 0xc600a81f30062 0x4404ec01512d1) (w 0x64426784aa813f 0x1a1c07181b88147 0x2e401740a9802a 0x6cc1588059030e))))))) (q (q (q (q (q (q (w 0x18c431a86210b56 0xf1c30f402f8082 0x4dc030805d003a 0xc10d83f9018e) (w 0x6dc1e381ea80bb 0x105c02e83eb0a4e 0x16ac31a80590832 0x86c15880410c62)) (q (w 0x40402e40598006 0x86c15885eb05ce 0x3443740618006 0xf1c1c9813b0c3e) (w 0x1e41fe400d872a 0x7417481370172 0x18c4310803300c2 0xd440cd88cb0082))) (q (q (w 0x34019c0030436 0xc10d824305d2 0x1f5c2d581430cfa 0x7640cd88cb0906) (w 0x36020863107ee 0x5cc293803300b9 0xc10d83c3005e 0x18c431a81430c92)) (q (w 0xc0420340338082 0x18600f801080bb 0x1d6c3d284fd1231 0x2ae069862c80f3) (w 0x68c100804d10ed 0x1360d288ab032a 0x96406804f0049 0x70c406844f0031)))) (q (q (q (w 0x65c420819b0d1a 0x6f402182888033 0x84c28e404383a2 0x10c4068019089e) (w 0x15c0ae806d0caa 0x21042d6822f0092 0x4d407c85a70d1a 0x8dc0cd81970266)) (q (w 0x8ac05d846503ee 0x66001821b0072 0xacc39682fd0111 0x18d409e86ad0556) (w 0x81a027c0370082 0x42b581f90a62 0x4fc1c982b30492 0xdc02784530776))) (q (q (w 0x8dc02086210e76 0x1d6c1978141031e 0x1d7438b876300ca 0xe411580bb0032) (w 0x32a000c0030436 0x86c01c822b0176 0x273c0c740378006 0xb201bc0370eb6)) (q (w 0x1ac11480fb077a 0x1d7438b80650eb6 0x2ec00c8001046e 0xc10d80390456) (w 0x401b80108003 0x12c32a824a8003 0x95c07c806d031a 0x7dc0eb81af006a))))) (q (q (q (q (w 0x65c2d6819b0d1a 0x139200cc15d02a2 0x10c00c8069026a 0x15c29b80110033) (w 0x169c42085ad045e 0x2ec0cd81970266 0x8ac0fb80030436 0x23ba016c4650072)) (q (w 0x4fc018876911a2 0x18d403f80070ece 0x1b0c0f6821505ba 0x8ac0018041028e) (w 0xb43ad86750072 0xe1411e40078002 0x1014153800906fe 0x1c46a8017008e))) (q (q (w 0x2ec16e88bf01da 0x8540c789cf0022 0x40a386c303da 0x1d6c33a80410b56) (w 0x8ac001821b005a 0x4fa003c0150072 0x1d62004c3bb00aa 0x8ac05d80070452)) (q (w 0x63c004821b0072 0xc000802d0eb6 0x16b442080188003 0x2ec099822f032e) (w 0x66c2d3805703ee 0xe411580030436 0x29c07a86a6800f 0x7540ae80a100e6)))) (q (q (q (w 0x1240e1888b0e0a 0x2ec09a80ef01fa 0x16b4420819b0b4e 0x654001821b032e) (w 0x1243c5807c8013 0x4d407f82d5071a 0x5e001821b0176 0xa24050822f0d4d)) (q (w 0xa0c0e881d502ba 0x5c012888b0f16 0x4d407f80fd05aa 0x65c420819b0b4e) (w 0xe411580030436 0xef40294017804e 0xaac39682e508c2 0xbfc1a380791232))) (q (q (w 0x1954315840b08a2 0x134053806d05c2 0x3e4024888b02ba 0x2ec076813501fa) (w 0x21040208635004e 0x86c0d288ab032e 0x22fc00a83e90006 0x86c02085ab0176)) (q (w 0x241fd40198006 0x1341708407085e 0x3f407c888b02ba 0x65c42080ed026a) (w 0x6445f8009802a 0x4400080bb08ca 0x86c02085ab004e 0x6601c822b0006)))))) (q (q (q (q (q (w 0x22fc00bc0170115 0x2ec02085ab0032 0xc10d80390456 0x5402e40198022) (w 0x56c1968224804b 0x9417782a70122 0x13c405d80ed026a 0x65c420819b0b4e)) (q (w 0x2ec45f80030436 0x1042d5807b0022 0x6da012c0030436 0x7bc04d83470d3a) (w 0xa9c048815b044a 0x66c2d3802507aa 0xc10d822b0176 0x6404284f100f6))) (q (q (w 0x114a012c0390002 0x3fc028814f0d3a 0x188445f84f10022 0x8ac05d80410b56) (w 0x44001821b0072 0x94000801900f6 0x8bc0ad80448003 0x66c2d38133044a)) (q (w 0x200cc1970b5a 0x1b0a000c081013a 0x1d6c0c781470c32 0x4ca000c001004b) (w 0x77400d402d845e 0xc621783488037 0x8ac003815f00ad 0x169c01c80030436)))) (q (q (q (w 0x2c3db40078336 0x268c203400b8f4e 0xc600a842f0062 0x1ec201ac1d50141) (w 0x7ec024800b8016 0x231c1114037832a 0x10e052815f03a2 0x8340aa826f0016)) (q (w 0x169c01b813501a2 0x8ac0cb88410336 0x7ec004400b8072 0x2c45f8195026a) (w 0x1042d5822b0176 0x115c01c80930436 0x4400380270002 0x2464265827a8013))) (q (q (w 0x1e6c3d884510282 0x1d402186530c02 0x169c42088ab0ade 0x5540f881f504de) (w 0x65c0d2800b0106 0x2ec068820d0336 0xc10d822b002e 0xe400880070012)) (q (w 0x1bba004c0270002 0x19a005c537048a 0x2c117823f139e 0x51411385370a42) (w 0x2400f80030436 0x2e04380098002 0x1cea003c0070021 0x1ec43da83c3009e))))) (q (q (q (q (w 0x4a00bc7a70e3e 0x8c01482d70246 0x102c20384290776 0xcbc39d82e1009e) (w 0x95443a86cd0492 0x8ac10d87a70f62 0x18840a1867d028e 0x401c80030082)) (q (w 0x4e00a813501da 0x7e0af882903f5 0x8ac10d8013002d 0xe400180410c42) (w 0x12400f81350002 0x8ac10d80bb026a 0x2c0cd85a70022 0x8da009c0390006))) (q (q (w 0x4400980178176 0x8ac001821b0016 0x4d400f400b8072 0x4e001821b0176) (w 0x169c0438011046e 0x24005879b0336 0xc10d80bb0002 0x1cd2005c0390456)) (q (w 0x3fc3f6801f007e 0x8ac10d80bb026a 0xc0cd85a70016 0x86a00fc0010072) (w 0x42011c003007a 0x2400f8087002e 0xe411580030436 0x7340c680a0803f)))) (q (q (q (w 0x137c02f805b006a 0x20c0438011018a 0x7c3cc879f00a2 0x2ec00080090016) (w 0xe411580030436 0x3c01887b68013 0x21f40af87a710ea 0x3b407f89d702a2)) (q (w 0x65401c822103ee 0x65c420819b0b4e 0x4400081a51156 0x3e0f180188017) (w 0x86c05d800909de 0x2c01c822b0006 0xe411581f7004e 0x86c05d800e8017))) (q (q (w 0x1c01c822b0006 0x13ac01c822b03ee 0x6a003c0090016 0x1144051400b89de) (w 0x1edc2ed865503b6 0x57401880a700da 0x70c44588750fda 0x3b409a80130092)) (q (w 0x654115821b0176 0x65c420819b0b4e 0xe400181a51156 0x1042d588bf0002) (w 0x13dc013800b0022 0xc10d80bb0012 0x1c0a380390456 0x914496801c8017))))))))) (q (q (q (q (q (w 0x2ec29b8521044e 0xe411580030436 0x8424e8424801f 0x13ac12480ab049e) (w 0x59c0b8401983da 0x29c03686610c56 0x3e407f82b30556 0x1ed41e1813d0732)) (q (w 0x1b340f680a90032 0x169c00982550fda 0x66c02486970c6a 0x2ec27b81430082) (w 0xe411580030436 0x40078011028e 0x3b400480070016 0x5c10d4007826a))) (q (q (w 0x2e01c822b0006 0x40078011000e 0x441088012800f 0xe41158009011a) (w 0x1e00080070f36 0x1c007800b0021 0xbe2000c0250002 0x21bc0374007802a)) (q (w 0x2e0d080108013 0x42007c19f0021 0x6ec0d54013937e 0x5e0648010802b) (w 0x86a002c0050021 0x2437940118006 0x20ec46582b10472 0x2004c0110336)))) (q (q (q (w 0x2c00040198a66 0x6e08780008017 0x200fc27d0001 0x9b4000402184d6) (w 0x3e0078000804b 0x2014c2630001 0xce40004031926a 0xde1208000806b)) (q (w 0x200ac0150001 0x5c000403d82c6 0x160028000802f 0x1c3a000c3190001) (w 0xaf449383c3006a 0x3c00383470076 0x4c165400780c2 0x4400380290036))) (q (q (w 0x1840a0821f00c2 0x1c1401140078132 0x25b438787070dee 0x155400c814107f6) (w 0x264115800700c2 0x1e04b80390056 0xc12a80ad02d5 0x18c007c03f0022)) (q (w 0x2c02086350022 0x18642a74013800e 0x4e00980370596 0x2e0c5800b01cd) (w 0x15641df80710165 0x2ec353801d0466 0x9413781ef0022 0x1a5c352800b0042))))) (q (q (q (w 0x1e940cb81430bda 0x1e7c3d1879b0e3a 0x1c2aa80130e8a 0x5c00780048017) (w 0x1e32002c0410c6a 0x13240a68023011e 0x2ec09e808312f6 0x69c33680410c62)) (q (w 0x1e42007c0110786 0x3c39087b10066 0x9c03183c300ee 0x3b40a18697000a) (w 0x1c11585550022 0xbc00640058016 0x442aa87a500b2 0x1e6c3cc871d0f12))) (q (q (w 0x3b4002879f0f46 0x25c01580070016 0x9da002c09f0072 0x1e08882470062) (w 0x954084815f0011 0x8ac0088005012a 0xa2c003803d0072 0xb414840078a9e)) (q (w 0x1c00a81ef03ce 0xc056822b000a 0x153c145801f0072 0x413b40038c32) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h79 h84 h86 h95 h96 h97 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2569746 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1277,Z2313,Z3603⟩,⟨(R u1 Z417 1),Z1536,Z2647,Z3828⟩,⟨Z637,(R u34 Z1916 34),(R Z2881 u55 55),Z3951⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128),Z4120⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1364 u31 31) u59 59),Z2343,Z3686⟩,⟨Z498,(R u98 Z1735 98),(R u84 Z2692 84),Z3866⟩,⟨Z714,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z2938 u59 59) u61 61),Z4009⟩,⟨Z1064,Z2200,Z3325,(R Z4138 u112 112)⟩⟩,⟨⟨(R u65 Z232 65),(R u84 Z1429 84),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3741⟩,⟨Z546,(R (R Z1794 u97 97) u103 103),(R Z2750 u125 125),Z3901⟩,⟨(R u16 (R u15 Z781 15) 16),(R (R Z2059 u103 103) u112 112),Z2990,Z4039⟩,⟨(R (R Z1151 u31 31) u55 55),Z2228,Z3495,Z4162⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1479,(R u34 (R u18 Z2560 18) 34),Z3793⟩,⟨(R Z612 u80 80),Z1852,Z2793,Z3926⟩,⟨Z936,Z2096,(R Z3096 u59 59),Z4060⟩,⟨(R u96 Z1216 96),Z2269,Z3566,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1285 u81 81) u90 90),(R Z2327 u125 125),Z3633⟩,⟨(R u1 Z424 1),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2664,Z3832⟩,⟨Z651,(R u98 Z1937 98),Z2901,Z3956⟩,⟨(R u84 Z1021 84),(R u98 Z2157 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z4124 u112 112)⟩⟩,⟨⟨Z185,(R (R Z1389 u95 95) u123 123),Z2362,Z3704⟩,⟨Z515,Z1746,(R (R Z2721 u55 55) u61 61),Z3875⟩,⟨(R Z719 u80 80),(R u39 Z2013 39),(R (R Z2959 u123 123) u125 125),Z4023⟩,⟨(R (R Z1071 u81 81) u86 86),Z2207,Z3335,Z4143⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1439 96),(R Z2456 u47 47),Z3758⟩,⟨Z558,(R u34 Z1801 34),Z2755,Z3908⟩,⟨(R u16 Z790 16),Z2065,Z2997,Z4044⟩,⟨(R Z1177 u95 95),Z2233,Z3521,Z4166⟩⟩,⟨⟨Z332,(R (R Z1496 u95 95) u125 125),Z2604,Z3801⟩,⟨(R Z616 u80 80),(R u39 Z1867 39),(R (R Z2805 u86 86) u114 114),Z3932⟩,⟨(R u84 Z950 84),Z2106,(R (R Z3119 u123 123) u128 128),Z4064⟩,⟨(R u96 (R u84 Z1226 84) 96),Z2276,Z3577,(R u96 (R u84 Z1226 84) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1299 18),Z2331,Z3641⟩,⟨(R u65 Z443 65),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2678,Z3848⟩,⟨Z664,(R u98 Z1948 98),(R Z2910 u128 128),Z3960⟩,⟨Z1032,Z2170,(R u63 Z3266 63),Z4129⟩⟩,⟨⟨(R u1 Z206 1),Z1397,Z2374,Z3719⟩,⟨(R u15 Z524 15),(R u39 Z1763 39),Z2727,Z3882⟩,⟨(R Z723 u80 80),(R u39 Z2020 39),Z2965,Z4028⟩,⟨(R u18 Z1081 18),Z2218,Z3445,Z4154⟩⟩,⟨⟨Z300,Z1453,Z2512,Z3765⟩,⟨Z565,(R u98 Z1827 98),Z2763,Z3914⟩,⟨(R u18 (R u1 Z833 1) 18),Z2077,(R (R Z3017 u90 90) u114 114),Z4048⟩,⟨Z1182,Z2242,Z3538,Z1182⟩⟩,⟨⟨Z353,Z1507,(R (R Z2620 u55 55) u59 59),Z3809⟩,⟨(R u15 Z622 15),Z1887,(R u127 Z2843 127),Z3937⟩,⟨Z961,(R Z2115 u97 97),Z3194,Z4091⟩,⟨Z1236,Z2294,Z3589,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1341,Z2337,Z3665⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1668 1) 34),(R u84 Z2682 84),Z3859⟩,⟨Z671,(R u39 Z1959 39),Z2922,Z3995⟩,⟨Z1043,(R (R Z2193 u47 47) u59 59),(R u63 Z3272 63),(R Z4133 u112 112)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 (R u84 Z1425 84) 96),(R Z2378 u112 112),Z3735⟩,⟨(R u15 Z530 15),Z1780,Z2733,Z3886⟩,⟨(R u15 Z735 15),Z2031,Z2972,Z4032⟩,⟨(R u18 Z1094 18),(R Z2222 u123 123),Z3467,Z4158⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1470 u31 31) u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3787⟩,⟨Z595,(R u98 Z1837 98),Z2779,Z3918⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2088,Z3087,Z4055⟩,⟨(R (R Z1203 u20 20) u32 32),Z2257,Z3543,(R (R Z1203 u20 20) u32 32)⟩⟩,⟨⟨(R Z401 u80 80),(R Z1521 u32 32),Z2643,Z3817⟩,⟨(R u15 Z630 15),(R (R Z1901 u97 97) u103 103),Z2870,Z3943⟩,⟨(R u84 (R u82 Z998 82) 84),(R u34 Z2125 34),(R Z3201 u61 61),(R Z4115 u112 112)⟩,⟨Z1251,(R (R Z2302 u47 47) u61 61),Z3595,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1280,(R Z2323 u125 125),Z3613⟩,⟨(R u1 Z420 1),(R u96 Z1542 96),Z2652,Z3829⟩,⟨Z638,(R u34 Z1922 34),(R Z2883 u55 55),(R Z3952 u112 112)⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u98 Z2151 98),(R (R Z3225 u125 125) u128 128),Z4121⟩⟩,⟨⟨Z172,(R (R Z1366 u31 31) u59 59),Z2345,Z3688⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z1736 98),(R u84 Z2693 84),Z3868⟩,⟨Z715,(R (R (R u39 Z1983 39) u47 47) u55 55),Z2946,Z4017⟩,⟨Z1065,Z2201,Z3327,(R Z4139 u112 112)⟩⟩,⟨⟨(R u65 Z233 65),Z1430,(R u16 Z2448 16),Z3745⟩,⟨Z547,(R (R Z1795 u97 97) u103 103),(R Z2751 u125 125),Z3902⟩,⟨(R u16 (R u15 Z782 15) 16),(R (R Z2061 u103 103) u112 112),Z2991,Z4040⟩,⟨(R (R Z1153 u31 31) u55 55),Z2229,Z3496,Z4163⟩⟩,⟨⟨(R u39 Z319 39),Z1481,(R u34 (R u18 Z2561 18) 34),Z3794⟩,⟨(R Z613 u80 80),(R u39 Z1854 39),(R (R Z2801 u86 86) u114 114),Z3929⟩,⟨Z937,Z2097,Z3113,Z4061⟩,⟨(R u96 Z1217 96),(R Z2270 u112 112),Z3572,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1286 u81 81) u90 90),(R Z2328 u125 125),Z3635⟩,⟨(R u1 Z426 1),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z2670 u20 20),Z3835⟩,⟨Z652,(R u98 Z1938 98),(R Z2906 u128 128),Z3957⟩,⟨Z1023,(R u98 Z2160 98),(R u127 Z3260 127),Z4125⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1390 u95 95) u123 123),Z2363,Z3706⟩,⟨(R u15 Z518 15),(R u39 Z1751 39),(R (R Z2722 u55 55) u61 61),Z3877⟩,⟨(R Z720 u80 80),(R u39 Z2014 39),(R (R Z2960 u123 123) u125 125),Z4024⟩,⟨(R (R Z1072 u81 81) u86 86),Z2209,Z3337,Z4145⟩⟩,⟨⟨Z244,(R u84 Z1440 84),Z2488,Z3759⟩,⟨(R Z559 u79 79),(R u34 Z1802 34),Z2757,(R Z3909 u112 112)⟩,⟨(R u16 Z792 16),Z2067,(R (R Z3013 u90 90) u114 114),Z4045⟩,⟨(R Z1179 u95 95),Z2235,Z3524,Z4167⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z1497 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3803⟩,⟨(R Z617 u80 80),(R u39 Z1868 39),(R u127 Z2834 127),Z3934⟩,⟨(R u84 Z951 84),Z2109,(R (R Z3120 u123 123) u128 128),Z4081⟩,⟨(R u84 Z1227 84),Z2281,Z3578,(R u84 Z1227 84)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1303 18),Z2332,Z3644⟩,⟨(R u65 Z446 65),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2679,Z3849⟩,⟨(R Z667 u79 79),(R u98 Z1949 98),(R Z2911 u128 128),Z3981⟩,⟨Z1037,Z2172,(R u63 Z3267 63),Z4130⟩⟩,⟨⟨(R u1 Z207 1),Z1398,Z2375,Z3721⟩,⟨(R u15 Z525 15),(R u39 Z1764 39),Z2729,Z3883⟩,⟨(R u16 (R u15 Z725 15) 16),(R u39 Z2021 39),Z2966,Z4029⟩,⟨(R u18 Z1083 18),(R Z2219 u123 123),Z3462,Z4155⟩⟩,⟨⟨Z303,Z1455,Z2513,Z3773⟩,⟨(R u16 Z571 16),(R u98 Z1828 98),Z2767,Z3915⟩,⟨(R u18 (R u1 Z836 1) 18),Z2080,Z3071,Z4049⟩,⟨Z1185,Z2243,Z3539,Z1185⟩⟩,⟨⟨(R u16 Z361 16),Z1509,Z2621,Z3810⟩,⟨Z624,Z1888,(R u127 Z2847 127),Z3938⟩,⟨Z962,Z2117,(R Z3198 u61 61),Z4093⟩,⟨Z1239,(R (R Z2297 u47 47) u61 61),Z3591,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1343,Z2339,Z3680⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1669 1) 34),(R u84 Z2683 84),Z3860⟩,⟨(R u16 Z674 16),(R u39 Z1962 39),(R (R Z2933 u59 59) u61 61),Z3997⟩,⟨Z1044,(R (R Z2195 u47 47) u59 59),Z3317,(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1426 96),(R Z2379 u112 112),Z3737⟩,⟨(R u15 Z531 15),Z1781,Z2738,Z3895⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2053,Z2977,Z4033⟩,⟨Z1129,Z2223,Z3472,Z4159⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1471 u31 31) u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3789⟩,⟨Z599,(R u98 Z1839 98),Z2781,Z3922⟩,⟨Z917,Z2089,(R Z3092 u59 59),(R Z4056 u112 112)⟩,⟨(R (R Z1208 u20 20) u32 32),Z2258,Z3545,(R (R Z1208 u20 20) u32 32)⟩⟩,⟨⟨(R Z403 u80 80),(R Z1526 u32 32),(R Z2644 u123 123),Z3823⟩,⟨(R u15 Z631 15),Z1905,Z2872,Z3944⟩,⟨(R u84 (R u82 Z999 82) 84),(R u34 Z2131 34),Z3221,Z4116⟩,⟨Z1254,Z2303,Z3596,Z1254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1282 u81 81) u90 90),(R Z2325 u125 125),Z3620⟩,⟨(R u1 Z421 1),(R (R Z1551 u86 86) u90 90),Z2653,Z3830⟩,⟨Z643,(R u98 Z1932 98),(R Z2884 u55 55),Z3953⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u98 Z2152 98),(R (R Z3226 u125 125) u128 128),Z4122⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z1367 u31 31) u59 59),Z2354,Z3697⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1739 98),Z2700,Z3873⟩,⟨Z716,(R (R (R u39 Z1984 39) u47 47) u55 55),Z2947,Z4018⟩,⟨Z1069,Z2203,Z3328,(R Z4140 u112 112)⟩⟩,⟨⟨(R u65 Z237 65),(R u96 (R u84 Z1437 84) 96),(R u16 Z2450 16),Z3749⟩,⟨Z548,(R (R Z1798 u97 97) u103 103),(R Z2752 u125 125),Z3904⟩,⟨(R u16 (R u15 Z784 15) 16),(R (R Z2062 u103 103) u112 112),Z2992,(R Z4041 u112 112)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2230,Z3500,Z4164⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1490,Z2594,Z3799⟩,⟨(R Z614 u80 80),(R u39 Z1855 39),(R (R Z2802 u86 86) u114 114),Z3930⟩,⟨(R Z938 u20 20),Z2102,Z3117,Z4062⟩,⟨Z1218,(R Z2271 u112 112),Z3574,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1290 18),Z2329,Z3637⟩,⟨(R u65 Z434 65),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R Z2671 u20 20),Z3837⟩,⟨Z653,(R u98 Z1942 98),(R Z2907 u128 128),Z3958⟩,⟨Z1025,(R u98 Z2161 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4127⟩⟩,⟨⟨Z194,(R (R Z1392 u95 95) u123 123),Z2364,Z3716⟩,⟨(R u15 Z519 15),(R u39 Z1752 39),(R (R Z2724 u55 55) u61 61),Z3880⟩,⟨(R Z721 u80 80),(R u39 Z2016 39),(R (R Z2961 u123 123) u125 125),(R Z4025 u112 112)⟩,⟨(R (R Z1074 u81 81) u86 86),Z2211,Z3339,Z4149⟩⟩,⟨⟨Z275,Z1447,Z2499,Z3762⟩,⟨(R Z560 u79 79),(R u34 Z1811 34),Z2761,Z3912⟩,⟨(R u16 Z795 16),Z2070,(R (R Z3015 u90 90) u114 114),Z4046⟩,⟨(R Z1180 u95 95),Z2239,Z3525,(R Z1180 u95 95)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z1499 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3806⟩,⟨Z618,Z1877,(R u127 Z2837 127),Z3935⟩,⟨(R u84 Z952 84),(R Z2112 u97 97),(R (R Z3122 u123 123) u128 128),Z4083⟩,⟨(R u96 Z1228 96),Z2283,Z3579,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1306 18),Z2333,Z3651⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1663 1) 34),(R u84 Z2680 84),Z3854⟩,⟨(R Z668 u79 79),(R u98 Z1950 98),Z2912,Z3983⟩,⟨Z1038,Z2174,(R u63 Z3269 63),Z4131⟩⟩,⟨⟨(R u1 Z211 1),Z1404,(R Z2376 u112 112),Z3722⟩,⟨Z528,(R u39 Z1765 39),Z2730,Z3884⟩,⟨(R u16 (R u15 Z726 15) 16),Z2025,Z2968,Z4030⟩,⟨(R u18 Z1087 18),(R Z2220 u123 123),Z3464,Z4156⟩⟩,⟨⟨(R u15 Z308 15),Z1464,Z2525,Z3774⟩,⟨Z593,(R u98 Z1829 98),Z2768,Z3916⟩,⟨(R u18 (R u1 Z838 1) 18),Z2083,Z3085,Z4051⟩,⟨Z1186,Z2252,Z3540,Z1186⟩⟩,⟨⟨(R u16 Z362 16),Z1510,(R Z2641 u123 123),Z3813⟩,⟨Z626,Z1898,(R u127 Z2850 127),Z3939⟩,⟨(R Z969 u81 81),(R u34 Z2119 34),(R Z3199 u61 61),Z4095⟩,⟨Z1247,(R (R Z2299 u47 47) u61 61),Z3593,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1355,Z2341,Z3683⟩,⟨Z459,(R u34 Z1720 34),Z2690,Z3861⟩,⟨Z703,(R u39 Z1971 39),(R (R Z2934 u59 59) u61 61),(R Z3999 u112 112)⟩,⟨Z1046,(R (R Z2196 u47 47) u59 59),Z3318,(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1427 96),(R Z2381 u112 112),Z3738⟩,⟨Z541,Z1782,(R Z2747 u125 125),Z3896⟩,⟨(R u16 (R u15 Z778 15) 16),Z2056,Z2978,Z4034⟩,⟨Z1130,Z2224,Z3488,Z4160⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3791⟩,⟨Z600,(R u98 Z1841 98),Z2782,Z3923⟩,⟨Z934,Z2091,(R Z3093 u59 59),Z4057⟩,⟨(R u96 (R u84 Z1213 84) 96),Z2259,Z3550,(R u96 (R u84 Z1213 84) 96)⟩⟩,⟨⟨(R Z405 u80 80),(R u96 Z1529 96),(R Z2645 u123 123),Z3826⟩,⟨(R u15 Z632 15),(R u34 Z1910 34),Z2873,Z3945⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u34 Z2134 34),Z3222,Z4118⟩,⟨Z1273,Z2307,Z3601,Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1283 u81 81) u90 90),(R Z2326 u125 125),Z3632⟩,⟨(R u1 Z423 1),(R u96 Z1643 96),Z2655,Z3831⟩,⟨Z650,(R u98 Z1936 98),Z2898,Z3955⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u98 Z2154 98),(R (R Z3227 u125 125) u128 128),Z4123⟩⟩,⟨⟨(R u84 Z184 84),Z1370,Z2361,Z3703⟩,⟨Z512,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2710,Z3874⟩,⟨(R Z718 u80 80),Z2011,Z2948,Z4020⟩,⟨(R (R Z1070 u81 81) u86 86),Z2205,Z3333,Z4141⟩⟩,⟨⟨(R u65 Z238 65),(R u96 (R u84 Z1438 84) 96),(R u16 Z2453 16),Z3756⟩,⟨Z554,Z1799,Z2753,Z3907⟩,⟨(R u16 (R u15 Z786 15) 16),Z2064,Z2994,Z4042⟩,⟨(R (R Z1155 u31 31) u55 55),Z2231,Z3505,Z4165⟩⟩,⟨⟨Z329,(R (R Z1495 u95 95) u125 125),Z2597,Z3800⟩,⟨Z615,(R u39 Z1866 39),(R (R Z2804 u86 86) u114 114),(R Z3931 u112 112)⟩,⟨(R u84 Z948 84),Z2103,(R (R Z3118 u123 123) u128 128),Z4063⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z2275 u112 112),Z3575,(R u96 (R u84 Z1225 84) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1293 18),Z2330,Z3639⟩,⟨(R u65 Z440 65),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R Z2673 u20 20),Z3847⟩,⟨Z654,(R u98 Z1943 98),(R Z2909 u128 128),Z3959⟩,⟨Z1027,(R u98 Z2163 98),(R u63 Z3265 63),Z4128⟩⟩,⟨⟨(R u1 Z205 1),Z1394,Z2365,Z3718⟩,⟨Z522,Z1754,(R (R Z2726 u55 55) u61 61),Z3881⟩,⟨Z722,(R u39 Z2019 39),(R (R Z2964 u123 123) u125 125),Z4026⟩,⟨(R u18 Z1077 18),(R Z2217 u123 123),Z3341,Z4153⟩⟩,⟨⟨Z282,Z1452,Z2511,Z3763⟩,⟨(R Z564 u79 79),(R u98 Z1826 98),Z2762,Z3913⟩,⟨(R (R u16 Z803 16) u32 32),Z2076,(R (R Z3016 u90 90) u114 114),Z4047⟩,⟨(R Z1181 u95 95),Z2240,Z3536,(R Z1181 u95 95)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1500,(R (R Z2619 u55 55) u59 59),Z3808⟩,⟨(R u15 Z621 15),Z1886,(R u127 Z2841 127),Z3936⟩,⟨(R u84 Z953 84),(R Z2114 u97 97),Z3177,(R Z4085 u112 112)⟩,⟨Z1235,Z2285,Z3585,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1311,Z2335,Z3661⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1666 1) 34),Z2681,Z3858⟩,⟨(R Z670 u79 79),Z1955,Z2920,Z3985⟩,⟨Z1039,(R (R Z2191 u47 47) u59 59),(R u63 Z3270 63),Z4132⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1420 u20 20) u32 32),(R Z2377 u112 112),Z3733⟩,⟨(R u15 Z529 15),Z1770,Z2732,Z3885⟩,⟨(R u16 (R u15 Z729 15) 16),Z2028,Z2969,Z4031⟩,⟨(R u18 Z1089 18),(R Z2221 u123 123),Z3465,Z4157⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R Z1469 u31 31) u61 61),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3784⟩,⟨Z594,(R u98 Z1836 98),Z2778,Z3917⟩,⟨(R u18 (R u1 Z840 1) 18),Z2086,Z3086,Z4054⟩,⟨Z1192,Z2253,Z3542,Z1192⟩⟩,⟨⟨(R Z400 u80 80),Z1519,(R Z2642 u123 123),Z3816⟩,⟨Z628,(R (R Z1900 u97 97) u103 103),Z2859,Z3941⟩,⟨(R u84 (R u82 Z997 82) 84),(R u34 Z2122 34),(R Z3200 u61 61),Z4114⟩,⟨Z1248,(R (R Z2300 u47 47) u61 61),Z3594,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1363 u31 31) u59 59),Z2342,Z3684⟩,⟨Z486,(R u34 (R Z1729 u2 2) 34),(R u84 Z2691 84),Z3863⟩,⟨Z707,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z2935 u59 59) u61 61),Z4005⟩,⟨Z1063,Z2197,Z3321,(R Z4137 u112 112)⟩⟩,⟨⟨(R u65 Z231 65),(R u84 Z1428 84),(R u127 Z2420 127),Z3739⟩,⟨Z542,Z1792,(R Z2748 u125 125),Z3900⟩,⟨(R u16 (R u15 Z779 15) 16),(R (R Z2058 u103 103) u112 112),Z2989,Z4036⟩,⟨Z1141,Z2226,Z3493,Z4161⟩⟩,⟨⟨(R u15 Z317 15),Z1478,(R u34 (R u18 Z2557 18) 34),Z3792⟩,⟨Z601,Z1850,Z2787,Z3924⟩,⟨Z935,Z2093,(R Z3094 u59 59),Z4059⟩,⟨(R u84 Z1215 84),Z2265,Z3551,(R u84 Z1215 84)⟩⟩,⟨⟨Z406,(R u96 Z1530 96),(R Z2646 u123 123),Z3827⟩,⟨(R u15 Z634 15),(R u34 Z1911 34),(R Z2880 u55 55),Z3950⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u98 Z2145 98),Z3223,Z4119⟩,⟨Z1274,Z2309,Z3602,Z1274⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
