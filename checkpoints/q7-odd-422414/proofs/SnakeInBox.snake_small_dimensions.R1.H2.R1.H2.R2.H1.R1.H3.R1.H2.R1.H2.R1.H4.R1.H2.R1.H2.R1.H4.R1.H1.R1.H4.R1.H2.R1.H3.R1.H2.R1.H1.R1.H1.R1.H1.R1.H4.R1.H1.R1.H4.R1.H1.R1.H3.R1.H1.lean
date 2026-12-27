import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131953610063926) (lf 155655) (lf 155655)) (lf 129204361732267) (lf 114912858300615) (lf 7852630109)) (node (lf 5301723147) (lf 1089970077883973778) (lf 1745045) (lf 3359031)) (node (lf 118209782145171) (lf 3422904347) (lf 133056612294818) (lf 3178857)) (node (lf 35736342732817) (lf 118211393151111) (lf 7584194605) (lf 548888))) (node (node (node (lf 9597689991) (lf 15435874371) (lf 9597689991) (lf 9597689991)) (lf 15906349229) (lf 12396716465226540220488) (lf 3187075)) (node (lf 44533509398543) (lf 16443187381) (lf 2040021) (lf 3473729)) (node (lf 221203) (lf 4362575917) (lf 1044962122311188646) (lf 3359091)) (node (lf 10773348927599370633250) (lf 1908937) (lf 132506990739664) (lf 119857237147676))) (node (node (node (lf 2885804043) (lf 128657222615126) (lf 2885804043) (lf 2885804043)) (lf 11745411214) (lf 16174948497) (lf 3522845)) (node (lf 5570224147) (lf 828762948696850582) (lf 6241869909) (lf 3457359)) (node (lf 103914386186381) (lf 106115557171361) (lf 132506789404841) (lf 3416479)) (node (lf 127005338443943) (lf 129207314800843) (lf 16309313715) (lf 14362632278))) (node (node (node (lf 1155085) (lf 131956831289446) (lf 1155085) (lf 1155085)) (lf 62126769446929) (lf 133604958691475) (lf 3326247)) (node (lf 99516339626131) (lf 66524816023577) (lf 778331) (lf 3391835)) (node (lf 6375530511) (lf 14228750536) (lf 15906726115) (lf 9664225296)) (node (lf 3288670217) (lf 14832771277) (lf 136355885252788) (lf 117659421818926)))) (node (node (node (node (lf 1335431) (lf 113262583201856) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 114363102478534) (lf 1711438234930348092)) (node (lf 96216999387275) (lf 3557187605) (lf 1540282755446358038) (lf 3522871)) (node (lf 117659959222418) (lf 172626681348122) (lf 958565) (lf 3391851)) (node (lf 12953329821) (lf 1035941177416278150) (lf 130307900154029) (lf 827416))) (node (node (node (lf 11208351879) (lf 16643981379) (lf 11208351879) (lf 11208351879)) (lf 26941189349415) (lf 114912858316945) (lf 3326211)) (node (lf 114909770817679) (lf 31339772796951) (lf 51133398278219) (lf 3178821)) (node (lf 745499) (lf 105565801316524) (lf 66528037642343) (lf 3342709)) (node (lf 98967590600866) (lf 50033081294923) (lf 132506990739664) (lf 133051376877596))) (node (node (node (lf 5033517067) (lf 14630559834) (lf 5033517067) (lf 5033517067)) (lf 62125695688749) (lf 63227757764691) (lf 3473695)) (node (lf 10134659219) (lf 35737953558581) (lf 6241755165) (lf 3211601)) (node (lf 8117288054694580748428) (lf 12953551008) (lf 136905372803241) (lf 3408255)) (node (lf 127005875364007) (lf 1053962173263995018) (lf 2007157) (lf 15704342563))) (node (node (node (lf 112711552966797) (lf 133056611369066) (lf 112711552966797) (lf 112711552966797)) (lf 3691421747) (lf 981902380739747986) (lf 3408175)) (node (lf 47830433718291) (lf 94300641436780481642561560) (lf 1810641) (lf 3244381)) (node (lf 1288081172622163982) (lf 56630687899719) (lf 15906726059) (lf 9664503824)) (node (lf 15637749927) (lf 14832738445) (lf 1693423836756607032) (lf 128654538260526)))) (node (node (node (node (lf 89070240874630) (lf 126456722931776) (lf 89070240874630) (lf 89070240874630)) (lf 7315234859) (lf 113813011087502) (lf 25636634718)) (node (lf 113811198713999) (lf 4094074901) (lf 14430134423) (lf 3440955)) (node (lf 10330428900450345598984) (lf 4362575901) (lf 1612345848116297798) (lf 3244397)) (node (lf 352291) (lf 7047028807) (lf 1974385) (lf 16241279000))) (node (node (node (lf 13356032135) (lf 126457662455886) (lf 13356032135) (lf 13356032135)) (lf 1360113478899417126) (lf 16174948559) (lf 3482023)) (node (lf 936836693155233932) (lf 1396146674501828630) (lf 12765570287955624935450) (lf 3342661)) (node (lf 119857237680266) (lf 35738222010401) (lf 66527500754985) (lf 3424633)) (node (lf 30239724199943) (lf 50033081278475) (lf 64329148424243) (lf 12215148598))) (node (node (node (lf 13624254603) (lf 133055537627226) (lf 13624254603) (lf 13624254603)) (lf 35737416622097) (lf 63227757748243) (lf 3195173)) (node (lf 12013723795) (lf 66524816023607) (lf 14832853149) (lf 3342675)) (node (lf 8117414157133615890572) (lf 680003) (lf 1117024664621220008) (lf 3539327)) (node (lf 8486285992611741450374) (lf 6241787981) (lf 7852679253) (lf 16241279011))) (node (node (node (lf 1171471) (lf 136355683172466) (lf 1171471) (lf 1171471)) (lf 7717937171) (lf 6241820755) (lf 3522863)) (node (lf 47832447000599) (lf 136902151184567) (lf 1859683) (lf 3162467)) (node (lf 2214830105) (lf 56630687883271) (lf 1062978719843958954) (lf 133050571571216)) (node (lf 1400875) (lf 44535523139655) (lf 16712114361) (lf 105565330604086)))) (node (node (node (node (lf 2617368583) (lf 136352327729216) (lf 2617368583) (lf 2617368583)) (lf 12684992683) (lf 44535523123217) (lf 8658034801)) (node (lf 927820697673220230) (lf 12685058227) (lf 16711868629) (lf 3350935)) (node (lf 237595) (lf 499757) (lf 128108608643239) (lf 3441009)) (node (lf 1400995) (lf 15638012103) (lf 13577380161132188991536) (lf 100066027552796))) (node (node (node (lf 40133852274697) (lf 136353267253326) (lf 40133852274697) (lf 40133852274697)) (lf 96218744414351) (lf 14027432081) (lf 3391755)) (node (lf 1812111379) (lf 101717107859607) (lf 14698569931) (lf 3244363)) (node (lf 85837127537679366701088780) (lf 11806492703664571351088) (lf 108807751456828358694338600) (lf 3187075)) (node (lf 88858040197222780681601030) (lf 120410416455883) (lf 1666395090623021106) (lf 1335363))) (node (node (node (lf 11476885643) (lf 16107044965) (lf 11476885643) (lf 11476885643)) (lf 62126769446957) (lf 120410953392339) (lf 3326245)) (node (lf 7748434236364146507923) (lf 66524816023605) (lf 14832738461) (lf 3473751)) (node (lf 2214780943) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 10939924496)) (node (lf 3825541159) (lf 14027432139) (lf 112434528969722038816768052) (lf 100067235512366))) (node (node (lf 3154255887) (lf 133602810945683) (lf 1745107) (lf 3162419)) (node (lf 3691175943) (lf 1116994424628740264) (lf 106994141370980030466244642) (lf 3408231)) (node (lf 4362346521) (lf 118211393167559) (lf 62129722712109) (lf 1335320)) (node (lf 7181033515) (lf 12322848423588720623686) (lf 1990875) (lf 119858981978166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133053121708086) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204361715851) (lf 114912858300559) (lf 7852630077)) (node (lf 3154239495) (lf 1482805) (lf 1761367) (lf 3408183)) (node (lf 118209782145159) (lf 172627352502314) (lf 827491) (lf 3211625)) (node (lf 35736342700049) (lf 127007486173319) (lf 110016382146554406048989228) (lf 13825064984))) (node (node (node (lf 11208302727) (lf 15704342595) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 12396576851988690042896) (lf 3195139)) (node (lf 44531361882121) (lf 16443220149) (lf 2040009) (lf 3506497)) (node (lf 6107127827) (lf 4362575901) (lf 127558852591782) (lf 3391859)) (node (lf 1417385) (lf 1646729) (lf 16175169768) (lf 126454307012636))) (node (node (node (lf 5033287691) (lf 131955757547606) (lf 5033287691) (lf 5033287691)) (lf 96218677297294) (lf 8855378520966094717072) (lf 3359007)) (node (lf 3422773267) (lf 101167352037526) (lf 6241869901) (lf 3490127)) (node (lf 103914654638229) (lf 106115490054304) (lf 136904835915977) (lf 3441021)) (node (lf 100616656707719) (lf 120410416439435) (lf 16309182643) (lf 14631067738))) (node (node (node (lf 15944059559947) (lf 133056342933606) (lf 15944059559947) (lf 15944059559947)) (lf 91880723694654925561987088) (lf 133605361377491) (lf 3244331)) (node (lf 116560313360530) (lf 66524279021593) (lf 6376054863) (lf 3473755)) (node (lf 1288047087359016974) (lf 1630279) (lf 130307900334283) (lf 113259361976336)) (node (lf 7046832169) (lf 15906513101) (lf 2039929) (lf 119858445107246)))) (node (node (node (node (lf 1204363) (lf 117660629778496) (lf 1204363) (lf 1204363)) (lf 3288703019) (lf 936862535504150670) (lf 1711438234393477180)) (node (lf 113809185431691) (lf 7852171315) (lf 1540282755446259734) (lf 3211577)) (node (lf 117659959222406) (lf 1548349) (lf 1892455) (lf 3441003)) (node (lf 12953329809) (lf 1035945575462789254) (lf 132507057627309) (lf 15435874328))) (node (node (node (lf 13355835527) (lf 117661569302606) (lf 13355835527) (lf 13355835527)) (lf 26941189349391) (lf 14027448521) (lf 3350935)) (node (lf 114908697043081) (lf 31339772698647) (lf 50033349713947) (lf 3195205)) (node (lf 120407060603027) (lf 103915929829532) (lf 62129454243913) (lf 3252619)) (node (lf 1368103) (lf 58829174317131) (lf 1990771) (lf 136349911810076))) (node (node (node (lf 80396297311661228071944203) (lf 126458467762266) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 35737416622121) (lf 63228026200147) (lf 3490079)) (node (lf 10403094675) (lf 66524279136309) (lf 12839352759550854397980) (lf 3244369)) (node (lf 8117414157133615939732) (lf 12953518240) (lf 132506789159081) (lf 3441023)) (node (lf 127005338427527) (lf 1679437) (lf 8121131123) (lf 15704809578))) (node (node (node (lf 774704907479523466) (lf 136355146301546) (lf 774704907479523466) (lf 774704907479523466)) (lf 7717953587) (lf 1089988771796639890) (lf 3440943)) (node (lf 1677910023) (lf 106115288719541) (lf 1810593) (lf 3342685)) (node (lf 1288081172622131214) (lf 56630687948871) (lf 130307900137643) (lf 126453501706256)) (node (lf 12416524425) (lf 15906480269) (lf 1693419988130267192) (lf 131953073193006)))) (node (node (node (node (lf 1105927) (lf 128655746220096) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 1712209) (lf 1056889)) (node (lf 113811198697611) (lf 7852236853) (lf 14430036119) (lf 3473723)) (node (lf 1269787) (lf 532541) (lf 1612345848116297766) (lf 3260781)) (node (lf 417827) (lf 7047094345) (lf 62129722695729) (lf 16643981336))) (node (node (node (lf 7305658333200028598407) (lf 128656685744206) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1360113478899417102) (lf 14027448465) (lf 3514795)) (node (lf 936836693155233928) (lf 1396146674501730326) (lf 12765570287405265141786) (lf 3211591)) (node (lf 119857170497674) (lf 35738221944865) (lf 66528037642313) (lf 3449251)) (node (lf 56628540203047) (lf 58829174300683) (lf 1666395641519816786) (lf 12885426211))) (node (node (node (lf 10403045515) (lf 136354072559706) (lf 10403045515) (lf 10403045515)) (lf 62126769446959) (lf 102157552558725185994768402) (lf 3227941)) (node (lf 14161207443) (lf 66524279136297) (lf 121510733455517) (lf 3359063)) (node (lf 2214813719) (lf 811075) (lf 1925227) (lf 9663873040)) (node (lf 8486322021408760414342) (lf 5436448781) (lf 7852679221) (lf 16241680498))) (node (node (lf 1140973579) (lf 92487031301390908245950482) (lf 7852433491) (lf 3178801)) (node (lf 3691175955) (lf 136901614297257) (lf 63229100089443) (lf 3309923)) (node (lf 2214830097) (lf 98530627489893313900199942) (lf 1941613) (lf 136349106503696)) (node (lf 3154485291) (lf 44535523106831) (lf 16712016057) (lf 12214362166)))) (node (node (node (node (lf 4764852231) (lf 13825065027) (lf 4764852231) (lf 4764852231)) (lf 11611234445) (lf 62127843434513) (lf 8658034753)) (node (lf 927837190414786698) (lf 16443154611) (lf 1761481) (lf 3375425)) (node (lf 6107144219) (lf 499741) (lf 128108608413863) (lf 3457393)) (node (lf 1466531) (lf 13490512009) (lf 13577380161132188794928) (lf 105563585773596))) (node (node (node (lf 109962438189190) (lf 119861129461846) (lf 109962438189190) (lf 109962438189190)) (lf 11745444006) (lf 16174948553) (lf 3375385)) (node (lf 3422724115) (lf 100617327796375) (lf 14698569883) (lf 3342667)) (node (lf 85837127663781805736280084) (lf 11806492703664571351072) (lf 108807751488355205353373736) (lf 3219847)) (node (lf 88859811084653856798556166) (lf 129206509478091) (lf 16443662563) (lf 13825064995))) (node (node (node (lf 13624369291) (lf 16241279077) (lf 13624369291) (lf 13624369291)) (lf 62125695672337) (lf 133605092925651) (lf 3162407)) (node (lf 15944596496403) (lf 66524279119897) (lf 995415378645057692) (lf 3490135)) (node (lf 1812127759) (lf 1679561) (lf 1630362445917470762) (lf 95667175669776)) (node (lf 2751782921) (lf 14832738507) (lf 136905641320661) (lf 105564793733166))) (node (node (lf 5301739535) (lf 133602945163411) (lf 14295916693) (lf 3277107)) (node (lf 5838659591) (lf 1116998273120764072) (lf 133606435250403) (lf 3424615)) (node (lf 4362346513) (lf 127007486189767) (lf 7315742797) (lf 11677319192)) (node (lf 7181000715) (lf 12322848423588720623630) (lf 1925339) (lf 12214640694))))) (node (node (node (node (node (lf 1138823) (lf 136351656640566) (lf 1138823) (lf 1138823)) (lf 1053937981860438178) (lf 114912858267791) (lf 1711438234930479196)) (node (lf 5301723143) (lf 3825639475) (lf 47834326425623) (lf 3424567)) (node (lf 100065692762246) (lf 172627352502298) (lf 860261) (lf 3342697)) (node (lf 106113677893777) (lf 127008023044231) (lf 132507057873101) (lf 14362001432))) (node (node (node (lf 13355786375) (lf 16107044931) (lf 13355786375) (lf 13355786375)) (lf 1062952877763674252) (lf 14027448525) (lf 3260675)) (node (lf 88520417992845) (lf 1499191) (lf 136353804878024) (lf 3522881)) (node (lf 221195) (lf 106115557138589) (lf 127008761233574) (lf 3424627)) (node (lf 1482921) (lf 15638012041) (lf 16175169744) (lf 128653330300956))) (node (node (node (lf 2885902347) (lf 133055269191766) (lf 2885902347) (lf 2885902347)) (lf 35737416622125) (lf 1728595) (lf 3408159)) (node (lf 5570256915) (lf 100617260679318) (lf 6241869853) (lf 3539279)) (node (lf 121508719730829) (lf 12953551032) (lf 136904835915945) (lf 3359103)) (node (lf 127005875314855) (lf 981897982156300426) (lf 133605898215603) (lf 15435874339))) (node (node (node (lf 86321394720907) (lf 136354877866086) (lf 86321394720907) (lf 86321394720907)) (lf 91882494582086001678942224) (lf 120410953375891) (lf 3309867)) (node (lf 1237015) (lf 94298575369917379513745432) (lf 778327) (lf 3490139)) (node (lf 10551960966120767406094) (lf 47834058006599) (lf 130307900334251) (lf 117657408552976)) (node (lf 7046897705) (lf 14027432077) (lf 1693423836756607080) (lf 11677769774)))) (node (node (node (node (lf 1335435) (lf 119859653066816) (lf 1335435) (lf 1335435)) (lf 4094009387) (lf 114363102478478) (lf 1711431637323710524)) (node (lf 96216999387271) (lf 4094107701) (lf 12617996332616565440534) (lf 3359035)) (node (lf 10330320810210796666888) (lf 4362575925) (lf 57731273482279) (lf 3457387)) (node (lf 105563922071696) (lf 1646665) (lf 131957302050988) (lf 15704342552))) (node (node (node (lf 11208417415) (lf 119860592590926) (lf 11208417415) (lf 11208417415)) (lf 26941189316623) (lf 132505178595529) (lf 3416479)) (node (lf 720655664502898824) (lf 30239992635415) (lf 12765570287955625001034) (lf 3227973)) (node (lf 120407060603019) (lf 1581121) (lf 62129454243881) (lf 3375481)) (node (lf 30239724216359) (lf 58829979623499) (lf 64329148555347) (lf 11677319203))) (node (node (node (lf 9597722763) (lf 128657491050586) (lf 9597722763) (lf 9597722763)) (lf 26941189333009) (lf 63228026216531) (lf 3522847)) (node (lf 14161191059) (lf 35737953558569) (lf 14832853205) (lf 3277139)) (node (lf 8117414157133615939724) (lf 581699) (lf 1080992019110232232) (lf 3473791)) (node (lf 127005875298439) (lf 5436448843) (lf 66528306159701) (lf 16107044899))) (node (node (node (lf 918820095555379338) (lf 133057014022256) (lf 918820095555379338) (lf 918820095555379338)) (lf 3691405331) (lf 1089990970819895442) (lf 3457327)) (node (lf 3691192343) (lf 136901614297269) (lf 1712289) (lf 3318163)) (node (lf 1288081172219478030) (lf 47834057990151) (lf 15772442827) (lf 128652524994576)) (node (lf 15637881001) (lf 8707854109071898132620) (lf 1693423836756508728) (lf 133052584837166)))) (node (node (node (node (lf 1006706695) (lf 131954281152576) (lf 1006706695) (lf 1006706695)) (lf 7315267629) (lf 62127843434573) (lf 1056881)) (node (lf 113811198697607) (lf 7852171285) (lf 118211594469526) (lf 3506491)) (node (lf 1946378259) (lf 4094074909) (lf 1612345848116068390) (lf 3285391)) (node (lf 811043) (lf 14027399367) (lf 62129454063665) (lf 10940022812))) (node (node (node (lf 13745036271623) (lf 131955220676686) (lf 13745036271623) (lf 13745036271623)) (lf 1360113478899384334) (lf 132505178595473) (lf 3547567)) (node (lf 936836693155217544) (lf 1396146124410372118) (lf 14832853203) (lf 3293511)) (node (lf 1286173) (lf 35737953509409) (lf 66528037642281) (lf 3473785)) (node (lf 56628003266567) (lf 99739700883462732043010058) (lf 1666395641519816754) (lf 12886237248))) (node (node (node (lf 11476787339) (lf 15435874405) (lf 11476787339) (lf 11476787339)) (lf 62125695688721) (lf 102158438002440724053245970) (lf 3260709)) (node (lf 12013756563) (lf 66524279136281) (lf 121510733389981) (lf 3408215)) (node (lf 2214813711) (lf 598083) (lf 59930564976683) (lf 85771570872336)) (node (lf 8486322024707295297670) (lf 7315628109) (lf 8121131093) (lf 16643981347))) (node (node (lf 1140973575) (lf 100617462112403) (lf 5704933397) (lf 3211569)) (node (lf 5838659603) (lf 136902151184565) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 4362346525) (lf 98531217785703672605851654) (lf 7584194667) (lf 10469212184)) (node (lf 7181017131) (lf 52232104534087) (lf 136905574121656) (lf 113261912113206)))) (node (node (node (node (lf 2617434119) (lf 14362001475) (lf 2617434119) (lf 2617434119)) (lf 15906218155) (lf 62127843418129) (lf 8657969217)) (node (lf 927837190414786694) (lf 12685090997) (lf 2040023) (lf 3408193)) (node (lf 50029725442067) (lf 35738221977629) (lf 127558852821190) (lf 3482023)) (node (lf 1859747) (lf 1712329) (lf 13577380161131920359472) (lf 113260167282716))) (node (node (node (lf 1138699) (lf 14362124374) (lf 1138699) (lf 1138699)) (lf 96218677297294) (lf 14027399313) (lf 3424537)) (node (lf 1812127763) (lf 101167352135846) (lf 990912328639266970) (lf 3408207)) (node (lf 85837127663781805736280076) (lf 11806492703664571285536) (lf 136905372803303) (lf 3375485)) (node (lf 88859811120682653817520134) (lf 113813212455051) (lf 16443662515) (lf 13825761358))) (node (node (node (lf 13624500363) (lf 16643981413) (lf 13624500363) (lf 13624500363)) (lf 35737416572945) (lf 118211795902611) (lf 3211559)) (node (lf 29139004497941) (lf 35737953443865) (lf 6376087639) (lf 3539287)) (node (lf 6375563287) (lf 1745097) (lf 1630362445917274154) (lf 100065222246416)) (node (lf 7046766631) (lf 15906480331) (lf 136905641320629) (lf 11677491246))) (node (node (lf 43433863553039) (lf 819754100241744018) (lf 1810645) (lf 3309875)) (node (lf 5838921751) (lf 4094058523) (lf 128658297348258) (lf 3457383)) (node (lf 18143888220177) (lf 113812943986823) (lf 7315742765) (lf 12214255640)) (node (lf 90068884478223274941366282) (lf 12322848423588720590862) (lf 16242262234) (lf 126456051843126))))) (node (node (node (node (node (lf 1204359) (lf 12885450816) (lf 1204359) (lf 1204359)) (lf 1053936882281627786) (lf 113813078204559) (lf 1711438234930479164)) (node (lf 5301985295) (lf 4094074931) (lf 1540282755446358086) (lf 3506487)) (node (lf 117657878806662) (lf 172627352436762) (lf 893029) (lf 3359083)) (node (lf 10805813393) (lf 963883583378350214) (lf 132507057873069) (lf 14630469656))) (node (node (node (lf 10134610055) (lf 16241279043) (lf 10134610055) (lf 10134610055)) (lf 1433647) (lf 132505178595533) (lf 3293443)) (node (lf 114908697059469) (lf 31339772796967) (lf 1794139) (lf 3547567)) (node (lf 6107127819) (lf 106115557073053) (lf 1908841) (lf 3309941)) (node (lf 1482925) (lf 1663051) (lf 16175136976) (lf 131951865233436))) (node (node (node (lf 5033385995) (lf 136353804124246) (lf 5033385995) (lf 5033385995)) (lf 26941189365777) (lf 50033618231379) (lf 3440927)) (node (lf 5570453523) (lf 1515577) (lf 6241820701) (lf 3178833)) (node (lf 6936696433977169445004) (lf 106115490054304) (lf 136905372803273) (lf 3383707)) (node (lf 100617059360903) (lf 1053955576194228362) (lf 1099011914909499570) (lf 15436374118))) (node (node (node (lf 112710479126669) (lf 131957099724906) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 133605092909203) (lf 3359023)) (node (lf 1677910035) (lf 94300641405253634983526424) (lf 778319) (lf 3539291)) (node (lf 1288081172622163990) (lf 56630151028807) (lf 15906726091) (lf 119856431841296)) (node (lf 12416524455) (lf 15906611405) (lf 13872528070710125199416) (lf 126455514972206)))) (node (node (node (node (lf 1335443) (lf 12885729344) (lf 1335443) (lf 1335443)) (lf 3020251149) (lf 114363102445710) (lf 1056863)) (node (lf 113809185431687) (lf 7852204085) (lf 14430134471) (lf 3391803)) (node (lf 10330428900450345598996) (lf 4362575917) (lf 57731273252903) (lf 3539307)) (node (lf 319523) (lf 5436416071) (lf 130307833036972) (lf 16107044888))) (node (node (node (lf 13355901063) (lf 13825253454) (lf 13355901063) (lf 13355901063)) (lf 25841409253391) (lf 114912858284177) (lf 3449251)) (node (lf 7674566190327676371080) (lf 1396146674501828646) (lf 12765570287955625000986) (lf 3293509)) (node (lf 119857237680274) (lf 35738222010417) (lf 66527500755017) (lf 3408249)) (node (lf 56628003282983) (lf 58829979639883) (lf 64329148555315) (lf 12214255651))) (node (node (node (lf 10403029131) (lf 131956025983066) (lf 10403029131) (lf 10403029131)) (lf 62125695688745) (lf 50033618214931) (lf 3178789)) (node (lf 10403111059) (lf 35737953558553) (lf 14832853197) (lf 3293523)) (node (lf 8117414155484147122316) (lf 614467) (lf 1117020816129196200) (lf 3506559)) (node (lf 6715398561535624495238) (lf 6241755211) (lf 66528306159669) (lf 16107462768))) (node (node (node (lf 918828891648401546) (lf 136355548954736) (lf 918828891648401546) (lf 918828891648401546)) (lf 7717969971) (lf 1744981) (lf 3506479)) (node (lf 5838675991) (lf 106115288719529) (lf 14765654176) (lf 3514795)) (node (lf 1318945) (lf 56630151012359) (lf 15772442795) (lf 131951059927056)) (node (lf 15637749897) (lf 1695823) (lf 16712114409) (lf 136351119769646)))) (node (node (node (node (lf 1543626759) (lf 133053792796736) (lf 1543626759) (lf 1543626759)) (lf 7315365933) (lf 62127843434569) (lf 1056833)) (node (lf 783705509597364358) (lf 12416622771) (lf 1761493) (lf 3522875)) (node (lf 1946378251) (lf 499765) (lf 1612345298024710182) (lf 3375473)) (node (lf 1368227) (lf 1646791) (lf 13577380161132188991568) (lf 95667980976156))) (node (node (node (lf 22541666230281) (lf 133054732320846) (lf 22541666230281) (lf 22541666230281)) (lf 1360112928808026126) (lf 16174948557) (lf 3383707)) (node (lf 1204243) (lf 101717107957927) (lf 14832853195) (lf 3162443)) (node (lf 85835946946058649289785356) (lf 70922862534705) (lf 108807456308923179341512744) (lf 3539321)) (node (lf 56628540137479) (lf 99740291179273090748661770) (lf 1666395641519685682) (lf 548899))) (node (node (node (lf 13624270987) (lf 15704342629) (lf 13624270987) (lf 13624270987)) (lf 35737416605713) (lf 102158438020455122562727954) (lf 3309861)) (node (lf 14161436819) (lf 35737953542169) (lf 14832803997) (lf 3424599)) (node (lf 6375612443) (lf 630857) (lf 58830516477995) (lf 9663963152)) (node (lf 3288670247) (lf 7315496973) (lf 8121131061) (lf 16644333688))) (node (node (lf 43431850270727) (lf 133602945179827) (lf 7852499029) (lf 3244337)) (node (lf 47832446984211) (lf 136902151184553) (lf 106994141352965631956762658) (lf 3359079)) (node (lf 2214797329) (lf 98531217821732469624815622) (lf 62129722712141) (lf 286744)) (node (lf 3154468875) (lf 43435743043599) (lf 1990891) (lf 117659958689846)))) (node (node (node (node (lf 4765048839) (lf 14630469699) (lf 4765048839) (lf 4765048839)) (lf 12684992653) (lf 62127843385361) (lf 3162371)) (node (lf 1187857) (lf 12416622741) (lf 16711868617) (lf 3440961)) (node (lf 6107144219) (lf 4362575925) (lf 127558852821158) (lf 3539313)) (node (lf 434217) (lf 15638077641) (lf 132507057856721) (lf 117658213859356))) (node (node (node (lf 1812062219) (lf 126458199326806) (lf 1812062219) (lf 1812062219)) (lf 11745443982) (lf 132505178546321) (lf 3391773)) (node (lf 3422740499) (lf 101167352135830) (lf 1810525) (lf 3440975)) (node (lf 88521223397517) (lf 11806492703664302850080) (lf 132506789404873) (lf 3391869)) (node (lf 100617059377319) (lf 120410282221707) (lf 16309313747) (lf 14362001443))) (node (node (node (lf 7453250302387237781643) (lf 128658296356966) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446953) (lf 120410819158163) (lf 3309863)) (node (lf 46731190542357) (lf 66524816023593) (lf 6376087631) (lf 3359067)) (node (lf 6375563279) (lf 1745101) (lf 1630361895557480490) (lf 105562780467216)) (node (lf 3825606697) (lf 13758980237) (lf 134706416484532) (lf 113261375242286))) (node (node (lf 3154239499) (lf 1089971177462849698) (lf 2007253) (lf 3326259)) (node (lf 47832446984199) (lf 4093992987) (lf 133056343859362) (lf 3539303)) (node (lf 35736342732825) (lf 127008023109831) (lf 7584194637) (lf 12885426200)) (node (lf 96218878664843) (lf 12322848423038629232654) (lf 8657805373) (lf 128655075131446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ce12a82610fb5 0x21cc3ad82530ebd 0xd341a9851090e7 0x63c0ca851290eb) (w 0x21e61ce836090ef 0x21ee20883950819 0x1bda43ec0790465 0x1d1c32146f78e8e)) (q (w 0x59c440c69b10ff 0x19ae399866a9107 0x59a442c7470d35 0x10a420648878252) (w 0x1a92445c0911113 0x1ccc39846a58c6a 0x1c62447c69f111b 0x1472448c7310e66))) (q (q (w 0x1d1c333489389f6 0x225e29485e4912b 0x184244cc1291095 0x1cb244dc6370e8a) (w 0x1cc42f4489d8e8e 0x1d1c3a247318c5e 0x228637b872c913f 0x228e29488970a22)) (q (w 0x1bf2452c7470d19 0x229e28b86fd8c62 0x227c39648a98e6a 0x225c455c611113f) (w 0x199e4428666915b 0xafa44ec89d0d01 0x7a42a848af858e 0x22ce1ec88789163)))) (q (q (q (w 0x1d1c38b48b5881e 0x10bc1b048b78e8a 0xef41b0442f8852 0x193631a864c9173) (w 0x1d4409488bb82d2 0x6cc11848bd8c22 0x230644a8716917f 0x94c19f48c38462)) (q (w 0x231e3a78610918b 0x1922464c64b0c66 0x1e9a465c66d0e3a 0x3bc3c348cd8622) (w 0x234607282be919f 0x1042469c12902d1 0x7e411948b5916a 0x1d941bf876a91ab))) (q (q (w 0x2366219840e91af 0x9cc32787390cf1 0x146c2a746798342 0xef420448db8732) (w 0x237e189833891bb 0x181a150c2a10bc1 0x238630985d7062e 0x238e2d383e30b45)) (q (w 0x239612785350b31 0x14a42f688910b31 0x5a2473c6130aea 0x229434d48e99196) (w 0x23b629e85a291d7 0x22ca477c4310b41 0x1cac35648f188f2 0x132c1ac86e911e7))))) (q (q (q (q (w 0x23d60e4851e8dd3 0x23de19e888102d5 0x1cf247cc7c10021 0x1c7436048fb8c6e) (w 0x1b0e37786c28d83 0x190a317c62f0d09 0x1d0434e464391f6 0x4b400848fb8e7e)) (q (w 0x1d1c36f48fd8256 0x23fe31986948dbf 0x1914480c7410d1d 0x23fe47f86e49207) (w 0x1cf23e1c7c30021 0x1ed400849058dbe 0x242631586b0920f 0xd82485c65906b2))) (q (q (w 0xdfc204490d8856 0x2436267890c921f 0x20ea3a5c74b0c21 0x19b2488c4df09c6) (w 0x1a8411a89138c62 0x4c4005812e922b 0x4c62128360825f 0x139441549179012)) (q (w 0x246e272880a9233 0x1a0248cc4e71231 0x223c2f446818e8e 0x247e340869a923b) (w 0xacc490c6330d0d 0x1ccc36b49238c96 0x122c492c6470daf 0x1b4e3a386d2924f)))) (q (q (q (w 0x1c7a494c62f0c8d 0xad2495c59d0c6a 0x24b6137864b1242 0x1d323d8c7b10021) (w 0x24be308866d0e3a 0x1afa498c6350ce1 0x72416249338dae 0x24de3a0873e926b)) (q (w 0x194249cc6330c95 0x24ee0d0868b0e76 0x19ba0b2c92702c9 0x18ce32582350c66) (w 0xd623e0c7c10351 0x18ac32c493d8d52 0x66c162462b8342 0x24043414659832e))) (q (q (w 0x250615a8305127f 0x1b544a1c7410dc1 0x58a4a3c4af128b 0x184c40c49499252) (w 0xdfc207494b8c2e 0x253e3268162929b 0x20fa4a8c6c10c91 0x1a124a9c8430a7a)) (q (w 0x18543c7466b8cd6 0x18c4324816a8d0b 0x13943f0466d8cda 0x102402b809692ab) (w 0xf6c1b04957881e 0x5aa4acc4ef0812 0x25763f0895b924e 0x17a4afc42512b1)))))) (q (q (q (q (q (w 0x25861ed84cf025e 0x20ea4b1c4e70fbd 0x148a4b2c4e509c2 0x72412149678392) (w 0x218c226884a92d3 0xcf4442874492d7 0x221619187458c22 0x8ea4b6c3110f51)) (q (w 0x25be21885a5043a 0x14524b8c4e110a5 0x139c41c49738a52 0x25de272884692eb) (w 0xb9e42e893b05cd 0x4232cc6590021 0x19b411a47bd8f7a 0x8042c485708cdb))) (q (q (w 0x162c2d045898776 0x25ee0cb81d092f3 0x16942d1839f0a9d 0x25fe0df824092fb) (w 0x1d3a4c0c1190f45 0x192e325874f8dde 0x169a4c1c8c902d5 0x261e1ce89858742)) (q (w 0x1c1a4c4c6310e35 0x262e39687078e8e 0x26362cb88910bd9 0xc1a4c7c383081d) (w 0xbe24c8c31b03f2 0x1c924c9c1a3034e 0xf641e447258e66 0x1c824cac40f0822)))) (q (q (q (w 0xf8c2c747478e8e 0x7b44cbc5a70b46 0x266e47d833a9333 0xcaa4cec7070e79) (w 0x1cb42f6499f853a 0x15d4294898c9343 0x23ac182498d8c1e 0x19ac11b49a38676)) (q (w 0x269639c861e8cd7 0x269e0d080030c9e 0x1cb2391c7410e45 0x7e411b49a98e8e) (w 0x26b616787849357 0x199e11986670679 0x26be30782510626 0x187e310861f0005))) (q (q (w 0x1d0a310c3950715 0x240437c47318e62 0x26ce2e486069363 0xad24dac5cb0b6d) (w 0x17b24dbc303127e 0x103244ec2b3113a 0x19a2310c4110c42 0x26ee34789b98e82)) (q (w 0x1e4a4dec2e10f09 0xc1a4dfc2cf05a2 0xcac1a248eb91d6 0x270e0d181a51383) (w 0xd824e2c1f90fdd 0x33c00849c7885a 0x9bc18449c9804e 0x18d631a86969397))))) (q (q (q (q (w 0x182234bc5730c15 0xc6c3d049cd8b96 0x274616a8786939f 0x1cf227fc19d09fd) (w 0x14a44d049d3914a 0x275629485ec9343 0x1a8638d86310d41 0x1e1238dc2d50f05)) (q (w 0x9bc2dc49d785aa 0xcec48f82b093b3 0x3b44a482b0923f 0x277613789db85aa) (w 0x1a4c38ec71d0e19 0x278610c823e93bf 0x7e428b89b11395 0xc124d8c4f30366))) (q (q (w 0x277c18349e384de 0x1c224f2c1f90aba 0x277c2ad49e78e82 0xbbc1a249df860e) (w 0x27ae216840e93d3 0xc0a4f6c9bd0675 0x14fc2d049ef8c6a 0x2306460823293e3)) (q (w 0x1682384c9b90e11 0x1ce435b49b98ae6 0x2436266890c8d6f 0x1dba4f9c3a30169) (w 0x94c4fac7eb04a2 0x21cc4fa49f7844e 0x27e630789d493eb 0x20324fdc5750c15)))) (q (q (q (w 0xb5440c49fd8bf6 0x280624b836093ff 0x1194501c49506f2 0x20341e183b90022) (w 0x2032502c7b509c2 0x40448384e10786 0xe22502c91b140a 0x20221c4c495072e)) (q (w 0x13844064a0789ce 0x28165028a069413 0x22cc505c029081d 0x246c018849508f2) (w 0x139c4048a05005a 0xc40148411140b 0x15d42cd4a0d940e 0x1bee39986fa941f))) (q (q (w 0x28464bd81e7057d 0x245a509c37f0821 0x102250ac8090856 0x286650a8a17891e) (w 0xd8250dc80908b2 0x133c1b04a1d86f2 0x14c1bc84bd143f 0x742510c40d0812)) (q (w 0xafc0c681e70122 0x23f406a84ef081a 0x280c1bf84cf097a 0x28840088101092a) (w 0x125c50a41d1892e 0x13844068a1b03a2 0x281450684e71012 0x1e6a0e8c91b0f6a))))))) (q (q (q (q (q (q (w 0x250447e8a058636 0x205c072802d04de 0x12f42fc81131406 0x246c0d587b5099a) (w 0x285450481d10fe2 0xd82506c42507de 0x28742044a1b88fa 0x287624b84bd099e)) (q (w 0xfb42fd88e30b19 0xd8447e84cf00d6 0x13844068497143a 0x1024049809106f2) (w 0x74c0d181e9081a 0x243c0e887b503aa 0x102a0e8c91b141a 0x28340e880290062))) (q (q (w 0xde420441d1940e 0x139c50c880883ab 0x2822506c1d11236 0x74448d8a0d08b2) (w 0x20241dc8a0083a3 0x28240e8891b09ce 0xd820e8c91b0936 0x1fc2500c4970936)) (q (w 0x283616382d50586 0x169250cc3810929 0x128c1b04a1d8862 0x288e4d485e89443) (w 0x28241dc8a011235 0x289e0d182fa944b 0x16ca512ca25140d 0x1cb427986370e42)))) (q (q (q (w 0x172c29285e91022 0x28342fd88130a02 0x205c0e887b50c1e 0x127440c877f088a) (w 0x282448d849508c6 0x8c4286855a8e43 0x1c5c334870d0b32 0x1a4c31b862d0c62)) (q (w 0x15d4183868d0d1e 0x18b60fc860f0636 0xb1440b89dd0fe1 0x1dfc40c81710bf2) (w 0x246c3cd80d5093a 0xac02988fd120e 0x7443da840d00e2 0x44c4068721144a))) (q (q (w 0x18de2668a1e8c63 0x1c82318c631140d 0x13342678361072e 0x123c48d468d901a) (w 0x2034318868d097a 0x18c62708721144a 0x17a2346c8730c59 0x1a343ed470d8b96)) (q (w 0x109422c8a028d1b 0x139c4068809142a 0x18c6318891b09c2 0x204a390c4cf1401) (w 0xac247ec81109e6 0xee4205493f927e 0x126c24b8a01122e 0x27240678907005e))))) (q (q (q (q (w 0x28023dac8090f6a 0x1ed425e89178772 0x1c8431884e71012 0x12f41e18a068f6b) (w 0x20424e4c7b50e42 0x10c41bf88150d1a 0x202420684110866 0x17ec27382431026)) (q (w 0x4b402c80530f36 0x1ed44e4811300b6 0x124431841d183a2 0x15720e8ca0903a2) (w 0x14342cc46318e3a 0x7460e8891a8d1b 0x1022098c42b0261 0x24ac338442b8862))) (q (q (w 0x1ed650882c48ce3 0x24fa3bcc7790021 0xd2248dc9cb04de 0x1aa2495c34b053a) (w 0x1aa61ac8003134a 0x24fe134826d134d 0x277a21dc43b06c1 0xd7c25249a583f2)) (q (w 0x137441549c986b6 0x682488c911105a 0xe74277490b9216 0x20ec08f879e9397) (w 0x1f8426e87e293bb 0x28261cb8386940f 0x28363ec80790eb9 0x284627280ef02cd)))) (q (q (q (w 0x13ba50ac7410c89 0x17a250fc18b0872 0x172c44fc611113e 0x28a64a18748944b) (w 0x28ae1d483b10d51 0x2844516c903060d 0x24a40b54a2f8232 0xc8c19d4a318562)) (q (w 0xcea51ac6171467 0x163a48ec61b123a 0x15d42ac4a3787ce 0x941cd803a9473) (w 0x14f42d3402583d6 0x1b8650a86e08737 0x285609484b1110e 0x108c1ac88f30d95))) (q (q (w 0x113c22386a88847 0x28ee29385a691e7 0x288251ec2e10bda 0x10dc21d4a218942) (w 0xebc08d84b08877 0x168c2c58360947f 0x4640b34a41930e 0x1d4c0b987749487)) (q (w 0x2c4010803a948b 0xdfc24a4021816a 0x103c01489568077 0x16c029840c948f) (w 0x1844325816880b7 0x18a434c86ba8c97 0x17b21dbc003076e 0x1b6a524c77b05c2)))))) (q (q (q (q (q (w 0x292e15889219242 0x59c526c9290561 0x1224492816a949f 0x249e493816694a3) (w 0x294e0e285410a3d 0xafa52ac8c902cd 0x1d3c36d4a57820e 0x2966245874f8c22)) (q (w 0x184252dc8c9110d 0x3bc3bd4a5d8e92 0x1cfc3a0874894bf 0x18143a4c6110e7f) (w 0x1ac6358835894c3 0x1dea52fca5f0915 0x1b6a531c7d905aa 0x3f452c46db8dde))) (q (q (w 0x184439f860a94b3 0xc2431a87508e7f 0x22442cb4a658c22 0x1f9c3f58529112e) (w 0x1a26353868894cf 0x29a630882b10ea2 0x1e5a535c0f105aa 0x28f43ed4a6d8636)) (q (w 0x29c6209859694df 0x1022539c31b0e7d 0xc1253ac40d0056 0xb1c1a54a778636) (w 0x1d363a6861094f3 0x13ba53dc43114e9 0x1a2415a4a7d82de 0x102453a838a94ff)))) (q (q (q (w 0xafc016897a9503 0x4a45324a83857a 0x2a1e07e8166950b 0x1dea45bc8b70c21) (w 0x1cb45244a8985c2 0x14a42884a498fb6 0x2a3606982be9517 0xd62547c1c50a3d)) (q (w 0xc41c346ad8d5a 0x2a4e28e8a918a3e 0x149254ac3830a49 0x2972458c51d1162) (w 0xc1c347c68f0e82 0x2a661d38a80952f 0x2a0254dc1290611 0xd840988a9d8776))) (q (q (w 0x2a860f4854c953f 0x106c27781870eb5 0x4a42584aa38826 0x1abe3578358954b) (w 0x19861ac89090cc1 0x144428b81dd0a75 0x1b9637786e49213 0x1faa377c0fd0561)) (q (w 0xc12553c7e7115a 0xc2c1a24aa98d1e 0x184451484ae9557 0x2ab623e84ee9453) (w 0x1682557c36b07f1 0x6ac2894ab18a7a 0x2ad603d89829567 0xcfa55bc07b02d1))))) (q (q (q (q (w 0x5c45084ab9859e 0x2af603d875a9577 0xa0227ec19d09f9 0x65c0e742818336) (w 0x14060ce8500839f 0x81a102c1990409 0x65c0e942078332 0x9fe0cd827e83a7)) (q (w 0x27d213ec19b04f9 0x6440fe49f5865a 0x225e30c889683fb 0xdda29bc5050a6d) (w 0xd3c1da4377869a 0x14e62828538876b 0x176229dc5050a75 0x64c13945d98a12))) (q (q (w 0x6e60c781b884e7 0x115a2c1c5070b05 0xd44229445786a2 0x11561a8845488a7) (w 0x6ea0dec18f0379 0xd341ba41bb831e 0xdce1a6837286eb 0x13d227bc19509ed)) (q (w 0x65427c44f5832a 0x221e270888689f3 0x228a472c61911c9 0x64c33c48a38c32) (w 0xb9e3ea82e68cf3 0x25821dbc34f076d 0xd3c515496189b2 0x23ce1a888f29457)))) (q (q (q (w 0x297a4afc35b12bd 0x25544ae4a5f89ca 0x189e313800292bb 0xa314c6290005) (w 0x189400146238c46 0x12e31c804a8007 0x682312c64f0341 0x194c0d046398ca2)) (q (w 0x194632a81a08c9f 0xd620d0c6570341 0x1d4430843598d56 0x18fe3a0863e8c23) (w 0x18f2025c7410095 0x1a9c320463d8e66 0x194e39c86f08c83 0x188a32ac7390cb5))) (q (q (w 0x1cec31c46238e76 0xd6639d83588c73 0x1ab2327c72b0c9d 0x1c5438946578e56) (w 0xe38a80028cb7 0x1ad2328c7150ca1 0x1bb436746a78dda 0x189e37686268d57)) (q (w 0x19fa356c6ed0d5d 0x1a64314467f8d32 0x65e0cb80108c53 0x420cec19d0021) (w 0x66c00841998332 0x1a663dc80108337 0x42357c7c70021 0x1f3c00846b58fa6)))))))) (q (q (q (q (q (q (q (w 0x1bb63ca80108d9f 0x42378c7d70021 0x1d6400847138f96 0x2600481a88023) (w 0x6a2006c00d0351 0xd4c27b400f801e 0x13d61a984f48353 0x6a227bc35309f1)) (q (w 0x140c27a41a98a06 0x13de28184f689eb 0x237a27cc1e911b5 0x139454347158c2e) (w 0x1cce2708a148e57 0x28ba39cc3e912c1 0x139452c473b82e2 0x1d461b184088e83))) (q (q (w 0x1d663ef83af155d 0x1fa429485750b2d 0x250c35e47958bee 0x47c18d8aa88f73) (w 0x1f1e13384d70f2e 0x1e5c3e5c11f1421 0x29243e7c77b0312 0x14a420984ef02de)) (q (w 0x10c43ac47d38f2a 0x153c2d347d78826 0x169446dc58f0346 0x1f4c3f587d711bf) (w 0x226c36089891272 0x1fbc3e3874d118e 0x17dc3f487e306c2 0x1f1e3f387e1140e)))) (q (q (q (w 0x1f1a3e9c11f14ed 0xd8424b83610942 0x1f1e2fb84fd0b8e 0x1f5e30984a10fdd) (w 0xd8423f83610f8e 0x258619785e68f8f 0x17e41b084790f8d 0x34004819a8f8f)) (q (w 0x1dec0948a10942b 0x1e543f54a2f82de 0x13bc3cac413086e 0x24043e9879709b2) (w 0x13843a68a5d1312 0x27d419e4a4984ce 0x6243ed8a3d0626 0x1cb43e98797030e))) (q (q (w 0x184444d89010d4a 0x138452cc16f14ba 0x99c3bd8a4909da 0x1f8c3e384fd0b8e) (w 0x1f7a524c7e70bee 0x1c41d383af0816 0x29de09481690966 0x1364257811f0f2d)) (q (w 0x123c53b4a87897e 0x2a1c277816f094a 0x262449c86e50f2a 0x1fa41af874d118e) (w 0x138422287ef0bee 0x1f1c3f387ef1492 0x10943ac47958fc6 0x1d6651784ef0826))))) (q (q (q (q (w 0x24043e9879709b2 0x231c52e86c11272 0x12743f08a070e9a 0x13f43f385c704ce) (w 0x17dc3f487e30f8e 0x250c52e4a498f2a 0x3c43da87d894ef 0x35c46386db0912)) (q (w 0x11a43bd800701a6 0x111424e87e1140e 0x1f1c1af87951492 0x29261f385a48f2b) (w 0x240c5084aaf886e 0x6243cb811f0fa6 0x1dec55784ef02de 0x1f6c21b849d0fc2))) (q (q (w 0x184c30b87eb0fde 0x2abe2e382670c2a 0x1b9c08f864d1575 0x2aee26c8a870f2e) (w 0x3bc39983af0fbd 0x6243cb8957098a 0x2aec50f84ef02de 0x185c3f587db086e)) (q (w 0x1dec003838b0c2a 0x1fbc24e87e108d2 0x183c55784450c26 0x1f1c1af84fd0f2a) (w 0x1e562fb87e90fc6 0x109455384df0fbd 0x13845534aaf886e 0x14c44854abb8fc6)))) (q (q (q (w 0xc6426085318a5e 0x1cb430386050bca 0x138452e889b126e 0x2abc55d85a50ae6) (w 0x1f943f785e10506 0xd7c3f387ad0fba 0x17243f187c70796 0x1aac33e42838f2a)) (q (w 0x18222f0c27308aa 0x12fc26c8a6d94da 0x1cf436089390eb2 0x281c44d874d118e) (w 0x1f9c141849d0fc2 0x17dc3f487e30f8e 0x1ed2141c7950b92 0x1a6a3acc00701a6))) (q (q (w 0x22dc2cd4aaf9136 0x2afe17f855c9577 0x1832560c6130fdd 0x24dc18384b10aaa) (w 0xd2a561c9011286 0x185c3ed85f109d6 0xc6c56186448be3 0x1e5c0948a11098a)) (q (w 0x1f840b781890ef6 0x10dc2f8849d09de 0x185430b87eb0fb6 0x1f1c2fb87e91582) (w 0x5a22f8c60f0b92 0x17c414147c78dc2 0x1faa141c7e30f2a 0xa0a2f8c4370c2a)))))) (q (q (q (q (q (w 0xee454042838bf2 0x24ce49983fe8f2b 0xffc562c95102d1 0x2b2602b83c8958f) (w 0x1d32565c40f0812 0x1fa43f58a390e3a 0x10cc439859a959b 0x3d43144acf8826)) (q (w 0x18aa568c16b01f6 0x29dc25843218642 0x135c3cb811f15a7 0x12c256ac3af097e) (w 0x131408f860b120a 0xd8c4584ad78636 0x2b3436184f107f2 0x2a8c5108acd918e))) (q (q (w 0x1fac2ba8ad70f2e 0x1f8c3ef8ad5075e 0x1fa414183610bf2 0x3bc3994aa38bee) (w 0x6243cb877b098a 0xd94354473382de 0xc9c1a446a986da 0x110455e83fa95b3)) (q (w 0x29ba55ec4ef0826 0x1cb455e84ed0e66 0x1fbc463889b0d86 0x125c51087e10ef6) (w 0x1f7c1d78ad51546 0x1f8c1b085f70fd2 0x15d439f4a6f8bf2 0x99c554473f8fd6)))) (q (q (q (w 0x2844321860a9547 0x1dec18d84c5023e 0x190e0b781890f2e 0x1ac418584c30c15) (w 0x14cc12d862b0692 0x165c2cd875b0a6a 0x13bc2098433159e 0x2af63d687dd0fca)) (q (w 0x1f6c18982e10675 0x238455e816f0c86 0x226c49b869b0e2e 0x1fa43f5857514ba) (w 0x1fbc2fc87e30bee 0xb1c15e8a628c87 0x1cb42e385ed0a32 0x1f8c52c889b04ce))) (q (q (w 0x13bc2d385270bf2 0x1dec3f786430862 0x11e4510847f0fc2 0xa0c537849708fa) (w 0x281a321c36108de 0xd842fc8643092e 0x22de45b85968c87 0xcfa503c4c5147d)) (q (w 0x34c2344a59955e 0x29be0c384ee94c7 0x1f7a55ec4d90872 0x2b3e1d383af121e) (w 0x17b256ac1df0cf1 0x1b42447c33f111e 0x148a56dc4550c52 0x2b7e2938add8356))))) (q (q (q (q (w 0xebc361807b07f5 0x10943ad87df118e 0x2b863f484130872 0x1ec20d8ac507f5) (w 0x2b8e0388168958b 0x1f3a572c1f51215 0x2b3c4e447cf82de 0x2b9e14185f70fd2)) (q (w 0x1cfc3f44ae987c2 0x2b4c57486428e7f 0x13643cb811f097e 0xebc5664ad38c86) (w 0x104c21b84250fbe 0x17dc3f486430506 0x2b345738642959b 0x15d42d287ea95cf))) (q (q (w 0x6243cb8ad70ae6 0xc03a816895d3 0x115455e86cd0eb6 0x130426280c70f2e) (w 0xc1425884b303f6 0x5bc3d687dd060e 0x21fc45286df0252 0xc4c170833b0d36)) (q (w 0x120c3bd8ae90fb6 0x13bc0b78ae7094a 0x16ac3f78ad3159a 0x190c1af85f70fd2) (w 0x17dc57086428007 0xc6c1cd873e959b 0x13bc25f84d90f2e 0x22be13388ae95a7)))) (q (q (q (w 0x1f840b780ef12b9 0x10241b1877b00e2 0xebc56787df081a 0x2b3e56987e9074e) (w 0xb3c16b82dd0cf1 0x12cc19d81f5089e 0x250c34d8307060a 0x191443f81291202)) (q (w 0x1ccc3ed8313145e 0x2b3c24e87e10ef6 0xc5668ad302de 0x17dc3f485ab0fca) (w 0x2aaa001c6430506 0x15d455d4643858e 0x28be4648a108e67 0xe00185f90fc5))) (q (q (w 0x1f8a55dc4670929 0xe1424a4acd89c2 0xc2fc8acc959f 0xc3eb83608007) (w 0x184c1cd87ee8faf 0x17c414186150fd6 0xd22001c0030fae 0xdbc1fe45f18616)) (q (w 0x2414257407780ee 0x12bc4a2848886df 0xd1a3ebc44d01de 0x1b842574905858e) (w 0x5bc3bd811b1422 0x47c1b78608928b 0xe2c207436f8636 0x2b4e1e48057000a))))))) (q (q (q (q (q (q (w 0x18243e985b1095d 0x1cf4480894315c3 0x47c18d889b14ba 0x1e5c00187ed15cf) (w 0x2bae2c385a495d3 0x2ba2576c5b10c11 0x13343f184d7097e 0x13343f184e106c2)) (q (w 0x9bc5274ae986c2 0x172c2ba8a66949f 0x2bbe014819694cf 0x2892468c26711a1) (w 0x2942578c7db05c2 0x1222579c0ef02ee 0x1ec3254af581de 0x6243cb811b0c97))) (q (q (w 0x1c0c29b4af782de 0x299c3f545378c72 0x225c4c58a3894cf 0x5924c5c5cb09e6) (w 0x2bca0b2c36b00f6 0x5c452a4af380f6 0x104c2774af981de 0x2bf60bb8a1095f7)) (q (w 0x1d6c3cb8119156d 0x2bfe0b7818b0312 0x1f6c1898a890675 0x1a6c3268aff95fe) (w 0x2c060b7889b0c22 0x28aa1b7c4c506dd 0x3a61b6836501d2 0x1d3c3f0844d15e9)))) (q (q (q (w 0x1fb41b084970ef6 0x15fc4854a2b8006 0x29e42f6457f8b02 0x14044584af58e5a) (w 0x2c1618583469607 0x14bc2bd857d1215 0x2a4c18587e70c0e 0x17943ed8527068e)) (q (w 0xb1c17082db05c6 0x226c44f872d0e7a 0x172c3d687dd0fca 0x2c1e3f780030fda) (w 0x44c077817714a9 0x299c4588401097a 0x2c1c21984310eb6 0x1f8c2fd87e90a02))) (q (q (w 0x11bc27784131456 0xc3f687ef15d2 0x1dec24b87e108f2 0x46457c4a2b86c2) (w 0x2ba60c4879714cf 0x2be617083131239 0x5bc2e58ae90fb6 0x125c3f0877b1456)) (q (w 0xc3f687ef06c2 0x28ac24b89549457 0x13144a24a2b86c2 0x260a4a2c1890f2e) (w 0x13145734ae981de 0x2c1e189874495cf 0x2b86262811f15c1 0x2c261b084a11455))))) (q (q (q (q (w 0x2c2e08d84c5095d 0x1dea3acc0d70eb1 0x2bce0c3875b15e6 0x5440a680cb01c5) (w 0x2c3e1b18494961b 0xb843048b050fb5 0x29745128937058e 0x242a582c4bf0b96)) (q (w 0x182430384c10b02 0xb6c29983470616 0x2bd449b82c705c6 0x2bc452e889b144a) (w 0x2c1427784370fd6 0x1f743f285cb0ef6 0x1fbc58483cb0f5a 0x2bc63f180030fda))) (q (q (w 0x160a582c5750c09 0x149c4dc47118e22 0x2c4e280851c9623 0xfe402180170c51) (w 0x30422b86d107fa 0xf1a021c4870916 0x6141a4445787ba 0x2c5e0c2834a962b)) (q (w 0x1562567c103159d 0x1c1258cc3d5079e 0x172c5824b1b8c56 0x14941cc851e960b) (w 0x2c7e34d833e963b 0x1822590c43b09dd 0x24dc2db84af05fa 0x1d2c52e87251286)))) (q (q (q (w 0x2c045904b23897e 0x29b2580c7ef06be 0x28aa536c4bf09a2 0xd22515cb01130e) (w 0x1e5c3ed8b018312 0x181c185831b0626 0x172c51587eb0aea 0x297449b87ef0fda)) (q (w 0x29b4515c5fb0fd2 0x1fb42e58a5d126e 0x2c8c4e54a6d8fde 0xdbc3cb8af315e2) (w 0x172c53687e3089a 0xdbe3f087ef0fda 0x29b63f7816f15fd 0x2bce12f82df0e29))) (q (q (w 0xdba57fc5f906dd 0x10ec4c24b238bee 0xdbc4c38002964b 0x15d455f84b0964f) (w 0x2c8c3f4873f075e 0x279c4a18aff0fc6 0x1cfe59387eb14ba 0x29b439f84bf1395)) (q (w 0xc30886a50c9a 0xdac243436f86de 0x1fa65448a248e7f 0x15fc16f825f0671) (w 0x182c30485d70baa 0x2a2624b8b2094db 0x1fbc3f687e90fb5 0x2bfe24d8002957f)))))) (q (q (q (q (q (w 0xcea55fc36f157e 0x14fc2d34b238626 0x99c22285b6964f 0x1f8c57b8af09653) (w 0x2afc50f875b1456 0x13ac5784a2b9612 0x28ae5848a2b099e 0x28aa55fc4f50b65)) (q (w 0xdbc57f836f0936 0x28ae08d84ae86df 0xd82578c08102d9 0x7f2269c4d509a6) (w 0xd1226ac64f0cc6 0xc40e7466385e2 0xa0257bc51f0a3a 0x2bfe16282c3052e))) (q (q (w 0x2cae22880f50919 0xd82596c54706c1 0x147224cc49f0932 0xe5c5494b2f8a86) (w 0xf8443c4b318a3a 0x16142d0487988fa 0x2cd6189833c9667 0x16ca59bc6290d75)) (q (w 0x2bc259cc74b0e4a 0x114449e861f024a 0x12241b683650892 0x1f743f280ef14be) (w 0x24e43bd83cb0f5a 0x1f8451088c70db6 0x1eb63f6836f093a 0x1f961ae835f1611)))) (q (q (q (w 0x2822578c129095d 0x113439f4a09805e 0x2cce21d8b328e7f 0x2c9a59dc74f0e7d) (w 0x3b40b34b3d873a 0x2d060728494967f 0xdbc3d684a30005 0x1eb61d3875086df)) (q (w 0xd82570c31b15c1 0xdfc28e4b438b0a 0x10241cb8a80968b 0x2d262798510968f) (w 0x19d613286390ce9 0x2d2e2a4853d12f5 0x1aca5a6c1010075 0x97c3154b4f86b2))) (q (q (w 0xa9c2f34b5184b2 0x2d5607e816a96a7 0x10325abc2850cf1 0xa40e74b59874e) (w 0x2d76178834696b7 0x1c9e35687270bb1 0x148a50dc3db1435 0x2b7c2f64b5f8a4e)) (q (w 0x22261dd888895bf 0x271a5b0c3bb0811 0x10b40ea49c7884e 0x2a761ad8a9c96c7) (w 0xdfc4878ac9081d 0x2b7e56f82b29593 0x2b2a5b2c0fd110d 0x2da61ad8b6786f2))))) (q (q (q (q (w 0x9f246dc3dd11b5 0x8841a4427d8532 0x16925b6c5a516d7 0x2dbe54088db91b6) (w 0x168a5b8c3a70821 0xe642d34b738a82 0xd6c2fc85f71596 0x22ac2f64b75885a)) (q (w 0xd8c51d85109157 0x101c25e4b77881e 0x10425bdc49516f3 0x9bc48f4b7d8706) (w 0x7ec2af491f8626 0x2e060e68a9496ff 0x2e0e0e683830a45 0x22c25c2c47908d9))) (q (q (w 0x2cba5c3c51d0742 0x44c5714b2f86f6 0x2e26226848895c7 0x1f825c5c44d090d) (w 0x172c5534b8d95d2 0x17dc2b68b870fda 0x1f9409884090fde 0x2b2c2d3836f0fbe)) (q (w 0x288426883a1072e 0x4c455e84ef1612 0x61c1b787df0fca 0x24762e5891c971f) (w 0x172c1bf85a5154d 0xc3f687ef094a 0x103c1cb8b0907ba 0x1f7c3f28131081a)))) (q (q (q (w 0x1d3c52f4b9186de 0xd8c5c8849d0fc2 0x1f7c3f28131081e 0x1134528474f86de) (w 0x1fa43f74a5181de 0x1fa652887e1093a 0x1fb4001849b1719 0x1d3c03887e914bf)) (q (w 0x25723f4c77b0fc6 0x1f8420480ef06c6 0x2e46510849d0772 0xb845c9c3131239) (w 0x5bc5c887ef172b 0x13bc3bd81890fb6 0x1c452f87e50262 0x1f6c3bd87e90e9e))) (q (q (w 0x4c4277816f0312 0x1d3e1b787df0fca 0x1dea3f4c89b1341 0x103c0388a01171a) (w 0x1d3c26c8b09072e 0xdbc3ef87e50262 0x2e3c3ad877b02ee 0x1e5c57387e28e9f)) (q (w 0x23fc18347978e9e 0x12f44648ae29343 0x1024206816f091e 0x280426783b909de) (w 0xdbc3ef87e50262 0x12de25b840894bf 0x4c42678b09072e 0x1e5c1b787df0fca))))))))) (q (q (q (q (q (q (q (q (w 0x10340388b9095c7 0x4c451083b90ef6 0x5bc1b787df0fca 0x1f941ad84a495cf) (w 0x10241e08b12971f 0x2e3c58483a1072e 0x2b9c3f785cb154e 0x1f940988ae309de)) (q (w 0x297c2d5836f0fbe 0x26145844aa78f2e 0x1dea571c7e50262 0x133c277816f1722) (w 0x2b9e1dc840d00e2 0x2a9c571835b094a 0x1f7c3f2813114be 0x260a3cbc79706de))) (q (q (w 0xdec25b4a5f81ca 0x103c0388b8c954f 0x126c1cb816f0ef6 0x1f9409884db09de) (w 0xd6c3a7836f0fbe 0x17e43cb87ed0006 0x2b2a1b7c7970fda 0x2a1c277474f872e)) (q (w 0x1b5432689430f9e 0x1f84226873f0dba 0x1fb43f38a21093a 0x1f6c2a3853d0506) (w 0x1fac30987ef0c2e 0x1f7c3f1836f0c2a 0xdbc30a87eb0b4e 0x1e5e250843a8507)))) (q (q (q (w 0x1fac14186130fde 0x28c2141c36f0c2a 0x1f1c50347cf81da 0x185c4a287da8f8f) (w 0x1fb424e87e1089a 0x184c3f784a30006 0x2ac45a347e586de 0x13bc1ed894587ce)) (q (w 0x1f8c510849d0fca 0x1fac21886130fde 0xa0e141836f0c2a 0xdac3f3853d0a39) (w 0x1ec077895d06c6 0x2c84280875b02de 0x287c3f085fb0ef6 0x12742508003099e))) (q (q (w 0x1fbc3ed84a31442 0x185430986170fd6 0x1d6e141836f0fbe 0x1d6c1418ae71441) (w 0x1dee2128a208507 0xdbc560875b0506 0xdbe23f85de8507 0x7d42ad475b8bea)) (q (w 0x1f9618d860a8fbf 0x1f9e2eb85d50afd 0x8fa4aec2e11009 0x11e445a4a3183e2) (w 0x15fa543ca190702 0x283a560c5330a6a 0x24c2064ae38d42 0x484092862895cf))))) (q (q (q (q (w 0xb6418f833a9613 0xcec14786089627 0x92c3124b8d863e 0x23ac59a4b8f848a) (w 0xd825cbc3131723 0xcea5ccc4d909ae 0x6825cdc30d05ae 0x222a5cec2450496)) (q (w 0x343d8488b8776 0x9025cfc009001e 0x3bc3be4ba1811a 0x2e9604984109747) (w 0x251a234c47908d1 0x19e24a3cb8b089a 0x81c11d4b8b818e 0x256e077895a974f))) (q (q (w 0x2ea62508b331441 0x16925d5c1c10a3d 0x11e45314bad8ad2 0x2ebe4e584a494c7) (w 0x24ce1b589330e7d 0xd1a5d8c43309dd 0xc945cf4bb3864a 0x14a44474bb5864e)) (q (w 0x228428a488f84a6 0x32c0a848a18bda 0xe9401040cb829a 0x74a0a6c0b503de) (w 0x87c03741ef83d2 0x26421d2c1490296 0xb1c3984bb7823e 0x46c27081688e63)))) (q (q (q (w 0x2eee0d582429773 0x27ea4d2c31b1349 0x274e18d899113a6 0x2ef61c0808f0815) (w 0x236a5dfc1ab0469 0x14c25e4bc1930a 0xf0c204841110f2 0x2f1613785b49787)) (q (w 0x2efa5e3c42d0811 0x193c35c4bbf9262 0x2f2e2fd85009793 0x6ac44e4bcd8a4a) (w 0x227628e85250a4e 0x25f25e7c26f0561 0x26a42d94bd18346 0x19c411a49a9912e))) (q (q (w 0x283c0fc88c08ce3 0x2e165c28a189183 0x103a5e9c0d10335 0x15f430348f191e2) (w 0x2f5e232838897ab 0x2cd25ecc20d134d 0xb0a571c26115c6 0x65c1214bdb8392)) (q (w 0x17411f4bdd8332 0x7a40e74bdf881a 0xc1a0e7c51d0a4a 0x60419e4be19376) (w 0x11e450c41818622 0x8cc4dd830297c7 0x1c26384855c9377 0x73a5f2c37f0a49)))))) (q (q (q (q (q (w 0xa0415f4be786fe 0x2bfc4bd81a503ce 0x6d40d789a697d3 0x6d627985b2835f) (w 0x16ce2fb84ff0ae1 0xdce1a68b4f06e5 0x8c25a7c7230b6d 0x9bc1574beb9262)) (q (w 0x2ae61298ab897db 0xdfc50988f10075 0x11e424788b491e3 0xd4c28189a697df) (w 0x2cde59b83b497e3 0x2bfa5f9c3a70abd 0x14925facbe90052 0x2d9a5fbc0290056))) (q (q (w 0x2cd25b3c35b073a 0x14042924bf984a2 0xdf61be89ea97f7 0x10b42d38399081d) (w 0x2ff629e851e93d7 0x2ffe13483170605 0x1082600ca1b09dd 0x2d0a601c3590d92)) (q (w 0x1dec2774b43930e 0x301e1cc838a980b 0x181a604c2250019 0xe5c1c54c0b8aea) (w 0x47406d813a981b 0x303e27985b4823b 0x1d8a608c5470b41 0xa0a609c08700f2)))) (q (q (q (w 0x127448c4c1592c6 0x30661b583fc982f 0x8da60dc41b0b39 0x21c4c14c1d925e) (w 0x308607e8488983f 0x1e9a611c1190f39 0x18542cb4c258232 0x27be4f78610984f)) (q (w 0x21c4044c298626 0x3400486b49857 0x8ec10c8206985b 0x6640cb823a985f) (w 0x2bba618c00d0012 0x2bbe11f823b00a6 0xe1a618c00f1861 0x13ec2924c33963a))) (q (q (w 0x20441b5880a986b 0x30e60f3823a986f 0x25f261dc3630a49 0xebc56b4c3d8b0e) (w 0x31061d0854e987f 0x6a2621c43b0b4d 0xfe2622c62b0dea 0xf940a84c47875e)) (q (w 0xb12624c4d909de 0x11741b04c4b838e 0x31361ee8a0088bb 0x21a2627c5cb106d) (w 0x172c3b84c518b96 0x315627987fc98a7 0x23ca62bc47d09b5 0x136a62cc3b10752))))) (q (q (q (q (w 0x136e4e5835b06ba 0x90262dc2f70695 0x10f41b04c5d8396 0xb4120443d8872) (w 0xe845504c5f804e 0x31861b78aa18bea 0x30e41208055040d 0x1662631c1e70346)) (q (w 0x319e1298c658a52 0x8fa634c4951231 0x279c2ad4c6b80e2 0x12c2636c1f914ba) (w 0x2545e94c6f875e 0x90415e82c30126 0x18542ba88b698e3 0x7b41d08550916f))) (q (q (w 0x67c1394c738be6 0x189c32f867d037a 0xc0c18380190186 0x225445282310466) (w 0x67e0fc83390d36 0x2294119803f060d 0xce40cf869b112a 0x7e42ad419f83f2)) (q (w 0xe841cb889298eb 0x34c15f81ee98ef 0xdc4854c79800e 0xf0420640378072) (w 0x10cc048840c98f7 0x31fe17882bc98fb 0x229e27988a70e99 0x25f21cfc39f0aa1)))) (q (q (q (w 0xbbc1a54c818442 0x133c1df84bc9907 0x321e0068196990b 0x32262d282211861) (w 0xa02645c0550475 0x323616182bd01a2 0x88411d81c912f9 0x2f7a647c1a30432)) (q (w 0x322c1204bdf8126 0x10c42208c129917 0x17d423f8b429923 0xf2443d4b43932e) (w 0x15244cb4c9386b6 0x2cfe0b88b3e992b 0x1df24a2ca1b1289 0x125c0984c9782ee))) (q (q (w 0x1fda64dc4ef1933 0x12445314ba39746 0x2cd630b8b3494c7 0x283a552c4e11549) (w 0x3c50a4a0f8c2a 0x10b62168c10942b 0x27ea4e6c6131399 0x139461049fb8c2a)) (q (w 0x2e2626e8b889823 0x28fa610c1031895 0x13845854a3f89be 0x2ade2738ab69617) (w 0x234a503c4df140d 0x137c39f48d389c2 0x2cae2728b2a8e7f 0x2c4a3e5c1710f95))))))) (q (q (q (q (q (q (w 0x13945aa4b138c26 0x2fc60ca8bf096ab 0x257a625c61918cd 0x13743eb495f86be) (w 0x1c9e28487268faf 0x274a59dc4df1675 0x187457149d38c2a 0x30f60d18c3c95c7)) (q (w 0x22b2633c1a31929 0x184c51248ad8c32 0x1e561ad8794944b 0x15fa562c4e71589) (w 0x1414560457f8a0e 0x2e3630b8b8c9583 0x29423f3c5070fcd 0x63c0d74a5189c2))) (q (q (w 0x14c62828530835f 0x2b424adc4e512b5 0x138c0b24ad189ca 0x28be2728a2e82cb) (w 0x28f257ac61915e9 0x1404e4a3d8c36 0x1c085409b8136 0x1864582409d8212)) (q (w 0x42e30b8b968213 0x2ae2582c61717f1 0x13744a34ab98c3a 0x24ce271893289bb) (w 0x30a24a3c617160d 0x18744474b078c2e 0x230630a88c0911f 0x31f25cbc1c715fd)))) (q (q (q (w 0x17dc4014bf98782 0x224c27d8a909853 0x2a4627985129127 0x7ba2bbc5771215) (w 0x6e264ac0310a36 0x87410341b9803e 0xd1264ec23b1916 0xd6c2c74c9f85d6)) (q (w 0x328e0d582409943 0x25ea27bc6f509ed 0x32966468281000e 0x17045fb4ca78532) (w 0x7240df897c9953 0x32b601382c29957 0x32be11d85691939 0x2032650cca10a9d))) (q (q (w 0x7245504cb18bf2 0xe2e649838a9967 0x2bba649ccb30585 0x15bc2804aef80b2) (w 0x147c58e8550996b 0x18e434582e4996f 0x2bee25f8afa9973 0x17d229ccb1b0a71)) (q (w 0x9d415e4b1b8a7a 0x17d414d82be9977 0x218c2948870997b 0x3400786f0997f) (w 0x30cc2924cc18012 0x330e1d784b29867 0x331630487e70c15 0x157a663c5cb1089))))) (q (q (q (q (w 0x9c04c4cc9875e 0x412665c2411916 0x13645004105819e 0x333e0f48c8c999b) (w 0x15fa668c4c50fad 0x172c616457f883e 0x24006800f0de2 0x34007819c99a7)) (q (w 0x72465b4cd58012 0x3366007819699af 0x172c4364cdb801a 0x1eac262885299bb) (w 0x33862e5880499bf 0x2d1a671c2f70689 0x14a42f34ce589da 0x2df604a8b7c99cf))) (q (q (w 0x41a674c031081d 0xa46564ceb893a 0x33b62c585a4995b 0x33be51084a10876) (w 0xafa650cca1132d 0x72415e4cf18202 0x184c3a489cc99e7 0x33de21885a699eb)) (q (w 0x3352021c36b0085 0x1e12179c2ed05e6 0x2a9c1b04cf989ca 0x33e2553c4cd099e) (w 0x17f267cc4cf1402 0x13843c34cfb8b56 0x1e0a67cccf919fb 0x245419c4cff89ce)))) (q (q (q (w 0x3400487129a03 0x1ec45e4713801e 0x3c0048198917b 0x3400487bc9a07) (w 0x6cc3fa4d05801e 0x4643d04d079062 0x342e0b488d31a13 0x1c2446a46338c66)) (q (w 0x14f457b470983f2 0x7e408c87a49a1b 0x343e4808303060a 0x8ea684c1291a11) (w 0xac2688c1ab03e2 0x3b43c24d1381da 0x7e43ff4d1581fa 0x52c027806e9a2f))) (q (q (w 0x81c11f404f82a2 0xff2037c0050052 0x34545d1415189ce 0x8cc46588d29747) (w 0x4600680109a33 0x3400780090d5d 0x30b60078c2c9a37 0x1db268ec2d50f21)) (q (w 0x2a0a68fc1f900f2 0x34861a38ca7994e 0x184268cc0791a31 0x10d42d34beb97d6) (w 0x2b1e2738ac69a47 0xaca692c6150e99 0x1045ec4d2781fa 0x2cfa694c2350462)))))) (q (q (q (q (q (w 0xd8c0194d2b8232 0x34b6129833c8067 0x34be16781790675 0x682698c26d0569) (w 0x34ce28481d9051e 0x1a242f3850d17d9 0x143644d86110e5a 0x9cc2ec867f0e51)) (q (w 0x134604467f8516 0x21cc40a4c0980aa 0x6cc42f49f793ee 0x34d611a88d50ffe) (w 0x21ba69bc7151025 0x31d269cc61d0c36 0x30a43ff4d3b8aea 0x34f60bc878a9853))) (q (q (w 0x289a52cc2d114b1 0x26842584a27834e 0x1fdc5d18a4e9343 0x34fe0d58cb6949f) (w 0x4a46a0c07902d1 0x10ac1cb83609a87 0x34660fc8d189a8b 0x81a18fc31f0641)) (q (w 0x2d4439443218436 0x32326a3c28f0bb2 0x1bcc0d44d498b56 0x172c2eb8c449a97) (w 0x2a526a7c6071a9b 0x640de4a958396 0x6ea6a8c2310466 0xb2c3154d53803a)))) (q (q (q (w 0x5e43c242cb85a6 0x21146638bc49aab 0x355e047898e978b 0x2fca5acc07116b1) (w 0x6e42894bf383e2 0x8fa0dcc5291516 0x19540dc4d598406 0x81a0dcc6250dee)) (q (w 0x1c742ad4d5b944e 0x357e049823e9abb 0x9026b0cbf71865 0xf0c2064d63812a) (w 0x34bc3c24d658116 0x49430f4d678d36 0x153421b85a49ad3 0x15362fa8a210946))) (q (q (w 0x359a388c64f0e21 0xc4c30b87f71136 0x35b608c879e9ad7 0x35be476821d132d) (w 0x35c62ba8d5d1a49 0x1d946b9c4410b49 0x156c4ce86069aeb 0x2a041ae8d44933b)) (q (w 0x14c42894d458862 0x2f3c0ae83049aef 0x24641e0896482bb 0x35e623c84a48783) (w 0x19442e886cd08a5 0x48409485b50b72 0x2c1c554872303ea 0x35ee189861714ba))))) (q (q (q (q (w 0x29a434d81530675 0x21126bec89b1552 0x22940ae491d923a 0x35f46b3826f0d02) (w 0x9bc40583130c2e 0x5764d687f7108a 0x202c2fc89651ad5 0x26b65d18bce8d03)) (q (w 0x5726b3c5fb1075 0x4a4554415d8d02 0x1fda340c83b12ca 0x306a0aec80b02ba) (w 0x6ac15a4d6b84c2 0x182c2aa84b09afb 0x24e45d188869aff 0xc9c3e04d818d2a))) (q (q (w 0xc1c0388a308f83 0x10943ca4a3182d2 0x36160d5823a9b07 0x361e32686351461) (w 0x10c41cd4d898c22 0x24ac62d87c09b17 0x2a626c6c1890692 0x2a946c58b750862)) (q (w 0x1e7c50384c51056 0x185442388431b1a 0x361c37386110c26 0x17e441d81291082) (w 0x2c043cf4a998bee 0x2a64580c30b0636 0x2a660ae85f912ca 0x20ec0948d810609)))) (q (q (q (w 0x293c16383449b03 0x25940948d810616 0x293e3fb826f1076 0x26da6c0c07102c5) (w 0x8fc12081f10356 0x1f0619287c0936f 0x1f026c7c189068d 0x6241a4834b18c6)) (q (w 0x2e8c6c089b69b23 0x46418286951272 0x21141378d910f3e 0x36443cf49b78fee) (w 0x293c2fd89b70636 0x26de0ae8a99108a 0x293e183890302d9 0x2a663b281770f09))) (q (q (w 0x5c43cf85f71b21 0x36064db815d0f0a 0xc14309815714d1 0x1a0c6c68901108e) (w 0x2e8c0b88bcf0f3e 0x3604422826f0f0a 0xd241a5830b058e 0x5743fb89b702de)) (q (w 0x1a0e07c861e82af 0x187a11ec1f10479 0x26de0908125010a 0x20ea6c0c5f912c9) (w 0x1e126c6c1290bf2 0xd123c2c79f02e2 0x28c26c8c299052e 0x28fa518c87f114a)))))))) (q (q (q (q (q (q (q (w 0x7ba51fcab70dc2 0x19543124d938052 0x151e2a38c429b2b 0x2aa26cbc4a11641) (w 0x18646734d9984de 0x2d0c23f8a4099cf 0x210c4a988ed1636 0x94c4a34a41907e)) (q (w 0x36761d789e49b37 0x254c6cfc4a11885 0x15cc4d94da19086 0x145c1c8853a9367) (w 0xeec206453b8a26 0x261c1f383609b47 0x5342d44da58b4a 0x4841368a64829b))) (q (q (w 0x8dc0ad82b49b4f 0x6c40d68bf09b53 0xc0c09283191b52 0x24c45ff8da714ca) (w 0x369e30886350d12 0x2fc2340c5fb0d01 0xad416980f301f2 0x184434481b30a1a)) (q (w 0x6b45f642d384de 0x13d437a82cb0c56 0x154c340831705a6 0x184434487bf107a) (w 0x9bc6d381f303ee 0x8dc156816c8597 0x210c4a98d22855b 0x14360908d6885a7)))) (q (q (q (w 0x254e0fc85f71081 0x6b45f8c50d0c49 0x2ffc6d483190362 0x1a244988a650606) (w 0x210a6b4c6110c6a 0x369e2b98575143a 0xc1c4808d8114b9 0x2c0442386131b1a)) (q (w 0x23044204b0182ba 0x1a0e07986829b53 0x55c3f089531601 0x8dc0d98da09603) (w 0x2ab46d284ee9b43 0x1d946d6c18b1b57 0x36846d7c0791922 0x244c52e86151086))) (q (q (w 0xab26d8c6931202 0x231c30889391262 0x36ce5d1816c855b 0x18546d0866f1272) (w 0x2882156c7f7055a 0x1e43b28db5957a 0xc1c18d879f055a 0x36343fb8db10612)) (q (w 0x36c62678a20855b 0x36826dbc18b180a 0x30126d0c23304aa 0x2f82602c18909a2) (w 0x1e43cf8da10636 0x25946db8765180a 0x36343fb82ad1232 0x1d944448a20855b))))) (q (q (q (q (w 0x1c404380791056 0x2c044a982ac9113 0xab60ab815d0fc2 0x181c2fd8da71081) (w 0x9bc18188a50e7a 0x9546d449538c26 0x10cc42187650bf6 0x134427784130862)) (q (w 0x254c18d879f0312 0x57c4eb891a92a7 0x24644b2895302c2 0x20743098cc71ad2) (w 0x211413787bf107a 0x290416389ac82c3 0x244c31782370366 0x246e3fb86930d22))) (q (q (w 0x1e7c0c484d11b2d 0x254e09481191076 0x254c1848daf1235 0x246e3fb826f1086) (w 0xc6c03c82551375 0x30146db879f0eca 0x18546b4891912ca 0x20740b088471236)) (q (w 0x211413787bf107a 0x1c945e241618fee 0x184c422874b0596 0x17ec4b242cb998e) (w 0x36ca165c2cb1237 0x231c49c868105fe 0x1a063fb884504de 0x1fdc5d18905179d)))) (q (q (q (w 0xc2c18d879f0312 0x191c480862f060a 0x210c4a98db30c8a 0x211413786810c2a) (w 0x1fdc16588471112 0x1f840b081f91082 0x5840fc88411236 0x5740ab87e1055a)) (q (w 0x57617a834682af 0x267a0b0c1f913dd 0x136451042ad9326 0x16d2340c4ef0597) (w 0x1bcc0d084f50b9e 0x20c03f86268de7 0x22260f982308fef 0x29ba4a9c44109dd))) (q (q (w 0x62c5d849ad8882 0x11f623e8da49377 0x2a924ebc8cb0465 0x361c42086e7075e) (w 0x9924f7c1290bee 0x193c313867700ee 0x182c5c6857d0342 0x2c066cd884280ef)) (q (w 0x16942d3858b1659 0x17d44d985a8965b 0x2f160fc83029367 0xc1c18180c316ad) (w 0x36240948d6696af 0x322c62f8bd2980b 0x36860e48bdb057a 0xc0430385d31af5)))))) (q (q (q (q (q (w 0x36962798d709af7 0x36a6550829b18c1 0x16e2468c8d10609 0x322c5d34daf89e6) (w 0x2a3e0f68a8e9b67 0x14524f8c43f13e1 0x22945ab4db78356 0xcf40cf869b05be)) (q (w 0x10fc2d3419f83f2 0x26f448e443f8a7e 0x226c34d89ec8a7f 0x247640583130c2e) (w 0x26f614c829d0579 0x368248ec91d108d 0x185c19d8db9858e 0x129c4b24dbb8626))) (q (q (w 0x2dba6b3c91d1ace 0x17e4488843116ea 0x15f429885e49223 0x181c238826b1632) (w 0x22340da8c0f139a 0x1a7c3838747126e 0x2dbe279869b0d3a 0x24444228cc713da)) (q (w 0xc4c30b87bf103a 0x20fc48e88471016 0x6e24f6cd671082 0x2cd4579873d04b2) (w 0x13cc5b786071626 0x25942fc8845198e 0x21044f688430aea 0x20f440e883f1ace)))) (q (q (q (w 0xc4c30b82a50f7e 0x24740ab88471016 0x23d429385e48373 0x25942fc8cc70a02) (w 0x36ec34f888d1236 0x55c3f0891d0372 0x6e6423880b0c2e 0x15f40cf82511ae9)) (q (w 0x1efc41e881d0ae6 0xc4c30b8157054a 0x353c63a419f9016 0x92c122871d0e7a) (w 0xc1c0858693114a 0x36340fc83130c2e 0x1a84625419f833e 0x210c1298575166a))) (q (q (w 0x211c405883f1222 0x17dc420891d0372 0x1a862688a6e8d3f 0x202c3df883d033d) (w 0x3634085419f8b56 0x142c0cf884304a6 0x17dc42081f90d3e 0x67e0dc88471016)) (q (w 0x67c40583130a7d 0x159c6a2419f908e 0x6e62188a9d0b4a 0x202c18986171809) (w 0x21c469453f9236 0x6e4326882b0acf 0x185c2fd86111076 0x6e629f87e11016))))) (q (q (q (q (w 0x6e434fc53d1751 0x61c34041b9833e 0x1d9441589118866 0x4a40b48d43010e) (w 0x1f840dc8b00923b 0x6e648d880b0a7e 0x4a41898a310d35 0x1dec1ee8a808a7f)) (q (w 0x17242a68a210946 0x369c6388607037e 0x7d41428b8a8a9b 0x2b6a48dc307060a) (w 0x221c04080850182 0x246c34a893911a6 0xebc4f784b30982 0x1cf4373854d1056))) (q (q (w 0xb1c0ef8a311b0e 0x14fc59a833b1b76 0x1efc41e881d0252 0x202c1898617054a) (w 0x55c0dc8841033e 0x20ec0dc85fd0b56 0x169426286968a7f 0x1d9448e84410f3e)) (q (w 0x94449c873d1086 0x42c34a88a504a6 0xc4c30b8129060e 0x20ec29f87e103f2) (w 0x6e4420819f1016 0x14fe30b8aae8217 0x149c55946979016 0x246e2d289b3193a)))) (q (q (q (w 0x1ba403d836707f9 0x1dc23787651632 0x246c209843b0882 0x1efc41e881d0b22) (w 0xcec0ef82c7033e 0x231c3618b350626 0x1d2c37d8a5d13ce 0x55c3f08dbb107e)) (q (w 0x202c30b81b91082 0x15d46bd8d7080ef 0x153441580771086 0x20fc279889b0e7a) (w 0xcec6dd82c703be 0x49408c8697166a 0x185c3df883d0242 0x21040cf880b0626))) (q (q (w 0x17e442284a70372 0x36240ab810b0fc2 0x1f8440583130c2e 0x13cc2b98c6c80ef) (w 0x210c2208a410b4a 0xcec1298765058e 0x211429f8b35160a 0x67c40583130c2e)) (q (w 0x1dc2fc81b91082 0x360c51040778216 0x14f46398da08217 0x17e4280810b11ea) (w 0x6e448c896502ae 0x1d921fec19f00ee 0x23544d7825305a6 0xc1c085815f0a16))))))) (q (q (q (q (q (q (w 0xc4c34d8895114a 0x246442081f912ca 0x142c6c1858e82bf 0x110416985a519de) (w 0x2c1412987651086 0x259448c815f166a 0x6e403b83fd0fc2 0x2e7203bc80b033e)) (q (w 0x152c1b0415f8fee 0x14a44b08c64833f 0x6fc64641b98c36 0xff65ac855c85a7) (w 0x202a29fc4391441 0x1a0203bc0771aaa 0x235226bc4d70876 0x168a2a5c1f917c2))) (q (q (w 0x1f041a4454d9686 0xd2c0ab807705de 0x172c3d4469780ee 0x5ac46582368f7f) (w 0xdac453886a8f83 0xd341a8848c8fc3 0x8b41208282907b 0x3172116c0710356)) (q (w 0x29343954895812a 0x1e447b48cb81fa 0x246e164862491ef 0x35f248ec22111d9) (w 0x94447b49618c5e 0x25864b0864691ef 0x1d524d7c07116a9 0x14f440049b380f2)))) (q (q (q (w 0x113458549ed8ffa 0x28c62a2852293df 0x25764df895d0ef9 0x26fe4df89ff0efd) (w 0x5aa369c6d30c75 0x290607789ff810e 0x340a526c2530e89 0xf3c1db4a6f801a)) (q (w 0x94403e8666876f 0x1742b58456879f 0x199e0cb82bc88af 0x1f8643887e110c9) (w 0x2abe3d3811b109d 0x2ee2559cbbf0585 0x3945594adb8c9a 0x1e72559c9830c22))) (q (q (w 0x3232580c82d023e 0x8ac4694b43838a 0x231c4a38a971272 0x17925acc1290626) (w 0x1fe25b7c5090a0a 0x425bac83b01fa 0x4ca008c009001e 0x3462099c005000e)) (q (w 0x4ac3de4b8b84a2 0x66c3334bbf825a 0x199e4e2886a8337 0x2962393c3930e4d) (w 0x6f24e2c61b04a6 0x167232acb8f0caa 0x19ac15a4be19582 0x2d6630b8b588cd7))))) (q (q (q (q (w 0x1e92526c61d1499 0x145a602c79d075e 0x1043134c4b86d6 0x20cc2ba883498bb) (w 0x1fd4168883898db 0x2400786ec99df 0x3c36746ed801a 0x265a681c00d0012)) (q (w 0xba268cc5a30442 0x6ac61d42e99276 0x99c0fc8a849277 0x2a6e0fc8a9a950b) (w 0x20e261dc2210b45 0x6cc54847e18fc2 0x353e08c81689a8b 0x2b1256dcadb0dcd))) (q (q (w 0x1db2562c3af0236 0x2edc4294d439a86 0x26426aac86b0f56 0x35d63d58d678232) (w 0x281a6bdc1f910cd 0x9543b14d7d95b6 0x46455b4d87906a 0x363608c87549b13)) (q (w 0x21326d3cc2504aa 0x11d433f4d439a86 0x2c2c57086090176 0x250c49b813b0fa6) (w 0x2ee4322863f1202 0x11d618d807902e6 0x1f0a33fc2eb1981 0x36ee007800d0012)))) (q (q (q (w 0x29526dec11914a9 0xdac4304dbf9846 0x370e09488529b83 0x260a4eec9dd0609) (w 0x308c5084dc59826 0x1e40b54dc78f06 0x1e43a94dc981de 0x1d926e5c1691422)) (q (w 0x3bc3c64d419a82 0x373e5128c2c9b9b 0x2c526e8c9bd1919 0x6141a14b15864e) (w 0x1e9458a87129ba7 0xc9c1928dba9bab 0x36fe60f8dbe9baf 0xe226ecc36b12b5))) (q (q (w 0x376e16184950062 0x2e1a34bc1850d2d 0xdfc0808bc3033a 0xd125e1cacf0076) (w 0xc9c6e94ddd843e 0x377e61d83449ba7 0x16926f0c2211439 0x2b244878de387ba)) (q (w 0x321a6f3c4351bcb 0x374c0c28347064a 0x2d9c2df88b0990f 0x2d9e2fb803b06fe) (w 0x59c03c81290ecd 0x16f45504dd382d6 0x404081819c9bd3 0x373e6e78cc09bd7)))))) (q (q (q (q (q (w 0x12f26bacd7510d5 0x4b425e4ded874e 0xbc465e875a9bdf 0x291c23c89c6997b) (w 0x21b26f8c03b06fe 0x289441b4df3944a 0x37de1bf8b869beb 0x1efe3df88970f45)) (q (w 0x21ac3338da510dd 0x2fa26d2c87110ca 0x33a657f8bf519d2 0x20e25a1c1a51685) (w 0x37cc4374df59bea 0x37e61778b429be7 0x37ee50a80090f69 0x3366006800919b1))) (q (q (w 0x379e5f28de71be1 0x20b26f8c5271155 0x59c0438dfd8252 0x23246854dff82d6) (w 0x38060c2814a9193 0x380e0d18541132d 0x34fa5e1c4631785 0x7e46b88beb09e2)) (q (w 0x2f865f0859a9a7f 0x1eac429811908e9 0x1a3c6ba44758ee6 0x381615186628d1f) (w 0x1e1a630cc611919 0xc44bd4e078bf6 0x32966528a829c13 0x1db43b7857518c9)))) (q (q (q (w 0x383613b8a149c17 0x21b44338cdd181d 0x31462ba8c509c1f 0x218c42f85cb1815) (w 0x221c3d04e1190c2 0x1e45594e139486 0x23a647482329c2b 0x213a4e0c1a31381)) (q (w 0x23fc3e94e1793f6 0x386e2e182c49c33 0x1b3a61dcc3b0691 0x1abe35786f10fd2) (w 0x1eac4388ae110a5 0x27de11389f69c3b 0x1da699c18f1a65 0x138c60c46978d2e))) (q (q (w 0x311e26f8c469833 0x23126b5c61d1ad5 0x186463248c58c3a 0x14e6282853898cb) (w 0x1c426a6c1951a99 0xd742a347118a0e 0x29062718a408a8f 0x2b1247bc17b11ed)) (q (w 0x64c49f4ac582e6 0x307e2738c1e927f 0x2f82325c4e70c95 0x18745364be18c26) (w 0x31be26f8c6e94db 0x353263cc0d718f1 0x186c52c4d4d8a12 0x1cce30a87328c37))))) (q (q (q (q (w 0x2a1226fc4df1179 0x138c02148bd89c2 0x21bc70788608087 0x21bc66e85e889c7) (w 0x2a1610e8a6e94b3 0x31040d282ef199d 0x1754171857e9c1f 0x17b42cc859d0bae)) (q (w 0x37243b742e38bca 0x1e4574457f8f1e 0x4643aa877515d3 0x3726308864d1b96) (w 0x1dcc3c98ae9108d 0x1e8c668878a95d3 0x3502668c9811096 0x1e7c46389390232))) (q (q (w 0x38726e5cdc91a83 0x3bc5214e1f8bf6 0x388e18d873a9c43 0x62c0c4816f1b91) (w 0x62c0c4816f1a82 0x372618d854a9a83 0x7e46bd82550ed9 0x191448083071c4b)) (q (w 0x9542a54e278616 0x2ab42524e2980f2 0x349448988d49c57 0xd2a716c86d10d2) (w 0x2b844274e2f9a82 0xc6c2628cf49c63 0x26244118be09c67 0x330271acd250e66)))) (q (q (q (w 0x38aa71bccd3113e 0x2ba271cc5a90742 0x2ba63b9879302ee 0x38ee3b381770f0d) (w 0x1e4442287cb0f51 0x38fe0bb87549c7b 0x1ea403c81731771 0xd22720c77110a2)) (q (w 0xbbc71b4e439a82 0xb1c5124e37858e 0x152e094854a9c8b 0x38ba723c1710f4d) (w 0x2ba65748e499c8a 0x3302725c1711485 0x1eac726cb15064a 0xd240778e4b1c9f))) (q (q (w 0x320c72488470f26 0x231c49c8d4115d2 0x38dc5a18c2c95d3 0x32fc1a48325064e) (w 0x3bc72587a915ea 0x1e44422887110da 0x24e444d8d4115d2 0xbac6e74ae9918e)) (q (w 0x5c471f4dcf858e 0x11046e58a45948a 0x38dc56c82211c72 0x35041a4892b0696) (w 0x3c6434ae995d2 0x372e1958c8d0012 0x2ba471cc2f10695 0x5dc2bf4ae99a82)))))))))) (q (q (q (q (q (q (w 0x19822bfc76f0f1e 0x15746a883cd06a6 0x15d40fc8a0f1a76 0x19842fb87128cc3) (w 0x14d429485330baa 0x2624489871d0a0a 0x340c69288ab113e 0xb1c57482a51982)) (q (w 0x1d3c7154d5185d6 0x14cc2ea86608e9f 0x227c5b785350a52 0x226c39687171156) (w 0x1d344898a5d13ce 0x15d43468d3a8cc3 0x7e45f5866110ca 0x29744f3889b0e2e))) (q (q (w 0x21ac3f4885e8cc3 0x140c62246618cc2 0x15d469d88e511c2 0x2f8420e86ac8d1b) (w 0x175429a85330342 0x215c2f488ab0bae 0x21ac3b687c91046 0x1c5c15286611a7e)) (q (w 0x210a5f0c89b0e5a 0x231c49c8be10afe 0x2f8620d8c188aff 0x23023a7c9c90e9d) (w 0x5844334c458836 0x38fe41e881c9a7f 0xe344e584bf1989 0x5840c9868c998b)))) (q (q (q (w 0x104c66280209c93 0x17544558e350a6a 0x1f2441185e90bae 0x1cf439687171c92) (w 0x331652e89e71136 0x331271ac5f91aa9 0x15fc71a86610a16 0x82416385ab054a)) (q (w 0xbbc6a88327043e 0xd2c5748a5d1202 0x15fe6a08e430616 0x15fc6bd8c25060d) (w 0xbbc1858d51064e 0x35041a58a5d1202 0x1fa4346457f9c86 0x1cf438b87570eda))) (q (q (w 0x198652e89e71136 0x238406185030cf1 0x5840fc83071a76 0x13243f2468d8aea) (w 0x14cc56086ad11c3 0x175c2ea88ab0342 0x208c42b8dd50bd2 0x1cb4330868d0f92)) (q (w 0x279c480889b0e7a 0xc9c71a466194ba 0x92433082ef1982 0x16ac1528255049e) (w 0xbbc163892b0616 0x35041a58a5d1202 0x19e2330cae91c86 0x175c06188ab03c6))))) (q (q (q (q (w 0x340c2f483070412 0x21bc42c8d7b1a7e 0x1cb4480857f0cc2 0x16ac152889b14ba) (w 0xbbc163892b0616 0x2ba47218d410696 0x19864f980208aff 0x13260d084c90d59)) (q (w 0x15fe57485f70afd 0x2724640858f12f9 0x35046418ae90bee 0x30ca4f9ce430afe) (w 0x24006800f032e 0x37c46aa4cc599aa 0x10c46628ad91876 0x27cc2fc8b3d1c56))) (q (q (w 0x35046418a5d1202 0xb1c574857f0bee 0x1aba2bfce2f05d6 0x26004800d001e) (w 0x363d1811f1095 0x694357c1890655 0xbbc4f9c3450346 0x3194448889695d3)) (q (w 0x15d4279899c9123 0x21144218841107e 0x13cc4d4499d998e 0x32dc2b7823a9353) (w 0x289465f4cc58392 0x38f44284d3f9156 0x34fc52c4d418b96 0x355608c8a109aa3)))) (q (q (q (w 0x22b26eac31b1c21 0x1efc6ea8c6518a2 0x1e3c6128a1098a3 0x24e46288e2f9086) (w 0x231c38b872d0e7a 0x1cb46a84c519136 0x38d61638d519136 0x3bc6de4e3d868a)) (q (w 0x36f642387930f56 0x38f60c4816f1c7a 0x231c49c85fb1a81 0x17ec6684d41915a) (w 0x33466a08863107e 0x250c49b85fb1c61 0x1e9c57e86451202 0x210c3b7878f184a))) (q (q (w 0x33466de8cd110da 0x35062808cd70505 0x38f46a08cc50505 0x3742574cae90afe) (w 0x38841724cc58392 0xa3c12d86390d16 0x1efc0ef8cc718a6 0x1cb469f88ad16de)) (q (w 0x21dc46389391136 0x96e3a586fb0a52 0x210c3c78e210f4d 0x24e4708825b05cb) (w 0x314444d88c70e7a 0x33446de830b065a 0x96c6d0828284b7 0x2ba41a081890316)))))) (q (w 0x96e0b7857f054a 0x25f2345c7e1108d 0x14045fb47bf9942 0x874100809917a2) (w 0x8ec1208c8b12de 0x10c44c388de8fc3 0x15d3 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,133604085973038),(4,5030631862444347478090086357909560),(6,1035947771532460059),(7,98967590600851),(8,810742502202146832),(16,7674746346958362910860),(18,13356179593),(25,6124994650490130194503),(27,16617053857904990317674203731435069449),(29,1040449725517127830),(33,465561775529117575924014466722377843097634),(37,126033247002113479417102347),(39,544755279439118145865691332752),(45,114363102093451),(55,1053938531616219271),(59,14362869846),(77,113261375783055),(78,14362787991),(101,8117414157133615882380),(116,16617195862012337906097615151594414103),(130,100065961238662),(132,14020070494803673833564),(133,1121522765751042255),(142,703177750965524787600633831443),(151,14631010459),(152,14228791503),(153,14631002247),(166,8892393607400011210892),(168,1504246261309030414),(171,14362787926),(174,1121502422705283232),(175,2028404388097315963414624241598479),(176,4722848419710847303727),(178,31133049944347491203989521),(192,11806492703663765823505),(203,91819019944070),(204,94018043199622),(205,828762946549137542),(206,124804368777350),(207,1085495617529675945),(208,14905419600110310195234),(212,194621209362531),(215,2089335797133173826439968242941962),(218,13651113095330943262802),(220,7627097171416228316220263823319101),(221,10847144907794660253702),(222,10847144912192706764806),(231,8523413684433464967302),(232,12885680192),(233,1035927981128999046),(234,968388282987135177),(247,1049465169229701254),(254,10994736874783114616842),(258,128654538801323),(259,128654404575370),(278,51680335159311),(286,96218408665131),(301,5030636817228073641828611867541598),(313,11289920813158069854226),(318,103916064104594),(319,133053122248883),(320,133052988022930),(321,11677712430),(336,136355885252793),(342,1116996623853338780),(357,16711917725),(361,8929052894624254124201),(369,511845826933345600091981485138497778163729),(370,86447051503457456257482784),(371,614054529363309102598229131288),(372,2434136759790973803798492227059736),(377,1121521114201645228),(399,15089887047995372142626),(400,128654337220746),(428,14499591248083033849922),(439,16443654324),(441,247614002861602096447494873094),(442,12027736546106405347334),(443,12027736550504451858438),(446,1085481323139809415),(452,8486470663288824971398),(453,4746653365566915461945481910894726),(461,136905372786896),(463,1117024664621293736),(466,544755278406032920444406988938),(474,12175256455500821782538),(475,262471398731836522570574807046),(480,129206979223647),(487,316936528740341710701602275345),(510,109415461452963107158966287),(529,247613398288011824690650169360),(533,132505044336838),(534,1121528814205788361),(535,116562259992721),(541,16174973137),(542,14228791441),(543,132506654941329),(553,12470404365078758055954),(554,12470512451469814947858),(555,130305953980587),(558,968389932053233811),(564,119861130453138),(570,41210489820906806433622178296437850159),(574,16175046864),(588,16711868620),(603,995415928132460742),(612,16617236419400277716548393958296010781),(617,121510733349021),(618,2150183021712667094620374800023562),(619,1121528813198770333),(621,119860257620124),(622,4243165518152533065754),(623,576510785384349713),(625,916150591401302634678472015922),(634,194620672491619),(635,224308023345251),(636,136355079839911),(638,15705358563),(639,16242229475),(640,16242262243),(646,1751936541212762118),(664,2454431560583041301546289728946210),(667,2271889873848535090615370251567138),(668,297137347494716228791800496162),(669,891425031574052344718489354278),(671,16711819409),(675,16712081609),(677,3948013092328505204750),(678,1121528813937164460),(691,1288079526509010976),(699,153825742750172195952898288667683769876514),(703,74961296891865898507026479),(705,13429734148749316948012),(708,8670987641972487217325),(729,1062978720112394410),(748,13724918087124272185396),(752,282276323961615250046836957202),(760,12953321533),(776,28992077918),(781,4464535439940503601184),(783,14351864145614343323654),(784,8486466158039661658246),(785,14499438098204019736582),(786,14315123789751604543522),(787,14942159955973048975366),(788,15089733908562725388294),(789,15089887040847405711394),(790,279806791444627780997826715674),(791,3449143),(792,1914089222441615402),(793,539789008703594854874414841870),(794,3547451),(795,14832853192),(796,14499591230488700059682),(798,3449113),(799,3416349),(800,3547421),(801,12952510521),(805,576504185160417297),(806,3547423),(807,14647165183078376472610),(808,14794739135668052885538),(809,3187043),(810,138851822372180542020913183647253517320198),(811,14647165200672710262850),(812,824241204979908742),(813,3285357),(816,936841092208402572),(817,136902151209143),(819,1117021362126258219),(821,16624574905800796888285198),(822,28411527860064937077555214),(824,316946806048744545341571121166),(826,2271877479334687806636249575604240),(828,282280554095039643588122443794),(831,74960522092586008640290936),(832,136903157612701),(833,14351864157160289263626),(834,16107184152),(836,3547447),(837,41210976791881935280580699381562064934),(838,284382828535036324292290543885481227339552528817029160),(839,74962034594965423569748015),(843,117658281451606),(844,80273610948675),(847,136905372819687),(848,120410483171473),(850,3547457),(851,3318087),(852,16617114724944771795730637837180223498),(853,3318099),(854,14942313105852063088706),(855,869298644012335265),(856,15052993570294320398402),(858,1089951383434608754),(859,3187019),(864,3481935),(865,3514703),(871,1080944184179867760),(873,2810137),(875,3449175),(877,3514711),(879,3383643),(880,2842911),(882,3514715),(884,247616118703174372530829410332),(886,810742502202245148),(887,1396163716999209010),(888,1116972981198831736),(889,549957784193497929607120731413282958934050),(891,3383655),(893,3449191),(894,3481959),(899,3383659),(900,3984978645766543630350),(902,1693423836756598840),(904,277331515939561726010775109666),(905,1053941280395296874),(906,175926222979120),(909,927808048926761015),(910,3481963),(912,14832853207),(913,3416435),(914,3449203),(915,2434178864865653283477311055216692),(917,1288077325875019802),(920,1715973171444654196),(921,508965588073840688),(924,995408229000396939),(925,391846155748876313),(927,12618090917005437362255),(928,70374583222327),(930,4722789856972772868128),(931,3383667),(932,25569525854),(933,28186771550),(934,28455207006),(935,74962034874235885373218976),(936,114363102478407),(940,1035943925054292115),(941,1121529363692978356),(956,80273610948632),(957,16711819471),(962,117658213859361),(970,8486488679886492393677),(971,16712081617),(982,114363101438023),(984,819735405792378934),(986,8486326530506415587462),(988,2842959),(990,927821796849270862),(991,9150670556728430788776),(992,28411490944058791521599502),(993,981864992377716826),(995,264947581521495545993851256846),(997,1288079527045734425),(999,28411823044005510519136270),(1001,172629432877085),(1003,4243165518152532705305),(1007,1630362445917470765),(1008,74962330125702413329678480),(1010,1711438234393477149),(1011,299616854756740847033538379810),(1012,4722911480553876996152),(1019,14942159963120948363279),(1054,1540282755446235158),(1081,864786795631353905),(1082,196819561537603),(1083,196819561537571),(1084,1810641),(1085,113813011112078),(1086,1360113478899417105),(1087,3383583),(1088,2629919),(1089,1445707159580131350),(1090,4722789856971967430685),(1091,157236269940758),(1092,1360113478899441702),(1093,1058459725644292241),(1094,3449209),(1095,36574175471409690399072288),(1096,4464634545524142039088),(1097,73450914556265487358607560),(1098,127007485976711),(1099,1693419988130340967),(1100,126458467762203),(1101,27717009502),(1102,571996609764141094017264181270),(1103,576527280542302264),(1104,38690090808164962095530022),(1105,4464634545523806453830),(1106,3383611),(1107,38689869460746878073749542),(1108,1697913690944749606),(1109,576527279736995896),(1110,544999334170386526),(1111,100615380738099),(1112,9150666051479267770566),(1113,14228791499),(1114,116562125701262),(1115,508965588745044048),(1116,954876934080757899),(1117,1950110317845626894),(1118,806214709224890415),(1119,11142297321521979711530),(1120,4169446089802174029838),(1121,1661854653933240358),(1122,11806425149669892284448),(1123,28723642462),(1124,8043483048054286974990),(1125,3209985700644520198170),(1126,1080949679992610877),(1127,119852807938071),(1128,11585384041230375272471),(1129,157236269940750),(1130,1360145914559586318),(1131,7637848342013284106256),(1132,113812742217870),(1133,74962293200719307437859016),(1134,936862535705477259),(1135,74962293200719307437867208),(1136,1711438234393354269),(1137,16175136973),(1138,13577348635934796931113),(1139,4464621031426389114928),(1140,28411527860067136100843534),(1141,176475643133978),(1142,136905372827879),(1143,132506990739663),(1144,1040449725315334286),(1145,2028466291749516060052333485178886),(1146,1044962122311065775),(1147,38689094508320955268513809),(1148,963850593868234838),(1149,3121473),(1150,8634112159971199967296),(1151,2842939),(1152,3416379),(1153,2580767),(1154,106115489857593),(1155,864771402066083904),(1156,7302553858654636807934968194465862),(1157,2028448957264014187371642338213922),(1158,121510733422799),(1159,1040449725382910154),(1160,136903090479249),(1161,3481903),(1162,1445681871819423758),(1163,120410953343179),(1164,14362984543),(1165,960671696029278924051612762146),(1166,1121528813870096557),(1167,38689869271569852583378966),(1168,2810167),(1169,1292563883072208918),(1170,2810143),(1171,3468379737510031605782),(1172,2547999),(1173,12953493664),(1174,1292596318665228310),(1175,20335034462),(1176,3547439),(1177,34760417753075173089165326),(1178,1040432131183337622),(1179,3416445),(1180,3514655),(1181,127008760193063),(1182,14315123807345938333762),(1183,247607957162471252242194317318),(1184,2213857014314992615446),(1185,3416411),(1186,616566985499175923570521514184),(1187,51681408974880),(1188,1400637078043279374),(1189,16644571265),(1190,1040449725382910094),(1191,1950076232582479886),(1192,2744607),(1193,132505916407953),(1194,117659421892654),(1195,7674777888649368436870),(1196,7822356349788219818144),(1197,391851652635893774),(1198,136351656190009),(1199,113813212414112),(1200,1292624905967648790),(1201,113261375381550),(1202,14631485535),(1203,1044962120432017583),(1204,1040432130981970062),(1205,8929260079443331440723),(1206,1089956879381569597),(1207,1085481321395232934),(1208,136354072559711),(1209,13208413754460270542886),(1210,136353267253343),(1211,136353804124255),(1212,1085495067505434797),(1213,1035923583082487942),(1214,1117025214578606248),(1215,100617059377294),(1216,126454307012635),(1217,576512431497592846),(1218,16174940361),(1219,1974473),(1220,3481969),(1221,4464630041924447559754),(1222,36574175489444982246998072),(1223,1040445877024571527),(1224,1414189110020775962),(1225,136351858475181),(1226,8634058125027579117706),(1227,132506856521900),(1228,1085496165473288361),(1229,14056995480657136648224),(1230,40214015230224041072210711570341658666),(1231,103916265373852),(1232,28413151371721600210911258),(1233,38688024574644483155820570),(1234,3984978658960615907354),(1235,2028404384168011861222355525255174),(1236,36574286205943719886905426),(1237,1360145914492403726),(1238,132505916383377),(1239,1288108114348269600),(1240,34760565381061610834354202),(1241,702640709861343247),(1242,1666398390298755122),(1243,14351922710002759065615),(1244,132506722107501),(1245,120960172171409),(1246,103916131229862),(1247,136352327213111),(1248,869295895233241244),(1249,106115221495964),(1250,36574175430877293685628960),(1251,132505379938511),(1252,16644751565),(1253,14765596832),(1254,1711434386572542012),(1255,119857237147709),(1256,981851245260513335),(1257,4169446096399176540186),(1258,13872528070709923864632),(1259,1292559484488859662),(1260,1666395090623021111),(1261,36572035410388215885144078),(1262,94908720584020615515045938),(1263,3984978658961488429082),(1264,103915594293390),(1265,1414193508939915290),(1266,3984978645767348936730),(1267,3416427),(1268,106115490046121),(1269,132505044328590),(1270,9187527987483609186358),(1271,1558308699096408093),(1272,1085497268072161425),(1273,106115221495969),(1274,1080959577744744497),(1275,1080969473349263407),(1276,13872496541113814605880),(1277,1711429987989159996),(1278,129205501902912),(1279,10551960991960700026902),(1280,1761484),(1281,968389382498779286),(1282,105563585773629),(1283,1558304301049831453),(1284,117661570228375),(1285,936862535235461255),(1286,819750799357165583),(1287,1657386792460615728),(1288,1288077324331466777),(1289,1040449725315760270),(1290,98968060395688),(1291,968389932321726666),(1292,968389382498336903),(1293,14832722120),(1294,16175169743),(1295,120960037953681),(1296,2040012),(1297,1670905838619754552),(1298,66528171769912),(1299,136352328261805),(1300,4722789871818260496410),(1301,12765570287955625000989),(1302,157783945461786),(1303,576508583206928409),(1304,1121523314097201318),(1305,11806492703664302719005),(1306,1441187618644819997),(1307,130307833176236),(1308,1630365194696540234),(1309,16174940265),(1310,13873037025297109098521),(1311,264946977058585738679263903761),(1312,10551929466763308433433),(1313,1288081172622188566),(1314,10470162465),(1315,7674777888649368625296),(1316,132505983910093),(1317,1544765462205054998),(1318,4169387534761486311456),(1319,3468258124926527127566),(1320,4243161012350191083534),(1321,1085494518957400233),(1322,576512431497625622),(1323,7896035226496384778374),(1324,113648177718838762169827384),(1325,576512435457097750),(1326,27918336094),(1327,680113918785617934),(1328,576524531226361948),(1329,14631461015),(1330,576512432705716250),(1331,576512435188637721),(1332,4722789852024635015190),(1333,38690090763120168722120729),(1334,517282369294109227816516188389196844990498),(1335,98967590625448),(1336,13577744960948678787176),(1337,576520132240310301),(1338,114363102478471),(1339,23287824478),(1340,12953321529),(1341,132505044336775),(1342,14765654049),(1343,1950088878576943126),(1344,8486466158589753508040),(1345,8486331036855090659496),(1346,130304208887976),(1347,968387729405624455),(1348,132505916858528),(1349,13208413754460270772294),(1350,950360688727310483),(1351,1040455771153162409),(1352,13208386729564038815782),(1353,8560329705974331457736),(1354,1040455772629491847),(1355,576512433376804890),(1356,117657408552993),(1357,1414189112973738031),(1358,8671005660219488985293),(1359,8671005660219757420744),(1360,9187577558973266985127),(1361,806214708352221210),(1362,190221686366282),(1363,1040453024655999183),(1364,576512433376870426),(1365,12953518141),(1366,14295892128),(1367,1080983767806246939),(1368,1121528814205984976),(1369,455617247536057158073672007694),(1370,4722789864667475001361),(1371,1288072926284955665),(1372,96718234826095207838384153),(1373,1094492920239800467),(1374,13758603409),(1375,111838699131638170830815314),(1376,299615645683329272013247643682),(1377,1032477055560802594234395230234),(1378,4169446095851568209937),(1379,2914918868503589240846),(1380,70730683825120790760251596),(1381,8634058125577939419334),(1382,119858445148206),(1383,1040449725516931207),(1384,1012721393541574235948188811274),(1385,4746653365566915466453483746058440),(1386,2312442300053332916468614301057042),(1387,4722852923312555245597),(1388,106114483224733),(1389,1562799100624347150),(1390,127558852591655),(1391,7626953603620156585099904277733398),(1392,940939013525417476617075908637),(1393,4169446089803314757649),(1394,17780452892580513814275791073520713762),(1395,936862535503962251),(1396,9150670556728431075532),(1397,132506923434157),(1398,114852675747837181495312435),(1399,96217670500491),(1400,1558297154291458130),(1401,1441218408795873321),(1402,15200986399433804357736),(1403,8560329705972183711912),(1404,544999330948579353),(1405,10738180177),(1406,1288077323928805393),(1407,1089971726278901906),(1408,981897978934050843),(1409,74962330121231253187920070),(1410,1441187618040840209),(1411,51681408991274),(1412,1842008533760172038),(1413,190221619183645),(1414,66498742345067554189582476),(1415,118211594076231),(1416,132505110683753),(1417,1441218405574549536),(1418,106114483200145),(1419,106115221397649),(1420,1630361895557636173),(1421,1121530463808970936),(1422,127008761258150),(1423,15200693613226860347424),(1424,132505916833952),(1425,1441222253865271328),(1426,16174973129),(1427,132506654998729),(1428,1666447872617250931),(1429,1540294300318351379),(1430,1121528812595183789),(1431,1121523315976560841),(1432,1044962122311319758),(1433,1085496718383546573),(1434,175926222913568),(1435,1825610005947136739023415943446534),(1436,4722888963654916227154),(1437,4722884453457749270607),(1438,16175128777),(1439,10551960978765352484889),(1440,118211594469399),(1441,1089998115766198441),(1442,1044962122311327951),(1443,1035945575999725770),(1444,13208386729564038815814),(1445,9187564044322335940742),(1446,8523364151436311453843),(1447,1878064824006098994),(1448,123616834470152191827386402),(1449,930969599633468175430514532391),(1450,1288077325875019790),(1451,6368958896100940936211556945182760),(1452,423388397114351648),(1453,819750800968704143),(1454,1121502422705299616),(1455,127006881923177),(1456,1058460275534569670),(1457,1085485721589465289),(1458,1288079527045947424),(1459,614091710584567811828033904790),(1460,8634058129426297249993),(1461,130305081319584),(1462,1085481872359006368),(1463,206716776947813),(1464,113812742193227),(1465,132506990731433),(1466,981902378725490711),(1467,108207753123015370616922210),(1468,66499000698578623949652111),(1469,544759813907237043329574289551),(1470,1040445326933483655),(1471,1630361895557480459),(1472,1040455772629557383),(1473,1044962121035997319),(1474,73148055835488931839885447),(1475,1117024664487215302),(1476,1540294300586926102),(1477,3948013095077217042449),(1478,14020966698481915174944),(1479,117269494144196338226946082),(1480,38688024574640084572438554),(1481,544998781192962080),(1482,544998781192765465),(1483,8929048386624566739079),(1484,14832697501),(1485,11806492703664101392409),(1486,122105197422654854925770786),(1487,819754099772031030),(1488,96218408689799),(1489,14362787863),(1490,932356186829086859),(1491,1053938531616211082),(1492,136905372819688),(1493,1044962122311000233),(1494,132506923434155),(1495,1117013668229972128),(1496,120960171901073),(1497,869295895300276381),(1498,7121294492848293650486),(1499,1414189112973713437),(1500,1288079523354746894),(1501,96218677100583),(1502,7933036814230610911367),(1503,8080601732130087682126),(1504,9150670556728431083723),(1505,614091710584567812377789718711),(1506,1414189110893363247),(1507,1085481323207401670),(1508,12212194965348715659298),(1509,16242204891),(1510,1089998118115131558),(1511,1396179110161997846),(1512,1117025214578606253),(1513,98416425255046),(1514,14020102020550418202669),(1515,69521315270132641979064454),(1516,16616688737389691836617105506075492358),(1517,1040432681274695830),(1518,788210208669253766),(1519,114363102257291),(1520,100949475365900790123339790),(1521,968391031765778567),(1522,1040455773166624934),(1523,69823804979453883109982342),(1524,73148498413213370851410054),(1525,4722789847626051567654),(1526,1396179110161997862),(1527,118211661652110),(1528,247607957051759260403119644678),(1529,1630414677014831202),(1530,73148498413213370851410063),(1531,127008760782983),(1532,1058466322848276625),(1533,1089999768187879590),(1534,1121528813870399654),(1535,172627016982570),(1536,114362834026656),(1537,277328795044833386145847509058),(1538,8634004053787322966044),(1539,1049465171377447046),(1540,8707709978488175976587),(1541,14020102020550821240892),(1542,126458200121478),(1543,13651113095330943262770),(1544,188022327492663),(1545,113259361722383),(1546,13825851438),(1547,16711794783),(1548,12322888959833724805134),(1549,111225898279992691517685777),(1550,4722789847075960176654),(1551,576504186167099414),(1552,968374537145409671),(1553,113260167282715),(1554,131951865233435),(1555,1657386792527921232),(1556,100063209406518),(1557,927847080649941007),(1558,1089970077414260850),(1559,1053946228398932106),(1560,98967791960232),(1561,8523413693231168536710),(1562,1094503917571063974),(1563,8486466149785069477952),(1564,101716571013289),(1565,1085495066498539680),(1566,1117025214511497389),(1567,38689611206324898136449053),(1568,136355080093864),(1569,16175136980),(1570,34156102363155810025086990),(1571,12322906976431257542726),(1572,923341288442667156),(1573,13208332681419566997542),(1574,15906562251),(1575,1089984367642452046),(1577,1089950282781990928),(1578,8486321992267675230262),(1579,121510666272924),(1580,2028466291749516073564784185065478),(1581,136902151053472),(1582,122406174399872410482499590),(1583,11745288327),(1584,75264561576132708304085172),(1585,128655277023401),(1586,13577348635934797389872),(1587,136905372811433),(1588,945869184734249055),(1589,11745443855),(1590,1080992567254687822),(1591,12765628834750780792858),(1592,932346290217803942),(1593,16108036281),(1594,1630362445917470767),(1595,133606435250377),(1596,8597218682273772396691),(1597,1058466322915647630),(1598,113813010899089),(1599,1121502422369714342),(1600,9150670554526656077992),(1601,106115154387104),(1602,986403780873633931),(1603,477900471950717255278740512902),(1604,8892267496166426796200),(1605,11745411211),(1606,1089972277175812262),(1607,9150670531986265071789),(1608,132505177284623),(1609,75264635363083714307678358),(1610,128106460790951),(1611,100059182276625),(1612,14430118095),(1613,120960709157024),(1614,130307832799398),(1615,106115490046133),(1617,11745214503),(1618,73148498417721920294600872),(1619,73148498440240468388593832),(1620,1094501715057696903),(1621,9150670557824788324519),(1622,101167351849095),(1623,15906234534),(1624,133603548414016),(1625,75264635363083714307678375),(1626,16242204843),(1627,9150666051479267508390),(1628,2028399433919380983149711151349784),(1629,828762948898177171),(1630,9187568547373482696854),(1631,9150675058121249792105),(1632,1116991675178483832),(1633,104576031423285595711594522),(1634,8929264567105543921839),(1635,1089988765688963158),(1636,13355924648408021327914),(1637,927837741647061136),(1638,14832820381),(1639,8929273571555952459945),(1641,9150675030637351862389),(1642,124806650757288),(1643,74962256293718160435437736),(1644,98967590600871),(1645,810742502202335366),(1646,1090003059340124272),(1647,1117012564825276509),(1648,1116992770998689846),(1649,136902151209129),(1650,1035945575932575905),(1651,13872496542763753201720),(1652,599232499923529774631753007250),(1653,136899332292742),(1654,132505111470253),(1655,9150512902143969075257),(1656,968375087236792467),(1657,1040432681274720431),(1658,544998783139414076),(1659,16175136975),(1660,14831837208),(1661,15705260147),(1662,14630510616),(1663,13825204248),(1664,316932297315487604913977212942),(1665,1080962878159519856),(1666,927840490828922958),(1667,8486430115490425069607),(1668,14631010331),(1669,10552519480648845754382),(1670,75264524642109965081100456),(1671,15385638485552504651823),(1672,11744403495),(1673,1396146674501828633),(1674,14361747479),(1675,1053942371987087403),(1676,132506856521917),(1677,1035926881885814886),(1678,1089937637928017975),(1679,1053921480796364815),(1680,599232499370023869629037084832),(1681,132506722099345),(1682,28455084126),(1683,1396163716999208998),(1684,3367548648892260790728930442054176270729756678),(1685,1288081174165692441),(1686,96718788444595699669393440),(1687,11806492703664571342873),(1688,1396146123604934675),(1689,1819518574713471015),(1690,91282533493058971835424782),(1691,11806970155047147995184),(1692,136355549028417),(1693,1630365194696540207),(1694,126450682830881),(1695,614091407983714102601770057784),(1697,708172432675113965813150113824),(1698,108203104088588605979025455),(1699,19940793260981850140194676532354359330),(1700,828762948831068275),(1701,222109000056931),(1702,4464639043075850993704),(1703,1288081172622188558),(1704,614091408353108355086780448824),(1705,10847144907794660253719),(1706,1288077324331491353),(1707,1040445877024596103),(1708,129204361478283),(1709,9150639008438275104906),(1710,1914089222441812010),(1711,113811198918795),(1712,8523413693231168536719),(1713,113811198886023),(1714,986402681496150155),(1715,172630506594333),(1716,2596396045687462869207213706395682),(1717,13577312602188029632529),(1718,117658213859355),(1719,9187564044875984593067),(1720,508965588342390826),(1721,16175169681),(1722,11585672299650516713519),(1723,487304456093550977346198510397108112375842),(1724,136353804869832),(1725,1080992560945946667),(1726,3948013102772791779342),(1727,63145347830451359732031829871780257818),(1728,16309207135),(1729,1035948325181448397),(1730,11745443879),(1731,8855364976073895190575),(1732,1288072926284980241),(1733,136905372786895),(1734,85771570864144),(1735,106115490054301),(1736,12953493683),(1737,1049465169229701263),(1738,10884029392041627942946),(1739,136905372696736),(1740,4722884448507866308634),(1741,508958439301832736),(1742,32644945142697762388041754),(1743,16712081640),(1744,127005942538415),(1745,1058460275534569614),(1746,614091408353126425563939930206),(1747,8855139796090580492315),(1748,75264561576132708304052391),(1749,16174940320),(1750,132505111371921),(1751,13651108587333000773682),(1752,16711917787),(1753,128654605910182),(1754,16711393425),(1755,1612380482799722566),(1756,127005875363897),(1757,981883686357368922),(1759,62265435670816832381779990),(1760,8855473044873370263623),(1761,136354072559643),(1762,62264992948959063352541206),(1763,10552465437452847923232),(1764,3947819430396427452430),(1765,4908821026067402602249398892429457),(1766,128649974702103),(1767,614091406618911780414843846750),(1768,1089975026022015142),(1769,86446239531432149898231830),(1770,7707914884910832174155544377737245),(1771,8043649714780571410522),(1772,3800421135784605851662),(1773,69521167673662056447795350),(1774,106115221528717),(1775,1085495066498629805),(1776,132505044230317),(1777,132505111470283),(1778,72846414748459278966325455),(1779,4888640140242243123109022066393238),(1780,75264598469620855723155623),(1781,1022435325195247754),(1782,990912328638873675),(1783,8117553796212875042955),(1784,1049409090042445880),(1785,9150675063618673557560),(1786,9150675044925767794744),(1787,9150666051479267893455),(1788,1089998116370178217),(1789,69519986946915757223903382),(1790,119860592492571),(1791,86446239810655326795202582),(1792,66498041368780108440174737),(1793,132506856513705),(1794,1121531010343166133),(1795,15771320344),(1796,1035937327380496551),(1797,7464521016090145384820854793568272),(1798,1094475326778867880),(1799,9150675059778302517431),(1800,7707914884910832174155544377737276),(1801,10552519480648845754390),(1802,455617247536057158073672007697),(1803,114856808282388700995469372),(1804,190771374735389),(1805,1094490720210043030),(1806,63145348291007674442138442922430759006),(1807,63145348291007674442215004116096057438),(1808,10551960996357739880473),(1809,47831574618137),(1810,8855491076861515391019),(1811,710650126732912641536348774426),(1812,4169446078806990471185),(1813,1117010369292337312),(1814,599235523196890619335517003790),(1815,10552618591730646515744),(1817,544998783139405853),(1818,614091408353108386423331823710),(1819,5030636803022125305162799107801182),(1820,136902151168160),(1821,119856431841313),(1823,1540348726613663766),(1824,86447125308448151752818735),(1826,101712946683998),(1827,1080949679992348697),(1829,1288081172420829206),(1830,74960522110592159805743224),(1831,74960522110592159000231964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218a628cdf10b4d 0x1f4441388450086 0x28946fa86d70d82 0x10ec237874b0e9a) (w 0x2ba43458c510826 0x162c2c385fd094e 0x1f840d58cab0392 0xd1464f82c71862)) (q (w 0x15fc141818b13d2 0x301c2d3468b84b6 0x32b404c842b0862 0x8ec1208c8b0ad6) (w 0x1f864c3854e8ad7 0x295a4f4c4310b4e 0x15a411f80990016 0x36442b581c713d2))) (q (q (w 0x25f4110832b0f7e 0x1a2c1a08cc51386 0x96c0c4818b0506 0x299c3d5425b8afe) (w 0xc9c6a888470f26 0xb1c1a4892b1c6e 0x8ea2b5c25b0696 0x335c0e4868b996a)) (q (w 0xd2c177856b13d3 0x15ae12d857f0506 0x320c141892b1861 0xd24647828294af) (w 0x15fc12d856b14ae 0x1e2c71087a284b7 0x38843d5456b907e 0x1ab2533c8470f26)))) (q (q (q (w 0x28445b4c07883e 0x260c3aa87a505c6 0x1cb438b80ef1c42 0x314646389391136) (w 0x22dc17180a102d1 0x314442087651ada 0x24e444d872d0e2e 0x28463242e3918e)) (q (w 0x4642ba88b702d2 0xb8c3a987750f1a 0x231c49c889b0e2e 0x1bec294887710ea) (w 0x15ac1728a670e96 0x231c49c81890316 0xb8e12d816f0bee 0x335c2e08a5f0589))) (q (q (w 0x9040388da105de 0xa0c0b782e30392 0x165a171c25b0afe 0x262418589fb15f6) (w 0x1cbc39a8349126e 0xb9629485750bda 0xd2a533cad90011 0x8242644afb85c6)) (q (w 0x1e8c3f380090fca 0x175c2ea87c51042 0x17a43f485350a66 0xb1c17582ef0bda) (w 0x1cf43968b6f15f6 0x17e466f44c99136 0x1eac2ba85358fca 0x1cf42fb84c910d6))))) (q (q (q (q (w 0x299a264c25b1136 0xd2c17782eb058e 0x132617184c90fcf 0x824298857b11c1) (w 0x242f685d70baa 0xb1c17582ef0bd2 0x1cf439687a715f6 0x218441287cd1136)) (q (w 0x21bc12d85f710ce 0x2617187e70992 0x30ba264ce470f1d 0x240e483491916) (w 0x15fc14185f705c6 0x32043df400984b6 0x2322171c3451386 0x8fc5b5807102de))) (q (q (w 0xbbc618897d043a 0x36ca3f3c2e305d6 0x265c3df81e983d2 0x299e0c48ad891c3) (w 0xa0c2fc88e10fce 0x96c00485f70afe 0x317c65482c48fcf 0x26257dc1c90482)) (q (w 0xd240548afb12de 0x9042d282070432 0x72464e823b1916 0x17dc2bf87e70506) (w 0x2382004c25b0012 0xa0c1a282e3064e 0x38543b9425b8bee 0x1f9e70a876a8aff)))) (q (q (q (w 0x15fc3f38e151c15 0x5bc0c5889b0e2e 0x314c605876c8aff 0x297c15f47e784aa) (w 0x1dbc133807914bf 0x5bc0c587e709c6 0x1c8c44d873d0afe 0x9543b947e794ba)) (q (w 0xc2c3f3886f0316 0xdca2bfc57f068a 0x1dca3f3c513003e 0x15fc1414c0b82ee) (w 0x37543d1457f8696 0x35c5878514985f 0x323414081ab0576 0xc9c3d24b0f8532))) (q (q (w 0xdca628c7131486 0xf441f9838f0baa 0x15d44fd88b70c0e 0xc943d243738036) (w 0x140c1b98c511486 0x6fc28985151306 0xafc15e80e50356 0x19342418529161e)) (q (w 0x1bec44d873d0c22 0x35da1b9c30b0e96 0x2ce415e84710356 0x15f4279826704d6) (w 0x138c67a86070af6 0x1f344128cdd10ce 0x1bec708837310da 0x29743a5873d0e46)))))) (q (q (q (q (q (w 0x242a1b9c30b1136 0x6ac289852d0a56 0x174458c81f51ba2 0x181c305855b0ba6) (w 0x13cc39e86fd0e3a 0x21ac44d8d250aea 0x20a442e886f10ca 0xc2c1b988710faa)) (q (w 0x15fc1a5834502de 0xfce71a83738012 0x2c6423b85d31215 0x15fe18d87e50c0e) (w 0x14ac2bf8a670f55 0x217441487d50a5a 0x1cf410484f30aea 0x15fe692871d1136))) (q (q (w 0x7c42bf8d850a25 0x13cc37e871d0ab6 0x36946608d250aea 0x21c4437886510d6) (w 0xdcc17582ef07e6 0xd14185868c86e7 0x15d463288e50492 0x17e46a143f38b56)) (q (w 0xfcc1a5816f0316 0x184431a864d054a 0x279c44d873d0e2e 0x107c13143f394ba) (w 0x193c0d086770d5a 0xcac10487e903be 0x11dc29488b707a2 0x181c2eb850913f6)))) (q (q (q (w 0xcb40c485750616 0xafc53185c684c7 0x17e41318277083f 0xd1418586070b92) (w 0x98e2ba8c650696 0x1934725811911a1 0x15fe3c686110c6a 0xc2c2bf81890f49)) (q (w 0xfcc131834b068a 0x1cf437d887510ee 0x14a444d874b0e2e 0x1e8a131c37309fa) (w 0x17e442584c50312 0xd2c1a2830b13f6 0x98c42f889b0e7a 0x17e4425426386e6))) (q (q (w 0x392a1f9c7e5098a 0x1e2c4c0857f91a2 0x6243d3464f8f46 0x1e3c612857e8cef) (w 0x184431a864d0f4e 0xd2c1a2830b0312 0x131c302426384c6 0x1074603457f8baa)) (q (w 0x98c16387e8883b 0xd241938d1a8c0b 0x1cf41f987a30312 0x181442f85751136) (w 0x98c17782eb06e6 0x47c6bf8a9687e7 0xc6c2fc884f098a 0x250c44d873d10ce))))) (q (q (q (q (w 0x299c3d3460594ba 0xbbc1f98d030c0a 0x98e1b9826305d6 0xd2a1f9c5350f55) (w 0x299c66045358312 0x181629a82eb05de 0x15d444d873d07e6 0xdcc131886f10d6)) (q (w 0x6940d1832a84c7 0xafc0728e1286e7 0x14a42fd8345161e 0x193469286fd02de) (w 0xc6c32743f38c22 0x193431a83f30f46 0xfce13180090c22 0x193e6128ab70edd))) (q (q (w 0x33d426285fb109d 0x21b43d3831b0f4e 0x98c1a583f30d1b 0x34fa1f9c2630bee) (w 0x98c34683f3058e 0x5bc0c5864e87e7 0x98c2fb83f28c9f 0xb4e0d282d287e7)) (q (w 0x14d2346c3270689 0x17a1f9c3f31c6a 0xfca030c061074e 0x98a1f9c2630bee) (w 0x1cf430886351c3e 0xfcc52e89431136 0x98c2fb83f30c0a 0x22ec6d38ab284c7)))) (q (q (q (w 0x37dc0c58c130c22 0x10221f9c16f0a02 0xdfc6fb856d09da 0x22ee60988c88c0b) (w 0xfcc2fd818b0c0a 0xa0c0b782630012 0x369c5128e2c87e7 0x304c308864d02d2)) (q (w 0x234612a8c448c0b 0x18162808df70c09 0x102460483e500d9 0x158466a82251426) (w 0xdfc6fb856f0ada 0x62c30285fb1176 0xb1c17582ef0682 0x98c004828307e6))) (q (q (w 0x240c182406d82de 0xfce3458cd6844b 0x98c6fc89e900d9 0x15b608c830480db) (w 0x13b44ab468b8636 0x17e41bf8b670206 0x5bc0c585f91176 0x24131806d0506)) (q (w 0x17046f582c49177 0xbbc66b88e59916 0x1b445d81c91b42 0x1ea2036c2630012) (w 0xd2a45dc79102e2 0x2914302490b80da 0x27a621c8a008c0b 0x267c330c21f0cc2))))))) (q (q (q (q (q (q (w 0x1814531c2ef0692 0x242c163806d04c6 0x2802302c2830012 0x2322559c37f12be) (w 0x17ec5598c13148a 0x30b47198dba961f 0x19841a446ed8dda 0x2c3c17782eb0dda)) (q (w 0x242c14186050bf6 0x181603682630012 0xdfc4dd895f18ad 0x148c15c8b668cc3) (w 0x32da485c37f1786 0x371407282c50b82 0xd247138d0a8b83 0x6ac3194b0f9b4e))) (q (q (w 0x304c5228b0f0b82 0x154448585f914c6 0xa0c1a582ef0936 0x98c00486050bee) (w 0x8644cf45c180da 0x7241a583490476 0x1b6131806d0b82 0x9543b845c18312)) (q (w 0x2b6466a4605944a 0x181411a4633996e 0xb1c17586330356 0x37cc1418df90696) (w 0x2acc60982c7125e 0x1b42e082830696 0x372a302c00904c6 0x2c546fc8347064a)))) (q (q (q (w 0xbac669889e925f 0x181458a892f058e 0x170403682631bf2 0xe7c1ad8ac88c0b) (w 0x17dc5e1890b0aa2 0x375c2a587128aa3 0xbac1a4830b064e 0xbbc2a885f91826)) (q (w 0x98c2fb80090696 0x4a46ce454b8506 0x1db43b3830b0aea 0x152c6c382550692) (w 0xd2c17785510bf2 0xa0c13185f70012 0x152c56c8d028a97 0x152e1a582eb05de))) (q (q (w 0xc946438a150579 0x2d9c1a381030202 0x2c546418bc30aa2 0xebc2f889e48aa3) (w 0x34146dd85750252 0xbac2fc8d030e26 0x320c58a85510696 0x170430285f70a96)) (q (w 0x1b413180090506 0x152e1778da080db 0x98c1f9c1c907e6 0x152c66b88e500da) (w 0x98c004806d0392 0x250c49b8e1e80db 0x5a433386451202 0x46412a807911d2))))) (q (q (q (q (w 0x6240c587ab0ee6 0x1b43f7886f02de 0x12fc4f484ee8aa3 0xd24727811913a6) (w 0x20e404388d10ee6 0x21bc280886b1bee 0x18ca2e0cdf90fde 0x244c70e82350356)) (q (w 0x19244808943126e 0x4a40bb81690c8a 0xbac12a80790f26 0x37e4437834b0ee6) (w 0x15442e085fb10a6 0x1b400482630fde 0x23240b887928c0b 0x1eac3308839010e))) (q (q (w 0x3934036800904c6 0x17042fd86050692 0x98c0048df90aa2 0x20e22a8c06d0fde) (w 0x234420983a7121e 0x95403c88c10e12 0x298c1a545c18aea 0x21ac2e087730316)) (q (w 0x1b43f7886f0bee 0x393400482630aa2 0x1dcc0c583491906 0x15442fb886b0b82) (w 0x21bc13180090fde 0x98c1f9806d80da 0x7242a58cb711ca 0x1b6004826300da)))) (q (q (q (w 0x39415f8b291bb5 0x29743918c131306 0x69466785a684c7 0x98e2e5826287e7) (w 0x2a0c65282990689 0x359c43445519386 0xb1c51285c18f52 0xa0c30886350aa2)) (q (w 0x33a2302c1890aa3 0x98c652843104ea 0x39472089c31506 0x5bc46389391ba6) (w 0x98e30285fb0506 0xbac1778c3d0dd9 0x17ec0c5818904c6 0x98e004806d0c0a))) (q (q (w 0x3482302c2eb1765 0x153c61d86ed05d6 0x320c2a885fb09b6 0x329226dc26300da) (w 0x2b646e78347064a 0x98e1318c8309b6 0x231c03c89391a9d 0x6240c587ab0ee6)) (q (w 0x387c34744db82de 0x2b6433f834a8aa3 0x1b9431a85510c67 0x226c46386110e7a) (w 0x98c3f784db1906 0x32444a68c1284c7 0x146c6ef44db80e2 0xa64222832b092a)))))) (q (q (q (q (q (w 0xb0c13383450b6e 0x39452e8723057e 0x116462145b79306 0x16dc163889e8cc3) (w 0x136c0b785b78b96 0x184431a85c10316 0x19fc2fd8d0a8cff 0x136c0b788c71272)) (q (w 0x175c2f0467f8316 0x47458586090baa 0x1a2c2fd8851098a 0x24044a189370b82) (w 0x4640b486450c7e 0x17063c887a90636 0x1b4131867f0011 0x15422f0c1890506))) (q (q (w 0x19144808943126e 0x1eac26d811902d2 0x17843f781890316 0x1b4131800902de) (w 0x29142db85c08aa3 0x16de24182a509b6 0x842d28223133d 0xd2421f84410696)) (q (w 0x15446fc85b70043 0x88e036800904c6 0x2a8a21fc4d11511 0x39141a382bf0616) (w 0x231c49c816d01ca 0x32446d545b78252 0x16dc21f8dba8b83 0x30b42e08ad90c0a)))) (q (q (q (w 0x37e41118ad90c0a 0x2403682630aa2 0x133c59e83608447 0x8423a443f899a) (w 0x2a2421f84bf054a 0x88c319806d0012 0x98c6fc85510506 0x69417789c08447)) (q (w 0x342c64885a684c7 0x5bc46389391882 0xa0c2fc806d04c6 0x1d5223ac1890446) (w 0x342c03c815b1322 0x24e431a8d431ba6 0x154652288c70c22 0xd2c2d28221133d))) (q (q (w 0xa0c2a883490882 0x1b42fb84750bf2 0x17c454b45518446 0x36ea2dbc1f90252) (w 0x181438985b70bf2 0x11d4641855115b2 0x11d611185f70506 0x19e432e80010379)) (q (w 0x31d2000c1930c72 0x75c00085030a0e 0xc1c11b8213050e 0x15460fc88d51536) (w 0x9cc2c1865b0cf5 0x18240f983d7052a 0x4f409d811d0c16 0xc6c34584c5060e))))) (q (q (q (q (w 0x4762a887a50f1a 0x47442689910f41 0x279c49b89131a12 0x1914324863f1202) (w 0x62c26d811d9a16 0x142c2d58591054a 0xa562fb816f0506 0x24044f389130aa1)) (q (w 0xa521ebc6450c92 0x291408e42958312 0x1644152802109b6 0x17dc701850b0b56) (w 0x862fc82950506 0xc1a08ec12907ad 0xf5e09481f90be2 0x1b0411b893b07fd))) (q (q (w 0xebc1eb86931226 0x5b40728de71a0a 0x7e42e08129023a 0x181466a87131b76) (w 0xa0c14a802115b2 0x11d42858e030bf2 0xa9411185ab0bee 0xe22010c06d0012)) (q (w 0xae45748e0f0cc2 0xb8c64e858b038e 0x98c4be85fd11c2 0xbac0388a5e8447) (w 0x15a4618823f1b22 0x98c4be8223187a 0x5bc004806d0042 0xae617782d2852b)))) (q (q (q (w 0x295a14ac1890529 0xae44be829516d6 0xa560368021044e 0xd8422d847f0b8d) (w 0xadc62085a7073a 0xbbc5e8858b193a 0x17dc12d84fd11c2 0x841138009052a)) (q (w 0x2fdc04c425b80da 0x2d3214accb517ca 0x66404c82b988ce 0xd24054829515f6) (w 0x30c454282190b4a 0x322c2a58da105d6 0x96c0e4823b0482 0x26004806d0042))) (q (q (w 0x8618581f10605 0x159a036c1890c9d 0x322a054c087023a 0x9ec678425b837e) (w 0xb4e0448d58852b 0x2bfa1ebc0ef0f1d 0x20b223ac2c501ae 0x330c40444db94b6)) (q (w 0x31722a5c813101a 0xbea2c1c1a1002e 0xb1406c81bf053e 0x40413d8467052a) (w 0x16de1b58836853f 0x17060c981950b71 0x36ba2f0c2e10f0d 0x16dc4314633889a)))))))) (q (q (q (q (q (q (q (w 0x10222dbcb890916 0x2a3231ccacb1bc6 0x1d645f4464f81ae 0x198661b88088cb7) (w 0xf1233dc9c70811 0xee425e43c58806 0x19fe21a8d648807 0x1a5419d88af0609)) (q (w 0x9c120468f8d46 0x71c00385f915fe 0x1a8e2fc8afe8d2b 0x2882376c4e51081) (w 0x139403b47098772 0x2e0408589188e27 0x24642fc85fb0a02 0x20b23acc965093a))) (q (q (w 0x1d62420c4e109ce 0xdf446d4759893a 0x26721beca7b0862 0x17ec307879f0636) (w 0x104c163898c913f 0x13440c484ef0696 0x20fc42181f9113e 0x1d644bb837d09ca)) (q (w 0x1c4c2fd86ed12aa 0x14045c085f91232 0xdf648c85fb0bf2 0xdf401480270d45) (w 0x13ba1bec695000e 0x2242351c4d10312 0x2fd4205489f8aea 0x1c50084250772)))) (q (q (q (w 0xdf408183810bf2 0x22be0e38d628703 0x94c44843818702 0x20cc41a8c4f0aea) (w 0x139c418489189ce 0x313c6c3889e9183 0x287c2738833106a 0x1d644ba889103a2)) (q (w 0x1e0a448c9631182 0x2e5c448489f82f2 0x1c1c08a01099e 0xe062fc837d0206) (w 0x2e5a448c4e71069 0x310447148c9800e 0x17e40038aff0386 0xdf40818a010eb2))) (q (q (w 0x118c5fd43818702 0xe040e68acf070a 0x25941bec5fb06fa 0x954684862c8703) (w 0x213c42687a10ece 0x1384425438589c2 0x40c70d8a188c5b 0xa45f747598702)) (q (w 0xe040818a190eb2 0x2f8c0038a1908da 0xe04081837d1082 0x213c473884c86fb) (w 0x11b60038b848703 0x17142918c730581 0x139c3de45c597ca 0x1ef627087c28eb3))))) (q (q (q (q (w 0x38a2468c4e1109d 0x21343f187671a12 0x4c420447e389c2 0x103a472c4970926) (w 0x273c3f148e780ae 0x1f8e0c4818b09c2 0x1ef424988dd1401 0x3264420837d0202)) (q (w 0x23a62fc89651082 0x1f8c27784d90709 0x280a1c2cacd11a2 0x1f8e212813108b6) (w 0x171c24e84970541 0x9ec2338295852a 0x1ed41de8ae68543 0x116e22d85c306c2))) (q (q (w 0x21cc17084e10701 0x24c045838503a2 0xef44b88cfd081a 0x1ef422d8a03093a) (w 0x1f8c2fb84fd0542 0x126c1be862d11a2 0x21042fc896511d2 0x139447c43818bf2)) (q (w 0x116e272883e870b 0x280a2e1c4e51085 0x179222ec49b08ba 0x14a43078743111a) (w 0x20fe27088508fc7 0x23a6468862d1316 0x42247cc4e11099 0x139c41b41098fc6)))) (q (q (q (w 0x24be27388329217 0x12744ba85cb1351 0x4262e581089277 0x1cd45a3898914e1) (w 0x183c4c58897074e 0x331c42285290aea 0x170c376897709ca 0x17ec1c0891908b6)) (q (w 0xb1c0d588a088b7 0x196406a82bf058a 0xd8c24784bd00a6 0xee420688e50812) (w 0x1cd61be860f1402 0x1cd23d6c7ad1145 0x1cd624b81310a52 0x58c51c80eb166d))) (q (q (w 0x1bfc37c864d13ce 0x6ac4ef851703f6 0x3543d582c50636 0x14c37880b70256) (w 0xd8c24784bd0226 0x1034472840900e2 0x13bc1e583b902de 0x15d40988a0109e6)) (q (w 0x1f5441488710f26 0x129c1be873510d6 0x18dc24b83ef0bf6 0x22a42f444a78936) (w 0xafc16282c70356 0x2dec029865901aa 0x10244728363091e 0x183c50083b9081a)))))) (q (q (q (q (q (w 0x13cc31b813106fa 0x21bc4338cdd10da 0x126c24b85fb094e 0x30bc39882be894f) (w 0x14c32c812b01aa 0x1024472848f16f6 0x183c50083b9081a 0x218c2e585fb06fa)) (q (w 0x219431b81310702 0xe0424b849b094e 0xc6c3ce44a788b6 0xfd41d384bd177e) (w 0x24ec451898b088a 0x12fc30385cb09e6 0x172c08485750fc6 0x2244497890b12ea))) (q (q (w 0x183c22d84a71182 0xfd62fd838106fa 0x305c1fa849d0216 0x4043de43f587ea) (w 0x25941be88dd092a 0x2d8447c445b9082 0x2594222848f036a 0x2e4c0e841b59082)) (q (w 0x25c2c4800f05de 0x129e00582c706fa 0x31f40e8888f1599 0x2bfc20684a70316) (w 0xb141dd82c7052e 0x13cc0d588f90586 0xd8c24988a312e6 0x1bdc3a381b508b6)))) (q (q (q (w 0x5bc2e585e50e5a 0x125c500813109de 0x21044b284ff0c1e 0x23443168529107e) (w 0x129a0dac3f50702 0x9414b80b5148a 0x25cc0d582c3058a 0x16cc37b80550332)) (q (w 0x1034472872d06c6 0x257c26c83e707d2 0x13ac5008a1b0bca 0x14a41be860f09d2) (w 0x12fc08488f90b96 0x234431684ff036a 0x2594420849b107e 0x25c2012c3f50702))) (q (q (w 0xfd44b28025093a 0x33941e08bc0804b 0x259421887951442 0x13bc4c2863680ab) (w 0x9402a89650862 0x16941f388de80ab 0x1ed20dac63906f2 0x196406a838191c2)) (q (w 0x123c2c58b7b00a6 0x10ac20688e50b4a 0x126c46f88db099e 0x94218837d093a) (w 0x37ea1e0c5fb00aa 0xfca1fac27704c6 0xfd42fe43f385de 0xa841f943f58f6a))))) (q (q (q (q (w 0xfd404987bd0f7e 0x161427e858b0312 0x239420683e709de 0x127421885a507ba) (w 0xdf41e080251402 0x53c0c642a180aa 0xca4071805b0116 0xdf413d82770f7a)) (q (w 0x288c60743f389de 0x99c1f9883f0b96 0x33f40e882e10c1e 0x103447282a10702) (w 0xf9c1ee83eb11f2 0x25c42d285850b16 0x10c424e84971402 0xdf43168055004a))) (q (q (w 0xa8648c80558782 0x58a1c0c10117ad 0x1e7461189911206 0x12444708be88783) (w 0x139c1e043f3990a 0x24bc0b7818b1826 0x2e5448543f580aa 0x88c1fa896288b7)) (q (w 0xe24072845b03a2 0x941f984bb025a 0xe043ac8a0112ea 0x17e467f816f06fa) (w 0x162c15080551082 0x13bc50085a50b0a 0x1c841508025093a 0x15615080551082)))) (q (q (q (w 0x20b43ce84c50fc9 0x10dc50082a08447 0x2792012c02500aa 0x13946b6879f0636) (w 0x62466b895500ab 0x12f41d387131bf2 0x12940838479019e 0x170c2ba896506fa)) (q (w 0x9448c8b8706f6 0xf0c02d84bc8543 0x1540c4871280b7 0x62c3894055874e) (w 0x25c02a840c87e7 0x1561f9891912aa 0x1545ed8a8f19ad 0xdec1508d7900b6))) (q (q (w 0x14043768b870aea 0x170c1be85fb0bf2 0x13bc4b28919004a 0x94c1898d008543) (w 0x6ac0e481d112aa 0x193c16282c705e2 0x183c23580d301ae 0x944b285f900e2)) (q (w 0x2314129891487e7 0xb1c178895503a2 0xb1415f81ab0392 0x12f41c280cf01aa) (w 0x5bc1be83f300b6 0x103403884a109de 0x944b28a210772 0x2a9c2e182a11232))))))) (q (q (q (q (q (q (w 0xa86012891912ca 0x1541f9c5730b49 0x2c9c6bc805b0dda 0x9415084ef0bf6) (w 0x1561be891912ca 0x1540e4896f174d 0x17ec5938d7900b6 0xa8448c8965004a)) (q (w 0x10fc15080250736 0x15601289650542 0x14040ce8deb1575 0xa846f288b08543) (w 0x126c50083b916c2 0xdfc2078057093a 0x154012837d121e 0x1e746c38dc88543))) (q (q (w 0x304c49784e71846 0x118c2478b0287eb 0xfd466b8c1488c7 0x62c2fc85011bf2) (w 0x129e15080250312 0xb842fc8b931215 0x5bc4ba84a703a2 0x17ec1508cff09de)) (q (w 0x15424e80550e42 0x88e6368222894f 0x129e15084a71081 0x7c42d283eb00bd) (w 0x179439b8931046e 0x3214247851d0a4e 0xefc24e89750c1e 0x129c01280551402)))) (q (q (q (w 0x1e7202fc2a11082 0x146c2d343bf8d16 0x304c02f84bb18d2 0x6ac0e489630136) (w 0x242c2e5800b15fe 0x7440c585fb0a02 0x5bc67f897508b6 0x1545448841093a)) (q (w 0x17e25380250542 0xb1413a8ced001d 0x119463485a70a36 0xdf4500805f0eb2) (w 0x17ec2808a5300aa 0x129c01282a11082 0x7e4498823680bf 0x17944b187371826))) (q (q (w 0x149429381ab0392 0x62c02f84930a3a 0x24bc2808af903a2 0x2a240b7860f0bf6) (w 0x129c01285cb19fe 0x15424e89751082 0x21042fc82a11216 0x129c420843f0542)) (q (w 0x246202ac0250542 0x15421884371402 0xa86276805480bf 0x21041fa84e7177d) (w 0x23d46398bda87d7 0x124c25e83eb182a 0x118c5c388b3087a 0xa844e5849d092e))))) (q (q (q (q (w 0x15401285fb0a02 0xdf4420891900be 0x15427488410bf2 0xfae22c81308543) (w 0xfd602a8c990541 0x1d9222dc8c3141d 0x118e2e1825509ca 0x116e23181f908b5)) (q (w 0x25a457f89550356 0xdf40058059020e 0xa842198413004a 0x118e02f85c300aa) (w 0x6ac0e4845b12a9 0xe1406780d5058a 0x101420084bd08c6 0xdf43bd8b8708f2))) (q (q (w 0x259421980250826 0x154098805f0b86 0x17ec37685010542 0x152012c3f512ca) (w 0x3602012c02509d2 0x2d0a012c02507ea 0x26443cc4055951e 0x9427387f480bf)) (q (w 0x1a240768bce81ab 0x33fc16a85e90e6e 0x183c24e89750b96 0x35648580d51232) (w 0xa86307899b0c0d 0x1e644d288e10fb1 0x1ec43fe84f30256 0x44c2fd80250ffe)))) (q (q (q (w 0xe164ed878a86fb 0xb1c4df818905c5 0x303c076878c85c7 0x1cb43448747179e) (w 0xe1417185e90e6e 0x183c2e5837d04de 0x44c038816f0bf6 0x3b44a48bce86fb)) (q (w 0xdf4402879305c6 0x1c40b785fb004a 0x7d429842e38226 0x2234183857f0bda) (w 0x191c18d8901126e 0x58c13487a90c8a 0xb5407689db0256 0x21a440188710d6a))) (q (q (w 0x218c3c888270fa2 0x17ec012860f05c6 0x12f4089807102de 0x103453d84ef00b6) (w 0x162c1e5848f01aa 0x10242d288df0ae6 0x17ec06a8917121e 0x1df20b1c49b093a)) (q (w 0xc4c57c82a105a2 0x8844c9834503a2 0xa8601285730b1a 0x1ac0c689931bb9) (w 0x28041f6813f014a 0x9448b840d097a 0x16e02d849d09de 0x13bc0b785cb0542)))))) (q (q (q (q (q (w 0x12742fd80d502c6 0x74c64e87ee814b 0xd8c08981a31362 0x29d420484bd0b1a) (w 0x2194435891700b6 0x37dc01280a5100a 0x17ec28080d502c6 0x44c4a7405b893a)) (q (w 0x103425e873700e2 0x245c16a80ed0bda 0x1e4465f880310e2 0x354012860f10da) (w 0x3546fb805b093a 0x58c24e85fb0a02 0x285a02dc4ef02de 0x16e06a805b0972))) (q (q (w 0x16c052c4e502ad 0x3264052405b804a 0x16e06a802500b6 0x29206ac0cf0979) (w 0x13843fc40a5804a 0x9bc6074025804a 0x1cb43a38de50c5a 0x183c67e82d50bd2)) (q (w 0x172c012884112ca 0x16c47c883f12e2 0x21043d688e8827f 0x18b427988d10b96) (w 0x259409f8df7107e 0x16c47c89711082 0x2d4c607413f8a02 0x1bdc3a3888d0a26)))) (q (q (q (w 0x13cc2cb87170e32 0x37dc2ba862d0a52 0x4fc209843111a2 0x259430788f90a02) (w 0x25c42e580251082 0x280209fc05b107e 0x161450041638776 0x58c48742a18b4a)) (q (w 0xfb42b4823a85c7 0x2be40e8818900d6 0x25cc0d584ef02de 0x1cb437b840906c6) (w 0x24c2c4888b112e 0x25cc0d98acd081a 0x1cb41b186f71402 0x58c44b8cfd0812))) (q (q (w 0x13fc420802512ca 0xa8446882e30c5a 0x25c42e5884112ca 0x1ae02d813f107e) (w 0x1ac2128a0112c9 0x259424e805b1082 0x1ae2fc805b80b6 0x1ac4b28de51081)) (q (w 0x6cc51d88a0827f 0x33f416a860f159a 0x18b44b888e1004a 0x18e42d283630b16) (w 0x12745008841027e 0x2b7a09fc06b12ca 0x1c2c0728689111a 0x16fc51c803b0e1e))))) (q (q (q (q (w 0xdfc5c383a709e2 0xfb21bec60f121e 0x2f7c64e823b0642 0x25cc0d581b30006) (w 0xaca190c40906c6 0x1ef40d584671682 0x8fc04a823b080e 0x15740f881f90006)) (q (w 0x1c1c19083a7077a 0x1cdc39686890dee 0x15d41be862d13f2 0x16c420813f11a2) (w 0xb54500849b11f2 0x259424e897119fa 0x210464c806b004a 0x16c2fb806b12ca))) (q (q (w 0x1ae052872100b7 0x29648783db1591 0x259402d8431036a 0x18b209fc06b1082) (w 0x4fc4688df70212 0x25c425f88f90a02 0x16c4b28841107e 0x2924500410980d6)) (q (w 0x210402d89650862 0x1a2468941b580d6 0x225c67c873705aa 0x9bc035802500b6) (w 0x234431685cb004a 0x6d44b882e300d6 0x20fc4b288410212 0x42602d84e900d6)))) (q (q (q (w 0xb944fd831303a1 0x18b44fc872f126e 0x286c67c890f05aa 0x210425f860f09d6) (w 0x23e44b28971004a 0x1ac02d813f11a2 0x1ac420896516d2 0x422012c05b09d2)) (q (w 0x259424e80250bee 0x60c3c7402580d6 0x2c04183405b8ede 0x42619189fa80d7) (w 0x43c08880dd006d 0x17e02f87fe806f 0x343206ec53d1661 0xf24208413f98ce))) (q (q (w 0xd2c15683488307 0x23346bd8a96836b 0x34e411f828304a6 0x9444d41d1804a) (w 0xb8e4df87f0855b 0x1a6c172c6170675 0x2132190c307114a 0x24dc4a184af1c2e)) (q (w 0x184c2f34323804a 0xe1664e85a486fb 0x142436681df0ca1 0x115459a8b8d0416) (w 0x64c19d860908e6 0x185461f40c7818e 0x203440988090aea 0xfb601288150f36))))))))) (q (q (q (q (q (q (q (q (w 0xc1c19180c70609 0x24dc48083130c2e 0x31e322887f0d36 0xc8e0128d091a16) (w 0xfd6309861510dd 0x20d2200c0250012 0x30fa111c2230c2a 0x1e343c187870aea)) (q (w 0x101e01281710992 0x941fa87490445 0x260c03d87668447 0x203222dc02514b6) (w 0x116c26d44638252 0x94578445b804a 0x231a239c8870dc2 0xc940ae44a7804a))) (q (q (w 0x12ee2f889fa82bb 0x1a7436f89371afd 0x2c041908b230d36 0x20e43c18b9905c2) (w 0x127424d83130c2e 0x12fc419882d1012 0x944a344db804a 0x11f6274847c89c3)) (q (w 0x1e843f288fb1645 0x2e644a5857505c2 0x213c40688530f0e 0x7c40e884e089cb) (w 0xc4c19189a100e2 0x941d783ed0252 0x12fc27284bf1732 0xa7c011865883a3)))) (q (q (q (w 0x1ffc12180af0e72 0xa0c3b681f101ca 0x1ec1908e131a56 0x1e940638071010e) (w 0xc8c17083e9025e 0x28045cc8d090626 0x744409886b0f1a 0x13a424e849b09d6)) (q (w 0x17dc2d584bf0906 0x17dc26d847d004a 0x2be0128a768047 0x1e82063cb9907d9) (w 0x5c43bf41d182ea 0x5e43ba42438f36 0x34e45cc8407053f 0x11f424e849b018e))) (q (q (w 0x2682011c5f70046 0x31e012811f0636 0xfd40574321875e 0x1e842ba8a72815f) (w 0x31bc01283f5109e 0x296a057cd09015e 0xfd420087ff01da 0x88c057884d0f1a)) (q (w 0x127424d8b99004a 0x8c2fb847d097e 0x2bc20387a48047 0x126c5cc822307ea) (w 0x8c23e84bf093a 0xb5444e40238bee 0x34bc0768882815f 0x6cc60e4223804a))))) (q (q (q (q (w 0x5e43a94323804a 0x185c40a43e982f6 0x62434043ed8c2a 0xa7e0ba829e880f) (w 0x1d8a26dc3af1471 0x59a272c80902f6 0x1892273c0251246 0x233440a44ff85b2)) (q (w 0x162608d8a3e8aff 0x90a2dfc4f109b5 0x2b6c5854243853e 0x1e740b88782853f) (w 0x179e30b880c8b87 0x944338aaf0f8d 0x1dac0d9875c8bd3 0x72e0e58ba08c1f))) (q (q (w 0x8ca316c1c11461 0x5ec55b46399826 0x1a76012874a8ca3 0x1b36012892313fd) (w 0x28a230dc0250c35 0x4040cc46df804a 0x268a0ccc2c51842 0x2f6c16282c704ce)) (q (w 0x940b346ed8392 0x5ae012816a82cf 0x5a2243c025090d 0x940b64169804a) (w 0x12c601284b082db 0x12b2257c025095d 0x9424544ad804a 0x1236012848c8917)))) (q (q (q (w 0x12ca244c0250911 0x941fd44b3804a 0xfe601283f887f7 0x260a1ffc02507fd) (w 0x9433646f7804a 0x1be60128a248cdb 0x29a237fc0251485 0x945354707804a)) (q (w 0x184601286108e17 0x1d32389c02514b9 0x945324719804a 0x1cbe0128a548e43) (w 0x2b82398c0251585 0x9456b4735804a 0xa0e01282828e73 0x28aa3a3c025160d))) (q (q (w 0x9445b4749804a 0x1d3601288a68e97 0x22123acc0251671 0x9445647ad804a) (w 0x1ed60128b3e8f63 0x33d23dec02514c1 0x9455447c7804a 0x1f960128d2a8fc7)) (q (w 0x35c241fc0251a49 0x946bf4841804a 0x58601281609107 0x366a399c0250e65) (w 0x943a24885804a 0x222e0128d688e8b 0x2faa447c025149d 0x941164891804a)))))) (q (q (q (q (q (w 0x226e0128a96845b 0x23da41ec0251079 0x9455a489d804a 0x228e0128b589143) (w 0x1f3a452c0251389 0x9452647cf804a 0x22a60128d98914f 0x1fa2456c0251aa1)) (q (w 0x946f947e9804a 0x1f0601287c09167 0x374a45bc0251c25 0x942b548c1804a) (w 0x230e0128e4a8ad7 0x22aa462c02514ad 0x946df48ab804a 0x23360128dfe918f))) (q (q (w 0x22468c0251c7d 0x942a54009804a 0x16de01285b68a97 0x296a46ec025124d) (w 0xf745694025804a 0x237e21885a51502 0x1f2c1d386e10961 0x238608d88451502)) (q (w 0x10c424e89451441 0xd8c038895a91cb 0xf7420488e9881a 0x238247bc16f0862) (w 0x21440c487a9098a 0x1e4447b8ab10f2a 0x127451084ef108a 0x205a3cac43111ca)))) (q (q (q (w 0x1e5625187950c2e 0x140246ec0ef11b9 0x218c29e851d1752 0x1ec4ad816506c6) (w 0x1e5441b818b0ee2 0x185c40b879101de 0x127442241658232 0x1e540b781648f2b)) (q (w 0x57461641659b56 0x1ea40c48c5b15b2 0x1e5c30b881702ca 0x152417b875a82bb) (w 0x1b6c2454165834a 0x1e5e30b880a8f2b 0x12742188709168d 0x2396525848891c3))) (q (q (w 0xd1247bc6170efd 0x185c408427d84fa 0xafc13389dc91f3 0x11cc37380e50c6a) (w 0x1e7c262831b1616 0x2c84178816f0312 0x1692239c1571076 0x198c373c4ed0442)) (q (w 0x107a41dc2f10696 0x17d42a4883b1c1a 0xa47dc5f905e2 0x17dc2fc83851182) (w 0x28845908a1f02de 0x19342fa8c790876 0x11a45d184890dba 0x17dc27e88fb0b8e))))) (q (q (q (q (w 0x127425185f908e6 0x11a627685a68007 0xc485c5f31642 0x24562fc88c08007) (w 0xa0c6c88c890689 0x122436e864d122a 0x5bc276818b1746 0x242c2fa85490696)) (q (w 0x17e424e84730006 0xe2fb84fd11f6 0x169413c82210655 0x13b40c4827d068a) (w 0x11142e3890b0696 0x17dc27e88fb0006 0x10c466a80dc8007 0x11a417a84ef1876))) (q (q (w 0xc29e8b1b1c06 0x310a001c5f7093a 0x131406342798be6 0x1b743268b64818f) (w 0x9f60b780f10916 0x107c13b8b2d1429 0x17d42a4827d0fe2 0x12743cb866104f2)) (q (w 0x185c3bf843b0bce 0x7e445f427989fa 0x128c46f827884fb 0x14f46214279893a) (w 0x2c842fc85f704f2 0x25e451040038006 0x17bc2fb89970876 0x185c40440038006)))) (q (q (q (w 0x574250800284f3 0x11ce0bb875e8007 0x202247dc2410505 0x31c19083a71502) (w 0x14540388bba818f 0x1b8c36086fd07fe 0xa0c33083af18de 0x47c06381f103f2)) (q (w 0x9e447c88130f36 0x14562fb8812818f 0x149c2f385f7018d 0x12fc5cc8b470b42) (w 0x2ac42518a1b02ba 0x185c0018a2107ce 0x31e00184e9093a 0x5760d18a370b51))) (q (q (w 0x31e0018db1018d 0xd2a1e0c3c11065 0x31c2d385a98be6 0xe00184e909d6) (w 0x1e8c42f81f90e75 0xa40e946e38f16 0x1b74326816a91f3 0xf04371836b0916)) (q (w 0xd146098ba30616 0x13bc2f9816f0312 0x18dc621843b143e 0x127447081571442) (w 0x140409f85470942 0xa0c00185ab0bf6 0x37465386628783 0x16ac2fd850102ca))))))) (q (q (q (q (q (q (w 0xf061e082f10006 0xf04371cd8b11c1 0x31e406a43c1893a 0xafc2c7810707ba) (w 0x13b427582990b4a 0x3744618899700de 0xbc4331883b0696 0x35624e81650bf6)) (q (w 0xe142d184ed0b51 0x10ec59645a9993a 0x3542d481d300de 0x16ac0b285fb0942) (w 0x367a037c3c10006 0x1be03780d58a7a 0x59617b82f51861 0xf0611d8d93047d))) (q (q (w 0xd842d285850bf9 0x1bc2a384a109da 0xc1c2ff84ae80df 0xc2d5806e8b53) (w 0x20ee30a8d0280df 0xa7a485c2f705ea 0x213c3d38843089a 0x6ac29d429f8c2a)) (q (w 0x245e03d816a922b 0x16742cd82170a71 0x234c4408b229233 0x249e6d082829247) (w 0x24be696833b058e 0xb0c49dc0e5122d 0x19c438f81ab0c9a 0x5a2338c0871836)))) (q (q (q (w 0x60608c81811102 0x33c238fc08b081d 0x25440a8427584ea 0x251e1308770928b) (w 0x5aa4a4c11902d1 0x2c083494d93ae 0x7645ec4107800a 0x8cc05e8045003a)) (q (w 0x24c40b58169046a 0xea05ec28d0c9a 0x2f419e494f88ca 0x59a05ec6a5067e) (w 0x2e6073810f0172 0x2b24a8c1ed1859 0x5bc1a440ad8282 0x2b40f58c2c8283))) (q (q (w 0x2b60b78141064a 0x3643a080330d69 0xc94616827f03ce 0x52470080650156) (w 0x13bc21e848108f2 0x244018a01108a 0x5bc51088710c32 0x4a40b64033957a)) (q (w 0x50625389390157 0x2e640f5c3a30165 0x264c056803309d2 0x280430c8009013a) (w 0x2af40b78a2110e2 0x2cc1d18e2a8067 0x2804019886d0882 0xce55e816f1442))))) (q (q (q (q (w 0xd22056c4411b55 0xe8c059c0b5028a 0x28845008e2b09de 0x184205acabd02de) (w 0x13a60b681458c9a 0x21e424081490226 0x1c405a843d014e 0x1e4442280ef0066)) (q (w 0x2804056886d0c32 0x5bc55e8a2110e2 0xcc0b7834a8067 0xcc0bb87708067) (w 0x29b2019c8bb0f22 0x184415686a50e7a 0x1c4a053c6170626 0x2c57740b5926e))) (q (q (w 0x22ee35286108d6b 0x1e424aac1f11135 0xce019881702f2 0xf124b1c1f90e41) (w 0x95443e43c587b2 0x25965c4880c90fb 0x1dfa4b4c0ef0efd 0x250c259497182ee)) (q (w 0x1ee63dc83fa92eb 0x2dda4bbc07b0ebd 0x72429249798862 0x260e22686de8a4b) (w 0x232e13781191195 0x12ca4c2c44d0965 0x23a421546e18dc2 0x1e6c0c3897691d3)))) (q (q (q (w 0x12b425f84c509de 0x250c22684371266 0x2a7c13c873f0daa 0x14f440884a30942) (w 0x17ec2f386171752 0x1e5c51083ed018e 0x16a2499c94b093a 0xe9c2d981f10252)) (q (w 0x1b5431a89431266 0x2a7c13c873f0dba 0x179c29e844d1022 0x31c2fd8ba90b0a) (w 0x12743cb84a10946 0x185c1f6894b1442 0x14f45a488108b53 0x103c2d383630a4e))) (q (q (w 0x294448b80711012 0x1a0455e816f0ebe 0x193437e87cb0f36 0x3bc5c486dd0db2) (w 0x23dc24e8797018e 0xfb44a58a21086e 0x16ce30b85a91026 0x1b5621b83b911d1)) (q (w 0x1ec3cd8abd0ebd 0x198446e895b0232 0x1e5c36a827901ba 0x140430b88f7093a) (w 0x5bc06385ab0b52 0x16cc2f3863709de 0x252c51084370946 0x8d414140c787da)))))) (q (q (q (q (q (w 0x1ec4a2891681bb 0xd845588a9c84f3 0xa0a1f6c42d138e 0xe9c4c2442d8476) (w 0x16ce49284888b53 0x12ca2f3c6e518dd 0x84418346d58252 0x257417146d9842e)) (q (w 0x1cfe13788e485c7 0x20045ed85f311e9 0x5e4520479790c2 0x122462c83fa8f97) (w 0xdb41b286d70d82 0x5ac13c86470c92 0x23d414148e580f6 0x23de21d85a091d3))) (q (q (w 0x249609486e111a5 0x1bda499c2ad163d 0x1c4120494580e2 0x22ee45d833a9297) (w 0x60a4bbc07113c1 0x60e5a58031000a 0x262e2da87250d39 0x1c5a111c1790445)) (q (w 0x14724c6c59d055a 0x14424cdca93072a 0x3bc3c1499d86d2 0x268e67788089343) (w 0x28424d2c0ef0911 0x1b6c24649a982f2 0x26fe05a86069363 0x1b0c0b6848507fd)))) (q (q (q (w 0x271612989329383 0x2624e7cb4f0e25 0x275e4bf81bf1916 0x5b2302c1890c09) (w 0xfdc24649db810e 0x192a1fbc4b302da 0x1b0438c464b82e6 0x277e50482c293bb)) (q (w 0x1e124f2c4350b49 0x18c438c46978d2e 0x1a5e34b8a988c63 0xe1a3c2c5410b4d) (w 0x1c7438c402b8056 0x15d430a89be870f 0x8fc47c823a937f 0x78e0f1853691f3))) (q (q (w 0x90429083950055 0xae2a081c10f0a 0x18c21cac2ad0e59 0x5140b44521875e) (w 0x18c61d784b28a6f 0x1e6205ac0b50c15 0x62c0c4875d1b12 0x389411b49e982de)) (q (w 0xf341da49f9846a 0x280e545881093ff 0x10400b81f5134d 0x24e43978169060e) (w 0x28263898901094e 0x201430c89d50ff9 0x283e3968a3c93ab 0x105620b84150d61))))) (q (q (q (q (w 0x285e08f83111135 0xdac50cc795094d 0x289613084e09447 0x541098291134d) (w 0xcfc05c810f03c2 0x2d200ac16b0222 0x172c3de40b58626 0x95c12e84fe8173)) (q (w 0x286a087c33d0676 0x103420781e1872e 0x27840f38a6e8427 0x8fc120834b1256) (w 0x31c04387eb0692 0x784277429180e2 0xa4441a840d081e 0x12741fa41e180e2))) (q (q (w 0x23741cbc8430523 0x20d42078363184a 0x6243b7878f00f6 0x104c0f0816f0316) (w 0xfd20f0c071018e 0x128c1fa44ff8d02 0xd8c4ad47bd8c6e 0x28843c784c912be)) (q (w 0x13fc148884307ea 0x17a42fb886c89ff 0x1ef442784c9053e 0x13fc41a87a709de) (w 0xa7e241841303c2 0xfd414f84130d01 0x13fe1a580c6853f 0x210a2f4c44d0e7d)))) (q (q (q (w 0x200214fc291053e 0x11c409c473f858a 0xc6c09e47bd81be 0x6243d3816f0fd7) (w 0x7ec43349a7818e 0x269c262884f0bf6 0x6243d38063022e 0x12c063818b0ede)) (q (w 0x18c0b486450c7e 0x1dbc0b781e1022e 0xa7c0c487a70316 0xe3c4ad404b818e) (w 0x436077810c934f 0x131c06f831b0275 0x1e3c0c487a71453 0x5bc0b486450c7e))) (q (q (w 0x210a515c0c703c2 0x17fc09b4a31893a 0x36c08680a30272 0x2b1c1cb836d0c3e) (w 0xd6449e86c90842 0x1dbc42c87cd104a 0x1e3c0c487a70316 0x18f4322863f0096)) (q (w 0x7840b781690c8e 0x12e14f8a2b018e 0x1faa051c9a71461 0x28c02583d107a6) (w 0x7840b486450c7e 0x1e3c0c487a702de 0x12e1fa80c7053e 0x195c01a80df0219)))))))) (q (q (q (q (q (q (w 0x36e36386cb0c3e 0xa7c0c48c250095 0x624612404b818e 0x28c206fc0c7053e) (w 0xfd43c783f111ba 0xa7c0b780df0096 0x36c2278b0a821b 0x27fc51889a70842)) (q (w 0x21643e68825021a 0x6243d3818b0ede 0x12c1e683f50f1e 0x191c31e86451286) (w 0x7840b780df02d2 0x195a06dc0c7053e 0x216441284191452 0x5a4322863f0f4e))) (q (q (w 0x28c210410d83c2 0x1ae435b86c7021a 0x1e3c0c4818b0ede 0x37c02583cd07ea) (w 0x31c14f81e102de 0x300c3de84888147 0xa4442180ef134e 0xf343c78859104a)) (q (w 0x1b5c322863f0096 0x5bc06f81690c8e 0x28c06d806303c2 0x62c3b781890f4e) (w 0x219a031c0c7053e 0xec41d9884f0bf6 0x28c06d804b00c6 0x24dc44183068097)))) (q (q (q (w 0x234c32289011286 0x18e2fb88670636 0xcea051c1751465 0x5e43c74015802a) (w 0x40408186ce81b7 0x436063871281bf 0x4de65982a30689 0x157a09cc4c50f49)) (q (w 0x5d440941e1870e 0x2a943d042918f4a 0x200c0198b54853f 0xe1e094884e86b3) (w 0xd121cbca7f0c21 0x9bc39043cd85f2 0xfc6129823087a7 0x10863a982d50ee5))) (q (q (w 0x1f942ffc9030d15 0x1854253465784de 0x122c4908bce8d6f 0x156441146b981e2) (w 0x1e42363c34f06a6 0x16141f646c9859e 0x181c23b85d887db 0xab439e8313016a)) (q (w 0x1b2e36489328bb3 0xb341878bf102d1 0x1d1432680f90592 0x31c30886f71266) (w 0xc343124721865a 0x56e0ad8683060a 0x1cbc383850d1235 0x184431a893f02b6))))) (q (q (q (q (w 0x2140adc32d018e 0x1c8418782cd0102 0xab434d833d067e 0x21c2390c32d018e) (w 0x1854309886d0006 0x1fae07680248f7b 0xf1246ec1c91005 0x21c1ff43c580ae)) (q (w 0x24f6279898a9237 0x20aa31cc9f70c71 0x20dc41988310c66 0x2594405493f905a) (w 0x13b42074965902e 0x269e06384a69317 0x21b440b88a70fd9 0x39439749ff8066))) (q (q (w 0x28ae07286f69453 0x2522518c0ef02d5 0x234a519c071028a 0x99c3f14a3f828a) (w 0x19b2521c0e5057e 0x4740b44a499826 0x106c0a8411d8252 0xbb42ee8b1a9497)) (q (w 0x9dc2ee841e949b 0x17bc20f45dd85da 0x30cc5fb8240883f 0x62c1a54a4f8392) (w 0xe6c23f843a94a3 0x1fdc37b447f9636 0x11fc42c81a114a7 0xb1c0c9828304a6)))) (q (q (q (w 0x3bc19b828503be 0x1bdc4db872e94ab 0x103c1b1848a936f 0x1fd40488a578866) (w 0x2004130875d136e 0x36843fd862508fe 0x77c163819314aa 0xb3c19b883d050a)) (q (w 0x294c14149b781de 0x201442e8da10342 0x77c1638193136e 0xb84077883d050a) (w 0x200219bc337059e 0xa0c6d0880508fe 0xb3c19b8259048a 0x165a19bc2c705c2))) (q (q (w 0x122a23fc38f0722 0x17dc57f459781e2 0x294e2498c0c936f 0x324c5ed85bd1b51) (w 0x2417882c3057e 0x30c40df8db28b7b 0x1e9c2628062837f 0x18e2fc884f155e)) (q (w 0x17740df894513c1 0x3942fb85f909fa 0xd141a5816f1b42 0x31824a2c00905e2) (w 0x25146e88cb30546 0x241788da1068a 0xf6420745bd8b7a 0x2edc3aa49458822)))))) (q (q (q (q (w 0x1e4480876d0ece 0x624460866d0c8a 0x17dc0b781ab01ca 0x262a336c2830bf2) (w 0x2417885f50a36 0x24e42ce8e2e94ab 0x296e15684a70e2e 0x1d4c3aa8e250e75)) (q (w 0x17dc336825511ae 0x128452a898b0bbe 0x142c18582830316 0x71466d8345064e) (w 0x24178834b005a 0x235e08c872e8cdb 0x1dbc2ef807900c5 0x19b40c584a114aa))) (q (q (w 0xa0c0e28cdb064e 0xd2c0b78345005a 0x1aba031c00905e2 0xd140318a830346) (w 0xaec00482f10696 0x381452a834a80c7 0x26ea15dc00905e2 0x25ea109c4330426)) (q (w 0xb403181a50576 0x25c0058cea80c7 0x30042044097805a 0x177e0c5892a8577) (w 0xbc40318a51012d 0x17fc37f40638012 0x32b401788b48bff 0x19b61788ceb0942)))) (q (q (q (w 0x18c0048c7f01a2 0x344336800880c7 0x13142fc876681a3 0x1dbc3b6875513a6) (w 0x1a4c489823700f2 0x19b67128da70606 0x8c61188d1f13f1 0x8c61188d0f0cd1)) (q (w 0xd2c0c581890cda 0x19a613381ab0616 0x28c2336c49d0011 0x1d543ba879f00f2) (w 0x38946d3889a8d27 0xc9c31b89bb0462 0x7145978cdb0bfa 0xa046d48501000e))) (q (q (w 0x198c18582990cd2 0x99c16181ab0506 0x18c00482f1057e 0x255c2098a5a838b) (w 0x1f8a118c5270a36 0x8c46d383450616 0xa0c1a5816f0312 0x32f40e6866d04ce)) (w 0x71415f85f71b52 0x2417880630586 0x463 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,136905371951218),(4,136352395354240),(6,1035947771532460059),(7,98967590600851),(8,810742502202146832),(10,29233222134318968870970962092448140150331454701578),(16,172636010537010),(17,1094496220117393614),(18,70374851346454),(21,72846304045474638944657577),(25,16241279009),(27,25577393804898231889894538207783788586574031274001),(29,1040449725517127830),(33,465561775529117575924014466722377843097634),(37,131950053294161),(39,544755279439118145865691332752),(42,1089998118584770729),(45,1080943082922844193),(47,94909310735715783997251610),(48,6272586617478516924429),(49,72543186998219611311366272),(53,94908720547991817959211050),(54,10552618580186109968463),(55,1121528811319730305),(59,14362869846),(75,9187262266861874708623),(77,113261375783055),(78,14362787991),(81,1441222253865271325),(82,70730683838633239379574991),(83,299615645351229325294250237986),(84,282282671486287056044596518944),(85,157236269858830),(86,16174547089),(87,571996609764141094017196826646),(89,66800826248525624625995912),(90,70375992688705),(92,576527280475308124),(94,71947061667895796566125446952206467086),(99,1572993),(101,8117414157133615882380),(104,7637821341861164540032),(106,16712081639),(109,131948912058401),(110,1360182748199043086),(111,8855405529915917942896),(116,16617195862012337906097615151594414103),(130,100065961238662),(131,14362534027),(132,14020034461607198728221),(133,1121522765751042255),(134,3408064),(135,64474048483590812123112580156039102481),(142,282282671486287042300231286798),(151,14631010459),(152,14228791503),(153,14631002247),(155,616566682234568230051031408807),(156,1053928081825964123),(159,75264524655623515695136942),(160,70374851264526),(162,2351232),(166,8892393607400011210892),(168,1504246261309030414),(171,14362787926),(173,136123914217833421882641177194563043934214),(174,8892384613398990160041),(175,2028404388097315963414624241598479),(176,576519580202450991),(177,129207046365387),(178,1121502422503907500),(179,157232310468630),(180,157232310468622),(181,157232310435854),(182,157231907782670),(192,38688024520588092078432270),(193,41377110008946352954966460263096967310),(203,91819019944070),(204,64986515114354248252702858),(205,828762946549137542),(206,124804368777350),(207,1085495617529675945),(208,14905419600110310195234),(212,194621209362531),(215,2089335797133173826439968242941962),(218,1116998822675087516),(220,7627097171416228316220263823319101),(221,10847144907794660253702),(222,10847144912192706764806),(223,1053942930199666860),(226,72544183185455484572647552),(229,127005338247303),(231,8523413684433464967302),(232,981870486714064929),(233,1035927981128999046),(234,968388282987135177),(240,576519582752784426),(241,2271889873848535090615370587144226),(244,1053970417654792361),(245,936859234150260878),(247,1049465169229701254),(254,10994736874783114616842),(258,128654538801323),(259,128654404575370),(265,113812406673550),(273,4722659249834464329753),(274,157783945527322),(278,3288653839),(280,72543186998219611311308928),(286,96218408665131),(289,12886179873),(301,100617059377291),(305,106115154387100),(313,11289920813158069854226),(314,968375087236817043),(316,2951834874649145163793),(318,11142315362309238030383),(319,133053122248883),(321,1425454),(328,1053947876390813729),(330,73450582438299419968684179),(335,12766128769493858074652),(336,132506923491536),(342,3383424),(348,8966158069548157690003),(349,936862535369932960),(357,16711917725),(361,129204361502859),(369,136352328237113),(370,1441187618913452064),(371,614054529363309102598229131288),(372,2434136759790973803798492227059736),(377,1121521114201645228),(399,15089887047995372142626),(400,3948017612972643139613),(401,4722830383870988599310),(411,56829182271844811085889124122635739154),(428,10552627581334896435214),(439,16443654324),(441,12684959900),(442,12027736546106405347334),(443,12027736550504451858438),(446,1693419988130267192),(448,69521315270132644193656966),(450,1085496167016816806),(451,131956025983003),(452,8486470663288824971398),(453,4746653365566915461945481910894726),(458,3088512),(459,576490992228941846),(461,136905372786896),(463,1117024664621293736),(466,544755278406032920444406988938),(474,12175256455500821782538),(475,262471398731836522570574807046),(479,1414243543161618482),(480,1049465169229766826),(482,119860794843279),(486,9150454358654328406184),(487,316936528740341710701602275345),(489,576523977913352218),(491,131948912238615),(500,9664208929),(501,986406530055807183),(502,75264524660117768534352077),(504,11142342363015744405542),(505,16174940269),(506,16644964481),(507,7018560560291902968519433935601686),(508,1504246261309063238),(509,1504246261309063182),(510,109415461452963107158966287),(511,1504245711217672206),(512,136355549552823),(513,8117553796213210980506),(515,136903157883037),(522,123314603015258981840576578),(526,122407908650548009959440401),(527,616567590404861637345681006770),(528,1116971876250738704),(529,247613398288011824690650169360),(533,132505044336838),(534,11409866798),(535,116562259992721),(541,16174973137),(542,14228791441),(543,132506655105243),(553,12470404365078758055954),(554,12470512451469814947858),(555,130305953980587),(557,8043708236834030223382),(558,968387733029568659),(561,119859652853787),(564,16175136929),(566,8929206034605582499975),(569,864770297587572761),(570,1089987120582672534),(574,1974493),(575,13577380161132188737607),(579,188022327492678),(580,188022327492630),(581,188022327394326),(582,1540278906820018198),(588,16711868620),(595,3506304),(598,1558296054712647754),(599,1558296054712647706),(600,1558296054712582170),(601,1558295504352788506),(603,995415928132460742),(605,14020394778715856134236),(612,131951865233441),(617,121510733349021),(618,2150183021712667094620374800023562),(619,1121528813198770333),(621,13355951674954057736271),(622,4243165518152533065754),(623,576510785384349713),(624,4362469408),(625,916150591401302634678472015922),(626,927847086018904097),(627,2066283055127843782678),(628,70370489188366),(634,194620672491619),(635,224308023345251),(636,136355079839911),(638,15705358563),(639,12349341825),(640,16242262243),(646,1751936541212762118),(650,133603548545088),(656,4722852930459380867114),(658,1040455772025577647),(664,2454431560583041301546289728946210),(666,12953518237),(667,70370891874318),(668,297137347494716228791800496162),(669,891425031574052344718489354278),(671,16711819409),(675,16712081609),(677,856725237389638869256136818714),(678,1121528813937164460),(680,492781045625923436017268661062686493327374),(691,1288079526509010976),(693,10552573555734372728864),(694,172627352502301),(699,153825742750172195952898288667683769876514),(703,1080969474155085885),(705,16616688715104353277841031299877453839),(708,32342160285471891928621073),(715,1540278906014588953),(724,12766061192959392145434),(729,157785757728790),(731,103372086837123639960854550),(734,1080970025723355264),(735,13356465088610716835919),(736,203417369329699),(737,113260167282721),(738,40380168722264981738463213210089865366),(748,112434824131138017588420660),(750,9187573047676252905653),(751,12953493649),(752,981851245260578873),(755,15827788350986566361114),(756,4243161012351801942038),(760,12953321533),(767,27489938415638),(770,106115154485405),(775,8486322008206566809616),(776,3539072),(781,544971292731113504),(783,14351864145614343323654),(784,8486466158039661658246),(785,14499438098204019736582),(786,14315123789751604543522),(787,14942159955973048975366),(788,15089733908562725388294),(789,15089887040847405711394),(790,1121523314097250473),(791,3449143),(792,12765628834200420999194),(793,111829881547431942942285874),(794,3547451),(795,14832853192),(796,91282754745906969293742122),(798,3449113),(799,3416349),(800,3547421),(801,12952510521),(805,576504184959090705),(806,3547423),(807,116010826260627),(808,1288072928499548177),(809,3187043),(810,138851822372180542020913183647253517320198),(811,63225609822233),(812,824241204979908742),(813,73148498539319109830754438),(816,8486466157489234174016),(817,136902151209143),(819,1117021362126258219),(821,16624574905800796888285198),(824,250478230740642524210951840706574749532177),(826,2271877479334687806636249575604240),(827,1080970024246444060),(828,282280554095039643588122443794),(829,1085484072322023622),(831,1085487920612253835),(832,136903157612701),(833,14351864157160289263626),(834,16107184152),(836,3547447),(837,21072592925),(838,106115221528733),(839,1059731987519132603201716748314),(841,86446092011550243540959260),(842,120408805597319),(843,14362001441),(844,80273610948675),(846,3440768),(847,136905372819687),(848,120410483171473),(849,120410483466397),(850,3547457),(851,3318087),(852,16617114724944771795730637837180223498),(853,3318099),(854,14942313105852063088706),(855,869298644012335265),(856,15052993570294320398402),(858,11745321099),(859,3506289),(860,4243142988607443623961),(864,3481935),(865,3514703),(867,199027308986435),(868,1089933786348986423),(869,73144734966614030054457376),(870,23878351220449002249256982),(871,1080944184179867760),(873,2810137),(874,190221619183690),(875,3449175),(876,172630640795674),(877,3514711),(879,576511335945879578),(880,1292583126337929242),(881,136905372688591),(882,3514715),(883,132503836139681),(884,247616118703174372530829410332),(886,4685689757393953524971057843535898),(887,1396163716999209010),(888,1116972981198831736),(889,549957784193497929607120731413282958934050),(891,70370891841550),(892,8121114680),(893,3449191),(894,3481959),(895,157232310493206),(899,576491542320398358),(900,136903896195275),(901,4722911466257004249113),(902,1693423836756598840),(904,277331515939561726010775109666),(905,3408000),(906,175926222979120),(908,3473536),(909,927808048926761015),(910,3481963),(911,936862535235281035),(912,247611886577276425851256455200),(913,3416435),(914,3449203),(915,2434178864865653283477311055216692),(917,1288077325875019802),(919,70370891874326),(920,126034796821385935850012698),(921,62129588273200),(922,114860719424489438063583261),(924,576520132038836253),(925,391846155748876313),(927,8855238887383789076534),(928,70374583222327),(930,576496490458251296),(931,4362485802),(932,1558296054712647709),(933,62129588469840),(934,4722884455657577693222),(935,74962034874235885373218976),(936,114363102478407),(940,576524531696156754),(941,1121529363692978356),(956,80273610948632),(957,16711819471),(962,132506654998697),(970,235851083202582),(971,616566683452012788372642512950),(982,576496489652813853),(984,66528239034471),(986,1288059731944095769),(988,1562793056464879630),(990,16241401970),(991,9150670556728430788776),(992,1734183115005916004366),(993,981864992377716826),(995,66528171753532),(997,10551929466764516515865),(999,2066283061724913541134),(1001,172629432877085),(1003,4243165518152532705305),(1007,1630362445917470765),(1008,1117025214377279656),(1009,70372771119130),(1010,157233853997081),(1011,487301631484064890391735115939970007236679),(1012,576527280341049400),(1013,576510783773736985),(1019,14942159963120948363279),(1053,1080962878159519873),(1054,188022327369750),(1055,3473521),(1056,62129588420650),(1081,864786795631353905),(1082,196819561537603),(1083,196819561537571),(1084,1810641),(1085,113813011112078),(1086,1360149213027319825),(1087,3383583),(1088,2629919),(1089,7708172342584394489531290641326106),(1090,62126769430560),(1091,157236269940758),(1092,1360113478899441702),(1093,316942875637765659303654801442),(1094,3449209),(1095,270239069131423758),(1096,576487143736950822),(1097,73450914556265487358607560),(1098,127007485976711),(1099,1693419988130340967),(1100,126458467762203),(1101,70372771053594),(1102,4722659249833927426065),(1103,113254932684833),(1104,576504185160384529),(1105,50032141525024),(1106,4464621008333423632416),(1107,508942496047685664),(1108,576523978249003034),(1109,70376865202232),(1110,74962330121229047251804216),(1111,113811735830663),(1112,9150666051479267770566),(1113,1117025764601888824),(1114,116562125701262),(1115,1288149350664634390),(1116,954876934080757899),(1117,576496490458316832),(1118,806214709224890415),(1119,11142297321521979711530),(1120,10552519474048621871126),(1121,157232109133846),(1122,869295344940482606),(1123,7600761190282103619606),(1124,1089971726882881671),(1125,4243142980910794932253),(1126,10552519508133482332182),(1127,119852807938071),(1128,188030850195478),(1129,157236269940750),(1130,1360145914559586318),(1131,70370891898902),(1132,113812742217870),(1133,74962293200719307437859016),(1134,8929264559407821111350),(1135,72846414743955679271837896),(1136,1121528813803233487),(1137,16175136973),(1138,2028466291749405393077799254933521),(1139,936862535571259531),(1140,1044962122311065646),(1141,176475643133978),(1142,136905372827879),(1143,132506990739663),(1144,1040449725315334286),(1145,2028466291749516060052333485178886),(1146,1044962122311065775),(1147,132506990739668),(1148,1035927981598785704),(1149,11141234734),(1150,8634112159971199967296),(1151,2842939),(1152,3416379),(1153,2580767),(1154,106115489857593),(1155,864771402066083904),(1156,7302553858654636807934968194465862),(1157,9187559518733214253185),(1158,121510733422799),(1159,1040449725382910154),(1160,136903090479249),(1161,3481903),(1162,891425033308082321392344514600),(1163,1288072926284922897),(1164,4103511361042210280158765329497078970909524002),(1165,1504245711217672239),(1166,1121528813870096557),(1167,38689869271569852583378966),(1168,2810167),(1169,4722776346173622190094),(1170,409872651033772046),(1171,127005942538286),(1172,2547999),(1173,12953493664),(1174,1292596318665228310),(1175,792351447360810974627047637024),(1176,3547439),(1177,576496490189815840),(1178,1040432131183337622),(1179,3416445),(1180,3514655),(1181,1288112511857721361),(1182,4722888963655520280626),(1183,7505090787060779112545627602010162),(1184,2213857014314992615446),(1185,3416411),(1186,113813212414094),(1187,8928872712701510950961),(1188,157232310493198),(1189,11745411087),(1190,1771099123350495215630),(1191,8523382168583599734931),(1192,8929273572105506881650),(1193,132505916407953),(1194,94016834600986),(1195,7674777888649368436870),(1196,7822356349788219818144),(1197,391851652635893774),(1198,136351656190009),(1199,113813212414112),(1200,1292624905967648790),(1201,576519579531337754),(1202,103372086783084849256726550),(1203,1044962120432017583),(1204,105558955261975),(1205,8929260079443331440723),(1206,1089956879381569597),(1207,1085481321395232934),(1208,105557411504145),(1209,13208413754460270542886),(1210,1878051077896093722),(1211,103915594293263),(1212,13208954238095219023970),(1213,1035923583082487942),(1214,1117025214578606248),(1215,100617059377294),(1216,126454307012635),(1217,4722884447410435317786),(1218,12765664862997775466522),(1219,1974473),(1220,3481969),(1222,576522881690370096),(1223,1040445877024571527),(1224,1414189110020775962),(1225,136351858475181),(1226,8634058125027579117706),(1227,132506856521900),(1228,1085496165473288361),(1229,8560329705974331482318),(1230,13208337187768711700553),(1231,103916265373852),(1232,113255536771095),(1233,9150512907648506642489),(1234,188022327492633),(1235,3506368),(1236,1288077326546059289),(1237,1360145914492403726),(1238,132505916383377),(1239,1288108114348269600),(1240,1932092074401251350),(1241,702640709861343247),(1242,1666398390298755122),(1243,1058446528887308434),(1244,132506722107501),(1245,120960172171409),(1246,103916131229862),(1247,63779258589244),(1248,1062238995113066032879649374222),(1249,106115221495964),(1250,4722875425365424463904),(1251,132505379938511),(1252,16644751565),(1253,14765596832),(1254,1711434386572542012),(1255,576524531696025650),(1256,981851245260513335),(1258,113648177664763679797084214),(1259,7600882813318754074758),(1260,1666395090623021111),(1261,1288072927291588630),(1262,2744448),(1263,7896134314484682907814),(1264,103915594293390),(1265,1414193508939915290),(1266,132506990534801),(1267,3416427),(1268,10552406904956309332022),(1269,132505044328590),(1270,9187527987483609186358),(1271,1558308699096408093),(1272,1085497268072161425),(1273,106115221495969),(1274,1080959577744744497),(1275,1080969473349263407),(1277,1711429987989159996),(1278,129205501902912),(1279,8929305101150786043964),(1280,1761484),(1281,886434588447054839993682411584),(1282,105563585773629),(1283,1558304301049831453),(1284,174242352316368503129206535781290741022738),(1285,936862535235461255),(1286,819750799357165583),(1287,15201202598604196814873),(1288,1288077324331466777),(1289,1040449725315760270),(1290,98968060395688),(1291,576510784444907549),(1292,70374583222294),(1293,14832722120),(1294,16175169743),(1295,120960037953681),(1296,2040012),(1297,576517382991372310),(1298,62126769307665),(1299,136352328261805),(1300,83021718093850),(1301,83021718093838),(1302,157783945461786),(1303,576508583206928409),(1305,78623671582749),(1306,1441187618644819997),(1307,130307833176236),(1308,1630365194696540234),(1309,16174940265),(1310,13873037025297109098521),(1311,70374851346446),(1312,10551929466763308433433),(1313,6789226048229694717975),(1314,10470162465),(1315,7674777888649368625296),(1316,62264992588645254035669014),(1317,12322933991431280402446),(1318,9187573055923462529205),(1319,8523413693231168676015),(1320,12953518225),(1321,126457193095302),(1323,12618505271264322183190),(1324,113648177718838762169827384),(1331,12953428125),(1334,517282369294109227816516188389196844990498),(1338,114363102478471),(1340,12953321529),(1342,14765654049),(1344,8486466158589753508040),(1345,8486331036855090659496),(1346,130304208887976),(1347,968387729405624455),(1348,132505916858528),(1349,13208413754460270772294),(1351,1040455771153162409),(1352,13208386729564038815782),(1353,8560329705974331457736),(1354,1040455772629491847),(1358,8671005660219488985293),(1359,8671005660219757420744),(1360,9187577558973266985127),(1362,190221686366282),(1365,12953518141),(1366,14295892128),(1367,1080983767806246939),(1371,1288072926284955665),(1372,96718234826095207838384153),(1374,13758603409),(1375,111838699131638170830815314),(1376,299615645683329272013247643682),(1378,4169446095851568209937),(1381,8634058125577939419334),(1384,1012721393541574235948188811274),(1386,2312442300053332916468614301057042),(1388,106114483224733),(1390,127558852591655),(1393,4169446089803314757649),(1394,17780452892580513814275791073520713762),(1397,132506923434157),(1398,114852675747837181495312435),(1401,1441218408795873321),(1402,15200986399433804357736),(1403,8560329705972183711912),(1405,1094501715326394503),(1406,1288077323928805393),(1407,1089971726278901906),(1410,1441187618040840209),(1412,1842008533760172038),(1413,190221619183645),(1414,66498742345067554189582476),(1416,132505110683753),(1417,1441218405574549536),(1418,106114483200145),(1419,106115221397649),(1420,1630361895557636173),(1421,1121530463808970936),(1422,127008761258150),(1424,132505916833952),(1425,1441222253865271328),(1426,16174973129),(1427,132506654998729),(1429,1540294300318351379),(1430,1121528812595183789),(1431,1121523315976560841),(1433,1085496718383546573),(1434,175926222913568),(1437,4722884453457749270607),(1438,16175128777),(1442,1044962122311327951),(1443,1035945575999725770),(1445,9187564044322335940742),(1448,123616834470152191827386402),(1450,1288077325875019790),(1451,6368958896100940936211556945182760),(1453,819750800968704143),(1454,1121502422705299616),(1455,127006881923177),(1456,1058460275534569670),(1457,1085485721589465289),(1458,1288079527045947424),(1462,1085481872359006368),(1463,206716776947813),(1464,113812742193227),(1465,132506990731433),(1466,981902378725490711),(1468,66499000698578623949652111),(1470,1040445326933483655),(1471,1630361895557480459),(1472,1040455772629557383),(1473,1044962121035997319),(1475,1117024664487215302),(1476,1540294300586926102),(1477,3948013095077217042449),(1479,117269494144196338226946082),(1480,38688024574640084572438554),(1484,14832697501),(1485,11806492703664101392409),(1486,122105197422654854925770786),(1487,819754099772031030),(1489,14362787863),(1490,932356186829086859),(1493,1044962122311000233),(1494,132506923434155),(1495,1117013668229972128),(1496,120960171901073),(1497,869295895300276381),(1498,7121294492848293650486),(1500,1288079523354746894),(1501,96218677100583),(1502,7933036814230610911367),(1506,1414189110893363247),(1507,1085481323207401670),(1508,12212194965348715659298),(1509,16242204891),(1510,1089998118115131558),(1511,1396179110161997846),(1513,98416425255046),(1514,14020102020550418202669),(1517,1040432681274695830),(1518,788210208669253766),(1520,100949475365900790123339790),(1522,1040455773166624934),(1523,69823804979453883109982342),(1526,1396179110161997862),(1528,247607957051759260403119644678),(1529,1630414677014831202),(1530,73148498413213370851410063),(1532,1058466322848276625),(1534,1121528813870399654),(1535,172627016982570),(1538,8634004053787322966044),(1541,1116971880478416921),(1542,126458200121478),(1544,188022327492663),(1545,113259361722383),(1548,12322888959833724805134),(1551,576504186167099414),(1553,113260167282715),(1554,131951865233435),(1555,1657386792527921232),(1556,100063209406518),(1557,927847080649941007),(1558,1089970077414260850),(1560,98967791960232),(1561,8523413693231168536710),(1562,1094503917571063974),(1564,101716571013289),(1565,1085495066498539680),(1566,1117025214511497389),(1569,16175136980),(1571,12322906976431257542726),(1572,923341288442667156),(1573,13208332681419566997542),(1574,15906562251),(1578,8486321992267675230262),(1580,2028466291749516073564784185065478),(1581,136902151053472),(1584,75264561576132708304085172),(1585,128655277023401),(1586,13577348635934797389872),(1587,136905372811433),(1589,11745443855),(1591,12765628834750780792858),(1592,932346290217803942),(1593,16108036281),(1594,1630362445917470767),(1595,133606435250377),(1597,1058466322915647630),(1598,113813010899089),(1599,1121502422369714342),(1601,106115154387104),(1605,11745411211),(1607,9150670531986265071789),(1608,132505177284623),(1609,75264635363083714307678358),(1610,128106460790951),(1611,100059182276625),(1613,120960709157024),(1614,130307832799398),(1615,106115490046133),(1617,11745214503),(1619,73148498440240468388593832),(1621,9150670557824788324519),(1622,101167351849095),(1623,15906234534),(1624,133603548414016),(1626,16242204843),(1627,9150666051479267508390),(1628,2028399433919380983149711151349784),(1629,828762948898177171),(1630,9187568547373482696854),(1631,9150675058121249792105),(1632,1116991675178483832),(1636,13355924648408021327914),(1637,927837741647061136),(1638,14832820381),(1643,74962256293718160435437736),(1644,98967590600871),(1645,810742502202335366),(1647,1117012564825276509),(1648,1116992770998689846),(1649,136902151209129),(1651,13872496542763753201720),(1653,136899332292742),(1654,132505111470253),(1656,968375087236792467),(1657,1040432681274720431),(1659,16175136975),(1661,15705260147),(1665,1080962878159519856),(1667,8486430115490425069607),(1668,14631010331),(1672,11744403495),(1674,14361747479),(1675,1053942371987087403),(1676,132506856521917),(1678,1089937637928017975),(1681,132506722099345),(1683,1396163716999208998),(1684,3367548648892260790728930442054176270729756678),(1687,11806492703664571342873),(1688,1396146123604934675),(1689,1819518574713471015),(1690,91282533493058971835424782),(1691,11806970155047147995184),(1693,1630365194696540207),(1694,126450682830881),(1698,108203104088588605979025455),(1699,19940793260981850140194676532354359330),(1700,828762948831068275),(1701,222109000056931),(1702,4464639043075850993704),(1705,10847144907794660253719),(1706,1288077324331491353),(1707,1040445877024596103),(1709,9150639008438275104906),(1710,1914089222441812010),(1711,113811198918795),(1712,8523413693231168536719),(1717,13577312602188029632529),(1719,9187564044875984593067),(1721,16175169681),(1722,11585672299650516713519),(1725,1080992560945946667),(1726,3948013102772791779342),(1729,1035948325181448397),(1731,8855364976073895190575),(1733,136905372786895),(1734,85771570864144),(1735,106115490054301),(1736,12953493683),(1738,10884029392041627942946),(1739,136905372696736),(1744,127005942538415),(1745,1058460275534569614),(1748,75264561576132708304052391),(1749,16174940320),(1750,132505111371921),(1752,16711917787),(1753,128654605910182),(1754,16711393425),(1755,1612380482799722566),(1756,127005875363897),(1760,8855473044873370263623),(1761,136354072559643),(1763,10552465437452847923232),(1766,128649974702103),(1768,1089975026022015142),(1772,3800421135784605851662),(1775,1085495066498629805),(1776,132505044230317),(1778,72846414748459278966325455),(1780,75264598469620855723155623),(1781,1022435325195247754),(1782,990912328638873675),(1783,8117553796212875042955),(1787,9150666051479267893455),(1790,119860592492571),(1793,132506856513705),(1794,1121531010343166133),(1795,15771320344),(1796,1035937327380496551),(1804,190771374735389),(1809,47831574618137),(1813,1117010369292337312),(1820,136902151168160),(1821,119856431841313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa060c584330575 0x32f42a1851b0462 0xb0c0e285f71b52 0x241788063057e) (w 0x304c112894880c7 0x624185879d1846 0xbc41a5834502de 0xa0c031800904ce)) (q (w 0x5bc52441c58b7a 0x31fc07281ab0696 0xbc46c381c5057e 0x16f414180630012) (w 0x18e00482f114a2 0x18c1fa82f114a1 0xd2c3578344838b 0xbbc112c1a3034a))) (q (q (w 0x62419586628463 0xbbc1a581a50346 0x18a0d2c06307ea 0x146c5b842bb87ea) (w 0x213c3ad84c5154a 0xafc2fd85f7012e 0x99c4338c7f1506 0x24044a1868b1322)) (q (w 0xa0c03c81690c8a 0x1cc204bc76f05e2 0x219c4278645098a 0x17242fb85f902d2) (w 0x27845508c6100e2 0x25c1a28da118e2 0x6243d38c250636 0xbc40d384ff02de)))) (q (q (q (w 0x4de1788136812f 0xb0c13380e50bfd 0x291a2dec2f118fe 0x17d4550877b0a36) (w 0xbc42de81371c0a 0x1dbc30287a702fa 0x20d404b8d030f1e 0xaec0d281c500c6)) (q (w 0x2d72031c0630c2a 0x25e03189bd00de 0x25c50a8de10689 0x25e03182f118fe) (w 0xaf41758aeb1981 0x24046ba868b04ce 0x1eac03c89490c8a 0x62c0b786130ee6))) (q (q (w 0x330209bc4310312 0x4dc6d541a58c26 0x25e03180970862 0xbc463f80d10585) (w 0x2a0a04bc0970012 0x198c14c82a31636 0x247466d40d185e2 0x4de15f8a83005a)) (q (w 0x17dc2fc84270305 0x2d2c65385a5195a 0x28546ef891d0442 0x3441788663026e) (w 0x24e44a4869281a3 0x60e11a866f026f 0x25ec5938281148d 0x33dc27c840f0052))))) (q (q (q (q (w 0xa0c04b80d10862 0x3824505409780c6 0x8c404b40d192f6 0x7163098838812f) (w 0x1a7c54142318012 0xefc4c882671066 0x304c4a486451202 0x6243ce82631846)) (q (w 0xbc471c816f0316 0x25c14180630462 0xa06521872e812f 0x5bc6c88a29057d) (w 0x38e40c48c2305e2 0x13b42d242bb8012 0xaec3738c30877f 0x38e4331818904c6))) (q (q (w 0xaee03180970012 0x18c1a5806f0461 0xbc411842bb8576 0x7243f042318576) (w 0x30c41788cf712de 0x1f8215dc2eb05de 0x169467b85851442 0x107c2fe42ef8862)) (q (w 0xbbc27e87bf0dc6 0x8841318c311b22 0x10c467b81890b4a 0xaec1a2834b1b42) (w 0x18e03180970462 0x1d7a04bc1010929 0x24f440b42318866 0xaee06388131022)))) (q (q (q (w 0xd820cfc19f1885 0x15242d342ef930e 0x107e167878c86c3 0x255a24ac1790f19) (w 0x94c6bd44f98e3e 0x15260e180d08a37 0x17f636e864d02d9 0x31a302c35f1665)) (q (w 0x5c46aa406f80de 0xe0600383808cd3 0x31a336c6171645 0x1314190466f9216) (w 0x1a4e309870c8643 0x572150c4310541 0x185c491415d83da 0x13560c884d48d5f))) (q (q (w 0x78a0c0c1750301 0xb5435c41e38a0a 0x1c3630b891e8d73 0x296227cc00509f1) (w 0x1874497471f87ea 0x17162e2803a8c3b 0xda398c6131159 0x29140c1403782fa)) (q (w 0x15c628c85708307 0x1d6e19680c70679 0x1e7e0b5887f0d36 0xfd23f0c02f14a5) (w 0x18643f4466f8cde 0x2e630980b88fd3 0x171205ac6170169 0x31c45e45c586fe)))))) (q (q (q (q (q (w 0x1cc62f18730915b 0x15322a8c1290aa1 0x9140f1454d8a7a 0x22f618c8bd483c7) (w 0x18da485c21d12f9 0x241fa84cd164a 0x248e03d8dd8923f 0x12f4423845905dd)) (q (w 0x1ad402b89230b16 0x32ac04c88650f7e 0x1a5411d823f0392 0x35d418387ef03e2) (w 0x252408c86451202 0x1ec2fd82630636 0x62c3c987ab0ee6 0x18c1f7816f0312))) (q (q (w 0x15e00483f5123e 0x153c2fd8c3b0f7d 0x15c641891f1396 0x1cea177c00907ea) (w 0x2b6452787ab0cce 0x17e4280892b034a 0xc2c3c982ef0bf6 0x2a246418349108e)) (q (w 0x247c03183ef00ae 0x24309800907ea 0x214c503886a80af 0x162443542ef8f56) (w 0x1eac3b9885319be 0x162e6768a008b13 0x18c34ac6130b11 0x62c0c4816f00ae)))) (q (q (q (w 0x184c42947ef8012 0x1fbc2c383be923f 0x12c21dfc00907ea 0x1bc408d813d00c2) (w 0x7c430987ab19be 0xfbc11387c10136 0x250c31f812f123e 0x1832030c16b0c8a)) (q (w 0x337c3458b0b0b62 0x32ac2b986130f56 0x250c49b80610506 0x40c0b586451202) (w 0x26f415f81ab01ca 0x18c64f830b0532 0x15c48f818b02de 0x98c0d282eb04ea))) (q (q (w 0x241fa83bf0312 0x1ef42fb869480c3 0x6240b7806300c2 0x18602b80090316) (w 0x27ba04dc6130ee5 0x17dc32287bd1286 0x1eac42385891772 0x247c0c4816f0c26)) (q (w 0x26c03d806100ae 0x186031818b0012 0xa0c1a489e11189 0x1c40308063010e) (w 0x98e4f08348825f 0x24ac64181a50011 0x8840a6427580c2 0xd2413a814d843e))))) (q (q (q (q (w 0x12c210fc0610882 0x323c1a442758f72 0x1b4c5c442eb80c2 0x1e4c3d58847006e) (w 0xea430987d510ba 0x184c3d54037869e 0x337a1d4c91f023e 0x1ef429385b10bd6)) (q (w 0x7e409c85f71876 0x223418383050966 0x1af435f86351286 0x18c1fd82750d8a) (w 0xc2c1a582c7025e 0x247c5b684130692 0x241d482eb0506 0x4be02b806115b2))) (q (q (w 0x1ef426e80e9006d 0x10ec2fb884708de 0x1e4c66f886b1402 0x82430987d510ba) (w 0x2db421b834b058e 0x2b641d4821f0136 0x2448f812f075e 0xde031805700c2)) (q (w 0x320c0d280611255 0x1004004803700c2 0x285466c82bc8013 0x18a01bc00905e2) (w 0x12f4427405780da 0x210c067864f11ca 0x18c24e84eb19d6 0x1f3442c800905e2)))) (q (q (q (w 0x3940c5876f02de 0x1a2c13382bf005a 0x1b041fd83a70b7a 0x15c32286491202) (w 0x62c025876f00f6 0x24178806302de 0x24178834b0c2a 0x15e30a87a68097)) (q (w 0x19da030ce390011 0x12e02580610c2a 0x3a603188a10ec9 0x1e8c3b589810c95) (w 0x5bc02580e91446 0x127403181890316 0x36a2074c0610012 0x39415f82c31bd2))) (q (q (w 0x3a600482f101d2 0x464097c31b0501 0x309409742098eaa 0x2402582f10f4e) (w 0x4be030818902de 0x2f6a10fc49d0011 0x9d600482f11456 0x149c0d589df0a45)) (q (w 0xa0c12a86710306 0xfbc10f807b04ea 0x5bc004804b05e2 0x3a403081890316) (w 0x824031812f0836 0x5bc004804b05e2 0x12e03081890316 0x1532074c9dd17c1))))))) (q (q (q (q (q (q (w 0x1b9c01b412f923a 0x12c1a583451b22 0xafa01bc00905e2 0x264005803719d6) (w 0x18c1f78a5113ae 0xde00482f1195a 0x243318219047e 0x304c09b84a68307)) (q (w 0xcac0c1828307de 0x5bc1788a5100c6 0x12c030818900de 0x127400486630532) (w 0x11a402540638012 0x2eb4103413780c2 0x8fc67584ed0016 0x12c09b8b4b006e))) (q (q (w 0xafc15e802d00c2 0xde00482f100c6 0xdc0d181831505 0x12c3318063025e) (w 0x22ea004c00905e2 0x3b43fc4037859e 0x4a4318404b8f0e 0x18e16a885280c3)) (q (w 0x262097c7eb0f05 0x1e6204cc0070016 0x5541fd411b8236 0x21ba09bcc6f075e) (w 0x60e400881505a2 0x19b2104c1291135 0x4bc3fa421f85a2 0x137c3af412f905a)))) (q (q (q (w 0x956063880d1012 0x1dfa13ac0ed0d99 0x21c41a42eb81da 0xea61b5848685e3) (w 0xefe15a89210919 0x55a200cdc11069 0x122203bc0770012 0xfc00a4437888a)) (q (w 0x11a62938db6802b 0x135226fc9f50e89 0xc1418180450416 0x271c4738b628a9b) (w 0xf54374437986f2 0x16c655e8a008b13 0xa522dec5ef0b8d 0x9ec23382b909fa))) (q (q (w 0x1cf44a18882852b 0x4a415687130412 0x1d2447f89e28413 0x17ae16388ba8573) (w 0x1e643ae8ac50ffd 0x15dc435460d9002 0x14b429587d51052 0x16742cd85050a52)) (q (w 0x15de2ba8c268a5b 0x2022318c7eb0f21 0x20ca31fc79d0622 0x24e44e0464b83f2) (w 0x19c60fc889a8cc7 0x24045e7864313c5 0x19de323862f0c8a 0x1a563c382cf1019))))) (q (q (q (q (w 0x2f235ec1290ff1 0x31c4fb876f02f6 0x20543e68859104a 0x2024520877e8d7f) (w 0x5d60ba87a68d8b 0x4344d3866312e9 0x2182366c087075e 0x21b442788670c66)) (q (w 0x94c2cd46d39086 0x1b9e3f385108b37 0x2b52374c89f1011 0xcf410780bb0512) (w 0x1a9409e813b0676 0x3c451140bb8c82 0x2e3c44486248277 0x34c209ec2c9059a))) (q (q (w 0x76428940f781ee 0xd7c1f6420f83ca 0x9ec06789348513 0xc4447580a2819f) (w 0x1a6c1538714867b 0x7e415681611122 0x31543ff42a78626 0x19063f287a887db)) (q (w 0x27da3b2c0c70c21 0x16c40a47b98862 0xfa44b8875e80b7 0x241c04788d88fcf) (w 0xbc57f47ef8012 0x241c3f780318062 0x22b465847ef8012 0xb1400482410506)))) (q (q (q (w 0x10cc207802f0a2a 0x152228ac009011e 0x10cc4c78515038e 0x2448387ef011e) (w 0x14564578282811f 0x31c07289710ded 0x2fc23f7c0090a93 0x99c0b08963062e)) (q (w 0x9343f78247058a 0x201c407807911aa 0x1c6448980130f66 0xc5e0048813018e) (w 0x70c44887b901a1 0x7e418b81ab039a 0x204c3af80c7044e 0x2448385150012))) (q (q (w 0xe9c018841081a3 0x17dc40b844d0966 0x4a406384a70dca 0x26da018c009101a) (w 0x17ec01880270052 0x23c004890701a2 0x2f2018c0091016 0x1fa2047c25100f2)) (q (w 0x1dec34040d185c2 0xc5e03c876e8387 0x29d23dcc1790f25 0x23c30847ef87b6) (w 0xf861f087ee9017 0x2e6c5c7850d1351 0x1e3c41288590f9a 0xe1c4d4878e8fdf)))))) (q (q (q (q (q (w 0x229c3f78744908f 0x2e0a3f7c6110d4a 0x17e45e548898a7a 0x1714236489f9702) (w 0x2e040e680051bd6 0x53c18584de88db 0x324c160827701c6 0x11b40998031018e)) (q (w 0x5bc1f084a1113e 0x31cc004895f031a 0x17bc00380051112 0x1dec53a83df1aae) (w 0x2e0c1c181cd1442 0x4ce3bd898f004e 0x28820a7c8a3109d 0x4cc280877b16c2))) (q (q (w 0x221a099c3831702 0x23020e6c66d1102 0x1cbc49c8d091b6a 0x9de07280c7134e) (w 0x151c46f84a1153d 0x24e400983130fde 0x4cc00480c7134e 0x14003803100ee)) (q (w 0x90a099c8af0506 0x4cc0e1c16f0386 0x29d2099c49d0012 0x4ce3bd81330e12) (w 0x1d92160c8a31095 0x11c422a43838012 0xf86004824287bf 0xce619c85930c0d)))) (q (q (q (w 0x352a236c2850de5 0x7e446a88bf0fee 0x1fdc19181a88b8b 0x93c31281a10ca6) (w 0x7e469d85c50492 0x184c00187aa8b8b 0x1fec3f98a088bdf 0xa140c880bf0552)) (q (w 0x226c3f1872f04ba 0x185c18984e11176 0x1db413088128c2f 0x2d6c0168a868de7) (w 0x286a016cbe517ce 0xdfc20480a518ee 0x3b444340a58046 0x16f62de851c8e13))) (q (q (w 0x1f223b2c4131621 0x1fbe0c881951992 0x222611d81ab09cd 0x330244fc90b0781) (w 0x22b61a5892b03da 0x16bc2ecc7290bb1 0x2ffc2ad874716a2 0x18d441f871d0aea)) (q (w 0x1ca618989bf0c22 0xac22eccb510bb1 0x9a433687e302a6 0x184434486a50592) (w 0x4a426541538626 0x1bac13789e30d16 0x184431a8b510bb2 0x54c05a83d10626))))) (q (q (q (q (w 0x16bc39385988997 0x2ffc2ad87470e52 0x18d441f871d1312 0xc4c4df84770c22) (w 0x1bae2ba80b507a2 0xf44375839315c9 0x1c543998599059a 0x1844352883f1312)) (q (w 0x2d418989bf08ee 0x37dc03b43d18aea 0x16b41fc84871072 0x155e36d86c30aae) (w 0x189c0a880170915 0x12a406283b508a6 0x21942ab85b91472 0x1f5435883910a56))) (q (q (w 0x1b6c361885d1052 0x1c8c41f871d094e 0x11dc2c883f50e26 0x15d405a8313137e) (w 0x31636886bb03f6 0xd5c58c84f30a71 0x20fc38e8595018a 0x15d42ec8b51016a)) (q (w 0x9640d0859107ea 0x31642e825f0faa 0x140406284cb0e95 0x17642d5826f13c6) (w 0x20a43ea83d10e52 0xfd4308863510ba 0xc4c4df84770b22 0x54c4358575016a)))) (q (q (q (w 0x143205ac59107ea 0x1d60b5816700ea 0x3532062c7b91031 0x251c40b415383ea) (w 0x2fc21abc189030e 0x2adc07583d19736 0x1dc4450825704ba 0x216c41387d1030e)) (q (w 0x1a94253893902de 0x288a12ec7bd0c22 0xe6c422886301de 0x1e440c68441093a) (w 0x1ea451a82e110e2 0xcb40b7886d04ba 0x1e443de86110d4a 0x97650f8a20831b))) (q (q (w 0x2412265c0ed183d 0xcc31845398616 0x21443de80091006 0xcc3de84ca8aaf) (w 0x1fb400488030f22 0x16566d88d968997 0x5ac32687bd0c21 0x200c3f680ed00f2)) (q (w 0x17122d6c0330012 0x1c74480812117fe 0x1c64389872f1226 0x1f4443680ed0c2a) (w 0x24401885b104e 0x176643481f90066 0x1c6437b871d07f9 0x2c5c192895087fb)))))))) (q (q (q (q (q (q (q (w 0x2c542ec83491a46 0x1f943d485fb030a 0x1ef40a280091006 0x155c3f685ad0ee2) (w 0x5163c884cb106e 0x1d140a2830f102d 0x31c40b87ed048a 0xb744994185828a)) (q (w 0x228c42842dd8496 0x205c01987ed0bf6 0xc7445d44cb828a 0x45c30f8b8f05ae) (w 0x3ac42285b10f52 0x1f2c05e816901ce 0x1dc43268087183e 0x1f44413885b011e))) (q (q (w 0x1e4401980c70c22 0x45e3f68145102e 0x2d2c47082770585 0x21c409985a70736) (w 0x27fc16382e11006 0x10cc352833b1a5e 0x23c3b88117106e 0x18443e8882710b6)) (q (w 0x205c3c88033018e 0x1ea213bc7ed028a 0x39c39781151b6a 0x1fc04186250c3e) (w 0xcbc43880bd030a 0x1dc416e82e105ae 0x1f44413885b011e 0x1e4401980c70c22)))) (q (q (q (w 0x9dc3f68145102e 0x1bdc11583fc822b 0x21142d8896c830b 0x27942b9818501de) (w 0x4544e2893310da 0x45c41b843304ee 0x21a4308808f0ee2 0x1f443c880330996)) (q (w 0x31c3f6885b104e 0x12ca047c145102e 0x1b94091872f0182 0x1941e44115894e) (w 0x1cbc17e82b0822f 0x516308868901da 0x205a0c2c2d50565 0x3684401427789c2))) (q (q (w 0x22ec16382d105bb 0xc7618987bd011e 0xff634589031291 0xc6c0478955047d) (w 0x28cc3de87a90232 0x132e3d487bd02de 0x47c2abc5fb10a1 0x17660c484ca8b5b)) (q (w 0x226a318c07102d1 0x17c62ec85f10f7a 0x17c440b83131135 0x10c420645f18f7a) (w 0x7a2318c6310d77 0x19043c841a38346 0x113c07a83f683d3 0x17c60f885f087ef))))) (q (q (q (q (w 0x176208805d1329 0xc7c4df828f1175 0xcc336464196a2 0x14f46b746eb85a2) (w 0x90464a840e8e4f 0xaa3dcc5a70e53 0x24ac616402b8aca 0x14f4202851c8acb)) (q (w 0x17c411f47ed8736 0x1ec35748bf811e 0x23162128b608d5f 0x22ac16382d505b9) (w 0x1e4447188710a4e 0x21143de8a01093a 0xc7440b42dd811e 0x30e465a8baa863b))) (q (q (w 0x2b641a58c2d18e6 0x23c16e81891256 0x237e00481b485bb 0x211424e82dd0996) (w 0x211424e8871063a 0xcc3f542dd8066 0x187218ec7bd10a2 0x2440b88e38626)) (q (w 0xab434d831d1006 0x17ec3c887bd0066 0x17641ab8276863b 0xf142b842778996) (w 0xc7618e886c878b 0xcec34d887f16c9 0x17ec4288791059e 0xc2c16e80331006)))) (q (q (q (w 0x289a2b8c817018e 0x37444de8329123a 0xc7404785710392 0x2dcc67b802a8653) (w 0x30b41a58c390a82 0x120c5338189064a 0xc74047832905ba 0x24aa195c32b0057)) (q (w 0x17ec1e245718996 0xf1611d85a30b4a 0xcac100858713c2 0x23c194802b0ae2) (w 0x21fc1ac402b863a 0x200c364833b0d36 0x8ec11f81c900e2 0xc6c3de82dd0066))) (q (q (w 0x132c1a488170f52 0x17c2194c08f0056 0xca63d483290b5a 0x8042c383c5117d) (w 0x11040a5804f0226 0x2c84277835f0902 0xac18e808f08fa 0x237411d402b8652)) (q (w 0x31c3c885f10446 0x62440b808f0626 0x155a015c3290056 0xda015c02b0252) (w 0x200c19680c70066 0x368201bc3130f22 0xcc18980370bd6 0xde19680c7011e)))))) (q (q (q (q (q (w 0x1cbc45d82fd0e0d 0xd2a18ec32d018e 0x2b642b243298bb2 0x139c08c87a90312) (w 0x6ac0e08329058e 0xb7407e808f0066 0xdc40b80091006 0x62456c82068383)) (q (w 0x8ec01b88170056 0xb7604781c11916 0x322c11d802b040d 0xd22015c08f0382) (w 0x205c01582190996 0x23c0e0823b006e 0x31c365402b85ba 0x235a01bc033065a))) (q (q (w 0x3b43de81c18066 0xb760c487a90f22 0x22ac39885271a31 0x4ee09d88368657) (w 0x12743bd8791108a 0xac431832b10e2 0x1ef41a582c70692 0x14fc3b8432b85ba)) (q (w 0x1ccc2bb8261197e 0x16da19dc4130056 0x2114021879101e2 0x10ec544883708de) (w 0x21e419d886d0862 0xac43188270fa2 0x1c5c40b841310d2 0x129c36d86c3055a)))) (q (q (q (w 0xda021c32b018e 0x205c436877104c2 0x61c0f4433b8656 0x20da0f4c6110c9a) (w 0x1e4407680331142 0x7a43b8833b0862 0x10e19580c70086 0x12744228a810275)) (q (w 0xe9c3c88a0f10e2 0xf042b981f10aba 0x1c6438e85a70b4a 0x218c19680c7055a) (w 0x10c43482a50056 0x68c2a7413b811e 0x1e4407681c10006 0x11f427781890f52))) (q (q (w 0x4ec40b85a70056 0x205a09dc043011e 0xab439e81090976 0x13ac5cc87bd0f52) (w 0x4ec4368869097e 0x42416e84ee8213 0xb3c00a41c18086 0x1e4407687b502d6)) (q (w 0x18ec32683570f52 0xab430880370d36 0x13bc0e080c7102e 0x216c41387d10212) (w 0x4ec43680430066 0x1e44167866c802b 0xde156869b0066 0x151c0cf889f0f7d))))) (q (q (q (q (w 0xd741ad843b0b4e 0x42616a87e88087 0x21b4438802b10c6 0x23c01582a50086) (w 0xd6c51080150f22 0xcc13b4015802a 0xdc40b404390da 0x4ee3de85d9006f)) (q (w 0x67e01587e910c5 0x205c156869b0dd5 0x15a461c41c1818e 0x30b40f681e98b46) (w 0x30f409d892b0696 0x70404780150056 0x34742f1819f10da 0xde0638036833f))) (q (q (w 0xca447c820102c9 0x316a047c08f0056 0x54152808f0276 0x5601b819f10e2) (w 0x2440b8a0f0f21 0x1e4201bc0151006 0x218c510887101a2 0x200c00488170056)) (q (w 0x2ec182408f802a 0x216c4b6811f142e 0x184431a88170066 0x544018009018e) (w 0x63441b40bb8f52 0xac2d283dd168e 0x12740048591102e 0x10c00a88031442)))) (q (q (q (w 0x205c01984e109de 0xae00a88030012 0x21c427780370085 0x2406382ad0056) (w 0x11f4015c0151006 0x133c05d8850806f 0xdc436808f09b2 0x1dc2015c02b097e)) (q (w 0x21b40478439144a 0x200c00488170066 0x19b201bc02b002a 0x1e4415682e10d36) (w 0x21e401b8d9710e2 0x31c019802b09da 0x544018009102e 0x259409485fc802b))) (q (q (w 0x72411d402b901a 0x17dc2fd802a8067 0x7240cc80e500e2 0x2449a80330406) (w 0x2a3a015c1c90482 0xa5c1008a150ade 0x7240158da10476 0xbea015c0090fb6)) (q (w 0x243ed8da1052e 0xac28088f50be6 0x15400487db1b42 0x245a019c02b0a02) (w 0x246ad403782ee 0x1bdc04884728087 0x322c03881991866 0x724063877f0482))))))) (q (q (q (q (q (q (w 0x149449a802f01ca 0x1f6c01585010066 0x1f6c0e4823b0012 0x152449a402f8012) (w 0x254049890704f6 0xce00487db005e 0x7246458afb120d 0x264004802f0fb6)) (q (w 0x904004875f0066 0x252c00487db0392 0xce00487db0392 0x5ac0b781470485) (w 0x15d42ad870f0c9a 0x86410d88ed102a 0x10c17682f3150a 0x1c40f88da11026))) (q (q (w 0x324072802b019e 0x66461984f1126a 0x322c017890704f6 0x72412080910476) (w 0x243ed80330396 0x1f6c0158da118c6 0x93c000402b8012 0xc2446a8237050e)) (q (w 0x191432489011226 0x60fc816d111e 0x197409281210c45 0x93c12481bd0002) (w 0x60fc894d0f82 0xce3c985cb0f61 0xcc021c5f70029 0xeec48780338f16)))) (q (q (q (w 0x23e3c1849d1402 0xa5414188af0ef1 0x287c4b982e30452 0x10743568753071e) (w 0x17540ef820b0342 0x1d2c2cc855d051e 0x14a42ba87b10fd2 0xf2c3c487810eee)) (q (w 0x1c7437e82ad0e2e 0x1e4c3c686130e32 0x1e0c1de83a7093a 0x1e3a04aca0107b6) (w 0x28041ee80950b4a 0x1e2c24b87830262 0x1e1c0b788d2812b 0x1c41f385f91512))) (q (q (w 0x4c4500840d0b4a 0x184432684970f06 0x25424e87930c26 0x32629a87748177) (w 0x99c16187d305c6 0x123c4b985c70356 0x12743c983630fc2 0x17e43c382c70f16)) (q (w 0x1ec43f485c90812 0x1bf404a80bb0f1e 0x184c30887190c6a 0x13f424b87830262) (w 0x25624e87930f16 0x1c6437e87511515 0x125c3c181310c32 0x14c205dc49d0f26))))) (q (q (q (q (w 0x181c2ad828d041a 0x1cb439e871d0bca 0x1d64156871908e2 0x172c30986f90172) (w 0x1e043bb85a50ae6 0x1e2c27987930796 0x14b4114842c819f 0x7c410881ab071e)) (q (w 0x7842898a8b0ab2 0x1c5c37e871d0dce 0x1c642e785cd074e 0x14a43d880bb055a) (w 0x13cc067878f0c32 0x1e243c58095002a 0xf2c24e87930906 0x125c3c181311402))) (q (q (w 0xee46f240958f1a 0x125c0988095121e 0x28e205dca010f06 0x2ec3c78b8709e2) (w 0x1e3424e87190e3a 0x25448783a706fe 0x2563c184970262 0x25405dc6130f25)) (q (w 0x23c3c74095893a 0x1e0c09880950542 0x1274019408f892e 0x10ec2c285a48067) (w 0x125c50080330f1e 0x184c1ca85e48067 0x17dc00a80958b96 0x1814293849d0f26)))) (q (q (q (w 0x194c55f40cf9402 0x85c56086250896 0x363c3bf40d18b96 0x13043ba86b1063e) (w 0xa3406880b9098a 0x1e243c087770616 0x186434e8725058e 0x11b205cc53303ca)) (q (w 0x13042c08ac10d5a 0x1ddc05c86090c0e 0x1cf42e587890f02 0x186434e8725055a) (w 0x1794703853303ca 0x172c37c82ad0e5a 0x154c50083cb002a 0x1e4c30c80330a16))) (q (q (w 0x17dc067878f093a 0x1e3c2b988f68067 0x17944df86070a4e 0x33e2fc80148173) (w 0x1e4c24b80b90b96 0xab439e872d093a 0x38a05cc0330f1a 0x13bc1f280cb1256)) (q (w 0x1dd43bf81891892 0x2e4185831b0626 0x126c31b84971402 0x2e624e87930c26) (w 0x1c641b186c1188d 0x164430c841b1162 0x3462d887528197 0x7e419083cf0eea)))))) (q (q (q (q (q (w 0x184c019878d011e 0x38e189849d0f26 0x1d4c3ba807b1af9 0x4ee0b78a1f0312) (w 0x1aba0a3c3f30e71 0x34409486171b72 0x38c14181470eea 0x2a240b7813b0efe)) (q (w 0x2e43c383af1402 0x184c019878d011e 0x125c21d849d0f26 0x51e18d87c681a3) (w 0x2e640528775002a 0x126c21d80d1097e 0x2e424e8793092e 0x32c38e85be814b))) (q (q (w 0x16c43a986130e32 0x1e3c2ba87390eea 0x1e1c1d78613014a 0x12743c9849b0172) (w 0x29604780330f1a 0x1dfa05cc5cb137d 0x17e45a88023143e 0x17543a986b118ca)) (q (w 0x106c20b8717051e 0x1d2c15688ab0f62 0x1e243c087770aea 0x1e341f78a010796) (w 0x14a430c8033011e 0x2943c5849d0f26 0x15e43ef40cb8f1e 0x2a2c1b386b10c56)))) (q (q (q (w 0xa3c10785cd0e3a 0x22ac3d887190df6 0x32c00a84f30d3a 0x1ddc3c786190a52) (w 0x28041e587890f02 0x1e2c04780330f1a 0x32e24e8793014a 0x14c418984710c11)) (q (w 0x16d4137826b1972 0x1c942f288bd041e 0x1d64396873d0df6 0x1be42e582ad0d3a) (w 0x1ddc00a84f30c26 0x1e2c1e587890f02 0x68c2d340d18f26 0x38c141858b0f7e))) (q (q (w 0x2a240b7813b0efe 0xfbc2fc87870046 0x32c24b843b01a2 0xcc3c6808f014a) (w 0x1d4a011c49d1402 0xd741bc403384a2 0x32e1338cf2811f 0x1382068c9dd188d)) (q (w 0x136a071c26102f6 0x245d1413b89e6 0x2fb46888302831b 0x226c19988908333) (w 0x10a403380b0833f 0x2fb411483028383 0x9bc3a341cb84de 0x80e0fc888a8403))))) (q (q (q (q (w 0x9bc134826d0b89 0x1c6410189310e3a 0x1ec3fa42118c22 0x3c440042178eba) (w 0x235c4d9421b8f1e 0x3c40ab42698dee 0x47c18d849d1282 0x6cc6cb84d70f4a)) (q (w 0x213409f878d10be 0x16ac13785950a02 0x1ffc113800300de 0x4fe43380c70012) (w 0x89c09f86130ccd 0x1dba136c1f90c2a 0x185440042778c2a 0x14ea150c0c70012))) (q (q (w 0x184c40242dd8e02 0xbce30a84c885db 0x27a217dc0ed0045 0x1f3c17643098012) (w 0x2404d80bb00f2 0xc7e063818b02de 0xbb213fc5ab04fd 0x2fb2176c0c70012)) (q (w 0xc0c348862f14f2 0xca60d980c704de 0x2417c89931331 0x28743fa432b818e) (w 0x8843cc87f90642 0xca45cf8bb50b2a 0xcac00182f7027e 0xc2c2c8826d0012)))) (q (q (q (w 0x4fe14e80c70682 0x2192190c47d1b2d 0x1bc19043298c26 0xcee45680c68657) (w 0x2419d83270369 0xcac3098d19018e 0xcee2188daa836b 0x1e408c80ed111d)) (q (w 0x6d40c480bb0f56 0xc2c13680c70c26 0x6d6195809b05da 0x4640b98a2d1291) (w 0x12740ab417380f2 0x62c19081a48683 0x177c0634321818e 0x62c0a6832086af))) (q (q (w 0x6d41ab8441018e 0x316c09f8864829b 0x184c0da818b0696 0x4fe063814d1c06) (w 0x191448086131ae9 0x1e417680ed02d6 0x62c03780bb0136 0x31c1a4816f0312)) (q (w 0x241e6413f827e 0x1854433414d818e 0xc8630a884e836b 0x31c00486150435) (w 0x4a433b870886af 0x5ca1acc0c701da 0x15c13b826d0636 0x31c09f818b0312))))))))) (q (q (q (q (q (q (q (q (w 0x264448187b482e7 0x15c30a8c250f1e 0x316c1a4883b064e 0xa841fa80c71256) (w 0x4fe0b9813f036a 0xdac15a87950d0d 0x240ab80f10366 0x38642574173818e)) (q (w 0x2e6425f87a3001a 0x212c4b584a31b2e 0x135c3a4879c801b 0x11346cb86e5097e) (w 0x5cc15a882d0d0e 0x3c4137800d0366 0x4fc2fb80150bf6 0x36063800902ae))) (q (q (w 0x135c3cc811f09b9 0x1ff46cb836b097e 0x17ec00687f50ff2 0x55c09f85f7002a) (w 0x4fa006c0c70012 0x2a7451041738d3e 0x5cc09f800d0862 0x29e42f4400d893a)) (q (w 0xd5c19082a1018e 0x54006849d02ae 0x31c00485fb0bee 0xc6c15c400d827e) (w 0x12fc26b8775023e 0x1e1c226877d1b2e 0x2401181570b2a 0x1a140068003018e)))) (q (q (q (w 0x1bc342400d801a 0x195c00a4173801a 0x62409f80570bee 0x5cc006806f018e) (w 0xc54135830482e7 0x1bc0b982a0836b 0xbe427f400d801a 0x10a0b9c0c70012)) (q (w 0x24ac063426d84de 0xad413682ec84ef 0x3b40b586470c5e 0x5bc0c5809b00f2) (w 0x31c17680bb04ee 0x36aa136c00d027e 0x5bc1ac42778b3e 0x158457b891f04ee))) (q (q (w 0x89c06380090bf6 0x6cc19480bb027e 0x10c006826d05da 0xaac2ff42b9827e) (w 0x5bc0c4831f0f56 0x2eca155c2ed018e 0x195c3e787ab058e 0x34063817700f2)) (q (w 0x3405d82ed04de 0x17dc00a826f0556 0x4fc6b9809b05da 0x184c15c826d001a) (w 0x534136c00d07ea 0xff43d542ab801a 0x13fc0b7831f05aa 0xc9c2fb801504de))))) (q (q (q (q (w 0x10c40e2807d0556 0x161c6b985a50136 0xfd417680bb034a 0x31c004826d05f2) (w 0x89203ec00d027e 0xca40d98275058e 0x2ec176807d018e 0x24b40b54225801a)) (q (w 0x5441b18add01da 0x15042fb8413002a 0xfd409f82250f0a 0x5ac32486c100fa) (w 0x3405d82ed01da 0x31c2208dac827f 0x36ac0f689f2844b 0x4fc0e2843119ee))) (q (q (w 0x26c05d817700f2 0xfd403e80c7044a 0x3f40ab400d801a 0x2ae04380aa80fb) (w 0x2f8209fc2fb1a29 0x2f3c021422580f6 0x6244e182c718c6 0x3414182ed027e)) (q (w 0x7a4631426d818e 0xa0c1fa834b03da 0x18bc13680c7001a 0x4fc0b541e98c8e) (w 0x1ca413b807102de 0x242188cf7143a 0x3414183f505da 0x245a136c1e9018e)))) (q (q (q (w 0x29440b7809b027e 0x7a406382ed0696 0xda13ac26d038a 0x169c220809b027e) (w 0x9b40e2827503da 0xfd417680bb03d2 0x31c495817283d3 0x10c43dc417383d2)) (q (w 0x24038807b038a 0x31c006828307ea 0x55c626890e83db 0x197c353837512b6) (w 0xe401a850b0376 0x261c088854f03b6 0x18f405d81e90012 0x71450e8cf70862))) (q (q (w 0x18bc159800d07ea 0x26c0f6816b0c8e 0xbb409f80c70316 0x10aa01ac17302de) (w 0x17dc64a858f07ba 0xc1c00a81f10476 0x1eac18581190cae 0xd416382d5068a)) (q (w 0x240405d8009034e 0x26c0f6816b0c8a 0x5bc176813f0316 0x5cc0c48a1d19ee) (w 0x31c006828307ea 0x8840a64035838a 0x71450e8035034a 0xbba01ac1e907ea)))))) (q (q (q (q (q (w 0xb5400a85f70bf2 0x6ac15a82b304de 0x3414180398476 0x19144a181890176) (w 0x7b40b586470c5e 0x4fc063818b0136 0xd40b9816f05da 0x46413785ee8223)) (q (w 0x6241fa888f0606 0x7b40b586451202 0x4fc063818b0136 0x6960b9816f05da) (w 0xc2c0d281f10071 0x62405d800d0506 0x191c31786451286 0x62c04d81ed02d6))) (q (q (w 0x5bc176813f018e 0x32ba01cc03502e6 0xd1416382b30356 0x5ac323862f0072) (w 0x4fc0c5809b03da 0xa0c0b9816f05da 0x81a01cc0c7001a 0x6ac00a8c8b186a)) (q (w 0x69c16382b3179e 0x694185814d068a 0x5ac323862f03e2 0xd8c0f4897d03da) (w 0xe42d2841304f2 0x26c006828307ea 0xbb409f80c70316 0x4440b9816f006a)))) (q (q (q (w 0x59448e88f8806b 0x1bc1a5834918b6 0x31c00682830012 0x4644444039806a) (w 0x4fc56c805705e6 0xa0c1a582c70cde 0xe415080c7001a 0x2417b88f880df)) (q (w 0x31c01a800d0506 0xd141b988f88137 0x3414180090136 0x26e063806f0312) (w 0x16f205dc49d0069 0x1b5c64a8519086e 0x5405d815704ce 0x191c31782b504de))) (q (q (w 0x5bc11f807102d6 0x8ec150813f0356 0x34141809b006a 0x31c004803900de) (w 0xd8c2dd851c8223 0x55c08885f50916 0xb1c13780150176 0x18bc36b82b3056a)) (q (w 0x6ac038816b0c8e 0x4fc04d823b047e 0xa0c004806f02de 0xa8401a80c7001a) (w 0xcac01a400d8072 0xd42d580028073 0x62439d80568007 0x7c41a2834b0616))))) (q (q (q (q (w 0x31c0048157001a 0x388c02b406f8d0a 0x19bc10c83490312 0x340f8868500de) (w 0xc063800902ae 0x15a001c035093a 0xd240b781891196 0x1bc163866f0432)) (q (w 0xe4150849d02ae 0x3401a80c70012 0x1844001c003002a 0x1e4a01ac689001b) (w 0x205201cc77302ee 0x1d1202bc8130172 0xc40a857f02ea 0x1b7c39e8aec80df))) (q (q (w 0x26e00182ad0fc6 0x105c2ce83351155 0xc15687170a66 0xc04385368173) (w 0x2ec451882c8177 0x4464238814818f 0x26320a6c003094d 0xc45041658006)) (q (w 0x1d9c071884e82e7 0x64c0c7866a834b 0x172c3ac41c58322 0xc120edc003089a) (w 0xfea0f4c1290626 0xd9462c88f30102 0x48c1fb41ed86da 0x88650188148247)))) (q (q (q (w 0x77c13782c90a99 0xf0c2698dee84db 0x9bc117839684eb 0x52117c00307a6) (w 0x13ec00a42778b8e 0xa862d5850084f3 0x17b2155c003067d 0xc2f242b98006)) (q (w 0xbbe230801485db 0x52179c5ab08d5 0xc30542f788ce 0xc7e0018598862b) (w 0x1822190c0030c0d 0x176c00a43298006 0x9ee13d80148657 0x1c1a19fc0030ded))) (q (q (w 0xc38543578006 0xd76001874086b3 0x1a72156c0030559 0xc38943658006) (w 0xdce001871886cf 0x28ba1bac0030e5d 0xc39a43798006 0xe560018b3a871f)) (q (w 0x2bfa1cbc0031735 0x16ac5fa43c58b56 0xf36001874c8797 0x1eb21e7c0030eb1) (w 0x224c00a43d38006 0xf7600187e287b7 0x220a1b7c5ab06dd 0xc0b043e58006))))))) (q (q (q (q (q (q (w 0xf9e001874482c3 0x2dba1f9c0031121 0xc60f43f58006 0xff6001889a87ef) (w 0x22a220bc0031139 0x16ac38f441d8006 0x10ae2d588b28853 0x22aa216c5ab09c5)) (q (w 0xc46344378006 0x10ee001868e8873 0x92225c5ab0cb5 0x16ac23a40258006) (w 0x1562d5805488c3 0x1bb2111c0030445 0xc19144678006 0x2be00180ae8647))) (q (q (w 0x116a235c0030dbd 0xc05e445b8006 0x11b60018982817b 0x24ca237c0031231) (w 0xc05144738006 0x60600181808147 0x1faa23ac0031411 0xc087449b8006)) (q (w 0x129e0018a22821f 0x14820f0c00303c1 0xc27444af8006 0x13060018a188977) (w 0xa02265ca4d0029 0x16ac49f42818006 0xaee2d582ba899f 0x273a23fc00308fd)))) (q (q (q (w 0xc07444dd8006 0x138e2ee801481d3 0x137a273c5ab0da5 0xc45d44df8006) (w 0x826001820889d3 0x28fa275c00312c5 0xc09744fb8006 0x5614a8014825f)) (q (w 0x19c214ac0031015 0xc0a044ff8006 0x140600189c48283 0xce2289c5ab1191) (w 0xc2cd43398006 0xf4600183d08a43 0xcf2153c003054d 0xc0a2433d8006))) (q (q (w 0x4560018114828b 0x1902296c0031721 0x16ac01745318006 0x34600180d0805f) (w 0x27720cfc003033d 0xc10145378006 0x84600182108407 0x9a229fc5ab1799)) (q (w 0x21cc06e40038006 0x9a6156873c81bb 0x151e26285e70299 0xc1a2a4c2cf09d1) (w 0x47c262831b07ca 0x153e137835687cb 0x35722abc4af0fe9 0x265a2b0c37309e6))))) (q (q (q (q (w 0x140048c8b03de 0xc4c2d783208acb 0x13cc2b288110e8e 0xdcc39e871d0ab6) (w 0x81c102858d055a 0x8742b481f10ae6 0x15c62b48cfa8adf 0x163c25e835f05e5)) (q (w 0x2c10e8569146e 0x81c2b8857980b2 0xc822b8c569043a 0x15942e588130626) (w 0x81410385730b1a 0x15bc156873d043a 0x12742b845658ad2 0x15bc2b2886b08ae))) (q (q (w 0x124c1e245658ad2 0x2c15081c90a4a 0x124e2b4821d040a 0x20122b7c9310019) (w 0x1cf419042018402 0x8042e58313055a 0xb1c55588188403 0x9bc5f689b50606)) (q (w 0xdf432183208ae3 0x15c467088050fe2 0x18d444687250e7a 0x341b282ad0d12) (w 0x149c64581ab0402 0x124c2228727132e 0x28dc2c68579097a 0x115c0f8857319f6)))) (q (q (q (w 0x87410280590aca 0x3f415a42018ad2 0x12bc429445784de 0x15a410082068927) (w 0x30142564201843a 0x36843df44ad8e92 0x1634102820704b6 0xae212dc21d0ad2)) (q (w 0xab439689970a4e 0x15962b4821d0b1a 0x204a2abc5570ffd 0x1aa2b8c9a3095e) (w 0x4e4256406b895e 0xc9413b844500d6 0x2a1428c8d910546 0x322c4cb81a303de))) (q (q (w 0x163410281f10ae6 0x8742b48207000a 0x1b9400686350616 0xd1410080cf029a) (w 0x15cc2ab82d10ae2 0xb1c12d856903e2 0x27443fc406b8aca 0x1594163825b00d6)) (q (w 0x21aa035c201019e 0x15cc03588390926 0x804067856903e2 0x132c27e84e280d7) (w 0x1634393806a8273 0x32720d1c569043a 0x81c00281a303a6 0x8141b08a850272)))))) (q (q (q (q (q (w 0x1634035858f07c6 0x15a410080cf043a 0x39449a8b7480d7 0x1e941e687a28347) (w 0x7be38e837283a7 0x9ac5e2829309b9 0x532100c00d0c6a 0x9bc15d42058db6)) (q (w 0x35143f8421d8fe2 0x153a12dc8111026 0x20543c78801059e 0xa8e13784ea8527) (w 0x1e6425f81471009 0x15cc1904345893a 0x20144ae86f887c7 0x1d7450f87f08927))) (q (q (w 0x124a0bec17d02fe 0xd140be417f893a 0x5f60118a010f32 0xbb426382db1581) (w 0x33840a386f90642 0x1e643f987af0636 0xab439e872d100a 0x8c24b8b211002)) (q (w 0x7820a3c345093a 0x8fc3ff83ed03e2 0x23c420683a70776 0x25240728071141a) (w 0x13b44f487f51186 0x5f41a28a1f028e 0x2804011814d1272 0x51e0bf87f10f32)))) (q (q (q (w 0x24e43cc88c30ef9 0x51e0a38ba3029a 0x172c4e685890641 0xb1c29a82e282fb) (w 0x5fe0a385e30df2 0xdc08984030fe9 0x11146da875d15fa 0x1b6c5c484890ff2)) (q (w 0x13643be814d1272 0x127451081571746 0x51e0a3817f100a 0x1e620bfc2051711) (w 0x1d72102c77d02e2 0x130c0f642db992e 0x1ffc06787f9026e 0x2e8c4d2848b0086))) (q (q (w 0x53436186db0dca 0x51c3be87af0ff6 0x55c21987f50826 0x4de53e82050b62) (w 0x29b418a89b91001 0x1fc417187150666 0x20143f987af0ff6 0xab434d873d0166)) (q (w 0xe341d084a30746 0x4dc25f8b9910f2 0x2ce16d820502de 0x4de0598ba3067d) (w 0x27542948af505c5 0xab439688050ffa 0xd8c27888b083db 0x1fe2068c0d109b6))))) (q (q (q (q (w 0x1ffc0688205819e 0x20fc38e81ed0086 0x10cc3fa8801028e 0x36d4209839d0882) (w 0x2e8c01240d1830e 0x13443fc81ed8166 0x61c2d880d109de 0xb6e171866c81a3)) (q (w 0x33a1a2c0b30fe2 0x7b43fc839d828e 0xe8e18984e88743 0x62464d44038166) (w 0xb8c2014493999a 0xe861d084930fe2 0x2cc256c4fb0ff1 0x3443ae807b073a))) (q (q (w 0x1d72257c3a10fea 0x1ec27d44c381c6 0x8160948204898f 0x130e40080d10985) (w 0x1fc2203c77b080d 0x30a2261c4070986 0x106c0a380b315c6 0x1ffa265c0d10eba)) (q (w 0x18b41ed87d90002 0x1fcc3d787fb0a8a 0x2c32000c7fd0166 0xd1c17a8b9f00d2) (w 0xd8c1b68001176a 0x245c32486c11496 0x12840ab8ba301d2 0x2cc251849d1442)))) (q (q (q (w 0x1fc40c4875d028e 0x1fd406882170996 0x426884ac8003 0x2cc40084c3042e) (w 0x85c09b400181a2 0xa22034c49d01a2 0x81430b87ff093a 0x1a420387f11442)) (q (w 0x2cc068875d0002 0x1a61d08001828e 0x5ca000c001095d 0x1fd405984831746) (w 0x1a603480d10eba 0x357a068c6fd06e5 0xb3c3c540e983fe 0xac46a982ae826f))) (q (q (w 0x8be11784ba83ff 0x8d2144c3330395 0x1a0c31281ad049e 0x34cc2da424f82b2) (w 0x148c40842af89ea 0x149c06e8a4b0a1e 0x5340b289310d86 0x1f6c2c889f7001a)) (q (w 0x5aa06ec75f0836 0x28ec17642f58b66 0x112423b83ce8667 0xe4e1c9899c86db) (w 0x9fa1d0c3631495 0x1c941b242998532 0x666137819887b7 0x532224c2d105c9)))))))) (q (q (q (q (q (q (w 0x15c40c44a39362 0x12b61898a0480af 0x144a134c26913f5 0xc2c0cc41038206) (w 0x14e45e74199858e 0x12be0068689083a 0x19ea261ca4502d5 0x1b82047c08f1172)) (q (w 0x1222265c8870252 0x39403b83650dae 0x1042248c491088a 0x1db226cc33f00e2) (w 0x1d843b487570422 0x10c27e827689bb 0xa0c60984ba84ef 0x13f613780ce89c7))) (q (q (w 0x30c2078c0f10309 0x616495834b18c6 0x13a41f384771a8d 0x303223bc9bf04d2) (w 0x7bc51c4519891e 0x14d629b891a83df 0xd441a985cb079d 0xa0c0fc81e08a8b)) (q (w 0x6122abc353069e 0x5bc4d7456595b2 0x1934218833b0f72 0xa9407e883d0dba) (w 0x126405788288ad3 0x12f406783b90542 0x132c3c08105103e 0xd441a780e50922)))) (q (q (q (w 0x207a057c37f054a 0x24c4928699129e 0xd3c05788f100e2 0x15a440e847d06a2) (w 0x5bc19d40af912a 0x31ac1ff40af815e 0x5340f086c303e2 0xd342ab80af1036)) (q (w 0x2be2a98353069e 0xc4c336826d1669 0xd441a989d8820b 0x2bc021882284db) (w 0xd441a786d4815f 0xd3c1a6853488fb 0x9b61ed826c8997 0x9b402140af815e))) (q (q (w 0x14d60bd847284db 0x14441fc87650ab1 0xdcc37d86c10e3a 0xd4c1a7834d06ca) (w 0x9b441180af1042 0x144429388ee87f3 0x15cc1a683650df6 0xd4c1b9871d0ab2)) (q (w 0x2bc410826d1046 0x2be1fc881b069e 0x11f21fcc1790f01 0x16e223ec14d0dca) (w 0x231450043db87b6 0x9b40f788228aaf 0x2bc4128353069e 0x9b623e881e815f))))) (q (q (q (q (w 0x10c00a447d819e 0x14de29b83fe8ad3 0x11f41a8835307b5 0x15b6188856c87b7) (w 0x125e1bf84971169 0xd340a686db090d 0xa2c0f1448786a2 0xf3c2398501086e)) (q (w 0x20a43c082e107b6 0xd4c243881d093a 0x201c1aa83510f6e 0x2bc3f9800908fa) (w 0xfe440341e38a16 0x78c05787f30012 0x181450041e38fba 0x10c42d085730d8e))) (q (q (w 0x2a2c24e88288517 0x21d4293828b104a 0xd9c1b289e70df6 0x78c4108353069a) (w 0x206c26587dc83c7 0x121c40e41e383c6 0x151423e41e383c6 0x7bc412428b9052)) (q (w 0xd3c41182a117fa 0x78c0e4847d06a6 0x9b20f1c0af0fe6 0x78e14581e30bf6) (w 0xb14072849d11a1 0x99c37d85170356 0x5341ed83650db6 0xd4c1a681e31042)))) (q (q (q (w 0x2be05787f30516 0x49e040812702d1 0x78e2a988fd03c1 0x7be0b3888105c9) (w 0x9b63c189a91055 0xfa2145c2610a69 0x59a1a6c2430b62 0xd740ab434f945a)) (q (w 0x253a1a8c36306fe 0x119431041018202 0x13cc0f083a7097a 0x28021a9c0070a16) (w 0x87c4374355943e 0x23c21edc8151002 0x14bc17643e981ca 0x11f629482b887f3))) (q (q (w 0x63c0ca8c4b0f89 0x132e326800c890f 0x3522280c0af0d51 0x25c03b452f9976) (w 0x14ea04bc36306e2 0x188c30f8703021e 0x14bc0d58517012e 0x25e05780b70c9e)) (q (w 0x43e158892902cd 0x28c0ef839708e9 0x2440a857f00de 0x3407686a51002) (w 0x1e9c42c87cd06ea 0x15fc2744167815e 0x8ac4a44371902a 0x53403783fd1272)))))) (q (q (q (q (q (w 0x20540ba857f0f4e 0x77c2c189488a2f 0x1bc49c826b0416 0xdd41ee83fd06e2) (w 0x1e9c42c87cd029a 0x2bc40a81750afe 0x2dc00480cf00df 0x1e3a0bac12b0226)) (q (w 0x44c0a689390f6a 0x5d4400812b0f4e 0xb940ef8b5682eb 0xb9635286350eb6) (w 0xdc62648c2506e9 0x14d63d384c90bfd 0x24e4036c06d068d 0xa5c1498835029a))) (q (q (w 0x33c14c827f0436 0x252c1ff421b9086 0x15546498501056e 0xc542e8886f0af6) (w 0x1f3405b8329139a 0x1c0058bd310b2 0x7ec00488150626 0xb1c27441fb90ce)) (q (w 0x12940b78c930527 0xf641ad835f09de 0x7ec25f84bd078e 0x1b0c2fd87470626) (w 0x5d4156814d0e7a 0x1c0058bd304ce 0x210c41a80cf01ae 0x7ee10d8009102a)))) (q (q (q (w 0xa0c4d389390f95 0x86c004881503f6 0x7ee41a88430f1e 0x35ec141879719ad) (w 0x17ec15080550e8e 0x241c088150a16 0x2f4c13380cf054a 0x10aa10dc0070016)) (q (w 0x33c196849d0306 0x60c03688148307 0xa5c41a814d1272 0x7ec10d829904fe) (w 0x1274216406d819e 0xd9c3918267129e 0x2c5e9806d0bf6 0x189a0c1c0cf000e))) (q (q (w 0x1bbc15a8d33036e 0x1ba0fdc0af01fa 0x33c05b806f984a 0x9042698b788437) (w 0x7242928cd70a86 0x17ec150805511ea 0xb1c06d84e8856f 0xd9c391842d1926)) (q (w 0xa0c10d80cf056e 0x219c40a831302c2 0x1c0058bd304ce 0x35c0ba806d0bf6) (w 0x2d544b08db28653 0x3f4038809100b6 0x69c103823f034e 0xa0c194880104fe))))) (w 0x33c40a831302c2 0x17ec433800b04ce 0x1b60c1884300da 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12215099446),(1,702640709861376022),(4,1581239),(6,432),(7,98967590600851),(8,810742502202146832),(10,8634044614227690414194),(16,172636010537010),(17,1761304),(18,6107168790),(21,127005874454574),(22,69823804979453883109982376),(23,1040432126954569774),(24,7896138809285666750528),(25,648554083757973528),(26,311),(27,1288072925815160849),(28,136349106503713),(29,1040449725517127830),(33,1925234),(37,119858981978135),(39,544755279439118145865691332752),(42,1040455771018829939),(43,74962256307210263055564860),(45,1080969473349779489),(46,8634058125027579355278),(47,94909310735715783997251610),(48,1558304301049856079),(49,9150566894760553275417),(52,100066094932022),(53,15906488491),(54,73753330420041643765948528),(55,8855301932278665314322),(58,117578587792389118355488785),(59,1753174),(62,117659958435863),(71,8892299034010014236811),(74,8121114728),(75,147288728388744199039159455781575997595465213963668188943005917194),(76,113259563843727),(77,517964540789882906),(78,14362787991),(81,175926222979101),(82,15503908888),(83,299615645351229325294250237986),(84,282282671486287056044596518944),(85,1288079526509010966),(86,16174547089),(87,67),(89,12214255649),(90,9150638968851023798327),(92,4464621016031213133857),(93,43433863675930),(94,8782530966338704686193726175051790),(98,136352327729185),(99,8043708193397885108250),(100,106115220340760),(101,1040432681274695731),(103,1794162),(104,359),(106,16712081639),(109,131948912058401),(110,4016392523092514450816431739633678),(111,8855405529915917942896),(113,7583834129),(116,113811198943371),(120,11437526309087280939033),(123,1396163716931960851),(128,8523382168583600005267),(129,968374536943755379),(130,6491148534273734228535672815599648),(131,14362534027),(132,544997684231462937),(133,1121522765751042255),(134,3408064),(135,2066283061724913549334),(136,10552618593932085690455),(138,50032745381907),(139,70730204146717879035895949),(141,819740900195745819),(142,282282671486287042300231286798),(145,104584702257691367991533587),(147,1288079526508888075),(151,981897980678881312),(152,14228791503),(153,136903090692231),(155,1035883993750773815),(156,75264524655616365983866994),(157,109412029935226482185691215),(158,7870322672226120318008302663680034),(159,450583),(160,6107086862),(162,274750367286427673),(163,12214755382),(166,428),(167,8855419001676365160480),(168,1504246261309030414),(169,36574323063397022435729448),(171,14362787926),(173,136123914217833421882641177194563043934214),(174,8892384607350803603625),(175,2028404388097315963414624241598479),(176,58827899027503),(177,129207046365387),(178,62129386946608),(179,594258371096500077754392453138),(180,157232310468622),(181,157232310435854),(182,157231907782670),(185,43432856961041),(186,1080984317495238768),(190,63140784256101981316972237160154890268),(191,63228026216470),(192,292760366004445198),(193,73753330420054288149667952),(194,1053948427422236832),(198,14362877975),(203,91819019944070),(204,94912114672356136280023095),(205,828762946549137542),(206,124804368777350),(207,2398288421857022713882),(208,14905419600110310195234),(209,69823509827029160740732951),(210,1080983767000760385),(212,194621209362531),(215,2089335797133173826439968242941962),(218,1414193508469940250),(220,7627097171416228316220263823319101),(221,10847144907794660253702),(222,10847144912192706764806),(223,1053942930199666860),(224,7637875372410832822414),(225,136903090765857),(226,247723820377620494),(229,777520040665260330118545809455),(230,409863303976976406),(231,8523413684433464967302),(232,981870486714064929),(233,70730646652354481600380956),(234,968388282987135177),(237,544998783407841367),(240,58830449360938),(241,69520318695538267999698986),(244,172629432999986),(245,936859234150260878),(246,117659958730806),(247,2398346976348357214230),(253,51509958133631061579194132508990128138),(254,10994736874783114616842),(255,767611684168065468537604784168),(256,517972786523054127),(257,32342455320773887665758242),(258,100063208980507),(260,58830046847036),(263,1612345298024603689),(264,34156102457741298341634082),(265,113812406673550),(267,927841588460568591),(269,8855423549262565367920),(270,70730646814520904912887872),(271,1441218405574565920),(272,886437612163876186140134916160),(273,292766964819116057),(274,12322934004626561294353),(278,3288653839),(279,517944196871700502),(280,941366134459334672),(286,96218408665131),(289,12886179873),(295,3367566349224661081091790417276970943113256970),(298,8043708263223383293984),(301,7261682063566002567025611843829807),(302,136903963189393),(305,869290946961080462),(308,62129588371516),(310,10552501493737053495322),(313,11289920813158069854226),(314,8080619774019407945867),(315,1099004767009914994),(316,129208120270962),(317,100617327632498),(318,11142315362309238030383),(319,100067639189619),(320,828762940776906778),(321,1425454),(324,6369444173129997091771864366571553),(325,62126769504273),(328,1053947876390813729),(329,101709188136992),(330,30225580753343275612766225),(332,103916064104563),(335,12766128769493858074652),(336,15705333875),(337,517972784711065626),(339,481920897947926575),(341,1441187618644951072),(342,413),(343,67133519155187911042231414372339908647),(347,39881525652447133173284773526313844851),(348,206716307046456),(349,70730646814484620961644594),(352,8486484114704615989280),(357,16711917725),(361,129204361502859),(365,11807033205447031529504),(366,960749673774033640112840310822),(369,136352328237113),(370,8782565638935674197612815825846304),(371,614054529363309102598229131288),(372,2434136759790973803798492227059736),(373,105557411684375),(374,206716307144808),(375,117112149532786),(376,1080977167783157775),(377,963886882650996851),(378,391858249705635854),(379,118211661160562),(381,14428856343),(388,1288135607105216566),(394,208914457788476),(395,1080943082922696719),(398,292764765795909654),(399,1657386792527921200),(400,208914994790460),(401,463901001343385614),(405,136905641074802),(409,1693485965002088564),(411,56829182271844811085889124122635739154),(412,940931148202611768844542771256),(413,16174932128),(414,292764764923469850),(415,2147663886),(416,16711598166),(418,1441288233086795830),(422,118210385420321),(423,270239069534109718),(424,1040445326732214327),(425,36558212244342111552862467683999604778),(426,120960709042321),(427,30790016974870),(428,544983387359035417),(430,5839044663),(432,136905372598441),(434,420),(435,416),(438,517967839459205205),(439,16443146355),(440,131951865233430),(441,424),(442,2147696662),(443,12027736550504451858438),(444,47830903504921),(446,1693419988130267192),(449,3539127),(450,1085496167016816806),(451,131956025983003),(452,8486470663288824971398),(453,4746653365566915461945481910894726),(455,14021083914121373245469),(457,13208332681419567013961),(458,517970588104056911),(459,1441187618443493401),(461,136905372786896),(462,14698332214),(463,1117024664621293736),(464,12323321319691535917070),(465,4362534944),(466,544755278406032920444406988938),(468,1540287703248683087),(474,12175256455500821782538),(475,262471398731836522570574807046),(479,26297162157928486757777430),(480,1049465169229766826),(482,824250001341431923),(485,69519986919880963575111795),(486,517972787932479526),(487,63779392733266),(488,435578046347548524027308050943971300679686),(489,35737349390365),(491,131948912238615),(493,96723216235200369814011936),(494,4026941466),(495,12470512455318239862802),(496,12282200097),(497,208923115028540),(498,14021083914120836374557),(499,35738154827808),(500,1040449725315268631),(501,986406530055807183),(502,8634112154473641828406),(504,11142342363015744405542),(505,26391433527334),(506,25233924197),(507,43433863675926),(508,1693419988130259017),(509,1504246261309063182),(510,4026875930),(512,8855473096552094556231),(513,100059920662582),(515,136903090774173),(522,123314603015258981840576578),(523,292766964282212369),(526,63225945579546),(527,1053900591283511351),(528,1116971876250738704),(529,247613398288011824690650169360),(532,13873068568086284468280),(535,116562259992721),(539,8121024568),(540,927827288299667478),(541,129361814882671981649723418),(542,14228791441),(543,132506655105243),(548,11806461178467179749408),(549,69521019978094682364231795),(553,12470404365078758055954),(554,12470512451469814947858),(555,1396179112242372646),(557,981897978128367638),(558,968387733029568659),(560,950360137830416499),(561,119859652853787),(563,571983612963129057768741535770),(564,1612416770911297606),(565,50583642456090),(566,517964540790104090),(567,500915584819723041118006952914951292125218),(569,35737886392352),(570,17780452848009835958736776225416757266),(571,2434171436923259975317096075903008),(574,1693419987928932408),(575,1657386792527667271),(579,1612415116274950179),(580,188022327492630),(581,188022327394326),(582,1540278906820018198),(584,1728663),(585,118211393101981),(586,128649974521889),(587,127008023109774),(588,16711868620),(589,50031470313497),(593,47834259308566),(595,56630687948822),(598,12886179901),(599,7121163851617876000790),(600,1558296054712582170),(601,1558295504352788506),(603,995415928132460742),(605,1745010702),(608,5839044630),(609,1288115264998785038),(611,50033080926225),(612,131951865233441),(613,287),(615,7505070978810781986970028349177906),(617,121510733349021),(618,262473513392659557448776220682),(619,1121528813198770333),(620,932356186827915286),(621,13355951674954057736271),(622,8633724806968509849616),(623,8855220860884947009568),(624,4362469408),(625,927837190413828118),(626,927847086018904097),(627,7505085835300621971024521898885170),(628,35738154893344),(629,58827227914266),(634,194620672491619),(635,224308023345251),(636,936862535235518603),(637,6107168782),(638,14697291827),(639,58827899002906),(646,1751936541212762118),(649,824254949143666803),(650,113811735502894),(651,8855301932278463455258),(652,126457998794886),(653,8855491033430806093867),(656,13577312604387119996975),(662,2398346971950981840922),(663,828762947891388531),(664,8295785334684867015603541810364448),(666,1080949679992487958),(667,43435675926542),(668,106113609998393),(671,1040451923734741107),(675,481935193209544730),(676,292766964819165209),(677,856725237389638869256136818714),(678,6368939089060312347606961734664232),(679,63225677144086),(680,60153936233633231935701740852378722318),(683,129207046365382),(688,517973337956999210),(690,1053948427422138525),(691,1288079526509010976),(692,968387731620257906),(693,10552573555734372728864),(694,172627688046621),(695,303),(699,1657386792460812368),(703,1080969474155085885),(714,136905372688544),(715,1540278906014588953),(724,12766061192959392145434),(728,14429692049),(736,203417369329699),(737,113260167282721),(752,981851245260578873),(774,594281947732747471301391278134),(775,8486322008206566809616),(779,6715096763726681030673),(781,544971292731113504),(782,96722588789153246367678496),(783,14351864145614343323654),(784,8486466158039661658246),(785,14499438098204019736582),(786,14315123789751604543522),(787,14942159955973048975366),(788,15089733908562725388294),(789,15089887040847405711394),(791,3449143),(792,10552623091485069541402),(793,111829881547431942942285874),(794,3547451),(795,14832853192),(796,91282754745906969293742122),(799,927847086824210493),(805,1053955567737233451),(806,3547423),(808,1288072928499548177),(810,138851822372180542020913183647253517320198),(812,824241204979908742),(816,8486466157489234174016),(817,129660504260980009196535822),(819,1117021362126258219),(820,157236001480729),(822,175926222979104),(826,2271877479334687806636249575604240),(828,282280554095039643588122443794),(831,1085487920612253835),(832,136903157612701),(833,14351864157160289263626),(836,3547447),(837,21072592925),(838,106115221528733),(841,206716307136568),(842,981890277923299383),(843,14362001441),(847,136905372819687),(848,120410483171473),(849,120410483466397),(850,3547457),(853,3318099),(855,3357663241523586924561),(856,15052993570294320398402),(858,11745321099),(859,3506289),(860,4464630027628312977433),(861,132505044336782),(862,119858981683227),(863,130875075275209289555632142),(864,3481935),(865,3514703),(866,86445797025743315833053216),(870,58032387354609374378450970),(871,1080944184179867760),(875,3449175),(876,172630640795674),(877,3514711),(881,136905372688591),(882,3514715),(884,113262583201825),(887,1396163716999209010),(888,1116972981198831736),(889,8633940996796946661425),(893,3449191),(894,3481959),(895,157232310493206),(900,1288079524898275353),(902,4243043901718992781334),(904,277331515939561726010775109666),(906,175926222979120),(909,927808048926761015),(910,3481963),(912,247611886577276425851256455200),(913,3416435),(914,3449203),(917,1288077325875019802),(921,62129588273200),(927,8855238887383789076534),(931,4362485802),(933,62129588469840),(935,74962034874235885373218976),(941,1441187618913386528),(975,2398346971950310670350),(984,66528239034471),(988,8892267506062165663886),(991,9150670556728430788776),(993,981864992377716826),(995,66528171753532),(1003,4243165518152532705305),(1010,157233853997081),(1011,12886081569),(1012,66528037625912),(1014,9187564043226314301583),(1015,1630431714076123171),(1019,14942159963120948363279),(1055,3473521),(1056,62129588420650),(1083,196819561537571),(1085,113813011112078),(1086,1360149213027319825),(1087,3383583),(1090,62126769430560),(1091,157236269940758),(1094,3449209),(1095,270239069131423758),(1099,1693419988130340967),(1100,126458467762203),(1105,50032141525024),(1106,4464621008333423632416),(1107,508942496047685664),(1115,1288149350664634390),(1120,10552519474048621871126),(1126,10552519508133482332182),(1127,119852807938071),(1129,157236269940750),(1130,1360145914559586318),(1132,113812742217870),(1133,74962293200719307437859016),(1135,136352395165852),(1136,1121528813803233487),(1137,11806956639300933394464),(1140,1044962122311065646),(1144,1040449725315334286),(1148,1035927981598785704),(1149,11141234734),(1150,8634112159971199967296),(1152,3416379),(1154,106115489857593),(1156,7302553858654636807934968194465862),(1157,9150670554525582319784),(1158,121510733422799),(1159,1040449725382910154),(1160,136903090479249),(1161,3481903),(1162,891425033308082321392344514600),(1163,1288072926284922897),(1170,409872651033772046),(1171,127005942538286),(1176,3547439),(1178,1040432131183337622),(1180,3514655),(1181,1288112511857721361),(1185,3416411),(1186,113813212414094),(1188,157232310493198),(1191,8523382168583599734931),(1193,132505916407953),(1196,7822356349788219818144),(1198,136351656190009),(1203,1044962120432017583),(1204,105558955261975),(1211,103915594293263),(1212,13208954238095219023970),(1215,100617059377294),(1216,126454307012635),(1218,12765664862997775466522),(1220,3481969),(1226,8634058125027579117706),(1229,8560329705974331482318),(1231,103916265373852),(1232,113255536771095),(1234,188022327492633),(1235,3506368),(1237,1360145914492403726),(1238,132505916383377),(1245,120960172171409),(1247,63779258589244),(1251,132505379938511),(1252,16644751565),(1253,14765596832),(1254,1711434386572542012),(1261,1288072927291588630),(1266,132506990534801),(1267,3416427),(1269,132505044328590),(1270,9187527987483609186358),(1271,1558308699096408093),(1272,1085497268072161425),(1275,1080969473349263407),(1277,1711429987989159996),(1278,129205501902912),(1280,1761484),(1286,819750799357165583),(1288,1288077324331466777),(1289,1040449725315760270),(1296,2040012),(1302,157783945461786),(1308,1630365194696540234),(1310,13873037025297109098521),(1312,10551929466763308433433),(1314,10470162465),(1317,12322933991431280402446),(1320,12953518225),(1323,12618505271264322183190),(1348,132505916858528),(1352,13208386729564038815782),(1353,8560329705974331457736),(1354,1040455772629491847),(1366,14295892128),(1367,1080983767806246939),(1371,1288072926284955665),(1372,96718234826095207838384153),(1381,8634058125577939419334),(1384,1012721393541574235948188811274),(1388,106114483224733),(1401,1441218408795873321),(1410,1441187618040840209),(1412,1842008533760172038),(1417,1441218405574549536),(1420,1630361895557636173),(1422,127008761258150),(1427,132506654998729),(1429,1540294300318351379),(1430,1121528812595183789),(1431,1121523315976560841),(1434,175926222913568),(1438,16175128777),(1442,1044962122311327951),(1443,1035945575999725770),(1450,1288077325875019790),(1455,127006881923177),(1458,1288079527045947424),(1466,981902378725490711),(1470,1040445326933483655),(1471,1630361895557480459),(1472,1040455772629557383),(1477,3948013095077217042449),(1479,117269494144196338226946082),(1484,14832697501),(1486,122105197422654854925770786),(1489,14362787863),(1490,932356186829086859),(1495,1117013668229972128),(1496,120960171901073),(1501,96218677100583),(1502,7933036814230610911367),(1506,1414189110893363247),(1507,1085481323207401670),(1508,12212194965348715659298),(1511,1396179110161997846),(1518,788210208669253766),(1522,1040455773166624934),(1526,1396179110161997862),(1529,1630414677014831202),(1532,1058466322848276625),(1541,1116971880478416921),(1544,188022327492663),(1545,113259361722383),(1548,12322888959833724805134),(1553,113260167282715),(1554,131951865233435),(1557,927847080649941007),(1561,8523413693231168536710),(1580,2028466291749516073564784185065478),(1581,136902151053472),(1586,13577348635934797389872),(1587,136905372811433),(1591,12765628834750780792858),(1592,932346290217803942),(1594,1630362445917470767),(1597,1058466322915647630),(1598,113813010899089),(1605,11745411211),(1608,132505177284623),(1617,11745214503),(1627,9150666051479267508390),(1628,2028399433919380983149711151349784),(1637,927837741647061136),(1638,14832820381),(1643,74962256293718160435437736),(1649,136902151209129),(1651,13872496542763753201720),(1656,968375087236792467),(1659,16175136975),(1661,15705260147),(1665,1080962878159519856),(1667,8486430115490425069607),(1668,14631010331),(1675,1053942371987087403),(1676,132506856521917),(1683,1396163716999208998),(1684,3367548648892260790728930442054176270729756678),(1690,91282533493058971835424782),(1691,11806970155047147995184),(1694,126450682830881),(1711,113811198918795),(1712,8523413693231168536719),(1717,13577312602188029632529),(1721,16175169681),(1722,11585672299650516713519),(1725,1080992560945946667),(1729,1035948325181448397),(1733,136905372786895),(1734,85771570864144),(1738,10884029392041627942946),(1739,136905372696736),(1744,127005942538415),(1745,1058460275534569614),(1752,16711917787),(1753,128654605910182),(1754,16711393425),(1761,136354072559643),(1763,10552465437452847923232),(1766,128649974702103),(1778,72846414748459278966325455),(1782,990912328638873675),(1787,9150666051479267893455),(1790,119860592492571),(1813,1117010369292337312),(1821,119856431841313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210c07e81890a69 0xa5c1a380091002 0x1b4004829904fe 0x1b613380cf0306) (w 0x210c3c7817705e9 0x9040d583be8307 0x69e07e841106c6 0x188449a880104de)) (q (w 0x33c00380710972 0x119442180d7088a 0x69c400420781a6 0x1c25c8621126a) (w 0x119442180d7088a 0xa5e27e81a781a6 0xd8c02d842f081d 0xc0449c83cd02d2))) (q (q (w 0x9041a9814d0356 0x2004004893510c2 0x12d443381a7052e 0x35c22f80cf0bf6) (w 0x69e10380d302ea 0x2402d83d7067d 0x24410384651086 0x11140c14297834e)) (q (w 0x69c048876f040e 0x210c14b880101fa 0xc5c141418388ca 0x15bc46a41a78306) (w 0x81e2fd828310ce 0x69c0c1828313ee 0x69c0c18206852f 0x26ac0d8850c840f)))) (q (q (q (w 0xa8c1b986251226 0x9342fd88670402 0x244008207048e 0x1f343b781a7052e) (w 0x60c141844510b2 0x1cfa0d3c0af019e 0x26ac24681ab01fa 0x1034204807106c6)) (q (w 0xfca100c4450972 0xdcc48989ab02be 0x244c100415f815e 0x219c0a683730db6) (w 0x119442180d701a6 0x69c21781830506 0x57a069c5fb08be 0x219c42c87cd016e))) (q (q (w 0x20543a3826b0bf6 0x16a06bc0cf0012 0x1bc214866d1222 0x35c0d582bd058e) (w 0x2440a874704ce 0x1a6c1418d7b016e 0x33c2fd82ad0e5a 0x21643e6820280b7)) (q (w 0x16c400826f015e 0x17ec43380cf0506 0x3b40bc870c80b7 0x1b414d827e81af) (w 0xb3c06b4183819e 0x35e06788150f1e 0x1e3c076854f019d 0x338c0a18c5a834f))))) (q (q (q (q (w 0xb54437868d1a06 0x3843c781a7058e 0x60c069817501b2 0x126206bc0d7054a) (w 0x127c26984bd0772 0x1e3c04e82d510de 0x35c152817501a6 0x33c06b80e50a9e)) (q (w 0x35e0b38866813b 0x274264878f184a 0x86a04ec5fb016e 0x36604e88010012) (w 0x24411f8bf30821 0x25c1e6876f06c6 0xa0463881250356 0xf9c27481df058e))) (q (q (w 0x205418988590f9a 0xab434d84f30012 0x1c7437e886710c2 0x200406c82b706e6) (w 0x34c2fd805b013a 0x205406d80cf02ea 0x16e04e88010012 0x33c036829b06dd)) (q (w 0x25e279886680db 0x27641a84a710c1 0x72461985fb0541 0x3bc02d809c81a7) (w 0xa0c069878f1086 0x1e3c077817907ee 0x33c02d8835000e 0x1e00488151086)))) (q (q (q (w 0x21bc01b8db50edd 0x3f40a683591272 0xdc4400826f106a 0x1c40080fd0f1e) (w 0x1e42180cf00b6 0xd0a04ec30b0605 0x19b2010c23b0042 0x205467882c7069a)) (q (w 0x1a6c003806d0012 0x16c43b7406d855a 0x3b43f280370f4e 0x20040a689390f1e) (w 0x1c02d883500da 0xde19a8288800f 0xd8c287852310c1 0xae42cb81ab0a4e))) (q (q (w 0x210c43782d501e2 0x1b6c3b785b11b6a 0x5340bb872d0d12 0x213c24d82ad001a) (w 0x210a02dc78f000e 0x13bc2128a0106f2 0xe1c004881502f2 0x1b6003805b1002)) (q (w 0xc4c17080ef03dd 0xb2c666886f1086 0x2440a817900da 0x1c02d8801070e) (w 0x210c077802480db 0x131c3b740d38b62 0x1b441a80d301b3 0x20540bc8007109e)))))) (q (q (q (q (q (w 0x1e3c02d88010012 0x3bc2b4884280b7 0xc4c35781ef106a 0x1c1c38007109e) (w 0x62440a878f02de 0xb1c02d81870ede 0xe1c189822280db 0x1e3c003806d1002)) (q (w 0x1b602d8189102a 0xafc069c0e506e9 0x16c0b78007070e 0x88a036c27b00da) (w 0x20041678387028a 0x6243c7881500da 0x1b6003805b02de 0x117467d84251b45))) (q (q (w 0x16c43b78ab7106a 0x2c06f838700da 0x1c42788d300e2 0x2c06f843b1272) (w 0x1c1c38009102a 0x10ec49c811081bf 0x20541898007070e 0xc4c06f88430012)) (q (w 0xe1c0698009102a 0x2440a80db000e 0xe1c137810e81a7 0x5bc0c48815059e) (w 0x20043c7813f00b6 0x16e003806d01a6 0x1c02d8aaf06e9 0x34e17884ba80db)))) (q (q (q (w 0x4fc02d84c900d9 0x2dc004806e80db 0x37e02d806d1002 0x35a070c13f06e9) (w 0x13243c780b70086 0x16c06f8007155e 0x35e057862680b7 0x2b42087c0af0c51)) (q (w 0x2bc3584143815e 0x59e057861e828b 0x2c220bac0af0c45 0x2bc0d74183815e) (w 0x6be0578d28834f 0x1a0a0f7c0af0fed 0x2bc2864201815e 0x2f605780bc840f))) (q (q (w 0x11d2053c0af014d 0x2bc0ad421b815e 0x91e057872082b7 0x1052126c0af0845) (w 0x2bc14a427f815e 0xa5605783d08513 0x84203ac0af00e9 0x2bc1014211815e)) (q (w 0x5f6057817c8407 0xdd2057c0af049d 0x135c6cb424f8226 0xa66219840c852f) (w 0xa6e3cd84cb1291 0x1d6c15bc2ff0465 0x1a9449881690573 0xaf64d3800d1272))))) (q (q (q (q (w 0x322a17ac37b09f1 0xf0c35d43178392 0x149c2e582ec8653 0x1fb428f8819065b) (w 0x8cc4d582510356 0x33c004832900e2 0x34498828303f2 0x94618b82ad0e5a)) (q (w 0xc4c20b8dcd00ed 0x23a1a3c0091026 0xd1c1bf803b08b2 0x204c189841701ca) (w 0xc5c141800904a2 0x128a047c0cf0542 0x1dc13a8251888a 0x2c743aa801f003a))) (q (q (w 0x6ac08c80d717ca 0x1c446a89ab173a 0x19fc3b48757007a 0x9c435d800d1262) (w 0xc4c0b084ff04d6 0x24047875f0eda 0xa8418b82830cfe 0xf2a047c3c3019e)) (q (w 0x24e43f3816b01ca 0x2c0388093029a 0x23c33f80cf0012 0xa6a047c5fb0652) (w 0x1dba14dc009114e 0xa6c40a87a70302 0x22c049828313ee 0x12b41f0808f00e2)))) (q (q (q (w 0x104c39941818012 0x27dc4538813081a 0xff214dc009095a 0x6ac0e983478232) (w 0x357c1b181f11916 0x17ec1e18ba5062e 0x137c40a41d3819e 0xf0c0e982830536)) (q (w 0x2425683e1011e 0xa620e9c1810bf6 0x6060c081d30786 0x74e1e180050c41) (w 0x124423081c90a31 0x24c5d2887b04ea 0x60406783c3000a 0x9d41ad8a008533))) (q (q (w 0xa6c248844a8537 0xf2a18bc0cf000a 0x2c18b81d3020e 0xe7c28e4107819e) (w 0x74e1bd8b2f0812 0x9d4179c47905e5 0x17ec150805503a6 0x41c06783c30016)) (q (w 0x23e04781810532 0x243c14d84790261 0x60414c8107011e 0x10743f8408f8786) (w 0x16411f410787ce 0x116425e40598126 0x103443d86370262 0x16602c83c30126))))))) (q (q (q (q (q (q (w 0x18dc25e8ba304a1 0x1ad45d2836310f6 0x1640ab80930786 0x2e8c2514059811e) (w 0x11640ab841106c6 0x23c26684bd088a 0x4c420641818786 0x1dba0c0c3c30302)) (q (w 0x11ec5d741d389ba 0x1f9c25e8149080e 0x13404583c309a2 0x22c522816f0302) (w 0x243417a404d8302 0x29120a4c0590c6e 0xfac277425189a2 0x5bc0268251097a))) (q (q (w 0x1360c0808b0786 0x34d44fb818d09b1 0x73c22c800d1262 0x1420284310262) (w 0x1c402c8283011e 0x12f402681810116 0xf0c06785fb0542 0x13e424782f2800b)) (q (w 0x2c25e80cf000a 0x27da002c0590786 0x169c2618d35031a 0x341cc89391262) (w 0xa0c2fd84b7029a 0x1344045807100b2 0x524047890d0c6e 0x24340ea8181000a)))) (q (q (q (w 0x161e180050c6e 0x2e00280530651 0x18d4096811300bd 0x17ec0478005001a) (w 0x1e32026c0590506 0xdd402680ed0546 0x1641418113019e 0x2ba026c0050bf6)) (q (w 0x215c3d28249036a 0x5641518d350f92 0x344988635045e 0x13405984c9019e) (w 0x23c01e85fb0016 0x4b408980590506 0x10cc522400b800a 0x14029840d025a))) (q (q (w 0xc6c1fe403d8786 0x1361418d170f32 0x16402680fd06e9 0x55c01e812d0226) (w 0x14c1e1800b1426 0x162fd808f000a 0x11ba005c0d11521 0xf9c38b81e5061a)) (q (w 0xf6156816508e6 0x144a026c0ef0ea5 0x71c1208043004e 0x14e6128516804f) (w 0xc1202cc3b316fd 0x205202fc303008a 0xaa41ba408b81b6 0x10426a408f87ba))))) (q (q (q (q (w 0xc6436c8314815f 0x4b60fc881281a3 0x18920a4c71b1071 0xc94008416582ce) (w 0xdac29b4011864e 0x6d613788008303 0x35a0e3cb9d124d 0x259c14141cf81ce)) (q (w 0x79605e800c83ab 0x16d40b385090c49 0x64413781f303ee 0x16c424e88de83ef) (w 0x17ec3b3424982de 0x7c4038888f0252 0x2b6411d8db30482 0x441a581e70616))) (q (q (w 0x5dc07683490023 0x8c0b780090166 0x29120f3c249148a 0x1aca11dc249199a) (w 0x6c41bb804702ea 0x5441fd87e90a66 0x1dbc15882b30186 0x3b425d87570ec6)) (q (w 0x1b0c16a843702ee 0x120c0068689029a 0x12742098c0b1826 0x124c11d84ef1512) (w 0x79c1418249148a 0x24059816f0046 0x90c2d887e68187 0x342420e40c38186)))) (q (q (q (w 0x1b603686ce82a3 0x79e20e83310a9d 0xa0a11dc32b04ed 0xce41be42498122) (w 0x79612981e484eb 0x9de0d58b5f086d 0xad214cc0850305 0xcfc34480711946)) (q (w 0x6c1e6429b801a 0x11c0f042a98032 0xc4c2a44045808a 0x78639b8692808f) (w 0x43fc811b06e9 0x43c27b83928237 0x1140b442b198b2 0xbce06b865e808b))) (q (q (w 0x15466b42f58376 0x1e00386ce860b 0xd9c39181b509cd 0x36606c884e836b) (w 0x37218ac0e30ecd 0x1afc05e875f0742 0x8d40d5814d0d86 0x34498828313ee)) (q (w 0xab434d8104817b 0x1e6206ec3671202 0x41600087f913de 0xc5e0c8818f046d) (w 0x200418cc31308ed 0x1fc43fd87af0ffe 0x7fe6ca81fe864b 0x7e4006824505c9)))))) (q (q (q (q (q (w 0x2c4c5c7432789c2 0x8dc28d82348653 0x2ae055884a846b 0x213211bc3f510b9) (w 0x724120432b8422 0x24e40b480710663 0xd360948339829a 0x119a1a9c13f0001)) (q (w 0x2574051435981ca 0x4fc1a2435b8f32 0x159c03882830662 0x24e4352802509f6) (w 0x2e621a2c14d001a 0x90c22084ef167a 0xd161a2816f0fce 0x3435285e10cd9))) (q (q (w 0x20340bc878686df 0xdc41b7880c86e3 0xdde163866c86df 0x1fe4168804b0639) (w 0xd141b7885286f3 0x26604c83c4868b 0x7340f482c70195 0xd6444386451202)) (q (w 0xfa2065c1290626 0x17041db435980e2 0x113423680f5130a 0x1fc04188f100ee) (w 0x1b9439180e500e2 0x534086802509f6 0x10c46f2436f8252 0xce4063828286fb)))) (q (q (q (w 0x31e1a288091bfa 0x154c1a6836f0505 0x31e67d80c7068a 0x202441c821f0fe9) (w 0x941ac84fa869b 0x1dc5b2810486b3 0x24e4352834d06b2 0x4340a6800d1286)) (q (w 0xa0a063c345018e 0x41645180cb8196 0x9ce13981ef0cf9 0x20220cbc19717c9) (w 0x88c3c1434d820a 0x37f4189834d0fea 0xdf2111c3451012 0xd3606382230086))) (q (q (w 0x4141b7c9690049 0x8221bec34d00ee 0x1ffc0008799098a 0x25740e642098626) (w 0x2b2a0e6c20901fa 0x12942cb835f06c6 0x2d9432386d70efe 0x1dc59e81cd0fe2)) (q (w 0x88c1a6804306fa 0x31e1118431018e 0x1d0c293888d05d9 0x15cc2b183210a3a) (w 0x223419941cd8b96 0x16942b983210e86 0x214c21885cb0626 0x72421883848413))))) (q (q (q (q (w 0x88e41682090086 0x213411183270505 0xa9418982090086 0x20341a2882d1092) (w 0x20344298379018e 0x7345e340c7818e 0x38ac189837b13e2 0x30c0b780c50e9e)) (q (w 0xd1437487e7086a 0x12fc3eb41cd818e 0x73423184ef0efe 0xdc4061869702de) (w 0xd1437487e7086a 0x10c3a741cd818e 0x1f9c21a80c302de 0xd1406386e9039a))) (q (q (w 0x73619c8282818f 0x80431242098176 0xbb609482088447 0xa0c60985b104d9) (w 0x1a9430e863f0672 0x53400684fb1272 0x31c17688350252 0xc9e09f814685db)) (q (w 0x213a199c2ed004a 0xce600686a511c6 0x1fe4168804b179d 0x214c00686890672) (w 0xce2199c0c70666 0x155a082c0c7020a 0x2d940a3434586fe 0x1934038849700ee)))) (q (q (q (w 0x1da1a6c00d09f6 0x1c424b840d0b52 0x4a40a684fb0dca 0x4141a6833286bf) (w 0xdc6145884e869b 0x1dc1b186b90f0d 0x1d9c048849711b2 0xb44452828306e2)) (q (w 0xd34429884f0ff2 0xcce0638333020a 0xd3619980c70115 0x43c37a84f503b5) (w 0xc1427881da86e3 0x2354024837083b7 0x56407d80f50466 0x76c141825302fe))) (q (q (w 0x1c8c25985c1018a 0x53408689310dca 0x4a422680c7001a 0xccc0618697069a) (w 0xccc0bc87870a16 0x3f409481e683b7 0x153a1a6c0c30d2e 0x3f41a6885305a2)) (q (w 0x30c34b81db0166 0x1c243bf41db8666 0x34104864d0fe2 0xcce231880d1012) (w 0x13ec1af80790461 0x125c03b4231805e 0x13ec012807101fa 0x8c41afc7f1069b)))))))) (q (q (q (q (q (q (q (w 0x5fa118c80d0666 0x8c4061869712d2 0xce20bfc1db101a 0x1ffa0edc0c705da) (w 0x1a41ad4231827e 0x43c368845501fa 0x184637811508e2 0x940428231075e)) (q (w 0x49c3f7812909f6 0x1b94006864d0d4a 0x18608689e7029a 0x1a94429821f0ff1) (w 0x4ba034c1db001a 0x10c0ed806900c2 0x141c18f406182fe 0x5fc02140698a0a))) (q (q (w 0x49e1a68804822b 0x9418880f50435 0x1ebc00087ff0f32 0xb4416c82df0ff6) (w 0xd6403b83a30252 0x4140308115024e 0x1d9c04888f081eb 0xa2c14180e516ea)) (q (w 0x1fe416888a5063a 0x41407a8853109e 0x204a030c0c700c2 0xa9401580a90086) (w 0xf7a054c80d0a16 0x43c2a58c6f0da2 0x10c07980fd0462 0x9437280850102)))) (q (q (q (w 0x2a43f8814d09f6 0x20343d9817f1012 0x125a054c06108c6 0x204c08e80f580e2) (w 0xa942858df704f2 0xdbc03b41058056 0x184406817f020a 0x2a41af80a9018e)) (q (w 0x26fa030c061101a 0x136c57983fd02a6 0x1a9409484e50626 0x2a608689e7001a) (w 0x674072827b0589 0x3584044808d02da 0x1254054833100e2 0x1934061850b0392))) (q (q (w 0x10c04580c5001a 0x31c030817f0252 0x125436686e88113 0x4a402180890506) (w 0x1840bf80c30d2e 0x22603081790f0e 0x4a4189823d07f9 0x94c153408d80e2)) (q (w 0x349c0d5808d0506 0x22c24a80b505a2 0x2cc07e81290976 0x30c00686890d2e) (w 0x31c0308089022a 0x22603081790f0e 0xf22046c0910661 0x70420680b100a2))))) (q (q (q (q (w 0x24c43c688d500e2 0x10cc1418253001a 0x4543c787e7011a 0x5e4121816f018e) (w 0x2c2028c08900c2 0x31f404881c1022e 0x90c0b787e70866 0x2260308089022a)) (q (w 0x94c05a82d10e29 0x3435280890506 0x14408a80db0166 0x136a028c0c700c2) (w 0x20408786f50352 0x152c1d78663010a 0x279c09180431026 0x43432686db0dca))) (q (q (w 0x142c404800d029a 0x118c40687b302fe 0x1a5c02880c7102a 0x9ca044c0610186) (w 0x5641438489089e 0xac2a884eb09fe 0x30c34b850b054a 0x1b6c00686351262)) (q (w 0x4344f387b3029a 0xd8c2cb877e811b 0x12ec03887e711b2 0x1b6c04680b301fa) (w 0x22408a8813029a 0x1a5c028880d08c6 0x1460bf80610186 0x1860e480990661)))) (q (q (q (w 0x1eec103832909c1 0x2260438083105e 0x1992046c20100e9 0x7fa04cc1fd01ae) (w 0x2a6187830d04be 0x97c040808502b5 0x2d6123833f04b2 0x12fc26884ad1399)) (q (w 0x36e2fd8050818f 0x4160b789530fcd 0x368414187c71ae9 0x342748635058e) (w 0xbcc0de4115895a 0x112208bc1d7003a 0x45c4d540a98152 0xfdc092812111aa))) (q (q (w 0xa9401782091856 0x24c440487b30a16 0xcdc173402f801a 0xa0c0b0824504d6) (w 0x19b416381df1b42 0x1a6c36d831309c2 0x40403b82ad029a 0xa945c086f1016e)) (q (w 0x21ac02880050542 0x253c37840b781b6 0xb415a8a9501ca 0x2d145f285410356) (w 0xc0a016c805000a 0xb340ad830f03ea 0x2d5437781250032 0xb403b84570e56)))))) (q (q (q (q (q (w 0x9bc49c862f0c6a 0x20140a68365001a 0x21743ea886b016e 0xb606d82a100a2) (w 0x7bc0d7865f0379 0x2de15e83e70106 0xb6405b865502bd 0x66a05bc1f905be)) (q (w 0x28a080c1c90a5e 0x1a6c08c8311011e 0x3e40b54117855a 0x9140fc82e48247) (w 0x63c1f887cc824f 0xcfc14c8374825f 0x3e4079810e82a7 0xc0415a40f382a6))) (q (q (w 0x35c07583f681f3 0xb1c6d081c70506 0x1e4c1cb84e10cda 0x20e410481250242) (w 0xab434d885d0faa 0x12fc268811482a7 0x28f208ac05101b6 0x1cb40118a8909da)) (q (w 0x149c04a415b855a 0x2cf408a815b1526 0x25606d82a102a6 0x21bc08ac08703c9) (w 0x54e42e87d51072 0x5ac21c85b11825 0xdd20adc14d1272 0xab434d816b0112)))) (q (q (q (w 0xbc2044c14d1272 0x744d5417f910a 0x2164433866d016e 0xae418b812104a6) (w 0x54c044817f02d2 0x24c404a83050506 0x534006869b1272 0xa84152850b055a)) (q (w 0xbc409401d81b6 0x14406780db003a 0xbe21f8104803b 0x554043864b033d) (w 0x2260068931046a 0x1560d58055196d 0xa8418282830112 0x204c02a89aa8113))) (q (q (w 0xa0c49880891856 0xa840178305001a 0x33c00e80db00a2 0xcb42d3401d80a2) (w 0xab401680558e5a 0x152016c01d0862 0x10c40168819055a 0x10cc350402d803a)) (q (w 0x2e04442800680ab 0xc141418051000a 0xb406d801d0542 0x21f402a875e8113) (w 0x204c02b81f9095a 0xa0c00689310112 0x140168305000e 0x36c1508b8100a2))))) (q (q (q (q (w 0x15d43b6402d803a 0x13bc20984330a42 0x1c1f084d102f6 0xa845c0816f005e) (w 0x1561568717000a 0x52c2ae80cd1bd9 0x7e409585750616 0x154409803100ae)) (q (w 0x1c141810d13ce 0xf84268802f060a 0x2e04016816f0186 0x14400280db0542) (w 0x1e02880cf003a 0x51c171813f0a9d 0x1e02880cf000e 0x7614280bf0435))) (q (q (w 0xb60b78bb10fcd 0x2a2017c311068d 0x9bc30d82d1114a 0x218442a87c50ffa) (w 0xd9431782ad0d36 0x14610386248063 0x1560fa857d0ab5 0x48413581a702bd)) (q (w 0x199c27f8161024a 0x21ac3ea885d0506 0x189404686748113 0x7d410a855a811b) (w 0x35c0398168812b 0x1d407580e7052a 0x1d60d086250cea 0x1582054c13f179d)))) (q (q (q (w 0x149c2b9800b0452 0x2522005ccf713ca 0x53449c802f015e 0x5c1388098815f) (w 0x644115820b0082 0xbc37f89490ada 0x3431a814d1272 0xc1c10580748083)) (q (w 0x53449c81291146 0x77c189800d0c6a 0x1a6c1cb866d09c2 0x95c03a4099855a) (w 0x13444d687730512 0x1e4c1cb809910a6 0x19b40ef80410f56 0x164442e87d509c2))) (q (q (w 0x53449c82ad0d36 0x1c4429388768083 0x8541ea878b0b46 0xc840ef82e10ae6) (w 0xc4c270866d0f8e 0x1bec02085cb1626 0xab41b2869b0e7a 0x1062a98591000e)) (q (w 0x1d60ef82d700e9 0x25404482270f26 0x13a449c869b13ce 0x53415684f3021a) (w 0x2194435831309c2 0x1644003885d0faa 0xdb40a240898082 0x13cc315807707f2))))))) (q (q (q (q (q (q (w 0x1e343bb878b0046 0xf5410a82ad0e5a 0xb6417083210a0e 0x13a43e3873d03be) (w 0xc4c2e582ad09c2 0x10600380410112 0x214c0428bf91071 0x3bc0948295067e)) (q (w 0x99c67880771422 0x1f5442e82d70a9a 0x3431a82ad0d36 0x154c27482c703be) (w 0xa0c01382d30de2 0x154c06e88050f26 0x38c3b9888510ba 0x21bc27082590626))) (q (q (w 0x14ac23f85108113 0x14c458c85d1028a 0x15d42798269137e 0x1c740ef808910d6) (w 0x13a449c89890dfa 0xc4c35b883f09c2 0x21743ea886510de 0x1e3c44b878a8113)) (q (w 0xab4274872d05c2 0x10404483130b96 0x88c65c4041800e 0x12417f820d06ea) (w 0x1bec10785590ac2 0x73a044c28d06ca 0x8341ba81a101d6 0x1584044804905fe)))) (q (q (q (w 0xd9437d820f0ab2 0x9ac10d4049851a 0x2261ba83dd017e 0x118a04ac4fb1019) (w 0x58c20640998bf6 0x1dc2d882550862 0xe3c3cd877f1422 0x1b94156873d101a)) (q (w 0x5a4038800d0c6a 0xf8a05bc14d1272 0x11044d685a5095a 0x3364048ab70ebe) (w 0x31c066843118f5 0x2640b48071016e 0xab439e88190b96 0x266020814d1272))) (q (q (w 0x204404c87b11029 0x1c02088190b96 0x1f1c238817c8133 0x2de094811905fa) (w 0x25fc11f890b0f7d 0x5a40388c2b0506 0x2dc0b4807112f2 0x1bec39683f9043a)) (q (w 0x23f41e7881106ca 0x1cf42e580990576 0x24e44078819055a 0x2de0038041029a) (w 0x15c67385750091 0x23f440980b7102a 0x43439689e70132 0x204440787b3055a))))) (q (q (q (q (w 0x10440c85cb000e 0x12616382808083 0x13a202bc0410085 0x12427440998bc2) (w 0x2de46d86ba8093 0xc4c094809910a5 0x2da04cc3130092 0xb6a05bc43113d6)) (q (w 0x33c04c82ad0d36 0x10406740998082 0x14242838320818f 0x1b444b48454819b) (w 0x2040608471021e 0x1ecc404854b18de 0x13ec00b881308c6 0x534372880d004a))) (q (q (w 0x545de8658802f 0x28443f883c900ee 0x1dfc09f806700ca 0x2843af81870162) (w 0x1d2c3cd8c650826 0x205429483e50aea 0x1b9431a8017016e 0x1c438b873d1272)) (q (w 0xab40a6800d01ca 0x15c409802509f6 0x2064020880d08c6 0x31c00380991022) (w 0x15e4d2877e8083 0x1960038d3d0081 0x1a5c03283950f0d 0x1ba402080c302f2)))) (q (q (q (w 0x4a43c340678082 0xb204cc04102f2 0x30c34b846d097e 0x5e403380990f0e) (w 0x56425340678082 0x26606186970302 0x1b6c04c84a90751 0x2860618697029a)) (q (w 0x5b204cc3af0131 0xd8c242840f00e2 0x180419a8c648163 0x9d205bc8970fd2) (w 0x102060c2d90bae 0x12ac24640c5818a 0x3062063c36b0302 0xec40ac80fb0562))) (q (q (w 0x1b0c2438099094e 0x113c1b286fb029a 0x1ba204cc0c30d2e 0x8dc1d38099168e) (w 0x26b425f846b0962 0x1cb412187e70882 0x30c0a686e5055a 0x12c404c846a81d7)) (q (w 0x33204cc14d0dca 0x3ee28485070372 0x43e06181110d2d 0x3041b4835d0cf1) (w 0x2bcc0f480a701a2 0x1a6c235844f0626 0x18d4156873d0e5a 0x1bec2948877001a)))))) (q (q (q (q (q (w 0x1c5c34b80b706ca 0x3ec06182ad0e5a 0x31409480eb021e 0x1cb438b806500ce) (w 0x53449c82ad0e7a 0x29a033c0070082 0x1cb438b80b9016e 0x19c3c340a7855a)) (q (w 0x22a033c04102f2 0x121c18980cd014e 0x1bec156873d0d2e 0x134408280c306ca) (w 0x1c03380410486 0x20d2053c065018a 0x172c03280a70f62 0x10412184d1020a))) (q (q (w 0x19c06780c500ce 0x10412184d1005a 0x28404c406580ce 0x1a5c4068463072a) (w 0x1944048811101e 0x19e00380410186 0x17ec06788fd0441 0x134408283650df6)) (q (w 0x2064061866100ce 0x1040328243000e 0x1a5c226805680cf 0x1940a686db101a) (w 0x10c02bc0410186 0x111c1d6824c8133 0x2e6423584b1071a 0xb40a686e5097e)))) (q (q (q (w 0x204c3f3809f0aee 0x3ac40a85290132 0x118c156871700ae 0x203c0618697101a) (w 0x204402082431032 0x19c1f7800700ca 0x15c268802c80af 0x106020824300ce)) (q (w 0x107202bc25f0555 0x1961c388010626 0x48a02bc2cd00ad 0x28b40b44067810a) (w 0x99410386728133 0x19b402a804903be 0x219c279831309c2 0x27e156869b0f9a))) (q (q (w 0x19b4279805500e9 0x2454161407589c2 0xcfc0a180e50e0a 0xd9437d814d1272) (w 0x8b410382dc8143 0x83c09280a10552 0x19b42798049058e 0x17ec419831309c2)) (q (w 0x1bec156869b0f76 0xcfa050c59106ca 0xa4c15f40a79342 0x11142dc826705fa) (w 0xcfc0b480e50712 0xd94392814d1272 0x2e642b80dc816f 0x6440ca88410f91))))) (q (q (q (q (w 0xb2410580508183 0x19b43a3841d059a 0x1f3442c82470626 0x24e403382ad0d36) (w 0x18a062c26f029a 0x18bc05280a90936 0xb1c528406386ca 0xd94317845b179e)) (q (w 0x18c052c07701fa 0x116a031c009028e 0x24e409f88b70b62 0x159414140d1829a) (w 0x24e468488cd0312 0x1dc07e814d06ea 0x346031804301a2 0x43ff85470f31))) (q (q (w 0x3ae3fc87f50d7a 0x24031804301a2 0x7640c782f480c7 0xad4040812101a3) (w 0x56c19f8375179e 0x18bc137850b027e 0x53449c806706ca 0x19c0a480a880cf)) (q (w 0x522033c3650c5e 0x5d432e81bb07ee 0x115c0c7801903b2 0xdd4317803f0242) (w 0x9bc1ab8365067e 0x142c033807701fa 0x18c0678009028e 0x1e6408c80ba80c7)))) (q (q (q (w 0x292033c7f50002 0x51a040c063093a 0x20604080a58012 0x62414182630309) (w 0x2d5445b88cd00e2 0x24e424e807701fa 0x2040218063029a 0x24040804301d6)) (q (w 0x12740314081819e 0x2ee6da8c128153 0x9bc14d40eb8872 0xa0c03b80fd01f7) (w 0x1dc07e8b5501d6 0x18c0a689390152 0x2404081470102 0x48406882b480c7))) (q (q (w 0x12a040c26f179e 0x23c4038800909f6 0x18c07e807701ca 0x3460ce81968153) (w 0x253c06880290a7d 0xdfc47880a9000a 0x18c07280fd00ee 0x122c00d80808053)) (q (w 0xd94317814d0db6 0x295c460401b807e 0x1c424b80770036 0xcfc1ba89390db6) (w 0xa4031850b029a 0xfe07a833e8037 0x74a054c02901f5 0xd4420788d90862))))))))) (q (q (q (q (q (q (q (q (w 0x1c403c85fb01d7 0x6c0318009067e 0x6e05482830052 0x23c403888d30095) (w 0xa607280fd00ee 0x34200dc01b0149 0xe9c1418b7d174a 0x111417b8925023a)) (q (w 0xec3fc87ff00e2 0xdfc067804311e2 0x18c28580e5031a 0xdd201dc0090036) (w 0x2400d803b040a 0x6e00d80ce8077 0x3c416a835104ed 0x214c1b2862f0f0e))) (q (q (w 0x2400d8063004a 0x12e01d807701fa 0x12c01d82fb007d 0x101c684403f80c6) (w 0x1dc07e804b86ea 0x6c01f803b00c6 0xcfc49c8028814b 0x12644a28071029a)) (q (w 0x2401d801b06fe 0x6e031803f014a 0xa616382d50191 0xee21881890e9d) (w 0xb545e7868903c1 0xfe42980fd0f0e 0x84a031c1890ac9 0x13d40fb40a58122)))) (q (q (q (w 0xd94392823311aa 0xd0a054c00d1262 0x16d204ec229013a 0x235405484f5051e) (w 0x6b40c186f5013a 0xb1c0e284570362 0x18bc39289310c6a 0x341ab81550242)) (q (w 0x142c137822f06ca 0x2405980fd02de 0x2a600d80c30d2e 0x1302064cdb104b9) (w 0x49422b8081003e 0x5bc1b284af0c5e 0x2cc061869701fa 0x272c221401f8012))) (q (q (w 0x142c00f40d189de 0xaba00fc0a90036 0x60c0f980d70dea 0x2f1402f83030242) (w 0xd94392826f083a 0x6c40c7800d0c6a 0x35e0aa82b68153 0x5bc04e80a9045e)) (q (w 0xb1c00686351262 0x115c13780fd06ae 0x30c34b83650c5e 0x33a04ec0090166) (w 0x212419540a9803e 0x5540948387038a 0x3c6061869701fa 0x276c060882f0421))))) (q (q (q (q (w 0x24e407e80f101a6 0x34e0618697029a 0xad416381ab0041 0x18d41b2862f06ae) (w 0x14e41834021801a 0x8fc0d581f10566 0x5bc25d80710482 0x18d41b2862f01fa)) (q (w 0x2cc0618697001a 0x1e407540f58012 0x3f407884bb00e2 0xa0c06186970166) (w 0x2400f801b019e 0x34c4ed883281d7 0x53449c80fd01e2 0x170a069c0c30d2e))) (q (q (w 0x34a078cd0913b6 0x2cc14180eb0152 0x612054c0090036 0x342425d834912ee) (w 0x5bc05480cf00c6 0x1a5c00480b301fa 0x10c00f801b0186 0xd444ac4063803e)) (q (w 0x5bc2188aad164e 0x38ea054c0090166 0x38ac4d68c910282 0x30c34b80fd1732) (w 0x3c459e816f052e 0x2a40a68939019e 0x1a5c05980fd0506 0x18c00f801b0186)))) (q (q (q (w 0x14f446f40a98012 0x2a42b283491a32 0x10c031801b02de 0x6cc22b401b803e) (w 0x30c34b80b3013a 0x2154108401f8012 0xc8c0e2806390c2 0x2414159409d83f2)) (q (w 0x64c18580630366 0x2740aa84eb09fe 0x2cc0b783650c5e 0x3f425740638012) (w 0xfdc68382b4813b 0x276089809c8153 0xd61418035003d 0x3ae0d980f90645))) (q (q (w 0x6ac1fe85390565 0x18bc11f824103e2 0x2443dc40f186ca 0x9cc0b44091886a) (w 0xdd449c80bf050e 0x2fe0a684eb09fe 0x1a5c07e816f0041 0xd400480b30186)) (q (w 0x8600480b304de 0x342201ac009064d 0x17ec01a83750926 0x12c012803e81f3) (w 0xd42fd80f900ee 0x242fd80350236 0x370c0848786807f 0xdd401283871132)))))) (q (q (q (q (q (w 0xfe01f80428097 0x1da01ac0350085 0x22646fe85b1094e 0x6c1ba845b1a12) (w 0xd601f80350bf6 0x20c441c814908f9 0x8401a403f906a 0x1e3c3f4878a806b)) (q (w 0x5bc00881770052 0x2cc061869701fa 0x10a008c1350012 0x129c0554029806a) (w 0x53449c80fd007e 0xd66da82ad0e5a 0x12041ba81130749 0x4fc07d80ce8157))) (q (q (w 0xe207cc009073a 0x2b64240804f0022 0x28842778a450262 0x5bc0528d8304a2) (w 0x66406740118186 0x18d43448a510692 0x12f404e80ce8073 0x111401c80d107b2)) (q (w 0x1b6c00684ef1822 0x32446f4039829a 0x4401c84d1148a 0x5bc06186970166) (w 0x4600d800901f2 0x26ec4e480ab0949 0x101c249813f1396 0x24000818909a2)))) (q (q (q (w 0x1c41094039800a 0x2fa027c33f0006 0x1ffc3cc81470232 0xa4027813f0f5e) (w 0x4414180390012 0x74c0bb878c809f 0x3f400d802900c6 0x2405980c30d2e)) (q (w 0x1c4075898080c7 0x10cc46c86a10162 0xd74608836300c6 0x30c34b80b301fa) (w 0x53436d8939009e 0x6c004800d0d12 0x2a2027c0110506 0x34344813f09fa))) (q (q (w 0x44141801b0012 0xa0c0048067009e 0x33a027c04f0022 0x44141804f003e) (w 0x18da008c00d0d12 0x62c21989bb03d6 0xe419f800300e2 0x1ee411c83c08007)) (q (w 0x6c004838519ee 0x252200fc4310052 0xc09f8799141a 0xcec0c584310d46) (w 0x7c0a689390506 0x62c52280090022 0x4421886a30676 0x10840b981488007))))) (q (q (q (q (w 0x26b406780210a9e 0x6242688297027e 0xc00880090002 0x862ca88de803f) (w 0x363201cc01f0022 0x24e41ba8c23122e 0xc243fa404f829a 0xe40c5804f027e)) (q (w 0x24001814d1272 0x5bc0104003803e 0xe008801f0006 0x460c484330e9d) (w 0xaca00fc05d047d 0xa0c03c860f0842 0x4a425d8071003e 0xd8c02580111c76))) (q (q (w 0x1dc006835d0d12 0x42038493027e 0xa400d80030012 0x1fe41f287988023) (w 0x18d439e80e10ffe 0x53400682ad0dca 0x7e68480090052 0x1e1a010c0110006)) (q (w 0xe9c258829f02e2 0x12fc1ae83630816 0x12ec03884331376 0x2cc07e80031a12) (w 0x30c0a686e50d2e 0x440108a450012 0x36d45d1804a8023 0x2400080030b62)))) (q (q (q (w 0x241a940218036 0x44001802108b6 0x129c44c80f48043 0x36d401a803f0506) (w 0xab439680110006 0x30c34b80fd0036 0xd600480010042 0x138c60980eb1131)) (q (w 0xe600686890506 0x4a425d807101e1 0x3f401a80391c76 0x62401080c30d2e) (w 0x6c00180090002 0x342407040218022 0xe60018021006b 0x31bc25f83551745))) (q (q (w 0x46c004814d0dca 0xe43ff87f90fea 0x342400880290012 0x1fd201fc0030042) (w 0xfc01c87f90c1a 0x4400180290012 0x8645dd40398042 0xd24163899f0566)) (q (w 0x34c141403f94a2 0x34344816f007e 0x1a5c07e84bb00e2 0x2405980c31a12) (w 0xc01080110052 0x8401c8a450072 0x57414e82f88023 0x11044d6834b0692))))))) (q (q (q (q (q (q (w 0x860c482970012 0x62414b84930075 0x22640638dfc8073 0xee061869702aa) (w 0xfe60980f10505 0x38ec01d84bb00e2 0xe40a686db08b6 0x40c4813f0042)) (q (w 0xc00480290036 0x2b4008401b8022 0xc00d80348043 0x1fe410b84fa8053) (w 0xcec00480210052 0xfa010c0030022 0x3f425d8071015a 0x8406186970166))) (q (q (w 0x342400880090676 0x7a004c0030036 0x240b780030036 0x260e482828007) (w 0xa0a008c0930505 0x31f4141401b97ba 0x8611f8282803f 0xa0a014c3850505)) (q (w 0x6fc141403591f2 0xee0d182828073 0x2f201fc0e90505 0x9c141404b844e) (w 0x13e0488282804f 0xa0a02ec0610505 0xcc414140619996 0x19e080828280c7)))) (q (q (q (w 0x1a5a048c1030505 0x26c02140938186 0x17ec3fc84c5023e 0x26e00087990636) (w 0x2f3a04ec0030081 0x126c3bf40a585d6 0x140c2da40a9901a 0x63c02840ab8a12)) (q (w 0x2d5422b872b0032 0xbac01289fc815b 0x221403240258006 0x19615285fb004a) (w 0x90c058cdb50fcd 0x2f604e8003004a 0xd9439280ab01b9 0x2f4063c55304de))) (q (q (w 0xb6165802c8193 0x5446da81290629 0x22c2fd8313083a 0x2f605e809d0006) (w 0x59a032c0650192 0xad407b80ff00be 0x2f403240c9827a 0x2f6442814e80cb)) (q (w 0x10a054c0030151 0x36d412140d180ca 0x64411182b481a7 0x91412582c900be) (w 0x19b418987470366 0x31c2fd82c109c2 0xab434d826f0156 0x1c9400686350d12))))) (q (q (q (q (w 0x96021802506ca 0x31e2c284270b49 0x5bc2ca84ad02a1 0xc04e80d1004a) (w 0x274012816f052e 0x36c012c04301a2 0x63c0ff40d18006 0x2fb4187830d03ae)) (q (w 0x3434484e908e6 0x9bc1b287250156 0x18d40e5871481b7 0x37618986a50d12) (w 0x192070c0030385 0x10c01280d10d3e 0xba409281e6804b 0x1bbc0c781d903f6))) (q (q (w 0x3434480fd08ae 0x1c9413780ab0126 0x172c02a85d306ca 0x11442da836713ce) (w 0xd9439284f30b72 0x2192032c09304de 0x4dc06d40318062 0x25e04b886081a3)) (q (w 0x134425e813f049d 0x16e41d3879b088a 0x204c47e8a390d16 0x3431a8003102a) (w 0xd9c4f383650e4a 0x55a06dc26f004a 0x1542e98023015a 0x1a2432682a5008e)))) (q (q (q (w 0x2ac1b389e7001a 0x9bc1b287250b6a 0x8e156869b00ae 0x14420e405789e6) (w 0x1542e981df0026 0x138403683130cda 0x13cc2da80570f9a 0x279c156869b01a2)) (q (w 0x1c9413780ab06ce 0x36c05c800506ca 0x14ac3a54013804a 0xeac079814504fe) (w 0x87451c80590ba2 0x2054404881311fa 0x279c15287b31022 0x1c9413780ab06ce))) (q (q (w 0x127403e405186ca 0x13cc4188031016a 0x2ac1528195012e 0x8c1b2872504de) (w 0x20d2011c0510172 0xc0288023018a 0xd02009c013004a 0x172c40c40238c66)) (q (w 0x2034409821d0046 0xc61b287251022 0xc5408b89110f41 0x34404e8023109e) (w 0xc405c83650e4a 0xc152801304de 0x121c05a4023804a 0xa940ab84cf01fa)))))) (q (q (q (q (q (w 0x1c9413780ab0df6 0x4ec409403186ca 0x204440a8809101a 0x15e24e809c80a3) (w 0x4c01180510062 0x94001836713ce 0x6d424e83da8047 0xa9400180130046)) (q (w 0x4e01282ad0d36 0xc011c1c30081 0x7740db81648063 0x174c1e6851108a2) (w 0x198402a80590b72 0x202440988fd043a 0x1bec15287b31022 0x9bc055836713ce))) (q (q (w 0x1db2028c3650e4a 0x166148817b1b6a 0x16469e817900c9 0x274061809300a2) (w 0xc01280130062 0x9f42c98c748027 0x205440988fd04b6 0x1e32032c2a51022)) (q (w 0x1a6c4338ab9004a 0x279c0098065055a 0x24c41b286fb06ce 0x1b60018025001a) (w 0x6cc13e832f17d9 0x19203ec26f02c2 0x1bec00689310006 0x941b389e706ca)))) (q (q (q (w 0x7e43a340658026 0x32404940b584de 0x1b406e83130366 0x2ac05a87c910be) (w 0x1c94009806504de 0xd9449886890c6a 0x1c009c025001a 0x6404040078006)) (q (w 0x3f45aa872b024a 0xc020834108ae 0x1934009850b054a 0x1d2a00cc00d0d12) (w 0x1a04209899b0a4e 0x204c1218041005a 0x30c0b78003102a 0x128421e87e6805b))) (q (q (w 0xc4c4fd84bf09de 0xb400380590116 0x5bc00982a10006 0x94156873d0032) (w 0x20541088812800f 0x1c00187b3101e 0x80c4334013804a 0xb60c8812e8033)) (q (w 0x9bc05588850031 0x344988013005a 0x9400383650e4a 0xc20f8d368033) (w 0x4c01282ad0d36 0xa8c06b816080b3 0x34498801900b2 0x4c01b800704de))))) (q (q (q (q (w 0x3434486350032 0x33c4064007800e 0xc3bf80070936 0x1e3c3bb83188027) (w 0xc4c02380cd0f1a 0x2742f182ad0e7a 0x1e01280070026 0xc12180b10139)) (q (w 0x1f43c64007800e 0xb3c00686891262 0x20642e582ba8027 0x193403980448033) (w 0x4842294037801a 0x3b424d86ab06ea 0x83c17480ad0342 0x174c02a85b9014a))) (q (q (w 0xaec40888fd0ba2 0x1a2432687b31026 0xd9c4f386fb001a 0x1c9413780ab0bc6) (w 0x180c63a404586ca 0x204c15d88fd02c2 0x11e137836713ce 0x2d442f801301b9)) (q (w 0x1440ab4013808e 0x112023c2a5093a 0x9bc00c80470062 0x23200cc0250006) (w 0x138402f81910416 0xb2416683130e8e 0x18d432685910746 0x2ac00c8007001a)))) (q (q (q (w 0x1161b2872504de 0x7a46da859503a1 0x1c001809d0fce 0x5bc00c800d0c6a) (w 0x4a00cc26f008a 0x64012800d0006 0xc06786948027 0xc4c04781290026)) (q (w 0x238405440198cda 0x1160018041000e 0xc02280cf002d 0x62009c013004a) (w 0x4e00982ad0d36 0xc12182970081 0x4e009816f000e 0x1c00980d50139))) (q (q (w 0x92427d81a4800f 0x83c044401380e2 0x9637984e08033 0x2ba01cc03f0071) (w 0x13a4105825f050a 0xc4401783e707ba 0x1c04d402f8232 0x18841dd8a20807f)) (q (w 0xfc04e8027093a 0xc0098094808b 0x17ec022801380e2 0x1442022c0030046) (w 0xe9c1b185590b26 0x1d7400f824911b2 0xf4c37d89e704c2 0x1ff4279836506ce)))))))) (q (q (q (q (q (w 0xc9200fc0010f32 0x1ffc00f80410bc6 0x11400187f11002 0x1274085401f800e) (w 0x11e022809d19f6 0x2882028c38b1329 0x15c3108051077a 0x27402280cf0a2a)) (q (w 0x33c009801f008e 0x4e0018023008e 0x1fc4083825f0111 0x1c3fd87af0006) (w 0x10408c85e3064a 0x43cc83111002 0xfc3ff80030fe2 0x234c467401f800e))) (q (q (w 0x1a6c43f802382d6 0x4403382c70cda 0x17ec021806300e2 0xd1403b80270056) (w 0x19a013c013003e 0x18c47480110be6 0x7c01385150542 0x1e7a013c013013a)) (q (w 0x1d9c13d82610076 0x32c189884f0f86 0x1c412480110056 0x127401380cf00c6) (w 0x7c28a8013013a 0x31c51040118062 0x4400180410027 0xed41358bc8803f)))) (q (q (q (w 0x15842af83030af6 0x7c401a402780aa 0x77c0948c67004e 0x279c59a83130c2e) (w 0xdc34d84030c6a 0xfb4156800d06ce 0x1ffc3fd87af0fe2 0xc02080070ffa)) (q (w 0x9c1028616804f 0x441f7804f0eba 0x1c3ff80030fe2 0x27b467b4027807e) (w 0x442c880030082 0x9e013850b000e 0x33ea01ac9490ee9 0x4400f809d11c2))) (q (q (w 0x14400a801a803f 0x6e177823a802b 0x271c5968361001d 0x33c09c827b0036) (w 0x13ec3e1400f8086 0xe400a8071001e 0x4cc02180cf0272 0x9c008801f013a)) (q (w 0x23ec202839a801f 0x2404e853d03aa 0xc40088027001e 0x46001812c801f) (w 0x1fc07382d702c9 0xcf4122824b0106 0x345c2968099069e 0xc4408c877d007e))))) (q (q (q (w 0x1fec05980010f32 0x1c00187f10f5e 0x17ec05e4015801e 0x24443cd401b801e) (w 0x1e44a1838f0ebe 0x13ec086873d0c6a 0xc40682ad0706 0x6c007809d002a)) (q (w 0x27407080430bf6 0x204c23180be8037 0x3c00380030f66 0x3c06780bd003f) (w 0x1dbc4888052804f 0x1b3c002884f1716 0xc40a80df10ce 0x6c04e80150266))) (q (q (w 0xd1c3cd4005801e 0x21f43af8911095a 0x3449880030022 0x2cd200ac09d001e) (w 0xab434d801504a6 0x9c007801b000a 0x4c002c0310036 0xe9c3184013813a)) (q (w 0x204c00881e308c6 0x1d9a008c00f0006 0x1384582884d0016 0x1a6c00882c11146) (w 0x1b8c0a682ad1272 0x3c009809d000a 0x14218809d0736 0x17)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12215099446),(1,193),(2,1966287),(3,55),(4,127005875298350),(5,13892476960),(6,432),(7,1695790),(11,70730204155719028090339360),(12,487303459253696161310808276219261161308186),(14,17780452833153648756054013807327133719),(15,8634058125021941334048),(16,11409670190),(17,1288149346034122766),(18,70729244645760587050524704),(20,1085496167016742958),(21,127005874454574),(22,1360219033223684131),(23,34156065564252600562614301),(25,648554083757973528),(26,1288115257482608654),(30,2434168957717639150335545359745056),(32,2031808),(33,1925234),(36,824194469963497498),(37,4868253717376505698524505139576846),(38,79170675859472),(41,1080969474155085871),(43,215),(45,16107331696),(46,69823066965544408020049966),(48,927832792838045742),(52,202317723639856),(53,15906488491),(55,8855301932278665314322),(58,33070043053145581105948851333826725697621338619929),(59,1753174),(72,968374534259236910),(75,8855491124144945102947),(78,248),(79,4036761590889917731969210144005138084802985990),(80,328068593506798791529354223290670622711840),(81,175926222979101),(83,927789357228883982),(91,38219666106967725941195023777007927310),(93,1121509567449391119),(96,15704399907),(103,1794162),(105,136902083747873),(106,16712081639),(108,8855419019271705583648),(112,16711802913),(113,7583834129),(134,3408064),(138,34155844108748123940339744),(147,71946777731502781862255606932087103520),(161,123623216985037856403734538),(166,428),(191,8855364932641105379343),(230,1040432122323795994),(242,34155844045687832680071182),(246,117659958730806),(274,12322934004626561294353),(289,12886179873),(298,8043708263223383293984),(310,10552501493737053495322),(331,136905372205213),(342,413),(350,7083842484671680348174),(376,1080977167783157775),(394,981863891188006977),(396,297140067983796383705699991584),(441,424),(442,2147696662),(443,175934276116512),(451,131956025983003),(482,824250001341431923),(486,517972787932479526),(489,35737349390365),(494,4026941466),(512,8855473096552094556231),(557,981897978128367638),(561,119859652853787),(564,1612416770911297606),(579,1612415116274950179),(595,56630687948822),(598,12886179901),(624,4362469408),(628,35738154893344),(693,10552573555734372728864),(703,1080969474155085885),(796,91282754745906969293742122),(799,927847086824210493),(806,3547423),(808,1288072928499548177),(820,157236001480729),(850,3547457),(863,130875075275209289555632142),(864,3481935),(866,86445797025743315833053216),(877,3514711),(894,3481959),(910,3481963),(1011,12886081569),(1105,50032141525024),(1107,508942496047685664),(1115,1288149350664634390),(1136,1121528813803233487),(1137,11806956639300933394464),(1156,7302553858654636807934968194465862),(1161,3481903),(1163,1288072926284922897),(1180,3514655),(1181,1288112511857721361),(1188,157232310493198),(1220,3481969),(1235,3506368),(1267,3416427),(1275,1080969473349263407),(1288,1288077324331466777),(1312,10551929466763308433433),(1317,12322933991431280402446),(1429,1540294300318351379),(1545,113259361722383),(1548,12322888959833724805134),(1554,131951865233435),(1557,927847080649941007),(1668,14631010331),(1717,13577312602188029632529),(1721,16175169681),(1733,136905372786895),(1754,16711393425),(1763,10552465437452847923232),(1790,119860592492571)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2387281 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x13844268849024d 0x7c00688a30626 0x10c470800f000e 0x362c0058005013a) (w 0x2740708005013a 0x1bf42798018800b 0xbc08c80a30622 0xab43cc83730d36)) (q (w 0x1ebc3fd80010ffa 0x2e00380030fe2 0x3e42b802f0f49 0x20243bf80ef094d) (w 0x371a008c0050006 0x12b42744013800a 0x5600182c3058e 0x5400cc0e5094d))) (q (q (w 0x4c1b583cd0356 0x343268db5001e 0x1d8a007c00b0bf6 0xddc161401381c6) (w 0x8943b683cd0356 0x1b04002801306d6 0x6400686a506e6 0x4400780050026)) (q (w 0x2c2fd805700ee 0x36d42b5400f813a 0x292c1c8803c8023 0x98403d841b1ad6) (w 0x1f1441880110ed6 0x178c001800f1022 0x19341b986c11312 0x1404e8057001a)))) (q (q (q (w 0x118c508877e801f 0xc443ba40138006 0x22dc68480ef0092 0x56006864d1b6a) (w 0x193403b800b0026 0x3c04e8057001a 0x4a418980488027 0xc0098255062a)) (q (w 0x2e00780050016 0x2dc042807b013d 0x20d400188150122 0x141b9871d10c2) (w 0x1c40085fb012e 0x24ec3b7400f8016 0x1bc0d58db5078a 0x1dc2008b2b079a))) (q (q (w 0xc2fd8867001e 0x2004430883500b6 0x1b6c006864d000e 0x274002800b029a) (w 0x1246da857e801f 0x20d4007838701b2 0xc0058801102a 0x2e04e8005000e)) (q (w 0x12740f6400f819e 0x1c00187f90082 0xc00b4013801e 0x3c00a4017800a) (w 0x1dc00b80138026 0x3c04e8043093a 0x1da418c40158016 0x5401280c101c6))))) (q (q (q (q (w 0x178c0078003002e 0x2e005809d0086 0x127403b801301b1 0x2740058815106a) (w 0x2e00780050006 0x304c407804b1011 0xdcc48986390322 0xaf400280030016)) (q (w 0xc6da89f71826 0x3e002809d0016 0xc61589490f35 0x45431f4013800a) (w 0xb412988a700d2 0x24e400780530026 0xdcc0a689891226 0x2e00580050006))) (q (q (w 0xf74274825f0039 0x46418883d306ea 0x20040008799005e 0xc3f887af0ff6) (w 0x18402e400f800e 0x2c0078009000a 0xab434d88e28013 0x56005800f0056)) (q (w 0x30940678db50011 0x3c00581cd070e 0x12a004c015013a 0x202461580131b6a) (w 0x269c49c87b3101e 0x14004809d0006 0x1a40bf81e48017 0x26240058253005a)))) (q (q (q (w 0x1400483731226 0x14c6da86be8017 0x14006800305e2 0x26004809d0016) (w 0x2e52080870069 0x2404e800301a5 0x2400187e6801f 0x36d43af4009801e)) (q (w 0x3bc33489170f36 0x34326805700ee 0x143bf8809013a 0x19a43be400f8006) (w 0x600380010f32 0x20c413680a11bf9 0x193403b8009000a 0x1d43b64007801a))) (q (q (w 0x1a6c3a9876b0ed2 0x4e006864d055a 0x1c1427984191211 0x1e243c68c1906d6) (w 0x494077878b0286 0x4c03d8651122e 0x3432680090b22 0x1b04001810d13ce)) (q (w 0x1dc1b986fd090e 0xdac23480288027 0x4c00884410b4e 0x1c1b986fd0bf6) (w 0x1dc006864d0002 0x116a008c5e30012 0x1ac6b94013809a 0x1c403d80130042)))))) (q (q (q (w 0x1400380110046 0x3432680010bc6 0x9b2003c00900ee 0x3422008c0051bfa) (w 0x1ec02480131b6a 0x33c00880230626 0x343268001000e 0x1dc007809d000a)) (q (w 0xc362400180ae 0x2ec0534007800a 0x269c49c80051b8e 0xca002c09d0006) (w 0x2c52082bd1b6a 0x144d38939010e 0xc4d38939000e 0x15c03b8001013a))) (q (w 0x27406a80088003 0xa5c12140018002 0xc04e800102de 0x12) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h15 h29 h31 h55 h59 h61 h62 h76 h79 h88 h95 h97 h108 h112 h114 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4046,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1053,Z1985,(R u62 Z3194 62)⟩,⟨(R u15 Z315 15),(R Z1286 u93 93),(R u108 (R u98 Z2158 98) 108),Z3572⟩,⟨Z554,(R u29 Z1464 29),(R (R Z2539 u97 97) u114 114),Z3793⟩,⟨Z791,Z1790,(R u62 Z2768 62),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4091,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1120 82),(R Z2032 u48 48),Z3318⟩,⟨Z363,(R u82 Z1329 82),(R u112 (R u108 Z2261 108) 112),Z3617⟩,⟨(R u29 (R u15 Z630 15) 29),(R u62 Z1515 62),(R Z2643 u119 119),Z3833⟩,⟨(R u18 (R Z900 u2 2) 18),(R u108 (R u98 Z1839 98) 108),(R (R Z2906 u119 119) u128 128),Z3951⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4119,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R u112 Z2057 112),Z3458⟩,⟨(R u1 Z421 1),(R Z1391 u123 123),(R u62 Z2335 62),Z3684⟩,⟨Z705,Z1644,Z2680,Z3875⟩,⟨Z950,Z1892,(R u125 Z2956 125),Z3996⟩⟩,⟨⟨⟨Z247,Z4154,Z247,Z247⟩,Z1202,Z2100,Z3506⟩,⟨Z491,Z1413,(R u63 (R u15 Z2398 15) 63),Z3735⟩,⟨(R u15 Z742 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u125 Z2731 125),Z3904⟩,⟨(R u18 Z982 18),(R u98 Z1942 98),(R (R Z3017 u114 114) u126 126),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4067,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,(R (R Z2005 u111 111) u119 119),(R u62 (R Z3200 u61 61) 62)⟩,⟨Z329,(R u18 Z1296 18),(R (R Z2193 u44 44) u59 59),Z3579⟩,⟨(R (R Z561 u76 76) u79 79),(R (R (R u29 Z1473 29) u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3803⟩,⟨(R u112 Z819 112),(R Z1795 u97 97),Z2789,(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4099,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1130,Z2041,Z3327⟩,⟨Z388,Z1344,Z2281,Z3632⟩,⟨(R u29 (R u15 Z634 15) 29),(R (R Z1548 u93 93) u126 126),Z2652,Z3849⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1854,(R (R Z2911 u88 88) u128 128),Z3958⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4125,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1186,Z2067,Z3464⟩,⟨(R u65 Z434 65),Z1395,(R u62 Z2349 62),Z3690⟩,⟨Z719,(R (R (R Z1656 u88 88) u95 95) u128 128),Z2691,Z3882⟩,⟨Z961,(R Z1903 u97 97),Z2965,Z4007⟩⟩,⟨⟨⟨Z293,Z4159,Z293,Z293⟩,(R u29 Z1236 29),(R Z2112 u97 97),Z3538⟩,⟨Z516,Z1420,(R u112 (R u108 Z2472 108) 112),Z3745⟩,⟨(R (R u15 Z748 15) u31 31),Z1754,(R u125 Z2735 125),Z3910⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),(R (R Z3094 u44 44) u59 59),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4073,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1083 18),(R (R Z2010 u111 111) u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z336,(R u18 Z1305 18),(R u108 Z2200 108),Z3593⟩,⟨(R Z590 u44 44),(R u29 Z1503 29),(R (R Z2615 u55 55) u59 59),Z3813⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1802 34),Z2859,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4108,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1151 u31 31) u55 55),(R u112 Z2045 112),Z3335⟩,⟨(R Z403 u88 88),(R (R Z1364 u31 31) u59 59),(R Z2300 u61 61),Z3641⟩,⟨(R (R Z668 u79 79) u93 93),Z1618,Z2656,Z3860⟩,⟨Z934,Z1867,Z2922,Z3984⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4130,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1190,Z2080,Z3489⟩,⟨(R u65 Z446 65),Z1401,(R u112 Z2359 112),Z3706⟩,⟨Z723,(R u34 (R u1 Z1668 1) 34),(R Z2699 u114 114),Z3886⟩,⟨Z966,(R u34 Z1916 34),(R u62 Z2971 62),Z4011⟩⟩,⟨⟨⟨Z300,Z4165,Z300,Z300⟩,(R u29 Z1254 29),(R u34 Z2122 34),Z3543⟩,⟨Z522,Z1427,Z2488,Z3765⟩,⟨(R u15 Z778 15),Z1766,(R Z2749 u119 119),Z3915⟩,⟨Z1023,Z1959,(R u108 Z3113 108),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4077,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1107 82),Z2018,(R u63 Z3269 63)⟩,⟨(R Z348 u79 79),(R u82 Z1319 82),(R u108 Z2252 108),Z3613⟩,⟨(R u29 (R u15 Z621 15) 29),(R u62 (R u29 Z1509 29) 62),Z2624,Z3828⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),(R Z2881 u55 55),Z3944⟩⟩,⟨⟨⟨Z159,Z4112,Z159,Z159⟩,Z1167,(R u112 Z2052 112),Z3363⟩,⟨(R u1 Z411 1),Z1375,(R u125 Z2319 125),Z3665⟩,⟨Z693,(R Z1628 u31 31),Z2671,Z3866⟩,⟨Z938,Z1880,(R (R Z2938 u59 59) u61 61),Z3991⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4145,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1197,Z2091,Z3496⟩,⟨Z455,Z1407,(R u112 Z2370 112),Z3721⟩,⟨(R u15 Z729 15),(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),Z3899⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),Z2989,Z4017⟩⟩,⟨⟨(R u15 Z308 15),Z1271,(R u108 (R u98 Z2145 98) 108),Z3553⟩,⟨(R u15 Z529 15),(R Z1444 u76 76),Z2513,Z3786⟩,⟨(R u15 Z783 15),Z1777,Z2757,(R Z3921 u76 76)⟩,⟨(R u29 Z1038 29),(R Z1979 u55 55),(R u127 (R u125 Z3162 125) 127),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4047,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1065,Z1988,(R u62 Z3195 62)⟩,⟨(R u15 Z317 15),Z1288,Z2170,Z3574⟩,⟨Z558,(R (R (R u29 Z1469 29) u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3794⟩,⟨Z794,Z1791,Z2776,(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4093,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1121 82),(R Z2033 u48 48),Z3319⟩,⟨Z366,(R u82 Z1332 82),(R u112 (R u108 Z2266 108) 112),Z3618⟩,⟨(R u15 Z631 15),(R u62 Z1516 62),(R (R Z2645 u119 119) u123 123),Z3835⟩,⟨(R u82 Z906 82),(R u108 (R u98 Z1840 98) 108),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3955⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4120,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1181 u95 95) u119 119),Z2060,Z3460⟩,⟨(R u1 Z423 1),(R (R Z1392 u95 95) u123 123),(R u62 Z2337 62),Z3686⟩,⟨Z709,(R (R Z1653 u88 88) u95 95),Z2681,Z3876⟩,⟨Z951,Z1893,(R u125 Z2957 125),Z3998⟩⟩,⟨⟨⟨Z249,Z4155,Z249,Z249⟩,Z1203,Z2102,Z3521⟩,⟨(R (R Z509 u66 66) u76 76),Z1414,(R u63 Z2399 63),Z3738⟩,⟨(R (R u15 Z745 15) u31 31),Z1746,Z2732,Z3906⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),Z3071,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4068,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1077 18),(R Z2006 u111 111),(R u62 (R Z3201 u61 61) 62)⟩,⟨Z330,(R u18 Z1297 18),(R (R Z2195 u44 44) u59 59),Z3582⟩,⟨(R (R Z563 u76 76) u79 79),Z1500,Z2594,Z3805⟩,⟨(R u112 Z823 112),(R Z1796 u97 97),Z2795,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4103,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1132,(R u112 Z2042 112),Z3328⟩,⟨Z392,Z1349,Z2294,Z3633⟩,⟨Z651,(R (R Z1551 u93 93) u126 126),Z2653,Z3854⟩,⟨Z917,Z1855,Z2912,Z3959⟩⟩,⟨⟨⟨Z218,Z4127,Z218,Z218⟩,Z1187,Z2070,Z3465⟩,⟨(R u65 Z437 65),Z1398,(R Z2351 u48 48),Z3691⟩,⟨Z720,(R (R (R Z1657 u88 88) u95 95) u128 128),Z2692,Z3883⟩,⟨Z962,Z1905,(R u62 Z2966 62),Z4008⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4160,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u29 Z1242 29),(R Z2114 u97 97),Z3539⟩,⟨(R u15 Z517 15),Z1421,(R u112 (R u108 Z2474 108) 112),Z3749⟩,⟨(R (R u15 Z749 15) u31 31),Z1763,Z2736,Z3912⟩,⟨(R u82 Z1010 82),(R u98 Z1950 98),(R (R Z3095 u44 44) u59 59),Z4030⟩⟩⟩,⟨⟨⟨⟨Z88,Z4074,Z88,Z88⟩,(R u18 Z1087 18),Z2011,(R u63 (R u62 Z3265 62) 63)⟩,⟨Z342,(R u18 Z1306 18),(R u108 Z2205 108),Z3594⟩,⟨Z618,(R u62 (R u29 Z1504 29) 62),(R (R Z2616 u55 55) u59 59),Z3814⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1811 34),Z2872,(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z139,Z4109,Z139,Z139⟩,(R (R Z1153 u31 31) u55 55),(R u112 Z2046 112),Z3337⟩,⟨(R Z404 u88 88),(R (R Z1366 u31 31) u59 59),(R Z2302 u61 61),Z3644⟩,⟨(R (R Z670 u79 79) u93 93),Z1620,Z2664,Z3861⟩,⟨Z935,Z1868,(R (R Z2933 u59 59) u61 61),Z3987⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4131,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1191,Z2086,Z3491⟩,⟨(R u65 Z447 65),Z1403,Z2362,Z3716⟩,⟨(R u15 Z725 15),(R u34 (R u1 Z1669 1) 34),Z2700,(R Z3895 u76 76)⟩,⟨Z967,(R u34 Z1918 34),(R u62 Z2972 62),Z4012⟩⟩,⟨⟨(R u15 Z302 15),Z1259,(R u34 Z2125 34),Z3545⟩,⟨(R u15 Z524 15),Z1429,Z2499,Z3773⟩,⟨(R u15 Z779 15),Z1768,Z2753,Z3916⟩,⟨(R u29 Z1025 29),Z1965,(R u108 Z3117 108),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4079,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1108 82),Z2021,(R u63 Z3271 63)⟩,⟨(R Z350 u79 79),(R u82 Z1323 82),(R u112 (R u108 Z2254 108) 112),Z3614⟩,⟨(R u15 Z622 15),(R u62 (R u29 Z1510 29) 62),Z2630,Z3829⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1829 98),(R Z2883 u55 55),Z3946⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4114,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),(R u112 Z2054 112),Z3432⟩,⟨(R u1 Z414 1),Z1381,(R u125 Z2321 125),Z3670⟩,⟨Z694,(R Z1629 u31 31),Z2673,Z3868⟩,⟨Z940,Z1881,(R u125 Z2943 125),Z3993⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4147,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1198,Z2093,Z3498⟩,⟨Z460,Z1410,(R Z2380 u126 126),Z3722⟩,⟨(R u15 Z735 15),(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3900⟩,⟨(R u18 Z973 18),(R u98 Z1936 98),Z2994,Z4019⟩⟩,⟨⟨(R u15 Z309 15),Z1277,(R u98 Z2152 98),Z3559⟩,⟨(R u15 Z530 15),(R Z1446 u76 76),Z2525,Z3787⟩,⟨(R u15 Z785 15),Z1778,(R u62 Z2761 62),(R Z3922 u76 76)⟩,⟨(R u29 Z1043 29),(R Z1982 u55 55),(R u127 (R u125 Z3164 125) 127),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4048,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1071 u93 93),Z1991,(R u62 (R Z3198 u61 61) 62)⟩,⟨(R u15 Z318 15),(R u18 Z1290 18),Z2185,Z3575⟩,⟨(R (R Z559 u76 76) u79 79),(R (R (R u29 Z1470 29) u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3800⟩,⟨Z817,Z1792,Z2782,(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4095,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1126 u88 88),(R u112 Z2039 112),Z3323⟩,⟨Z381,Z1341,(R u108 (R Z2273 u76 76) 108),Z3619⟩,⟨(R u29 (R u15 Z632 15) 29),Z1538,(R (R Z2646 u119 119) u123 123),Z3837⟩,⟨(R u82 Z907 82),(R u98 Z1841 98),(R (R (R Z2909 u88 88) u119 119) u128 128),Z3956⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4121,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1184,Z2064,Z3462⟩,⟨(R u1 Z424 1),(R (R Z1393 u95 95) u123 123),(R u62 Z2339 62),Z3688⟩,⟨Z717,(R (R (R Z1654 u88 88) u95 95) u128 128),Z2682,Z3880⟩,⟨Z952,(R Z1900 u97 97),Z2958,Z4005⟩⟩,⟨⟨⟨Z275,Z4156,Z275,Z275⟩,Z1205,Z2103,Z3524⟩,⟨Z512,Z1415,(R u63 (R u15 Z2401 15) 63),Z3739⟩,⟨(R u15 Z746 15),Z1751,Z2733,Z3907⟩,⟨(R u18 Z985 18),(R u98 Z1944 98),(R (R Z3092 u44 44) u59 59),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4069,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1081 18),(R (R Z2008 u111 111) u119 119),(R u62 (R Z3202 u61 61) 62)⟩,⟨Z332,(R u18 Z1299 18),(R Z2196 u59 59),Z3589⟩,⟨(R Z587 u44 44),(R u29 Z1501 29),Z2598,Z3806⟩,⟨(R (R Z824 u76 76) u79 79),Z1799,(R (R Z2801 u114 114) u126 126),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4104,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1135,Z2043,Z3331⟩,⟨(R Z400 u88 88),Z1355,(R Z2297 u61 61),Z3635⟩,⟨Z653,Z1606,Z2654,Z3858⟩,⟨Z922,Z1860,Z2920,Z3981⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4128,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1188,Z2076,Z3467⟩,⟨(R u65 Z441 65),Z1399,(R u112 Z2356 112),Z3703⟩,⟨Z721,(R u34 (R u1 Z1663 1) 34),(R Z2696 u114 114),Z3884⟩,⟨Z963,(R u34 Z1906 34),Z2968,Z4009⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4162,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u29 Z1247 29),(R Z2115 u97 97),Z3540⟩,⟨(R u15 Z518 15),Z1424,(R u112 (R u108 Z2479 108) 112),Z3756⟩,⟨(R (R u15 Z750 15) u31 31),Z1764,(R u125 Z2743 125),Z3913⟩,⟨(R u82 Z1011 82),Z1955,(R (R Z3096 u44 44) u59 59),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4075,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1089 18),Z2014,(R u63 (R u62 Z3266 62) 63)⟩,⟨Z345,(R u18 Z1308 18),(R (R Z2222 u111 111) u123 123),Z3595⟩,⟨(R u15 Z619 15),(R u29 Z1506 29),(R (R Z2619 u55 55) u59 59),Z3823⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1826 98),Z2878,Z3942⟩⟩,⟨⟨⟨Z146,Z4110,Z146,Z146⟩,(R (R Z1154 u31 31) u55 55),Z2047,Z3339⟩,⟨(R Z405 u88 88),(R (R Z1367 u31 31) u59 59),(R u125 Z2308 125),Z3649⟩,⟨Z671,Z1623,Z2665,Z3862⟩,⟨Z936,Z1874,(R (R Z2934 u59 59) u61 61),Z3988⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4141,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1192,Z2088,Z3493⟩,⟨(R u65 Z449 65),Z1404,Z2364,Z3718⟩,⟨(R u15 Z726 15),(R u34 Z1714 34),Z2710,Z3896⟩,⟨Z969,(R u34 Z1922 34),(R u62 Z2977 62),Z4013⟩⟩,⟨⟨(R u15 Z305 15),Z1264,(R u34 Z2126 34),Z3546⟩,⟨(R u15 Z525 15),Z1433,Z2511,Z3774⟩,⟨(R u15 Z780 15),Z1769,(R u62 Z2755 62),(R Z3918 u76 76)⟩,⟨(R u29 Z1032 29),Z1969,(R (R Z3119 u123 123) u128 128),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4081,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1109 82),Z2027,(R u63 Z3273 63)⟩,⟨(R Z351 u79 79),(R u82 Z1325 82),(R u112 (R u108 Z2255 108) 112),Z3615⟩,⟨Z625,Z1512,(R (R Z2641 u119 119) u123 123),Z3830⟩,⟨(R u82 (R u65 Z866 65) 82),(R u108 (R u98 Z1836 98) 108),(R Z2884 u55 55),Z3949⟩⟩,⟨⟨⟨Z194,Z4116,Z194,Z194⟩,(R (R Z1178 u88 88) u119 119),(R u112 Z2055 112),Z3434⟩,⟨(R u1 Z417 1),(R (R Z1389 u95 95) u123 123),(R Z2324 u111 111),Z3682⟩,⟨Z695,(R Z1630 u31 31),Z2678,Z3873⟩,⟨Z941,Z1882,(R u125 Z2945 125),Z3994⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4149,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1199,Z2094,Z3500⟩,⟨Z471,Z1411,(R u63 Z2394 63),Z3724⟩,⟨(R u15 Z737 15),(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3901⟩,⟨(R u18 Z974 18),(R u98 Z1937 98),Z2995,Z4020⟩⟩,⟨⟨Z310,(R Z1282 u93 93),(R u108 (R u98 Z2154 98) 108),Z3560⟩,⟨(R u15 Z531 15),(R u29 Z1453 29),(R (R Z2537 u97 97) u114 114),Z3789⟩,⟨Z788,Z1779,(R u62 Z2762 62),(R Z3923 u76 76)⟩,⟨Z1046,(R Z1983 u55 55),(R (R u125 (R Z3175 u93 93) 125) u126 126),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4065,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1074 u93 93),Z1997,(R u62 (R Z3199 u61 61) 62)⟩,⟨(R u15 Z320 15),(R u18 Z1293 18),(R (R Z2191 u44 44) u59 59),Z3578⟩,⟨(R (R Z560 u76 76) u79 79),(R (R (R u29 Z1471 29) u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3801⟩,⟨(R u112 Z818 112),(R Z1794 u97 97),Z2783,(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4097,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1129,Z2040,Z3325⟩,⟨Z383,Z1343,Z2276,Z3620⟩,⟨(R u15 Z633 15),Z1540,Z2647,Z3848⟩,⟨(R u82 Z910 82),Z1852,(R (R (R Z2910 u88 88) u119 119) u128 128),Z3957⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4122,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1185,Z2065,Z3463⟩,⟨(R u1 Z426 1),Z1394,(R u62 Z2348 62),Z3689⟩,⟨Z718,(R (R Z1655 u95 95) u128 128),Z2690,Z3881⟩,⟨Z960,(R Z1901 u97 97),(R Z2962 u123 123),Z4006⟩⟩,⟨⟨⟨Z288,Z4158,Z288,Z288⟩,Z1235,Z2106,Z3536⟩,⟨(R u15 Z513 15),Z1418,(R u63 (R u15 Z2402 15) 63),Z3741⟩,⟨(R (R u15 Z747 15) u31 31),Z1752,(R u125 Z2734 125),Z3908⟩,⟨(R u82 Z998 82),(R u98 Z1948 98),(R Z3093 u59 59),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4071,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1082 18),(R (R Z2009 u111 111) u119 119),(R u63 Z3235 63)⟩,⟨Z333,(R u18 Z1303 18),(R u108 Z2198 108),Z3591⟩,⟨(R Z588 u44 44),(R u29 Z1502 29),Z2604,Z3809⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1800 34),(R (R Z2804 u114 114) u126 126),(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4106,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1141,Z2044,Z3333⟩,⟨Z401,(R (R Z1363 u31 31) u59 59),(R Z2299 u61 61),Z3639⟩,⟨(R (R Z667 u79 79) u93 93),Z1617,Z2655,Z3859⟩,⟨Z924,Z1866,Z2921,Z3983⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4129,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1189,Z2077,Z3488⟩,⟨(R u65 Z443 65),Z1400,(R u112 Z2357 112),Z3704⟩,⟨Z722,(R u34 (R u1 Z1666 1) 34),(R Z2697 u114 114),Z3885⟩,⟨Z964,(R u34 Z1910 34),Z2969,Z4010⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4163,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u29 Z1248 29),Z2117,Z3542⟩,⟨(R u15 Z519 15),Z1425,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3763⟩,⟨Z777,Z1765,(R u125 Z2744 125),Z3914⟩,⟨(R u82 Z1012 82),Z1958,(R u108 Z3111 108),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4076,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1094 18),Z2017,(R u63 (R u62 Z3268 62) 63)⟩,⟨(R Z347 u79 79),(R u82 Z1316 82),(R u112 (R u108 Z2250 108) 112),Z3596⟩,⟨(R u15 Z620 15),(R u62 (R u29 Z1507 29) 62),(R (R Z2620 u55 55) u59 59),Z3826⟩,⟨(R u82 (R u65 Z859 65) 82),(R u108 (R u98 Z1827 98) 108),(R Z2880 u55 55),Z3943⟩⟩,⟨⟨⟨Z158,Z4111,Z158,Z158⟩,(R (R Z1155 u31 31) u55 55),(R u112 Z2051 112),Z3341⟩,⟨Z406,Z1369,(R u125 Z2310 125),Z3661⟩,⟨Z692,Z1624,Z2670,Z3864⟩,⟨Z937,Z1875,(R (R Z2935 u59 59) u61 61),Z3989⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4143,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1196,Z2089,Z3495⟩,⟨(R u65 Z452 65),Z1406,(R u112 Z2368 112),Z3719⟩,⟨(R u15 Z728 15),(R u34 Z1719 34),Z2719,Z3898⟩,⟨(R u18 Z971 18),(R u34 Z1924 34),(R u62 Z2978 62),Z4014⟩⟩,⟨⟨Z307,Z1265,(R u34 Z2134 34),Z3547⟩,⟨Z528,Z1438,Z2512,Z3784⟩,⟨(R u15 Z782 15),Z1770,Z2756,(R Z3920 u76 76)⟩,⟨(R u29 Z1037 29),Z1971,(R u127 (R u125 Z3161 125) 127),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4083,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1119 82),Z2030,Z3317⟩,⟨Z353,(R u82 Z1328 82),(R u108 Z2257 108),Z3616⟩,⟨(R u29 Z628 29),(R u62 Z1513 62),(R (R Z2642 u119 119) u123 123),Z3832⟩,⟨(R u18 Z891 18),(R u98 Z1837 98),Z2897,Z3950⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4118,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2056,Z3452⟩,⟨(R u1 Z420 1),(R (R Z1390 u95 95) u123 123),Z2329,Z3683⟩,⟨Z699,(R Z1631 u31 31),Z2679,Z3874⟩,⟨Z948,Z1887,(R u125 Z2955 125),Z3995⟩⟩,⟨⟨⟨Z244,Z4153,Z244,Z244⟩,Z1200,Z2097,Z3505⟩,⟨Z472,Z1412,(R u63 Z2396 63),Z3733⟩,⟨(R u15 Z739 15),(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3903⟩,⟨(R u18 Z981 18),(R u98 Z1938 98),(R (R Z3016 u114 114) u126 126),Z4022⟩⟩,⟨⟨(R u15 Z314 15),(R Z1283 u93 93),(R u108 (R u98 Z2157 98) 108),Z3561⟩,⟨Z532,(R u29 Z1455 29),(R (R Z2538 u97 97) u114 114),Z3792⟩,⟨Z789,Z1789,(R u62 Z2767 62),(R Z3925 u76 76)⟩,⟨Z1052,(R Z1984 u55 55),(R u62 Z3193 62),Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
