import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2577461 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 126456320278586) (lf 155659) (lf 155659)) (lf 3825541159) (lf 12322848423588720623686) (lf 3195139)) (node (lf 43432789794827) (lf 62125695688745) (lf 16443482325) (lf 3342661)) (node (lf 1237015) (lf 101167352037526) (lf 12987084341976316444752) (lf 3375485)) (node (lf 10671579287) (lf 1876169) (lf 13577380161132188991536) (lf 10603749406))) (node (node (node (lf 4765048839) (lf 16107044931) (lf 4765048839) (lf 4765048839)) (lf 58827026554891) (lf 53331750412305) (lf 3522833)) (node (lf 96217938911367) (lf 132503030800529) (lf 14564368537) (lf 3162451)) (node (lf 12282159239) (lf 1531963) (lf 1908965) (lf 95667175669776)) (node (lf 1286289) (lf 5436416071) (lf 63228563054643) (lf 12483584058))) (node (node (node (lf 1138699) (lf 868442) (lf 1138699) (lf 1138699)) (lf 7315234829) (lf 132506252353741) (lf 3326245)) (node (lf 11879456911) (lf 133603213631667) (lf 12765570287405265141786) (lf 3539297)) (node (lf 50029725442067) (lf 4094124077) (lf 62129454243913) (lf 100065759117336)) (node (lf 434221) (lf 50033081294923) (lf 7852679221) (lf 100067235512366))) (node (node (node (lf 7453250302387237781643) (lf 16242221170) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360113478899417102) (lf 14295916691) (lf 3408183)) (node (lf 12013723795) (lf 16443220149) (lf 123160135106716) (lf 3539307)) (node (lf 837756402579759250) (lf 1597507) (lf 59930564976683) (lf 100066027552796)) (node (lf 56628540203047) (lf 7315628109) (lf 1990843) (lf 113261912113206)))) (node (node (node (node (lf 1335431) (lf 13825065027) (lf 1335431) (lf 1335431)) (lf 7046897705) (lf 114912858300615) (lf 3326211)) (node (lf 43433863536647) (lf 11879702701) (lf 14564253847) (lf 3162443)) (node (lf 30238650343447) (lf 31339772715033) (lf 123709823844560) (lf 3539325)) (node (lf 87421510402190) (lf 1630279) (lf 132507057856689) (lf 123155906297886))) (node (node (node (lf 11208351879) (lf 13825163342) (lf 11208351879) (lf 11208351879)) (lf 96218878664843) (lf 62128917192777) (lf 3391773)) (node (lf 6420178585566483398790) (lf 32439284441139) (lf 1777865) (lf 3359067)) (node (lf 10330573028832560988180) (lf 1414163272303001626) (lf 57731273482279) (lf 113259361976336)) (node (lf 1843353) (lf 7047094345) (lf 1666395090623021106) (lf 13825761358))) (node (node (node (lf 2885804043) (lf 15369764960) (lf 2885804043) (lf 2885804043)) (lf 11611234445) (lf 123709085524113) (lf 3359023)) (node (lf 1204243) (lf 8929061900174174208146) (lf 6510321755) (lf 3359079)) (node (lf 32437673615371) (lf 12685107381) (lf 13282160193960214593576) (lf 113259898847256)) (node (lf 1417385) (lf 58829979607051) (lf 134706483601589) (lf 113261375242286))) (node (node (node (lf 112710479093899) (lf 16107044970) (lf 112710479093899) (lf 112710479093899)) (lf 97318524510351) (lf 5973385299) (lf 3522871)) (node (lf 14161436819) (lf 31339772796967) (lf 6510338127) (lf 3457393)) (node (lf 1286173) (lf 811075) (lf 1630362445917274154) (lf 10469720092)) (node (lf 127005338443943) (lf 15906480331) (lf 1711438234930479196) (lf 15369420854)))) (node (node (node (node (lf 1597579) (lf 15033172035) (lf 1597579) (lf 1597579)) (lf 12416589993) (lf 114363102478478) (lf 3482023)) (node (lf 113809185431691) (lf 11879702673) (lf 14497136790) (lf 3359055)) (node (lf 10671562903) (lf 12416639129) (lf 106994141370980030466244642) (lf 3441023)) (node (lf 10671562897) (lf 13893181639) (lf 1085497268139327664) (lf 10604068894))) (node (node (node (lf 13356032135) (lf 126457662455886) (lf 13356032135) (lf 13356032135)) (lf 783720904639398026) (lf 123709085573325) (lf 3408159)) (node (lf 7600842271574581174406) (lf 63225610002451) (lf 15101272265) (lf 3539291)) (node (lf 14563877013) (lf 12685107379) (lf 1612345298024710182) (lf 9664544784)) (node (lf 319523) (lf 14564270279) (lf 134706483716307) (lf 1335397))) (node (node (node (lf 5033517067) (lf 133055940280416) (lf 5033517067) (lf 5033517067)) (lf 15906250925) (lf 8855378520966094717072) (lf 3506479)) (node (lf 3422740499) (lf 7852171315) (lf 53332555767837) (lf 3539303)) (node (lf 87421711769747) (lf 103916399599773) (lf 15638257865) (lf 15369175064)) (node (lf 1876141) (lf 113813212455051) (lf 16443580601) (lf 15369355310))) (node (node (lf 17043571204107) (lf 96768768688294) (lf 7852466261) (lf 3506491)) (node (lf 29139004497941) (lf 1396146674501730326) (lf 6375989279) (lf 3391859)) (node (lf 8117414155484147122316) (lf 1859779) (lf 7315742797) (lf 10469851164)) (node (lf 127005875364007) (lf 15906611405) (lf 1711431637323710524) (lf 133053121708086)))) (node (node (node (node (lf 1543626759) (lf 15435874371) (lf 1543626759) (lf 1543626759)) (lf 32438747504683) (lf 53331750412365) (lf 3424519)) (node (lf 113811198713999) (lf 16174686381) (lf 53332287234073) (lf 3490127)) (node (lf 12282159251) (lf 1515701) (lf 860261) (lf 83572547584016)) (node (lf 1843359) (lf 13893165191) (lf 1990771) (lf 11678277678))) (node (node (node (lf 40133852274697) (lf 15033172058) (lf 40133852274697) (lf 40133852274697)) (lf 3288703019) (lf 132505178595529) (lf 3522847)) (node (lf 44531361882121) (lf 100617462112403) (lf 50033349713947) (lf 3408225)) (node (lf 17044376608779) (lf 12550758555) (lf 127558852821158) (lf 86871619387416)) (node (lf 1368227) (lf 14027399305) (lf 16309182643) (lf 1335402))) (node (node (node (lf 13624270987) (lf 1876074) (lf 13624270987) (lf 13624270987)) (lf 1433647) (lf 63228026183699) (lf 3162419)) (node (lf 5570453523) (lf 12148170901) (lf 6241820701) (lf 3342697)) (node (lf 102814874558603) (lf 1548473) (lf 15638012073) (lf 133051108442136)) (node (lf 30239724216359) (lf 6241755211) (lf 16376463544) (lf 133052584837166))) (node (node (lf 25840603766799) (lf 1450033) (lf 16443416787) (lf 3178821)) (node (lf 954848893111279762) (lf 101717107859607) (lf 106390194929471084095537232) (lf 3252619)) (node (lf 10551960965571011592206) (lf 1679555) (lf 130307430383788) (lf 10940039198)) (node (lf 8486322024707362447522) (lf 44535523139655) (lf 1056865) (lf 12482986042))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483117114) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046766631) (lf 12322848423588720623630) (lf 3227907)) (node (lf 43433863536651) (lf 62125695688721) (lf 16443416725) (lf 3162439)) (node (lf 17044108140563) (lf 100617260679318) (lf 15101305049) (lf 3391869)) (node (lf 10671579279) (lf 1745101) (lf 13577380161132188794928) (lf 13087522846))) (node (node (node (lf 79187223900077411688054791) (lf 16107724912) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 90067113590792198824411146) (lf 62127843434513) (lf 3375385)) (node (lf 113810124955783) (lf 16174686353) (lf 15101272265) (lf 3227987)) (node (lf 6715326495144419672198) (lf 33539064422427) (lf 1941733) (lf 100065222246416)) (node (lf 1843357) (lf 5973286983) (lf 1666395641519816786) (lf 1597475))) (node (node (node (lf 1006739467) (lf 16107044954) (lf 1006739467) (lf 1006739467)) (lf 90673421238059478307651596) (lf 123709085556881) (lf 3162411)) (node (lf 14026940559) (lf 133602945163411) (lf 1810525) (lf 3162467)) (node (lf 50031738724379) (lf 4094124061) (lf 62129454243881) (lf 102264782405656)) (node (lf 10773348927599370633250) (lf 58829979623499) (lf 13724904574675183108148) (lf 102266258800686))) (node (node (node (lf 24740957921293) (lf 15435907174) (lf 24740957921293) (lf 24740957921293)) (lf 1360113478899384334) (lf 16309182611) (lf 3424567)) (node (lf 14161207443) (lf 16443154581) (lf 123160135041180) (lf 3285391)) (node (lf 837756402579759242) (lf 581699) (lf 58830516477995) (lf 102265050841116)) (node (lf 56628003266567) (lf 7315496973) (lf 1982650) (lf 12214550582)))) (node (node (node (node (lf 1597575) (lf 13826023502) (lf 1597575) (lf 1597575)) (lf 11879653543) (lf 114912858267791) (lf 3350935)) (node (lf 43433863667727) (lf 132503030849709) (lf 14161600663) (lf 3195211)) (node (lf 30238247673863) (lf 12416639157) (lf 1859683) (lf 3359103)) (node (lf 10671595665) (lf 56630151028807) (lf 132506789224625) (lf 10604027934))) (node (node (node (lf 13355835527) (lf 123159127523406) (lf 13355835527) (lf 13355835527)) (lf 102815948431499) (lf 53331750363153) (lf 3490077)) (node (lf 7600770206283894702214) (lf 63225610018867) (lf 14564270233) (lf 3391835)) (node (lf 10330573028832560988168) (lf 1414163272302936090) (lf 1612345848116297798) (lf 9664413712)) (node (lf 1843345) (lf 5436416009) (lf 16443662563) (lf 737315))) (node (node (node (lf 5033287691) (lf 126458870415456) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 132505178546321) (lf 3408175)) (node (lf 1543675923) (lf 1482805) (lf 53332555816989) (lf 3408231)) (node (lf 50029859659787) (lf 12685107373) (lf 16175145191) (lf 10201284632)) (node (lf 1482921) (lf 99739700883462732043010058) (lf 16443416757) (lf 11677679662))) (node (node (node (lf 112711552966797) (lf 16241279082) (lf 112711552966797) (lf 112711552966797)) (lf 97318524477583) (lf 6241820755) (lf 3359035)) (node (lf 7748434236364146507923) (lf 30239992635415) (lf 6510338079) (lf 3482023)) (node (lf 10478164980977407000588) (lf 1630403) (lf 1630361895557480490) (lf 123155772080156)) (node (lf 100616656707719) (lf 14832771277) (lf 1711438234930479164) (lf 126456051843126)))) (node (node (node (node (lf 1335443) (lf 15033983072) (lf 1335443) (lf 1335443)) (lf 15637815465) (lf 114363102445710) (lf 3514795)) (node (lf 113809185431687) (lf 16174686383) (lf 14094483606) (lf 3408207)) (node (lf 12282175639) (lf 1515703) (lf 1035953273856082082) (lf 3473791)) (node (lf 1302681) (lf 127007486189767) (lf 132506990543024) (lf 131951999451166))) (node (node (node (lf 7305658333200028598407) (lf 13825294414) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 837764100167843978) (lf 132505178595533) (lf 3440927)) (node (lf 1187857) (lf 92487031301390908245950482) (lf 51133398278171) (lf 3318163)) (node (lf 7969822186296669536392) (lf 12685107371) (lf 128108608643239) (lf 131951059927056)) (node (lf 352291) (lf 15638012103) (lf 134706483585203) (lf 15435874339))) (node (node (node (lf 10403029131) (lf 15435874405) (lf 10403029131) (lf 10403029131)) (lf 12684992653) (lf 8855446076609772716176) (lf 3522863)) (node (lf 5570224147) (lf 7852236853) (lf 6510321741) (lf 3178857)) (node (lf 87421711769739) (lf 12685058205) (lf 15638257833) (lf 126454038577176)) (node (lf 1876149) (lf 112163810721930) (lf 16443449529) (lf 126455514972206))) (node (node (lf 25839664226315) (lf 96768768688270) (lf 7852433429) (lf 3522875)) (node (lf 46731190542357) (lf 1396146124410372118) (lf 12913153249393756454942) (lf 3424627)) (node (lf 1302559) (lf 696393) (lf 7315742765) (lf 131951865233436)) (node (lf 127005338427527) (lf 14832738445) (lf 1056863) (lf 12482797626)))) (node (node (node (node (lf 2617368583) (lf 15436636262) (lf 2617368583) (lf 2617368583)) (lf 58827026571307) (lf 53331750412361) (lf 3244301)) (node (lf 96217938911371) (lf 132503030833297) (lf 1549291054346960968) (lf 3539279)) (node (lf 100615985488007) (lf 12416622745) (lf 893029) (lf 85771570872336)) (node (lf 10537345169) (lf 15503777927) (lf 64329148555347) (lf 12214255651))) (node (node (node (lf 900812294115631238) (lf 827482) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094009387) (lf 114912858284177) (lf 3178789)) (node (lf 10035244958226898321416) (lf 133602945179827) (lf 12765570287955625001034) (lf 3473761)) (node (lf 32437673631771) (lf 846779546229620890) (lf 127558852591782) (lf 10200834072)) (node (lf 1400995) (lf 15638143177) (lf 1099011914909499570) (lf 16107044899))) (node (node (node (lf 11476885643) (lf 16107044965) (lf 11476885643) (lf 11476885643)) (lf 26941189349391) (lf 12470404363979179180050) (lf 3309875)) (node (lf 12013707411) (lf 16443154611) (lf 123709890928797) (lf 3359083)) (node (lf 102815008776339) (lf 1548465) (lf 8855486620552901755048) (lf 86871887822876)) (node (lf 56628003282983) (lf 7315497035) (lf 16376332472) (lf 102266795671606))) (node (node (lf 43432789811215) (lf 26941189365777) (lf 14832836821) (lf 3195205)) (node (lf 954862087250813074) (lf 100617327796375) (lf 12987084341976450695256) (lf 3449251)) (node (lf 1288081172555055126) (lf 1745091) (lf 1974385) (lf 95668115193886)) (node (lf 8486285992611741450374) (lf 44535523139599) (lf 8657969249) (lf 123157785346106))))) (node (node (node (node (node (lf 1138823) (lf 131953878499386) (lf 1138823) (lf 1138823)) (lf 3825606697) (lf 12322848423588720590862) (lf 3260675)) (node (lf 25840603750407) (lf 11215841098488869093392) (lf 14564352199) (lf 3211591)) (node (lf 30238247673875) (lf 1515577) (lf 15101305041) (lf 3416479)) (node (lf 10671546511) (lf 1876181) (lf 13577380161131920359472) (lf 113260301500446))) (node (node (node (lf 9597689991) (lf 16241279043) (lf 9597689991) (lf 9597689991)) (lf 90068884532266470469812234) (lf 62128917192781) (lf 3424537)) (node (lf 113811198697607) (lf 8855234388183685070992) (lf 1843417) (lf 3277139)) (node (lf 1253401) (lf 32439015923739) (lf 2007269) (lf 102264245534736)) (node (lf 1253521) (lf 7047028807) (lf 1666395641519816754) (lf 1597603))) (node (node (node (lf 2885787659) (lf 16241279066) (lf 2885787659) (lf 2885787659)) (lf 11879686315) (lf 132505178579089) (lf 3309867)) (node (lf 14027202705) (lf 6863008549520194945170) (lf 53332555817045) (lf 3228003)) (node (lf 32437673615379) (lf 4094074909) (lf 57731273269289) (lf 10201096216)) (node (lf 1417379) (lf 58829979639883) (lf 16443662549) (lf 11677491246))) (node (node (node (lf 9887797121270329483274) (lf 131956831289446) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1360112928808026126) (lf 1089987672217763986) (lf 3473719)) (node (lf 12013756563) (lf 9002857885867424759956) (lf 121510263619740) (lf 3375473)) (node (lf 837755303000948874) (lf 614467) (lf 1630362445917470794) (lf 13087506460)) (node (lf 56628540137479) (lf 14027432139) (lf 8657936445) (lf 123157516910646)))) (node (node (node (node (lf 1204363) (lf 737347) (lf 1204363) (lf 1204363)) (lf 12416524455) (lf 114363102478534) (lf 3416479)) (node (lf 81605370723237347941498886) (lf 11879702697) (lf 14497235142) (lf 3244363)) (node (lf 30238650327059) (lf 12416639157) (lf 63229100089443) (lf 3383707)) (node (lf 1302685) (lf 56630151012359) (lf 132506990739664) (lf 15369224222))) (node (node (node (lf 11208417415) (lf 13825253454) (lf 11208417415) (lf 11208417415)) (lf 102816082649227) (lf 62128917192721) (lf 3522845)) (node (lf 7600842263877932630150) (lf 32439284424723) (lf 1777817) (lf 3473755)) (node (lf 12416393367) (lf 1414162721943142426) (lf 1612345848116297766) (lf 123154966773776)) (node (lf 1008893188419813520) (lf 7047159881) (lf 16443662547) (lf 1335386))) (node (node (node (lf 2885902347) (lf 15033253984) (lf 2885902347) (lf 2885902347)) (lf 12685025453) (lf 132506252353681) (lf 3440943)) (node (lf 5570207763) (lf 3825639475) (lf 6241869853) (lf 3424615)) (node (lf 50031738740763) (lf 12685107357) (lf 132506789404873) (lf 123155503644696)) (node (lf 1876137) (lf 99740291179273090748661770) (lf 1103514964915290292) (lf 123156980039726))) (node (node (node (lf 918820095555379338) (lf 133057014022256) (lf 918820095555379338) (lf 918820095555379338)) (lf 96218744414351) (lf 7852433491) (lf 3391803)) (node (lf 1220629) (lf 1396146674501828646) (lf 6376087631) (lf 3506545)) (node (lf 10478164998020038606868) (lf 1663171) (lf 1941613) (lf 15369207836)) (node (lf 127005875314855) (lf 15906513101) (lf 1711438234930348092) (lf 12214681654)))) (node (node (node (node (lf 1597587) (lf 1597541) (lf 1597587) (lf 1597587)) (lf 15637881001) (lf 113813011087502) (lf 3547567)) (node (lf 96217938927759) (lf 132503030849681) (lf 1777753) (lf 3440975)) (node (lf 100615985488019) (lf 12416639145) (lf 1089996469384528034) (lf 3506559)) (node (lf 1302673) (lf 15503794375) (lf 132506722107568) (lf 133051511095326))) (node (node (node (lf 13745036271623) (lf 131955220676686) (lf 13745036271623) (lf 13745036271623)) (lf 837765199679471754) (lf 114912858316945) (lf 3473695)) (node (lf 44531361898509) (lf 92487031319405306755432466) (lf 51133398212635) (lf 3342687)) (node (lf 1269787) (lf 12550824107) (lf 128108608413863) (lf 133050571571216)) (node (lf 417827) (lf 14564335817) (lf 16309313747) (lf 15436374118))) (node (node (node (lf 10403045515) (lf 15436914790) (lf 10403045515) (lf 10403045515)) (lf 15906349229) (lf 1728595) (lf 3178801)) (node (lf 3422773267) (lf 12416622771) (lf 53332555702301) (lf 3211625)) (node (lf 102815008792731) (lf 12684992669) (lf 16175145161) (lf 10201415704)) (node (lf 1026919682631073954) (lf 1679437) (lf 15638143161) (lf 11677810734))) (node (node (lf 17043571204103) (lf 96768768655502) (lf 14564368595) (lf 3350935)) (node (lf 99516339626131) (lf 101717107957927) (lf 1843297) (lf 3309941)) (node (lf 17044242358287) (lf 11953940565911115726914) (lf 132507057627309) (lf 133051376877596)) (node (lf 127005875298439) (lf 15906480269) (lf 25636634718) (lf 13087752250)))) (node (node (node (node (lf 4764852231) (lf 868419) (lf 4764852231) (lf 4764852231)) (lf 32438747488267) (lf 44535523123217) (lf 3244303)) (node (lf 113810124955787) (lf 11879653521) (lf 15101272277) (lf 3178833)) (node (lf 10671546503) (lf 1515689) (lf 958565) (lf 86871082516496)) (node (lf 1286297) (lf 8486430125394151096454) (lf 64329148555315) (lf 12215148598))) (node (node (node (lf 900812294652502150) (lf 1876058) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315234859) (lf 132506252353743) (lf 3195173)) (node (lf 10035389090457605750792) (lf 102816485367955) (lf 12765570287955625000986) (lf 3490145)) (node (lf 50029859676187) (lf 1548349) (lf 127008761233574) (lf 10939990040)) (node (lf 1466531) (lf 14564270217) (lf 2007157) (lf 16107462768))) (node (node (node (lf 13624369291) (lf 16108003440) (lf 13624369291) (lf 13624369291)) (lf 25841409253391) (lf 12470512450370236071954) (lf 3326259)) (node (lf 14161191059) (lf 12685090997) (lf 123709890863261) (lf 3391851)) (node (lf 102815008776331) (lf 1515697) (lf 59930565173323) (lf 10940022812)) (node (lf 56628540153895) (lf 7315529805) (lf 134155989614776) (lf 12214362166))) (node (node (lf 43433863553039) (lf 62125695688749) (lf 16443449557) (lf 3260741)) (node (lf 954862087519248530) (lf 101167352135846) (lf 12987084341976450695248) (lf 3187075)) (node (lf 1288081172555055118) (lf 1679561) (lf 62129454063665) (lf 100066161770526)) (node (lf 8486322021408760414342) (lf 44535523106831) (lf 3162371) (lf 12483076154))))) (node (node (node (node (node (lf 1204359) (lf 133053390143546) (lf 1204359) (lf 1204359)) (lf 7046832169) (lf 12322848423038629232654) (lf 3293443)) (node (lf 43432789794823) (lf 11216124826914660876304) (lf 14564352151) (lf 3342663)) (node (lf 17044108140551) (lf 31339772813337) (lf 15101272273) (lf 3473789)) (node (lf 87421577519247) (lf 1026937276964864194) (lf 132507057856721) (lf 10603937822))) (node (node (node (lf 10134610055) (lf 16241942642) (lf 10134610055) (lf 10134610055)) (lf 102816082665643) (lf 53331750395921) (lf 3244315)) (node (lf 113811198828687) (lf 1466419) (lf 15101272217) (lf 3277145)) (node (lf 10330573011789929414664) (lf 1414163272303001642) (lf 1892455) (lf 13087408144)) (node (lf 15100747921) (lf 5973352521) (lf 1666395641519685682) (lf 13825064995))) (node (node (node (lf 1812062219) (lf 15033213024) (lf 1812062219) (lf 1812062219)) (lf 12684992683) (lf 132506252353737) (lf 3375405)) (node (lf 7674638247921714299016) (lf 8929043885775664726162) (lf 53332555817037) (lf 3309923)) (node (lf 50029859659795) (lf 4094009373) (lf 13282128667113555558440) (lf 13087473688)) (node (lf 1482915) (lf 50033081278475) (lf 16443662517) (lf 13087653934))) (node (node (node (lf 95118293049483) (lf 133056342933606) (lf 95118293049483) (lf 95118293049483)) (lf 97318524510375) (lf 1744981) (lf 3506487)) (node (lf 14161240211) (lf 1499191) (lf 6510338139) (lf 3408241)) (node (lf 837756402512576650) (lf 680003) (lf 1630362445917470762) (lf 113260167282716)) (node (lf 100617059377319) (lf 14832738507) (lf 8657805373) (lf 12214640694)))) (node (node (node (node (lf 1335435) (lf 1597530) (lf 1335435) (lf 1335435)) (lf 15637749927) (lf 936862535504150670) (lf 3449251)) (node (lf 96216999387275) (lf 132503030849705) (lf 14497235094) (lf 3342667)) (node (lf 30238650327047) (lf 12416639145) (lf 106994141352965631956762658) (lf 3408255)) (node (lf 15100797085) (lf 12027628456416746422278) (lf 132506990739632) (lf 126454441230366))) (node (node (node (lf 13355901063) (lf 15369617486) (lf 13355901063) (lf 13355901063)) (lf 837765199746654370) (lf 101553901350691461298487368) (lf 3359007)) (node (lf 7600842271574581174410) (lf 63225878470707) (lf 15101272277) (lf 3490139)) (node (lf 14563877015) (lf 103916399648939) (lf 1612345848116068390) (lf 126453501706256)) (node (lf 1335331) (lf 14027399367) (lf 16443662515) (lf 15033720928))) (node (node (node (lf 5033385995) (lf 131956428636256) (lf 5033385995) (lf 5033385995)) (lf 11879686285) (lf 8265082710607389065360) (lf 3457327)) (node (lf 1812127763) (lf 4094074931) (lf 6510321749) (lf 3457383)) (node (lf 85232590957988797898440714) (lf 103916399665309) (lf 132506789404841) (lf 10201374744)) (node (lf 1482925) (lf 99740291233316286277107722) (lf 16443580633) (lf 11677769774))) (node (node (lf 1171471) (lf 792729753094504590) (lf 6241853525) (lf 3473723)) (node (lf 15944596496403) (lf 1396146674501828630) (lf 6376087583) (lf 3539313)) (node (lf 10478164998020038606860) (lf 1728707) (lf 7584194667) (lf 126454307012636)) (node (lf 100617059360903) (lf 14027432077) (lf 1711438234393477180) (lf 131953610063926)))) (node (node (node (node (lf 873787397950750854) (lf 1876163) (lf 873787397950750854) (lf 873787397950750854)) (lf 1400875) (lf 1712209) (lf 3383707)) (node (lf 113810124972175) (lf 11879686289) (lf 53332287332377) (lf 3457359)) (node (lf 10671546515) (lf 12416639129) (lf 827491) (lf 3539327)) (node (lf 15100797073) (lf 15503843527) (lf 1085497268139327664) (lf 11677319203))) (node (node (node (lf 22541666230281) (lf 133054732320846) (lf 22541666230281) (lf 22541666230281)) (lf 1417261) (lf 123709085573321) (lf 3490079)) (node (lf 44533509398543) (lf 102816619602099) (lf 52232909840411) (lf 3375457)) (node (lf 17044376608787) (lf 12550824091) (lf 127558852821190) (lf 85772107743256)) (node (lf 811043) (lf 15638077641) (lf 16309313715) (lf 868387))) (node (node (node (lf 11476787339) (lf 868453) (lf 11476787339) (lf 11476787339)) (lf 8707709976289488486540) (lf 63228026200147) (lf 3211569)) (node (lf 5570256915) (lf 12685058227) (lf 6510321693) (lf 3309929)) (node (lf 102814874558611) (lf 851282596235411612) (lf 16175145129) (lf 131951596797976)) (node (lf 1368103) (lf 5436448843) (lf 16376463576) (lf 131953073193006))) (node (node (lf 25839664226311) (lf 96218677297294) (lf 14832804051) (lf 3547567)) (node (lf 99516339658901) (lf 101717107957911) (lf 53332555800657) (lf 3342709)) (node (lf 1288046537603203086) (lf 1646787) (lf 131957302001836) (lf 10603487262)) (node (lf 6715398561535624495238) (lf 1695823) (lf 1056881) (lf 113262180548666)))) (node (node (node (node (lf 4764917767) (lf 1597546) (lf 4764917767) (lf 4764917767)) (lf 58827831894059) (lf 62128917192783) (lf 3457297)) (node (lf 113811198697611) (lf 16174686377) (lf 1777877) (lf 3211601)) (node (lf 12282224791) (lf 1515673) (lf 1876195) (lf 10939924496)) (node (lf 15100780697) (lf 1646665) (lf 64329148424243) (lf 12482723875))) (node (node (node (lf 900812294652559497) (lf 15435874394) (lf 900812294652559497) (lf 900812294652559497)) (lf 4094042157) (lf 132505178595473) (lf 3309861)) (node (lf 114908697059465) (lf 102816619585683) (lf 12765570287955624935450) (lf 3514795)) (node (lf 32437539397651) (lf 4094124085) (lf 1908841) (lf 95667712540696)) (node (lf 1859747) (lf 1663051) (lf 7852679253) (lf 16241680498))) (node (node (node (lf 13624500363) (lf 16241279077) (lf 13624500363) (lf 13624500363)) (lf 1360113478899417126) (lf 16309199059) (lf 3359031)) (node (lf 10403111059) (lf 16443187381) (lf 123160135106764) (lf 3457387)) (node (lf 711654513434574986) (lf 12617973936) (lf 59930565173291) (lf 95667980976156)) (node (lf 30239724199943) (lf 5436448781) (lf 15571026104) (lf 13087719478))) (node (node (lf 25840603750411) (lf 26941189333009) (lf 14564368533) (lf 3293509)) (node (lf 954862087519273109) (lf 101167352135830) (lf 12987084341976450662480) (lf 3219847)) (node (lf 1288081172555022350) (lf 1745097) (lf 13577380161132188991568) (lf 102265185058846)) (node (lf 8486322024707295297670) (lf 43435743043599) (lf 3187075) (lf 15369453626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21be39682830f99 0x1042438c3b5070d 0x1232439c415075e 0x18ba43ac52b0712) (w 0x1bec32648778e1a 0x2a243dc6cd10f3 0x1bec319487d80ae 0x5343fd487f8d9a)) (q (w 0x12ae25583869103 0x2002324c70d0c91 0x1ada441c83f029a 0x221e0bf888590ee) (w 0x222630b870b0be9 0x1c2a445c70d0d6d 0x22362fa86b70e1a 0x1c34335488f89fe))) (q (q (w 0x1cba449c6b71123 0x18fa44ac865085a 0xdd40e1867f0d66 0x226630886ce912f) (w 0x83417f489b8a62 0x227e0138412913b 0x104c450c3e510e1 0x229638686e49147)) (q (w 0x10ec1c348a78e16 0xf441c3443b886a 0x18e630a86389153 0x1b92455c1e104bd) (w 0x132c3b948ad8c92 0x1c542fa48af9086 0x22ce31b86131163 0x22d632786eb0c69)))) (q (q (q (w 0x13fa45bc10105fd 0x5340be48b9885a 0x228e45184149177 0x22f627384eb0f0d) (w 0x22f441c84ef0f11 0x22fe10f8260917b 0x1962460c397107d 0xacc31d86598dfa)) (q (w 0x47c0c448c38386 0x231e1e8840c918b 0xed424848c98866 0x229436448cb875e) (w 0x233621983868d93 0x5f2467c3af073a 0x4240bf48d1916a 0x235616a82c491a7))) (q (q (w 0x177a46bc54b0b1d 0x1c1435c48d9895a 0x185c38048db8e06 0x237e35f86bc91bb) (w 0x1c4c34bc6eb0d2d 0x1a6635f869891c3 0x18ba471c60f0cc5 0x221427e462f91ba)) (q (w 0x1aa638686a891bb 0x184c33848e58d6e 0x23a6382866c91cf 0x239c35748eb8c62) (w 0x203c3d6801691cf 0x1fe40ab81590f5b 0x23be354870091db 0x1ebe3d78813002d))))) (q (q (q (q (w 0x1e863fa87a1002d 0x17d2478c3970819 0x183e30787118e22 0x20a2255c4a10955) (w 0x193a479c7ad013a 0x27441548f58c22 0x340b048f78f5e 0x10c41c3416182c6)) (q (w 0x2124273883c82c7 0x197e386865e91f3 0x18dc17886130ccd 0x23f6471863291f7) (w 0x23fe2c286150ddd 0x1e763ef879d002d 0x193c480c6eb0e25 0x240e131864f8bea))) (q (q (w 0x9ca482c6150ca5 0x1c1438149078452 0x184e30986369213 0x752485c4ad0bb5) (w 0x29c139490d841e 0x244633c8374921f 0x182e0e1860b0c81 0x177c29285c71219)) (q (w 0x1eb2320c1b90bb6 0x1ada486c7af09ce 0x1eba489c2630c92 0x1eb248ac7cd045a) (w 0x62248bc15d02b6 0x124a48cc15d0136 0x62248dc36b06de 0xa4c1af491d814e)))) (q (q (q (w 0x24864748660923f 0x1a42491c2f30652 0x249e35b89258e1a 0x104a494c7050d55) (w 0x1684298492b872e 0x24be34b8634925b 0x21e43314931880a 0x24ce2fb875690f3)) (q (w 0x2a249ac4a50bbd 0x24de209840d00b2 0x1861f3816100c1 0x5863e484f10ef5) (w 0x24e61b583710a79 0xa2c2c9824b04e1 0x1f1c00b493b887a 0x1ea400b47998f32))) (q (q (w 0x14343c847a99016 0x24fe286884c927b 0x20e207ec2d901f9 0x9ca4a0c76b027a) (w 0x5fa4a1c09f045a 0x16524a2c263116a 0x15d42c84947919e 0x6e40fd45918866)) (q (w 0xb6c2d782c883f7 0x79c14682749293 0x18dc35f87149297 0x1c56459817e8c6f) (w 0x253629085250bb1 0x253e1da83bb0b29 0x10541da83e508a5 0x184437449518826)))))) (q (q (q (q (q (w 0x1dac26688388dd3 0xdfc1c1845292a7 0x1b6e38686da92ab 0x255e1a1821f0655) (w 0x163a379c6fb0de5 0xfb42bc49598ada 0x73410a85950b1e 0xce1cc803292b7)) (q (w 0x25763f181e1107d 0xbb24afc5230af1 0x9924b0c26510f2 0x13b441c487990f2) (w 0x1bf42fe49639056 0x70c001863b12cb 0x25a610d822112cf 0x164a4b5c7050de1))) (q (q (w 0x1c14365496d84f2 0x17f4001496f8de2 0x23a436545fd8bfe 0x25c648486e68bff) (w 0x192a4b9c2450465 0x25de33689758e0a 0xd7a0fcc1b903f1 0x25ee14f897986ae)) (q (w 0x20a24bec1c90396 0x258e4b184e709d2 0xcb24bfc439070d 0x7841324981855e) (w 0x185630a86729307 0x17b2339c3430ed1 0x26162f984d70686 0x14c24c3c1010311)))) (q (q (q (w 0x2244380498983c2 0x263630886649317 0x1a424c7c11d0f5d 0x25d43784691914a) (w 0x229637586de8de3 0x25d6123824d04e5 0x1b3a4c8c20b04e5 0x14c4176898d931a)) (q (w 0x14c42ff89809327 0x260615783288bff 0x198436ec7050db9 0x265e30a8326932b) (w 0x23ca456c8ad04c1 0xfdc05188f709ce 0x139c3fd48f392c6 0x266e0ad89998ff2))) (q (q (w 0x20fa4cec56d0b19 0x21024cfc84b09ce 0x268e42689a189ce 0x19e4350c6fd0d41) (w 0x1a2637e8688934b 0x1e624d3c43d0a11 0x17ba4d4c0a3014e 0x12741c349ab8ade)) (q (w 0x26b6249848f0722 0x26be25183910921 0x11dc28484090921 0x26bc4d6838708ea) (w 0x26c62b785828813 0x14c2366c6fb0d99 0x22740fd49b390f6 0x26d61cb8414913b))))) (q (q (q (q (w 0x10324dbc0a70821 0xc424849b98722 0x128c1c349bb805a 0xe6424949bd893a) (w 0x27062b6896c937f 0x17324e1c477070d 0xb7e2eb85df05be 0x160412f85290acd)) (q (w 0x1844372864b0dbe 0x19b433786170c1a 0xd0c2b7832b0cd6 0xbc2294c21f0be6) (w 0x175a306c52f131a 0x17a4308c53f0b7a 0x17cc37287010b02 0x176c10a855a8c2f))) (q (q (w 0x22942b4466b8bae 0x58e21b81628cdb 0x103236fc0a70829 0x23fc32949c5887a) (w 0x23fe44e83028ca7 0x1cf63a3873d002d 0xdd400189650cf1 0x3bc01c80350cf3)) (q (w 0x2596094812b01e6 0x271e15482ad12cd 0xb7a4e4c447070d 0xc0a4e5c5d70a4a) (w 0x14fc2ec49cd8582 0x15bc26685ee939f 0x147c28949d18be6 0x13841c184e28a27)))) (q (q (q (w 0x138e02e841489c3 0x176a376c6bf0dd9 0x1c8a10ac5d7042a 0x27563e089d380f2) (w 0x13ea4ebc29104e5 0x276e0bd89d9910a 0x18c24eec3430655 0x223427d49df8e0a)) (q (w 0x2786494870e911b 0x13244f1c5f50976 0x19e24f2c4e70bf2 0x14ea1e0c3c1078e) (w 0x123a1e3c3b7075e 0x23f40bf49e7894a 0xfc42bc48fd85de 0x100c49384f88af3))) (q (q (w 0x15bc2b249e9883e 0x27b62a5859493d7 0x1aaa4f7c14d02f5 0x12fc4f786ab93be) (w 0x11044e449df829a 0xf1409e84be9393 0x27ce1ae85de93e3 0x16542c682510af1)) (q (w 0x27de44284fe93eb 0x124a4fcc13b02f5 0x132425f49fb872e 0x26464c8827693fb) (w 0x27fe2098029126d 0x280602e80550821 0x18de2fa863702f9 0xf3430486750d1d))))))) (q (q (q (q (q (q (w 0x1bb435e4a038006 0x1504214857e8d7b 0xbbc30786628ddb 0x198e459817a8c1f) (w 0x15fa4fbc9f702f5 0x82c0fd4a05883e 0x282638785f4940f 0x2232505c4d71119)) (q (w 0x1c143874a0d8992 0x17a42fa87038e06 0x1a0634083748e1f 0x1b3a507c7010bd5) (w 0x1b3e29585f51202 0x13f2480c09d0311 0x161c2eb4a11882e 0x1c2c44584f89427))) (q (q (w 0x15fc364852a9117 0x17d438185ee8d93 0x285630a87168e07 0x17ba50bc5f5065a) (w 0x19dc3344a199316 0x1234017848e8cd3 0x1044015840c805f 0x28761a183289437)) (q (w 0x287e017839d0919 0x177a510c4950919 0x12943354a23862a 0x289e2528508944b) (w 0xbf417f802d03f5 0xfc41f685089453 0x28b60cc877a9457 0x28be21181ab0e41)))) (q (q (q (w 0xbf2453c8a70be9 0x38c17f4a31861e 0x14e410685de9467 0x7b429c4a358aa6) (w 0x25c42f44a378aa6 0x152c2eb49718afe 0x28ee18983009473 0xcb251ec6b709f9)) (q (w 0x1c3451e4a3f829a 0x156a385c5f50e16 0x53425f470d841e 0x19fe33f83749483) (w 0x14ac29882030a91 0x290e2528a1e8407 0x13f2445c88b0be9 0x291603d8403124e))) (q (q (w 0x1aba4d2c9a506e9 0x28542fa46af8d7e 0xcf41af4a158652 0x17d44f084bc948f) (w 0x29261cb848c93c3 0x1c52525c98b0bd9 0x23842fa4a4d80f6 0x1ec0be48e18802)) (q (w 0x29461c48404949f 0x24c603d893102f9 0x176a529c07b0e41 0x36c07e4a558626) (w 0x144e0df851281fb 0x7da164c1bd0591 0x6e40ff41f78372 0x173629285cc83ff))))) (q (q (q (q (w 0xb1a28ac1bf0a29 0xdbc23242c7837a 0x8be0dd822e88cb 0x8c2119c1bb0465) (w 0x6e40fe42318376 0xe761b5839c83fb 0x8d2162c1bd0589 0xdb41e942358376)) (q (w 0x22861b688a087a7 0x15da2adc5210ab5 0x6f446a45778a46 0x25260de894891ab) (w 0x26a2479c8f31179 0x6ec4b949a9813a 0xf3e1b283ce92e7 0xf2a1e6c3650799))) (q (q (w 0x6cc11243cb86ca 0x151e28c8546844b 0x170a2a4c5190a91 0x6d415a45c38a3a) (w 0xace0da82b2856b 0x117222dc36708b5 0x6cc111445d86ce 0xe3e1b1838e8447)) (q (w 0x1442287c1b70a1d 0x13ac4694511836e 0x27be27789ee91a7 0x22e24fec4e713f9) (w 0xdac46748b98bf6 0x230e0da88c2919f 0x280a4f4c5fb13d1 0x13740304a0386ca)))) (q (q (q (w 0x26b648d89ac80c3 0xf024b4c1b312d1 0x139c50643c186ca 0x27de27589f6941b) (w 0x251a498c4f11261 0x246c204494786d6 0x181e30380028813 0xa304c6090005)) (q (w 0x180c00146018c02 0xe30280028c07 0x70a011c6190045 0x18f40e146058c76) (w 0x70e31f81c28c33 0xdd2121c6470485 0x19f41ba463b8cf6 0x13ce35a84f286eb))) (q (q (w 0x17d231ec7170be9 0x1c1431445f58e26 0x189637d86248c53 0x187a011c6fb0045) (w 0x1afc315461f8dd6 0x188633b86208c57 0x1b0a316c6770c59 0x1bf4341463f8dfa)) (q (w 0x190e37e86428c8f 0x180233bc6ff0d15 0x1bfc30c46018dfe 0x18ee37f863a8c33) (w 0x1a8a33dc6f90d89 0x1be4301467d8df2 0xe37180028c07 0x181a1bac6e306e9)))))) (q (q (q (q (q (w 0x1acc33f46078d66 0x197633a865c8cff 0x5a304c6750c11 0x71c00b41b98372) (w 0x6fe0df8016838f 0x5a0d7c1af002d 0x6f400b41bb8376 0x7160e28016837b)) (q (w 0x5a33ac7b1002d 0x1ed400b46838ef2 0x1a8e3df80168d17 0x5a359c7bd002d) (w 0x1ee400b46b58eba 0x5e38f80168d7f 0x752004c00903a9 0x4c0ea400f801e))) (q (q (w 0x7563d281d48027 0x1442287c3690a1d 0x145c287451186d2 0x144628b85108a1f) (w 0x1452361c3710a25 0xdc40df45158a3e 0x6be3d181ae837f 0x75233ac8150ce9)) (q (w 0x1e0c34141d5902e 0x1a2e40d868a8d07 0x1aca351c8270d45 0x1d9435a46b39046) (w 0x1afe40f86be8d6b 0x27a200bc727002d 0x13bc4ef46c589d2 0x1861f980608dc7)))) (q (q (q (w 0x14221f9c5f91419 0x15bc2bf46eb87ce 0x1bee49486928df3 0x235237ec1431439) (w 0x3842ed86ff85ee 0x1f441c3849d091e 0x1f1c28985e10b76 0x1c4e070848e8e0b)) (q (w 0x1f441c385c50e09 0x1f441c3845f0f8e 0x240de47058f8e 0x13bc5164717801e) (w 0xfc41ae85928e3f 0x176c22085090ebb 0x1e964948a088ef3 0x19aa3d8c3c513c5))) (q (q (w 0x129438287d10ef2 0x1ed61f885928ef3 0x1ee62848431143d 0x123c3bd81850821) (w 0x222427684ef0f92 0x1d7c1a185ed0e02 0x130c1f384dd07d6 0x1c143e387b90f96)) (q (w 0x17843e187790b7a 0x38c47f47b9894a 0x16b43dc47bd800e 0xe2420747b98ef2) (w 0x205e45385828f7f 0xbfa4efc3230ad1 0x40424749e3890e 0x17c24f4c5f313f2))))) (q (q (q (q (w 0x242419584bf0ac2 0x1dea506c8e91252 0x18c4281819913d2 0x1d7c0a18343141a) (w 0x16f43ea84c309ba 0x178451387c30be6 0x1c142fb87d70882 0x27a6355817c8e0b)) (q (w 0x1c1250ec6070cb5 0x1f2c3bc87b90b5a 0x11042fb87d68e0b 0x1ee6497817c8ef3) (w 0x1ec09e8a57880e 0x6ac0d187210ebe 0x296e02c83d294b3 0x1f2252ec413081a))) (q (q (w 0x9444af4a5f9492 0x17d2128c58d0b2a 0x1f543eb89eb114a 0x12341c488e094c3) (w 0x117c24e8a4891c3 0x65c05a872094c7 0x101c371816f0ef6 0x123c1c481010802)) (q (w 0x1ab43168697091a 0xd0c0a184bf0d62 0x11ec26d84770ebe 0x65e1e287c30986) (w 0x50c2f788ef097d 0x28e2371c343099a 0x117c47048ef8b8a 0x65c24e8509082e)))) (q (q (q (w 0xe1c3ea87c9078a 0x1f2c2f087c70fa2 0x1f441c3870514c6 0x127452f41978f8e) (w 0x1f2c0cb845f09da 0x1f1c3e883870e0a 0x11345298402832f 0x13344f848e1882e)) (q (w 0xf1447887c894a7 0x243cc4a5f877e 0x100a531c00f0026 0x1c0b247b98f72) (w 0x1ec21187b894cb 0x297e52f87d48f73 0x1f543eb856f0e05 0x299e3d284be8e07))) (q (q (w 0xbfa534c14d0f71 0x1dea535c2c3022a 0x1b8c3af818f14d2 0x1f5c3e4856f078a) (w 0x110c22084310e42 0x65c2f087c30faa 0x29a62a589f48887 0x1d7c3eb856f0dc5)) (q (w 0x1f543e884dd14d2 0x1f0c2218a5f144e 0x110e0cb87050bc2 0x205a523c305148d) (w 0x110c3e548178ade 0x297e10582fc8887 0x26a408b84630925 0x1dec21883970826)))))))) (q (q (q (q (q (q (q (w 0x1f2c27684ef0f92 0x65e38281970886 0x17dc3eb84af11dd 0x65c3e387d1070e) (w 0x29a43eb44438e0a 0x1de438287d10bee 0x1de451381970886 0xf020cbc1970886)) (q (w 0x12f425f83c188b2 0x424331477989da 0xc6418e8a629353 0x15bc3ea4a6d8fa2) (w 0x15fc348840094df 0x1f542b783c5145e 0x1f5c3358a490f92 0xe242eb853f0fa2))) (q (q (w 0x14343674a2f891a 0x28bc51c87d30faa 0x1f2c23b848d0712 0x175c29f81970fb2) (w 0x1f441c3847b0902 0xcec2f146cf8f8e 0x1f2c38f86ce945f 0x14240d584508d9f)) (q (w 0x4042484a718d9e 0x29d601481b894e7 0x1b5a45bc2a7116d 0x4f431b4a778cfe) (w 0x6643bd875f00f6 0x1643cc46378346 0x22c434c88e094f3 0x1c7e38f87ca91c3)))) (q (q (q (w 0x29c253dc8a70afd 0x1f1c3e88387095e 0x29f622a848e94e3 0x1f541e288e11459) (w 0x12bc28487c914e2 0x1b3c3e387d1070e 0x14fc2de897091c3 0x1d7c2ef85db099a)) (q (w 0x26a2516c1a30626 0x1d7c3bd87c1027a 0x68c0cc8a2d0e7e 0x105c3ea856f0352) (w 0x23844d384af0fae 0xe1c25786cf0a12 0x1b3e3e587c70fa2 0x1b3a470c3130bbd))) (q (q (w 0x133425e46cf8e3e 0x3a43de471f827a 0x12324d4c4650f7b 0x12ec516c38908aa) (w 0x298e3e88a6294e3 0x222a4d2c9a508b9 0x11543d8488b883e 0x1c2a53fca1f0faa)) (q (w 0xa6c5314a81883e 0x2a162b785e89507 0x124424680e308c9 0x14da544c395150f) (w 0x14da2a6c3950a9a 0xedc2c74a8b872a 0x12c1e74a8d8b26 0x13fa1e7c4050802))))) (q (q (q (q (w 0xf642b24a8f883e 0x182c36c43d987c2 0x17b446d84fa9523 0x3f607e81329527) (w 0x124254ac1010925 0x23740bd4a978736 0x2a6e07282fe9533 0x2a1a4efc9df097d)) (q (w 0x2a2254ec37f075e 0x40453e4a8986fe 0x1c8431b87ca953f 0x68c27246378356) (w 0x2a8e16082fc9543 0x1762552c92f0805 0xc4c1af4aa78b7a 0x13f446d85ee9553))) (q (q (w 0x1e6246dc4d70686 0xc40fb4aab822e 0xb22556c5390a6e 0x2abe181830105aa) (w 0x2ac61ca84a90921 0x2aae0178aab091d 0x113a450c4751141 0x163c2c682111506)) (q (w 0x2ad62aa83869567 0x2ade254849f070d 0x2a2a55cc5510a6d 0x48454b4a8b8aa2) (w 0x2af616d85cc9577 0x28e455fc48105bd 0xfac4384ac18a96 0x155416f487188f6)))) (q (q (q (w 0x17342ed4ac386fe 0x2b1e20f888e958b 0x151a564c31f0bbd 0x14d418045478dae) (w 0x44c2ef84910daf 0x2b36304868e9597 0x2b3e30286430445 0x2b4638886f30b45)) (q (w 0x1f5c569c41f09f9 0x2b5e29f852e95ab 0x18442bf4ad98bae 0x242435d86e90bd2) (w 0xc342ed46118d72 0x2b7617085cc95b7 0x28f256fc31d0bbd 0xe0c3674ae1883e))) (q (q (w 0xf9c51346cf86fe 0x72c2e64ae387ca 0x166c4b84ae58ab6 0x1f5c530841f0ade) (w 0x1f2c26487b1078a 0x19e2530c7d50fb2 0xe341c5804d0ae2 0x1434295856b0aca)) (q (w 0x27f4530854b0fa6 0x116435786cd0dba 0x22c43888a0908ae 0x1e5c3e287cf0f62) (w 0x13243ea83c50fb2 0x1f5a530c53f0f96 0x17a42b6856f1566 0xdfc1c185bd0b96)))))) (q (q (q (q (q (w 0x1c0416f85d70bbe 0x1f541fb87d11112 0x1f3453087cb0992 0x66452c877a94c3) (w 0x1f541e28a870712 0x298436787cb14b3 0xf0622b83c094c3 0x2984559c49507e5)) (q (w 0x1b5c2494ae78f96 0x2b9e57387cc8daf 0x2ba624a83f30f99 0x222435b84fb0f99) (w 0x2b9a576c49515d7 0x2b6a530ca61094a 0x28d45564adb8b8e 0x2b9e084817a946b))) (q (q (w 0x1be2574cae90f95 0x105c4ce46f9883e 0x1adc38084f90bd2 0x28e42de88890992) (w 0x2ba444587d70a96 0x1f52445c7cd0992 0x22243eb86e50df2 0x26763e6853f0a96)) (q (w 0x269420d83a30801 0x15c44fe846901ae 0x17a43ea83c50f62 0x1a6435785d70b7a) (w 0x1f3c44488b10e02 0x2ba453085990f8a 0x267444587cd0992 0x1f342648ad49117)))) (q (q (q (w 0x29fa4cec8890d6e 0xfdc3e3899d0aaa 0x222c3e684c915d2 0x1f342648ae09117) (w 0xe8c4d2499d9112 0x13e627c840108d2 0x165c39082111505 0x35c27c84170842)) (q (w 0xf143d8857113fa 0x15b44ce87d70faa 0x177c2de85c70bd2 0x1a64357888b0bae) (w 0x222445886b70e02 0x29842cc87c50f9e 0x1f2c3e684c915d2 0x222e453858489f3))) (q (q (w 0x28a2453c34b06bd 0x18dc27c499d8582 0x18de1cb853689f3 0x53422a8aab0ef5) (w 0x14aa4fec9fd0976 0xe243e98a618a1a 0x2a0e20688f114ff 0x11545248a7f0919)) (q (w 0x1f5454183bf13ca 0x1b3429f84f90f92 0x176a53fc7d90e22 0x29b45318aab8b96) (w 0x227c2484ad58532 0x29bc3eb489f8732 0x1c042f4856d0b1a 0x29fc2eb85bd1112))))) (q (q (q (q (w 0x29fe23c838694df 0x2bb453784170e15 0x1a241e64a6f8f9a 0x152c0fd4ae19222) (w 0x29bc3e54ae98aae 0x227c53c841294df 0x160a53cc39711e2 0xaac2d24aed8d7a)) (q (w 0x38c2484aef8b82 0x29e6524839714f2 0x2bc61bf8391150d 0x1a12579c89f0f31) (w 0x7ec1804af58c76 0x2be61df841095ef 0x7da57dc3890a55 0x9e42c04afd8052))) (q (q (w 0x2bfe2ec835f0a7e 0x1bd633f86f50b85 0x1f24308841714f1 0x2c063ea856f09f2) (w 0x1f5c5808a1114f1 0x284627c87c9092a 0x277c23883c30de9 0x1abc36e86ed0bd2)) (q (w 0x282419f86e50e02 0x15bc38188891162 0x17843e187cb0faa 0x1f5c2cc87c50f9e) (w 0x1bd21e1ca110fa6 0x2baa238c2d308e2 0xf0e3e68a6f0786 0x123a37ac3b30819)))) (q (q (q (w 0x277e23187038232 0x11c62f784710bd1 0x2276160889d1399 0x23c44e6c3e90b19) (w 0x1dea508c4330a96 0x1044037809d1176 0x10cc4bf4a7987a2 0x29242d886369603)) (q (w 0x16ea581c54b1472 0x171424785db05ee 0x29e45794b0588be 0x15541284af38866) (w 0x26e2583c3870872 0x118c24744398872 0x3642b0832c9613 0x11a41d389a508e2))) (q (q (w 0x1adc25e84bf09fa 0x21dc47489291212 0x1dec0a688bb0c62 0x10443e5806f013a) (w 0x1f0c58383d107aa 0x277c2f08b050f32 0x16643e287cf0fa2 0x1f5458187c70a26)) (q (w 0x13e43e48495113e 0x118c2ae887481b3 0x1f2c53c8af313fa 0x163429f85e10f86) (w 0x13f41d384710ada 0x1adc2cc87c50f9e 0x1abc30988890e02 0x1f4c38886cd1162))))))) (q (q (q (q (q (q (w 0x1f2424a87d51606 0x23523e1c3d509f2 0x176c2dd85e101c2 0x117c2e28875891e) (w 0x1f4406c87c3160e 0x125458187c70a26 0x21d206cc4f90f92 0x2c1c22f85c5160a)) (q (w 0x2c0c28980d90866 0x13e43e487d10f8e 0x29bc3e68aeb092a 0x8442ca40d98786) (w 0x23c452d84128787 0xe4452e47c3872e 0x296e16b82c493fb 0x270a4e6c9cd04a1))) (q (q (w 0x152c31b49c387ce 0x36426487ca94df 0x11d423240d98f9a 0x12440718a4894f3) (w 0x37c4fd4aeb872e 0xe4c55c4af381ce 0x2ae610581f68727 0x1612581c3e90819)) (q (w 0x118c2464b058d7a 0x68c06c4b0b8722 0x2c3e25280d8961b 0x1f54541853f05bd) (w 0xf9c2cc87110d9a 0x2c3c2848b0d09ca 0x1f1c3e886cf02c6 0x2a0e27c87c901b2)))) (q (q (q (w 0x1422473c8e70655 0x58c2728b0f8946 0x1f4427c87c90d9e 0x65c1be8b0d0f8e) (w 0x36606c8a830fb2 0xad20cbc2a705f9 0x17e43e644f98cb2 0x129456a8a588cb3)) (q (w 0x155c3e487cb0b26 0x152c2aa86590e0a 0x1b3e06c85f70fae 0xe1c52cc4771485) (w 0x1b3c25285091456 0x1f443e3854b0aaa 0x3642fb87d70cb2 0xa6453689348d9f))) (q (q (w 0x1f5c32c86cf0b2a 0x1de2367c0d90bee 0x18c41c6838b1252 0x133409e8a4f1262) (w 0x6640d1877b0ebe 0x1f4c1c5c7970f9e 0x105c3e487cb0a96 0x1f443e389c908ce)) (q (w 0x110c3ec844d0e42 0x196436784470882 0x1de606c85f70fae 0xe2c3e985151469) (w 0x119c3e385df0626 0x1c843bc87d9095e 0x110422684470886 0x1f5c36784171392))))) (q (q (q (q (w 0x1f2c3e887c70bee 0xe2e06c86590f92 0x294a221c10911f9 0x1854195446793d2) (w 0x1b3e2fc80d88cb3 0x1de636784a50f99 0x21f40548a01145d 0xf9c16d8a1b0822)) (q (w 0xd742728a630bb6 0x164c1ad8ad50532 0x14ac43f817a8f2f 0x1f0428683890212) (w 0x176c18987d514ba 0x1e5c51584e50902 0x155c3e987050fb2 0x269c29f854b0aaa))) (q (q (w 0x4f40d4873f0356 0x1d7c3e581990ef6 0x1f5c21e87790346 0x1f3406c838b0bee) (w 0x27cc2ca47058d9e 0x1f5c21e87790e0a 0x1f3406c838b0bee 0xabc49140d98d9e)) (q (w 0x1b3e2a585368717 0xd7a382c4311379 0x11f42e6475f84f2 0x22e23cbc5d90ef3) (w 0x17623e0c42d15da 0x135c54947c785c2 0x1f3e0a184bc8f93 0x6e23e8c33105f9)))) (q (q (q (w 0x12423e9c02d01c6 0x17ba3eac92514a2 0x11d445147d78686 0x21f64df83990922) (w 0x182247ec09f0821 0xe1a4f4c1450292 0x142426dc4dd09b6 0x4c007879c89bb)) (q (w 0x9ac55c4a2f8fd2 0x245174a358052 0x294614a8272945f 0x1052531c28b04e5) (w 0x7f413b4a6d813e 0xc413b4a839322 0x9d44b982769527 0x2ae6119827092e7))) (q (q (w 0xf4a56ac1e90a71 0x1fa45174aed87ca 0x28be10781fc8fd3 0x14ea586c1e904e1) (w 0x50c4ab4b118a96 0x4f4277817c9627 0x2c5e1498592962b 0x26aa58cc0a90821)) (q (w 0x262e1a189571316 0x261644887011309 0x19aa55fcabf0bad 0x168a572c2df15ca) (w 0x16f42ee496f92de 0x12343e984909637 0xbc44c685308fa7 0x2c762c58272931b)))))) (q (q (q (q (q (w 0x98258fc31d0011 0x194c1314b21920a 0x103421c88cc8ca7 0x26c410f88ac919b) (w 0x2c8e55b85d6915b 0x2c9645e80a712c5 0x26fc593ca790921 0xf442294b298732)) (q (w 0x1b7c20985e11512 0x2a0c149839712a2 0x45c3d789151286 0x258c12c811f023a) (w 0x22f459281950ff6 0x1ebc2f08b28922b 0x24540c4899b02ba 0x1fec4b18b25117a))) (q (q (w 0x2a2607081bc922b 0x8ca595c11d1179 0x25cc54181fd0392 0x2cbe541805b165b) (w 0x1b7c576caed0825 0x2cce18982fe9663 0x6e45978b3581ca 0x204c5988399072e)) (q (w 0x62448a832112c6 0x1762598cb25117a 0x156c1ae82ff1292 0xe5c0fe8b378526) (w 0x232c36f82731322 0x34500805d00b6 0xc844b18b31000a 0x2c9445e8189122a)))) (q (q (q (w 0x9dc02d89729663 0x62448a83211662 0x1242598cb25117a 0x2ce620988a19142) (w 0x2cee1cc89bf0dbe 0xa4c1ae855b0bbd 0xe441cb8b3d851a 0x9d402f86df0912)) (q (w 0x2cac08b87af04ee 0x2c9445e89631662 0x2d060c688bc967f 0xa4c42789d11099) (w 0x2424195821704e6 0x1dac0a18b2511d2 0x274648a88391682 0x2a0c320839712a1))) (q (q (w 0x2d0e13382930512 0x17c32084890dbd 0xc145a182730452 0x21444e8866105e2) (w 0x45c3d78923055e 0x50c59289631656 0x2d043b581951072 0x47c3f28b3f03ae)) (q (w 0x22f448a8b310202 0x24545a0876b0686 0xec61d8839c922b 0xc02491c493091e) (w 0x6e413b49d183e2 0xdb436f4b258376 0x47459d4b2b86d6 0x2ccc5964b31814e))))) (q (q (q (q (w 0x1743d68af301ca 0x2cc40538189122e 0x258c48a84e7107a 0x2cd40c44b2d917a) (w 0x139c41e8b310f5a 0x22f44b180a7122a 0x1b7c1cb8917165e 0x62441e8b31165a)) (q (w 0x139c45e8963014e 0x245c59b4b2f922a 0x2a0c4c8800d0722 0x20f459886df072e) (w 0x16c139891509ce 0x29c5968189165e 0x1b7a4c8c8bd12c6 0x83402f81fd072e))) (q (q (w 0x2cb6053827504e6 0x10441cb805f1505 0x122459e4b2f8826 0x2a0c02f86df0722) (w 0x264408f81170f5a 0x258c053883d1662 0x2cd648a84e7117a 0xedc24685b50c6d)) (q (w 0xa4c2298951153a 0x29c08f8b2f018a 0x2cd41cb86df07a2 0x2cc44c881170f5a) (w 0x22f448a84e7107a 0x6344bc4b2f92c6 0x1b7c1cb81fd0396 0x9cc596822900be)))) (q (q (q (w 0x29c597894304ea 0x264408b87ad023e 0x2454273883d1662 0x1eb236fc8bd12c6) (w 0x7da48ac11d022e 0x7de29b853d041e 0xc9a4a1c9770655 0xe5c29e497792ee)) (q (w 0x2cb61cb81f69323 0x78410f850d0bfd 0x83416482fe8bff 0x2cbe55781fb0396) (w 0x1caa593cb270925 0x1f5a598c283032a 0x210c2c7856d09ae 0x14fc0ca872b0506))) (q (q (w 0x1c0412f852f04f2 0x19bc44888f51132 0x1b7c3e588bd0be6 0x255c27388c10712) (w 0x1f2c09a8841043e 0x78459ac6df09ce 0x1f2c02e84151182 0x139c3fc81530ed2)) (q (w 0x2cde45e815d0dbe 0x105459a81d71475 0x1fe40a9876900ba 0x60459b87e302ba) (w 0x2cd648684e7117a 0x1b7c45e819510dd 0x1f3409a8528966f 0x5743fd81530ed6))))))))) (q (q (q (q (q (q (q (q (w 0x2cdc45e86df121a 0x2cd44268b35109e 0x13341a18a1882a7 0x1f92294c5f31626) (w 0x4d44288b2f0bfe 0x1b7c3e688bd0302 0x76c4b34a198ff6 0x127c24741db83c6)) (q (w 0xe244268a1908be 0x54c5008415119e 0x57459a89b5133e 0x60447c890d00ba) (w 0xd0c5254153917a 0x16ec4a985bd1626 0x17cc2ff851310a2 0x20e436f87cd133e))) (q (q (w 0x4d43f2884d0ed6 0xe2436f88ff1236 0x78e45e81810926 0x16ec2de898512ad) (w 0x26842ff8513108a 0x139c3e587690fc6 0x23fc249838903c6 0x54407280e7133e)) (q (w 0x1b7c0a98af31336 0x22f40c0891b026a 0x26c435e850082a3 0x246c47c887c82a7) (w 0x54645e818102a2 0x1fea0f1c2830e49 0x21342b785290bc2 0x103a280c6df0f9a)))) (q (q (q (w 0x105c2448513877e 0x14344d8861713d6 0x2134294c5f30ade 0x1ba4452850110a2) (w 0x1dac59b86650cbe 0x98c03b89688bff 0x1b94294461784be 0x185c32586490dba)) (q (w 0x211c40882b1109a 0x1b7c3e681e1166e 0x14a645e811f0fca 0x122430bc49f1145) (w 0x14a428088508cbf 0xc2418381950e5a 0x7842ff82f105e6 0x47c08887e50e9a))) (q (q (w 0x1b7c3e688bd0202 0x254c0c488390ed6 0x22f2280c151117a 0x1402294c1510312) (w 0x197a280c8bd031a 0x15bc42045ff901e 0x177c2de853f12e2 0x135c21685ff0bb6)) (q (w 0x6340ca87690e56 0x21022ffc4e70be6 0xbc433286e91362 0x1cac21685ff060a) (w 0x17cc0808b31032a 0x23e43e581e109ce 0x62428084e70dbe 0xe3a2ffc8bd02a2))))) (q (q (q (q (w 0x1f8a32fc36315ea 0x17fc280898589ce 0x140645e8151118a 0x169a2ffc9850fc9) (w 0x241412f498592d6 0x1cb4273872a9337 0x1d34273874a9343 0x1f3427387ca9433)) (q (w 0x148431b88548f9b 0x16d45244a4b8a3e 0x14542bd819512a2 0x544462811d03ee) (w 0xdb436f8397117a 0x2bd6280899f136a 0x27ea3e6c6df0f99 0x26d42098af51142))) (q (q (w 0x1404525899f072e 0x26d459c89fa8a03 0x121445148a1872e 0x139c421448588ea) (w 0x139c4224af5909e 0x23244bf4b1390a2 0x1042464c0110826 0xe44467838707a2)) (q (w 0x232600888c9072e 0x87c12f89c10ad1 0x1f3420883bf1346 0xda428b8966919f) (w 0xf6c56683ca92ff 0x15ac2b38365096e 0x260c195807712fe 0x9ec12f44b7843e)))) (q (q (q (w 0xcf44d1821f096e 0x2684467858b06be 0xc1c0da82ad032a 0xbc417983050612) (w 0x241433486150dba 0x78429786d10d96 0xfdc1c48397133e 0x1f340a888c50bfe)) (q (w 0x2864080850115ea 0x45c48680410222 0x14fc45e8529023a 0x123422f85e28083) (w 0x243446483210082 0x22f4294811d022e 0x10647c850115ea 0x3c088c299114d))) (q (q (w 0xc142ab85db0b96 0x14b444c866505e2 0x2cb44cf81e10a1a 0x17844d185151626) (w 0x1b7c29f80411332 0x1f340a888c50bfe 0x243446480110202 0x22f4294811d022e)) (q (w 0x10647c850115ea 0x268a13dc3050bbd 0x171458983078a1a 0xbc433288990a62) (w 0x12344cf838903c2 0x4043e684791492 0x2bd408b890d1192 0x10413d88f90a02)))))) (q (q (q (q (q (w 0x23142ff8529023a 0x1042eb8151117a 0x2bd447c88c9093e 0x47408b890d0a02) (w 0x98a020c8bd0a52 0x186c032415180fa 0xd0c3b940658c06 0xc261ac85da84f7)) (q (w 0xec2020c04112c5 0xec6249848f0056 0x12de5978029155d 0x14f2280c97704c9) (w 0x2b2294c0290056 0x3a4247461b832a 0x233e47980409193 0x1382479c42d10d9))) (q (q (w 0x26cc4c1490d831a 0x232c4fe497783c2 0xb0c47f49b386fa 0x124c1c489770bfe) (w 0x61403786df08c6 0x22f402089630146 0x233c2f1899f0f9a 0x268c3e6821f0642)) (q (w 0x11f417180fe9383 0x1762075c5bb01d6 0x14bc29f82ed060a 0x260c32688e30d9a) (w 0x17fa07fc7cd03c2 0xa9c2d780ff0586 0xe240c6819301d6 0x2c4c2318493091e)))) (q (q (q (w 0x1bc10f89c10a1a 0x1b0c46781850306 0x267c45e80410f9a 0x1d7c13140eb9346) (w 0x1b4418280ff920a 0x7841c485311326 0xafc07485ff0926 0x61403782a70662)) (q (w 0xb8e45e80410f9a 0xd241a585570025 0x9e41418af50b2a 0x1b4419d890504c6) (w 0x102c4bb8531042e 0x23e40c1806f0712 0x1044b180971342 0x1f340f082e3117a))) (q (q (w 0x10cc581859292ef 0x1f3413c828315ea 0xe3c08582f09307 0x17643238a19060a) (w 0x14fc1d28911095a 0x14742de85bf06c6 0x1b342d185310a5a 0x192c326896b11c6)) (q (w 0xe1c1ea898304c6 0x124c248845508ea 0x23fc2ff81e112ee 0x1784589850d05c6) (w 0x268c4d980eb1332 0x23e43e689a1133e 0x61448d806f0dbe 0x258c051809707ee))))) (q (q (q (q (w 0x3ae46788bd0082 0x27ec29e85b50a29 0x61448d80eb072e 0x3ae45e804112c6) (w 0x1b7c173851503ed 0x6e44fd8463072e 0x246c4b180a3013a 0x10407588bd030a)) (q (w 0x42c59985fe8217 0x3ac0dc89fb01d2 0x61448d80a3013a 0x42e45e804112c6) (w 0x267c0eb83070a61 0x124c1c482c31626 0x42c0ff88ff01d2 0x27407581b90dbe))) (q (q (w 0x22f40c2891b0146 0x2bd2171c04112c6 0x241413182830b2a 0x124c20582e30da2) (w 0x23fc107820b01d2 0x268408581ff03f6 0x25c03786df0f9a 0x27407581b903ae)) (q (w 0x61448d89630146 0x65a020c8bd0082 0x185412f832703ae 0x46c54440eb920a) (w 0x212a085c30105fa 0x152c29c419783c2 0x724105897883ff 0x46c0fd81cb05c7)))) (q (q (q (w 0xc9a183c2ff05fa 0x10ba19fc2a9067e 0x16921eac63b0d3e 0x22c38e45a38a1a) (w 0x1e439445ff80fa 0x362323c5ff0f0a 0x108c2c2416182c2 0x1b7e32782648d3f)) (q (w 0x1c52197c32f06bd 0x78448147cd8116 0x65e0cb87e4917b 0x1d9a467c5fb151d) (w 0x23e63fb87850276 0x20143c9813b0ee5 0x258e26b84fa9207 0x100a2bfc5f70afd))) (q (q (w 0x17ec5024977883e 0x264e4cb863c9307 0x265e11186070c89 0x1a8a4ccc2910e69) (w 0x267e430800f0012 0x268614682890011 0x268e14682890e2d 0x1e824e0c2470465)) (q (w 0x27f63ff800f0012 0x9c237dc6fb0805 0x3c00481bb0372 0x15453a4a0583aa) (w 0x1ada50cc27304e2 0x4c4fe47d58faa 0xcec2f082c693fb 0x28160098a0494eb))))))) (q (q (q (q (q (q (w 0x1e34004800f0d05 0x257a547c78d0026 0x2b362c7859507da 0x6ea57ac33304e1) (w 0x9c413a82290142 0x8341384b038516 0xe2429e4b138422 0x108421688349663)) (q (w 0x5740ad87ae9667 0x10d455b4b358ff6 0x2ce61e286e2966f 0x100259dc9c90b29) (w 0x26c00b4b3d878a 0x159a04ac0a1012a 0x7bc1814b3f92b2 0x2c7e18c8b1e9683))) (q (q (w 0x2d0e57585d50c6d 0x2d1608e802b0311 0x2d1e26484d70ed1 0x29d2593c5e1164d) (w 0x1faa5a4c33b01c2 0xce413b4b4b8a1a 0x2d3e14681d4969b 0x4c1a482bd0675)) (q (w 0x2d461348289051a 0x2d4e1be837f09c9 0x1e424a9cb4712a5 0xbc0914b558ade) (w 0x7cc13a4b57891e 0x14e25adc52916b3 0x9d25aec5e10a2a 0x1c325afc027005a)))) (q (q (q (w 0x2d862ec85db0776 0x11f41bf870d0bbd 0x113a5b1cb610b9a 0x24c3414b658706) (w 0x15c11940938122 0x8340e48b1304ea 0xa84547420d8422 0x1bc1394b678536)) (q (w 0x2dae18c85da96d3 0x14225b6c55715bd 0xf143c34b6f9392 0x2dce1e284be96e3) (w 0x2a22225c44b070d 0xbf4180809f014a 0x11e40b14b7584ea 0x2de60d1875a96ef))) (q (q (w 0xe724b7c96f0a55 0x2dee2328a87000e 0x29ee2fb856f14f5 0x1e1a5bec21f0acd) (w 0x154c29c4b7f8992 0xe401b88969703 0x2e0e18988a68073 0x17d25c2c31305f9)) (q (w 0x299a44dc50d1136 0x3a41644a678286 0x156a5c3c2db0b66 0x114258ec3b7163a) (w 0x123a5c4c37f0706 0xc4c52a82ff170e 0x2e3616d82fc9717 0x1a0a5c7cb8705fd))))) (q (q (q (q (w 0xecc50f4b918232 0x15c1384b93891a 0xbf407082c8972b 0x102c1ce4b978602) (w 0x2e6e08983009733 0x2e5413a4b9d8416 0xa7c14c8a8e972b 0x10f42268646951f)) (q (w 0x1f463e88b96973f 0x2b325d0c1171649 0xecc2ef4ba38aae 0x107c3f04ba5891a) (w 0x22c3f04ba78fde 0xa9c2de82e49753 0x5b419485ed01da 0xd0c31488e91212))) (q (q (w 0x14561b8851481db 0x2b725d5c1990081 0x148c2bc4bad8902 0x1c36290870c8af3) (w 0x24a4e1c36f1385 0x13bc5204093812e 0x26c62fb89b0812f 0x26aa38bc0130e2d)) (q (w 0x4845a049ab8bee 0x27c627689f09483 0x293a38fc4ef0e3d 0x13b45294a4f89e2) (w 0xed61da8a9c94a7 0x2b0a45dc4ef1175 0x10406c4a9d8702 0x25fe0db897e9587)))) (q (q (q (w 0x2e92569c5fb15a5 0xd9c4d24b418952 0x1be62fd86f8934b 0x262a570c36515c1) (w 0x6cc4cb498b8bee 0x12161b78484932f 0x2e8a5b0c94d16c1 0x17dc4b84ba58392)) (q (w 0x1ee627887b892e3 0x1f223e0c5fb0f81 0x2c43e47c98bf2 0x76e0d881da90fb) (w 0x18420a9c5f702a5 0x13a446746118bee 0x2bc00280b0919f 0x2c60ea8716815f))) (q (q (w 0x2bc2376c5fb0dd9 0x13a44bb47178952 0x2b4e2748ad292ef 0x236a3d8c4ed0f61) (w 0x17dc45648db8bf2 0x180c30e808c915b 0x27f63ff89fc975f 0x9ba5d8c5d50b1d)) (q (w 0x1bc4c349c19382 0x2ece286852c930f 0x28ba532c00514c9 0x2ede0188bb58a6a) (w 0x2ee638d84210ecd 0x17c5ddc24b0465 0x9c45ca8bba977b 0x2efe185835e9777)))))) (q (q (q (q (q (w 0x9d25e0c9bd14a9 0x7ea5e1c06f03ae 0x163a5e2c2c9000e 0x14525e3c5210a46) (w 0xe742484bc98b6e 0x232e465844e9797 0x2d825e6c0270601 0x2f461808bcf83e2)) (q (w 0x2f4e3c481ab0e39 0x104a5eac41f0846 0x13344d54bd78132 0x2f6e28a853697b3) (w 0x2bda5eec54b0bb1 0x7bc0dc4af7937e 0x46c5924bdf8216 0x108c415411b822a))) (q (q (w 0x27c3414be18e5a 0xb6c17f4be3814a 0x12944704be58bb2 0x2fa62528a5497cf) (w 0x268400780131649 0x2fae144828d03aa 0x46c48e81151535 0x46e59580a717be)) (q (w 0x246a54dc56f0f81 0xf142b54bed823e 0x17262e485ba97df 0x2a925f8c0df02bd) (w 0x2e4a552c179078a 0x83c57a4bf388f2 0x10fc21e81ac95eb 0xd2c1a48a0497eb)))) (q (q (q (w 0x2fe614c8b8297ef 0x2fee23e85e10b99 0x3406f82310675 0x2ffe08982fe97fb) (w 0x135c38e81a10eb5 0x82c5514c018842 0x4c0df499d933a 0x300e28f8009001e)) (q (w 0x6e2602c2b70161 0x7540078c078026 0x302e14488a69813 0x2fda606c4790b99) (w 0x8ec5674c0f83ce 0x166e2cd89ea9823 0x304e18e828d06bd 0x1bd260ac48115c9))) (q (q (w 0x18da37ac55b076e 0x1f4a60bc5e10a2a 0xc42094c19976e 0x4e409b86089837) (w 0x307608386088273 0xcea60fc19d0e71 0x3012610c34f056e 0xbfa611c297053a)) (q (w 0x301417f4c258232 0xcea613c02d03d6 0x122429e4c2981be 0x30b6266875a9857) (w 0x2f32520ca411721 0xadc2e64b918052 0x7bc13b4bcd8582 0x30860ac8c20985f))))) (q (q (q (q (w 0x30c657284651681 0x30923e8c7d11551 0x37c17f4c33857e 0x1c7261ac2bf0676) (w 0x7c417e4c378506 0x15c02f84109873 0xc040f68c0480af 0x1e5c4704c3b85fe)) (q (w 0x177a61fc557187b 0x154c620c5d90ef2 0xc742ec4c43863a 0x311e15782ee988b) (w 0x176462283191805 0x250e4a18260988b 0x1d4400780130e79 0x1afa624c7510012))) (q (q (w 0x2164009800f0012 0x4c00481ba9897 0x3c00487a8989b 0x1f82627c82f0026) (w 0x98a628c83103c2 0x4ec3b44c5390f6 0x315e0be88bb18ab 0x97a62cc54b1559)) (q (w 0x22fa378c5a50de2 0x14fc5534c5b920a 0x3176286883e954f 0x317e41583c51071) (w 0x123262ac14d18a9 0xbb2630c36f06d6 0x14340f08b7d132a 0x11b453b4995855e)))) (q (q (q (w 0xe94103854907b6 0x14c42b585a90b4a 0x87c4ca825f0a5a 0x229444c88f50a1a) (w 0xbb4330896b0cca 0x2e521edc1e1055e 0x29de0e2899583fa 0x1fb2306c1e10c19)) (q (w 0x1eb2631c7db043e 0x319635a87af0996 0x3c00980090f5d 0xa4119827298cf) (w 0x5343ad4c69800a 0x13bc3c24c6b8286 0x4f43b14c6d89da 0x784084875298df))) (q (q (w 0x98445a88ba98e3 0x319e4248c6698e7 0x3c00980090d15 0x6a43a1485590aa) (w 0x267e009899e98eb 0x31ca63bc1a90eb1 0x47c17f4c7380f2 0x18f263dc2a718f3)) (q (w 0x87c639499b9336 0x31f621f859498e7 0x31fe569808b110d 0x17d252bc4f114ad) (w 0x4ec5734c818bee 0x32162a98ade9907 0x2512643c08b1055 0x1aac38f4c898116)))))))) (q (q (q (q (q (q (q (w 0x323603e872c9917 0xacc2e1865d0ded 0x2fc01d45c385a2 0x14842eb40bf8772) (w 0x78443143b98a4a 0x149613188bf0fda 0x12fa32ec56f16f9 0x21dc31146f791ce)) (q (w 0x53403c817c8c47 0x323e267867e91cf 0x324626984cf0d01 0x143a647c4d3191d) (w 0x1bc57c46c78d8e 0x325645285669927 0x9ca64bc4c909f9 0x11a422e4c99813e))) (q (q (w 0x32760a485fc9937 0x2b320f4c1e91701 0x32025c0c8d70496 0x18f2640c56f192a) (w 0x14fc4ac46598cb2 0x17bc2b084be92b3 0x275e10b89d68ac3 0x2daa64fc43d13d9)) (q (w 0x10b464b4b6b8b8e 0x43c2fe4c978bee 0x641d386789943 0xf7c02184730196) (w 0x5ec27d84fd0bda 0x1c040b7816d02fa 0x2244315861311be 0x4ec26b83290ce2)))) (q (q (q (w 0x10e2fc84eb0686 0x13ac0a684c91531 0xb5448f40cb8bf2 0x1aac4f8416d85ae) (w 0x11ce0148a2e87bf 0x2cea275c4cb0f9d 0x22cc527462b8aaa 0x328e31c8a4e9533)) (q (w 0x2602652c4cb0e15 0xe942a44ca791d2 0xe1a654c52d0a62 0x253e2c9894f07e2) (w 0xbca63ec2a318f9 0x3272655c26502ea 0x77c0ec8605028a 0xc9c19f8cab0682))) (q (q (w 0x18543348905142e 0x43465041458c7a 0xd0610f8992867f 0x264e042807f0c0d) (w 0x16524a7c47b129d 0x22d41304c9d887a 0x32b614a85929943 0x164c2ca85751569)) (q (w 0x2ad4222844a956b 0x112e10f8326888b 0xbf45ca8b5f1511 0x2d8a657c1f113a2) (w 0x2ae2658cb6105b6 0x1b646544ab9972a 0xb5c16e82fc9967 0x32de04588ba996b))))) (q (q (q (q (w 0x15a265cc1e7172d 0x4041804c939926 0x32ee132817f03ae 0x239a4a1c21f1285) (w 0x27662fc84c913b2 0xf8c022824100c9 0xcac2f78103020e 0x185448489f902de)) (q (w 0x1b0435c86390c5a 0x28a2022c13b0686 0x196189854b0526 0x13fa120ca1d0569) (w 0x13c57042b5910e 0x180c313814e87c7 0x5fc45a8264829f 0x18b605282748c4f))) (q (q (w 0x9060da80d50481 0x235a45ac0a516b1 0x1cca50ec255049a 0x2cce5998729083e) (w 0x2d665fc85571809 0x1c2a4edc13d13b5 0x12045e64cbd885a 0x33065d685da997f)) (q (w 0x20a2661c5f7109d 0xa842ca4cc58842 0x1df2150c43f0aae 0x1eac0a74ba99752) (w 0x177c23e8bcc998f 0x5fa664c54b17ba 0x3c6264ccb8116 0x4e43404c4d83aa)))) (q (q (q (w 0x4c007815e999b 0x276e26589da999f 0xbf24cfc861133d 0x2c145694cd18372) (w 0x13243954b05883e 0x335609e884299a7 0xf7c58a4cd78ee6 0x134434043df8996)) (q (w 0x18e458a44d189aa 0x33660a6866289ab 0x314e0f08c530a5d 0x196266dc1ed172d) (w 0xa9c5ff4cdd843e 0x33862a585de99bf 0x14da671c6131629 0x12fa672c37106d6))) (q (q (w 0x2824385892907ae 0x30145144ce7898e 0x14003815e99d3 0x14003816699d7) (w 0x33b60a687da82cf 0xf8a668c1bd19a1 0xd9452b43e387ae 0x21e41794cef86c6)) (q (w 0x33c65e685da90f3 0x12f2679cc5f1099 0x20d21e0c4bf0782 0x1ad267ac8330ade) (w 0x33de00780090026 0x3c00480130d65 0x216c410889699f3 0x95456648978f76)))))) (q (q (q (q (q (w 0x13244204cfb8b1e 0x33fe2e38bdc99fb 0x28fa680c5c70bb1 0x132c4f84a3f843e) (w 0x341612a858e9a07 0x341e0a583c90981 0x2eca684c2451899 0x13543584d0b83c2)) (q (w 0x343618f88d889ab 0x343e1e2813d0f71 0x20a43c3808b18ad 0xa646014d118ff2) (w 0x132c46e8b149a27 0x30de61b879291bb 0x241431c826302fa 0x345e58a8d109a2b))) (q (q (w 0x34663fb88bf1065 0x346e402821f10d1 0x1cb45f0807d1159 0x13545294d1d9056) (w 0x44c07e8bfe89ab 0x72c0e782a481fb 0x1fdc045877e9a3f 0x140610f85009a43)) (q (w 0x1ca20f1c1e31009 0x293a691c8350506 0x329c3184d258276 0x349e170890a994f) (w 0x1172694cd170ec5 0x135c56946a18d42 0x345c37e877e9a57 0x34442fc84fd1772)))) (q (q (q (w 0x1944474861311be 0x191c13186470c96 0x2e765ce835e9773 0x1eb2688c10113f1) (w 0x345e009800f0012 0x345a67cc85d19f1 0x1e43924d17907a 0x1dfc6908d289a5b)) (q (w 0x13d44a9888c9a53 0x34c626b87669a5f 0x32dc3b387a70089 0x1d5a022c6c10c72) (w 0x164a695c7371a56 0x2a8c61e4d3397ea 0xc3c0e5820b0426 0x34d665a8b969547))) (q (q (w 0x2dca69bccf50bdd 0x2c269cc17d0d56 0x2ccc15a4d3b929a 0xa0c54d42b58c8e) (w 0x13246698cfd1086 0x124c01889229537 0xa0c4564d3d8602 0x350603c842d1a7f)) (q (w 0xd5c1af829d0359 0x156a6a1c1c90396 0x351e2ec8d458952 0x31fa6a4c31314aa) (w 0x93c0b84d4b8992 0x6b46a6c35506be 0x16e44f18a549a9f 0x14cc2dd4d518b5a))))) (q (q (q (q (w 0x173c29b4d538bb2 0x14d44704d55891a 0x354c2d58d550912 0x354e6a882ff170a) (w 0x124a615c2fb1855 0x30ac36b4d558a6a 0x16dc2d78a550bb2 0xd7a2dbcd511aa6)) (q (w 0x14f236bc2991a0a 0x16da615c2f90916 0x1143fa4d058626 0x2cc2228361101e) (w 0xd544a981ad09f6 0xa6424a849f06be 0x16bc69d8a551a92 0xc4c4a68a290576))) (q (q (w 0x341409284f504b2 0xd8618785b6808b 0x34f41078b870bb1 0x2e926a9c2ff0602) (w 0x125415a8d57853e 0x35445a0839d091a 0x6846a981010242 0xd8418784f51a86)) (q (w 0x350e0d08d4286c3 0x11609283610089 0x1cc21b0ca9b09f5 0x1e43958725147e) (w 0x1b0431c861502fe 0x9546994a3f86c2 0x352414c8aa906aa 0x28a415d80b10b5e)))) (q (q (q (w 0x49412c894d0b6e 0xa0c0a94a9b808a 0x35262dc89fa82a7 0x137a6a8c13502e1) (w 0xc4c54d4d5387d6 0xd8403788869537 0x12542448ba512a2 0x13d4518820b0c82)) (q (w 0xd86080830f0392 0x28fc24a85af14a9 0x4041b082a71aae 0x1cac0a6872486c3) (w 0x19060bf817b00f2 0xc3c6a183610089 0x11627a81251536 0x7b46ab85af16c1))) (q (q (w 0xc3c02282ff0602 0x1aca022c5e11536 0xd863d687a91a96 0xa940d68353177d) (w 0xdc455b4887839e 0x152c5378a1111c2 0x1b3c24488e086e3 0x4ec4c54a318a96)) (q (w 0x1142f14a3f89ae 0x352e28a89909537 0x35661898be51879 0x356e41b84210e69) (w 0x2abc25b8c1b165d 0x2abe0e58cda896f 0xc4c6648a3105fd 0x2cbe54d80450a2a))))))) (q (q (q (q (q (q (w 0xc4c4a68bf919d1 0x2a6c12c8b2f1837 0x30146118b82965f 0x1d9c09e88289993) (w 0x18e40bf817b0116 0x6844a984fb0d82 0x336e27a8101056a 0xc0429a82bf164d)) (q (w 0x33a61898d5905fe 0x3ec1f583ef1aa1 0x2554229834d13ee 0x221c4ff81ad082e) (w 0x11e42ed43ef89ea 0xdb455b83871492 0x1bc2098415086a 0x13ec360863902fe))) (q (q (w 0x4641f781a112a6 0x336c1c983971322 0x253428a8ce90202 0xfbe27a82590626) (w 0x10d66028c23114d 0x6b4360834d01fd 0x13d43238b3309fe 0x20bc563885c81ff)) (q (w 0xc040eb80ff086a 0x4941f740ff85fe 0x10d65978a9b008a 0x156c1bf83bb1589) (w 0xc4c51482b7187a 0x2cbc21a825908a7 0x30fa21aca9b008a 0x34ba417c30f0396)))) (q (q (q (w 0xc3c14f835f069a 0x1f34698888c910f 0xad414e835f069a 0x30ec08085151322) (w 0xc3c0e681c903da 0x2a8c5b187d0856b 0x1f4618781cd0396 0xd7a15ac887056a)) (q (w 0xad421a48878662 0x2a1a21ac0451536 0x3c5c285cb0a6a 0x176c470894d180a) (w 0x5640b849558626 0x93c2408483035a 0xd2c5c185cd052e 0x4641b08955039e))) (q (q (w 0x176c27a81011576 0x353a127c313092a 0xcdc65f8bcd0906 0x93c17f8c3b1992) (w 0x13d4189894d0bb6 0x114092824f892a 0xd8659784351536 0xe5c5248479150d)) (q (w 0xc4c4fbc5db12ab 0x30fe1cb8490958b 0x12540228ac506c1 0x9645978453086a) (w 0x20ba1b0ca9b008a 0x3212562c361008a 0xd8456287d1092a 0x1160228a9b086a))))) (q (q (q (q (w 0x3c0ea8009180d 0x28a4105835e86c3 0xdb4451443585fa 0x228e1cb89b50fa3) (w 0x223254dc3f30f0d 0x1143c2888f1802 0x28a45c38a1e958b 0x2cbe2ab85550a96)) (q (w 0x176c5978a810f25 0x2b1424a831311c2 0x1143c282590f06 0x68461b888a9803) (w 0x14fc60084d70eb6 0x176c5978793083e 0x2b1424a831311c2 0x1143c282590f06))) (q (q (w 0x2cbe0228a9a958b 0x28a45c387031291 0x176c47083710aae 0x16dc4aa43718626) (w 0x222a381c3130bb6 0x14fc61b871d085a 0x12541b8879311c2 0x9643c68ac5165e)) (q (w 0x2e1c5a0488b808a 0x222c6a18a290ab6 0x23842ed83710e06 0x9641898b2f092a) (w 0x1143c6812509ea 0x153c5664371958a 0x17a22a7c1c9053e 0x1e12381c5bd16fe)))) (q (q (q (w 0x1c1c37486f912aa 0x152c3c9856f0e06 0x125447085db0a7e 0xdc42f08791165e) (w 0x20bc60d4703808a 0x2e141988aa88e0f 0x1c1c229820f0426 0x1c0c54d849511c2)) (q (w 0x1141b882590bc2 0x68439b40458626 0x1d5c6a08719147e 0x1c0e3a1875506e3) (w 0x1b0417f86391a21 0x135c02184fb054e 0x1edc42b819d0ee2 0x250a445c803103a))) (q (q (w 0x1d2a4a1c0790506 0xdc4151871913b2 0xcaa1b8c75506be 0x13240a684fb1126) (w 0x87c1b8833d0e96 0xdc602287430eaa 0xa9c6a481d71771 0x19040808bff0602)) (q (w 0x254c27d86c10c72 0x9e40d2819d09ea 0x112c694489386be 0x44c5ff82a71a92) (w 0x13ec36086390c2a 0xcf427a819d12a6 0xdc61b888931116 0x178a3e8c7d10829)))))) (q (q (q (q (q (w 0x12246ac437186e2 0x1b3e367854b11c2 0x1254445c54b11c1 0x1e465d489386e2) (w 0x18c4474895693b3 0x2a6e0d08718947f 0x2b1668f82e11551 0xb2401d82d90265)) (q (w 0x1d546a087188593 0x3f2597c7430eae 0x7b41ca819d0076 0x123c180849108be) (w 0x125459781131576 0x11444987029773 0xdc40228bb9034a 0x3a41644bb99126))) (q (q (w 0x2aec248848f072a 0x1254597811317fe 0x69438142c9955e 0xdc44498bb90592) (w 0x22cc47342c9808a 0x1143a187190e96 0xe561ab8aa886e3 0x2e5a381c1c90426)) (q (w 0x34f2449c94d16c6 0x7ea459c11315ee 0x22dc4fc48e78062 0x1cec3a787370086) (w 0x2f145cb40438e8a 0x4ec51f47459452 0x2a6a021c7370086 0x18f4309890513b2)))) (q (q (q (w 0x1d5410f80431162 0x674021c0450e86 0x22cc5c385da8e9f 0x9640218a29095a) (w 0xd5c5ce42c98592 0x10c16481cb0392 0x11460f40438e9e 0x12b456542c98086)) (q (w 0x1e4466f83408e9f 0xd0c3bf80450e72 0x10c3bf82c90eb6 0x1ce40d083708087) (w 0xb2602180450622 0x4ec3aa834319b9 0x1ce43a182c90e6e 0x10e02280430622))) (q (q (w 0xb264fc89ef0ed1 0x29221b8c3110e9d 0x1734127874f88f2 0x1c643e084950bb6) (w 0x68413c8d1f1546 0x15bc189834d06be 0x178428a86cf0eae 0x114021875504b2)) (q (w 0x125415a80fe849f 0x107c63f86110202 0x15bc18987491a56 0x178428a86cf0eae) (w 0x1cdc26b80430eaa 0x27da07fc045049e 0x3fc51b83ef092a 0x178428a86cf0626))))) (q (q (q (q (w 0x26ac3aa40ff8086 0xd3439b84d7049f 0x22245548701067a 0x1c1c22987571546) (w 0x11412c80ff0bc2 0x15bc38740ff8086 0xdc61b880fe856b 0x2e6a1f7c5e10085)) (q (w 0x1c1c22981cb16c6 0x10c1888259129a 0x3fe1b880ff07de 0x9821b8c1131875) (w 0x1db467b43ef91a2 0x4443c683709167 0x178412c87070622 0x3fc02180450e72))) (q (q (w 0x10c65e87928087 0x1ce40ce875b09ae 0x69407f871d008a 0x10e02280ff0e72) (w 0x145c881651189 0x29ac08f830103f6 0x10c682818d04b2 0x3fe0e4897a808b)) (q (w 0x63418382bb008a 0x11602182591a0a 0x178a188c5150d9d 0x6340214045808a) (w 0x161455387c886e3 0x1cc43b883430506 0x34fa367c80310d2 0x34c438d877300fa)))) (q (q (q (w 0x9ea3e4cb3309ae 0x3ae10f80eb1362 0x1ccc2b9827f1185 0x17bc28e82d101aa) (w 0x17b4225832b1356 0x3ac13c835f067a 0x1664173821f0f92 0x54a075c6151666)) (q (w 0x1c943b1880509ae 0x24243678b3301d6 0x1b0435d86b90dd2 0x210a075cb3309fe) (w 0x16bc2ed41539356 0x96418380eb092a 0xb8c0fd40eb8086 0xc045b08b87137e))) (q (q (w 0xaec02280eb023e 0x16dc12c8371060e 0x2b142ec40458086 0x1142f140eb987a) (w 0x1140ca8042808b 0xc4438340458626 0x9601280be84f7 0x2cf205fc0a717c5)) (q (w 0x139c27542d189da 0xc1e2778d0685c7 0x2ff2188c30d17c9 0x72c621437181c2) (w 0x16de2788c8889d7 0x19235cc11f1481 0x139c64b40658aae 0x1b062908b588d77)))))))))) (q (q (q (q (q (w 0x3042367c1b3159d 0xdfc31547c98366 0x22de4068cc68c57 0x31fa461cbc7128d) (w 0x6d44e344e989d2 0x251e0e88ab491a3 0x276a222c1d10889 0x13c43e6497b89ce)) (q (w 0x26fe1898c3c8f9b 0x2d8a273c4e711b9 0x72453b48dd929a 0x27664a68cb0938f) (w 0x2dca4edc4f11531 0xddc31549f789da 0x28de2fd8b048c57 0x253a40bc5f7102d))) (q (q (w 0xa6c222494f978e 0xf0627683c0888b 0x2d92276c4210805 0x178413d4a3f86fe) (w 0x6f213dc259008a 0x14d45934a41813a 0xadc15f80eb11ba 0x65408f82ff0602)) (q (w 0x11402182590626 0x10e02285e104f6 0x11639584cb0e35 0x8c2075c24b1899) (w 0x15bc426427b848a 0x346c141873094ef 0x1e458a4a99843e 0xd2c1a4899e9537)))) (q (q (q (w 0x72c10989be9547 0x22b621188ac954f 0x32ba557c1431315 0x213a55ac1f11272) (w 0x8432f4abb90de 0xa0c39740218a5a 0x4f45524acb90ca 0x29ce1c48a72954b)) (q (w 0x210a567c7cd0f11 0x72c65c4af7899a 0xd54144835e960b 0x2cf666b8a4e965f) (w 0xca2456c2831159 0x2aba194c3430276 0x1e443ad8787099a 0x31cc41c4aaf8efe))) (q (q (w 0x213c396886f109a 0x6840c687fb0f12 0x34744264b598346 0xa346574b638ff6) (w 0x125453e4b65861e 0x72c18780fe96e7 0x1d8c54d872481ff 0xc3c5824a9b8ff2)) (q (w 0x297e52f8a28960b 0x132c56988e513ed 0x27e43b74b9b8286 0x2a6c3bf4b9d8f1e) (w 0x2ee61138c4c9537 0x2c923dfc4170f7d 0x55435a4bc59656 0x33644144be382b6))))) (q (q (q (w 0x45448e4be58fee 0x22345b984bc822b 0x198c08088b10d5e 0x120e241817097fb) (w 0x11941bf84751795 0x6d40db85a89797 0x2f2e5e5892297ff 0x300614781e704e1)) (q (w 0x1e12519c0e91465 0x2fba603c79113ee 0x63c0b34c118a1a 0x1c002804102ca) (w 0x59419b830282cb 0x48425284910062 0x13c441441658082 0x2314181cc6d0f0e))) (w 0x129424883990056 0x59602081650242 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,59485062437019639940388342522091995207),(17,127242025229758921382625287),(18,114910240563337),(23,14497235079),(25,7637699726526800527495),(28,16617053857904990317674203731435069449),(32,1835103),(33,824229107063308335),(34,702640713217318928),(43,114363102224523),(48,557139818393957665187208216715),(50,1085495615583305905),(73,932325396946477086),(74,788217355763310608),(75,12765561280205473407007),(87,927837191354318991),(88,1026919683100868776),(95,932341339932188702),(101,3579078221850168516630),(108,11677712430),(117,1067478468093370536),(118,8458230325794783869908324549107738),(126,65289816507440175504367752),(127,1085469777059979420),(133,7158165463547197513866),(136,132503702012077),(138,7637776301465502171283),(141,7637780809464249835658),(156,123615100178952994481725446),(162,174241189120177733403786993010358222077983),(167,1825580289944514897476308764278790),(168,11142189231282564939793),(169,14020606418759874986044),(176,113261375897646),(177,8412728724089973891266),(178,12282028127),(179,102265185853575),(182,132503299317935),(203,8486511180284925698087),(215,80273610948643),(220,873790146729820294),(221,873792345753075846),(222,873796743799586950),(223,124804368777350),(225,14905419600110310195234),(226,873793445264703622),(227,873797843311214726),(234,107214464712872),(237,2089335797133173826439968242941962),(241,8855274904080005603375),(244,127008761045161),(251,8523413684433464967302),(252,1035927981531660455),(253,1035923583082487942),(254,1035927981128999046),(255,132506655146150),(257,891425031278863905493223014470),(262,102266997956777),(266,16376332457),(273,10994520702001000833034),(274,10994736881380184383498),(279,102266259734699),(280,95669055742090),(281,102266125508746),(282,102266259726474),(288,282270278373146871828672757766),(289,124523344187269095199424524),(295,14020210105291201019928),(296,132506722107596),(317,97318457401482),(336,132505044066449),(345,11289920813158069854226),(346,4722888962556008579164),(354,837769598330101906),(355,1089971177462849682),(356,10552240223384739504150),(360,12322906976431257542726),(367,1089998668475072724),(369,12765583798204147130397),(385,13825720415),(387,12765628834200420605963),(388,16376332477),(392,127555631227030),(404,1414162721943052317),(407,842274297401966763),(415,117570471175457090184601610),(416,38689574254271261716135983),(432,1026919682631073959),(440,6936818040514165268627),(442,14794739153262386675778),(453,34758831188952051053969430),(455,1468216364308684806),(457,127008761307337),(458,6863013053119621071004),(462,1035941177416278150),(472,1035943376841785487),(474,16242057417),(476,1876184),(480,57491443542417847953778846112267059206),(481,1085495067505270953),(483,127007620407462),(485,12175256455500821782538),(486,12175328513094859710474),(487,6775141880085588885621298107613254),(489,13691871370),(490,2271877492634163252127011237855298),(492,1630361895557636173),(493,19109924334234076596652248870003597359),(495,32342344752912628957028366),(497,262473514573408822846990909467),(503,28411527860067136033734670),(505,6510305368),(516,8412728721340859244694),(538,8486349051803691532462),(540,132505044336841),(541,8412670175645416308881),(545,28411823044005510452027406),(546,1085484071449370769),(549,11585037196439035723823),(553,73148867559771176569258152),(557,1522266157712302098),(558,1522279351851835410),(562,133055135768722),(563,264947581521495545444095442958),(568,63140926230495745020704593117195075650),(569,1049465169229701263),(577,74054823978158554413744268),(578,1026940026213752974),(597,1026940025743884441),(603,4908912639373555927299068930474130),(616,123314123386407213708361757),(618,3948013102772724670478),(621,8412728729037172129949),(622,68917073725758914401157277),(624,15034196124),(625,932353984919879819),(627,38689205305889981880049678),(628,34155733486838173420216342),(629,16242237609),(630,100948885029553636389298190),(633,15052975561944064442398),(636,14352080331592878678034),(640,32340979549720044529565710),(647,194621209362531),(648,194621209395299),(649,936862535235256395),(650,1982691),(658,91282385702865980080119822),(660,127008760782983),(675,1819511980663832616),(676,1621357445551554600),(678,132506655146185),(679,16175128745),(685,1080992019110232232),(688,63145347830451359732031829871780257818),(699,16108069036),(700,15906611372),(703,1657386792527921232),(712,8892375592454766067885),(717,109412103731213275081891914),(721,13651113095330943262770),(731,2914801762269296582678),(737,4317051569788667977746),(740,8966135550450710519986),(742,134706416484532),(762,28455207006),(766,14351864145614343323654),(767,711647911263723535),(768,14499438098204019736582),(769,14647012050793696149510),(770,14315123789751604543522),(771,14942159955973048975366),(772,15089733908562725388294),(773,15089887040847405711394),(774,31435871654542306642878486),(775,4722789852024635015190),(776,13024374155688110948432),(777,3514655),(778,3547451),(779,8412692692543437553806),(780,14499591230488700059682),(781,7600842272124269838470),(783,3481873),(784,3547409),(785,2351385),(786,3449113),(787,28411490944058791454490638),(788,3416349),(789,1085492869622997168),(790,932341891634348167),(791,3121439),(795,127558852821199),(796,3547423),(797,14499591248083033849922),(798,28992077918),(799,3187043),(800,86445058939811432486920214),(801,3186987),(803,927828394320977935),(804,3383599),(807,20335034462),(809,316946806048744545341571121166),(812,4722789854223926640666),(814,13355951674954057474095),(815,30226244894692669781499910),(817,576512431430516758),(820,3547447),(821,9003092098339969892552),(822,1914089222441615402),(825,85767947264059),(826,80273610948709),(827,3219787),(828,2028448957264014187361744988487686),(829,3252579),(830,3252563),(831,14942313105852063088706),(832,15052993570294320398402),(833,711649014735487006),(836,3187019),(837,1035908187906162790),(840,3023183),(843,3481935),(844,3514703),(847,111225898279992691517685777),(848,1751962932847730706),(849,1089951383434608754),(852,3383643),(853,2842911),(855,3514715),(857,1080944184179867760),(858,702641815480746012),(860,6752310067928769839134),(861,1585329197751689233),(862,3023201),(863,80273610948714),(864,1085495615851782323),(865,1884387),(866,34155733486843123370377230),(867,222109000056931),(868,316946806196426614562297086022),(870,3449191),(871,247605539200129040543652315146),(875,132506721910957),(877,3383659),(878,3416427),(879,4722789847075960176654),(881,38689611147776452572176413),(884,3481969),(885,1013428677374484683),(886,13577312604388663763017),(888,287236849347309189185243791398),(889,3449203),(890,8855486620551492485288),(891,232760536037143348928926007322),(892,13577312603838975057999),(893,12802463769505168965646),(894,1414180314733232157),(895,837771247530205330),(897,8597020508496736886940),(898,8412728726838752960706),(899,8929309625642007322798),(901,576514084926357584),(902,1080992019110232231),(903,576524531226361948),(904,28186771550),(905,118761350127763),(906,576512431430483982),(907,16242041033),(911,1558295504352436253),(926,684627416971264024),(930,599232499111769452597506064552),(935,1103508916796039375),(942,1085489020191482041),(943,12617973809),(956,134706416525492),(971,1089998667736613044),(972,783706608773414958),(974,819735405792378934),(976,837749804301860922),(978,23287824478),(980,927821796849270862),(982,80273610948698),(983,1008886590141939808),(984,4722848418613416312911),(986,1085489020191482032),(988,4169319985712931749905),(990,1035943925054292115),(991,932356183070220359),(992,34156139337734042256015377),(993,127007553347788),(995,127556033904821),(996,247606446115881703097323814922),(998,576504186167091222),(999,104575551798932480008347677),(1000,8412692695292820635790),(1001,972886384183664778),(1002,106695673250022493715554318),(1003,14020102016151365050397),(1012,819754099772031030),(1035,508965588073840688),(1047,133057081696425),(1066,1035926881885814886),(1079,8264925050529462878257),(1080,1026942225639678146),(1081,113813011112078),(1082,9003105606939023392950),(1083,3383583),(1084,16624574905800796888285198),(1085,2941231),(1086,1026934524561440903),(1087,2941215),(1088,8264979067335235330075),(1089,1035930175721955355),(1090,2892063),(1091,102816686694576),(1092,27717009502),(1093,132506655064247),(1094,576514084926357592),(1095,576514084926324816),(1096,3383611),(1097,73148867559770626880626868),(1098,8855473062466563088465),(1099,594245071879327059109264850984),(1100,3481959),(1101,38689869460746878073749542),(1102,73450729886136376067539078),(1103,118761216139399),(1104,1040456872140914830),(1105,8523422702080093708430),(1106,3481963),(1107,102816686669997),(1108,68916594069877852527411339),(1109,11142297321521979711530),(1110,34156102363161857339039758),(1111,1080949679992873053),(1112,28723642462),(1113,810742502202245148),(1114,1040445325188653191),(1115,27202970889757340920266758),(1116,12987016787982040104977),(1117,1288079525166702606),(1118,38689426680315922522431502),(1119,11142315338119512449038),(1120,113812808974426),(1121,72846340956976084891861126),(1122,100615985512590),(1123,936862535705477259),(1124,118759269515411),(1125,8265082710607388655760),(1126,72846193301955953345216706),(1127,1585329197751664719),(1128,2028404386284037923462673126735878),(1129,10551974489564368805902),(1130,837771247731761298),(1131,132506990731440),(1132,15570763929),(1133,3984933620767533785117),(1134,8929305122042178601127),(1135,3514721),(1136,15571026103),(1137,3449143),(1138,2892123),(1139,1035937327380496551),(1140,3416379),(1141,2580767),(1142,707150362641645626),(1143,1094507216106094805),(1144,127007553347786),(1145,8929305058264664907793),(1146,3481903),(1147,67705712620638843091812430),(1148,7600896314770914394139),(1149,1292563883072208918),(1150,936862535503962251),(1151,8486326530506415587462),(1152,932332544376094859),(1153,8855274911783164182555),(1154,3547439),(1155,792729753295634571),(1156,3416445),(1157,16376070297),(1158,15034196127),(1159,932341891634380959),(1160,14315123807345938333762),(1161,1589797059895279630),(1162,87421308977242),(1163,842260551895662682),(1164,842269348257251467),(1165,1597590),(1166,932341340804694166),(1167,132503769120943),(1168,2580791),(1169,1035943376841785478),(1170,3383631),(1171,2892111),(1172,3416411),(1173,127007553347726),(1174,108203104070562660382826534),(1175,2744607),(1176,2951834874649078087697),(1177,131951596937240),(1178,15571099832),(1179,62871780463815627174445190),(1180,15503745190),(1181,8892344067255361183910),(1182,711631969956159518),(1183,1008869545362612320),(1184,1008892084880662555),(1185,279806789858045660521390358545),(1186,28411527860064937010446350),(1187,8892285521011236274349),(1188,134702658117778),(1189,100617059377294),(1190,1876152),(1191,8892326058356624605360),(1192,72543814295617704243101838),(1193,15033663581),(1194,1103514965116649679),(1195,11585037195888474431514),(1196,132502963200105),(1197,1085469226834428073),(1198,1035927975893524519),(1199,15906472108),(1200,16926990841658739207225358),(1201,12987084341976450662429),(1202,3122240455364105195389349438561857214248787978),(1203,2028404384168011861222355525255174),(1204,2170465435547780508135207559380998),(1205,3416435),(1206,132506990542897),(1207,35063091988392191936053318),(1208,4280153591239116816464),(1209,837765749099577482),(1210,103915594293390),(1211,12322934001327489499150),(1212,6863017556719248441500),(1213,38689205305894379926560790),(1214,1085469777127088284),(1215,29922832695026112912244742),(1216,11585073225236054728730),(1217,13577312604388730871887),(1218,1878064824006098994),(1219,87421509361679),(1220,13208332681418425950255),(1221,34156102421708652494954522),(1222,31133455732197912253612054),(1223,8264857500385557954656),(1224,127008761307302),(1225,122406174417886809864421391),(1226,69519950035413760782459014),(1227,163425616307353245215308726278),(1228,1089968428347703312),(1229,4722789847626051567654),(1230,73450729886136926427553966),(1231,1089970077414260850),(1232,1026919682966675591),(1233,68915929865480813361356946),(1234,34458075586179676921987090),(1235,1085491220020134095),(1236,8929260076152112210094),(1237,1711429987989159996),(1238,8412728722990328021142),(1239,123708951306390),(1240,1657386792460615728),(1241,13893181590),(1242,127007486197902),(1243,936862535503962271),(1244,114363102478537),(1245,14496882823),(1246,1026944424662892738),(1247,133056477716660),(1248,57128607958316401283940490),(1249,1026942225236975816),(1250,1085491219147604166),(1251,569511057688933808552142848134),(1252,8892357587952331268290),(1253,133056477987028),(1254,132506722107595),(1255,16376070249),(1256,1040432681274695830),(1257,6715263390866586460175),(1258,6715398548333900587023),(1259,96216999378987),(1260,8929305122042178592935),(1261,576504185093308433),(1262,1414162721406165018),(1263,133605159788691),(1264,4722789871818260496410),(1265,977397129965658290),(1266,53332421525578),(1267,15101214870),(1268,123615100291544634567647238),(1269,1630365194696540234),(1270,132506654998704),(1271,1288079525166702614),(1272,104576031414278396255133725),(1273,15571026097),(1274,1085495068847743184),(1275,12765628834750780792858),(1276,10551960980964509982742),(1277,127007687565462),(1278,837768498281513018),(1279,62871780463815627778539664),(1280,114363102093451),(1281,262466865186225991416331452422),(1282,8412526042313250930856),(1283,1035925232752582790),(1284,27918336094),(1285,576514084926324765),(1286,8458052039154094851968165726347290),(1287,1855553423006335036),(1288,132506654990541),(1289,1099010816136118481),(1290,4722789854223926706202),(1291,4722789853673566847002),(1292,7158129430352400441490),(1293,114363102478471),(1294,132506654843053),(1295,8486475166888452751554),(1296,14094483545),(1297,127557845835945),(1298,9003092098339969966280),(1299,15101296848),(1300,8486331036855090659496),(1301,130307229155533),(1302,14496194631),(1303,1049465169229701254),(1304,1085494518957400215),(1305,116010826260627),(1306,100067437764751),(1307,4169432588352093806640),(1308,134156593717464),(1309,12282282134),(1310,15200693630821596889168),(1311,1008923428546789520),(1312,62569069307989413369864326),(1313,8486515699285099086018),(1314,2596388618048186500223332623048721),(1315,11811659833),(1316,127008090243279),(1317,15369625702),(1318,4722789864667407892497),(1319,1288072926217846801),(1320,1085463728873414798),(1321,12765628834200219279389),(1322,16376332471),(1323,2914918868503522131982),(1324,69521536658086976307134658),(1325,851282596369686674),(1326,114363102494918),(1327,8486331036855090684078),(1328,13208386729564038815814),(1329,1085463729074946190),(1330,102265051635847),(1331,38689094629935189449990173),(1332,1085494519091929296),(1333,1094475876803010707),(1334,932356186829086859),(1335,132506655146191),(1336,104580052813494214753599559),(1337,14496096279),(1338,56826413423925238221193362),(1339,123152886505568),(1340,133055471313042),(1341,508965588745044048),(1342,14496743507),(1343,9039931532844889342146),(1344,4722875442960161013839),(1345,8486322025257252274310),(1346,14020102020550821240924),(1347,133055404212422),(1348,873796744135131270),(1349,15503999177),(1350,132506990485680),(1351,1085466478122352670),(1352,13318999609771288756258),(1353,896312544523829383),(1354,14094483479),(1355,127008089751687),(1356,72542412014223955658661931),(1357,86445059002895918640349231),(1358,133057081966793),(1359,14496194583),(1360,123709890920652),(1361,1089975026223218802),(1362,2170450587824128617940059114618894),(1363,133053189333161),(1364,12617965744),(1365,118761551495349),(1366,8560329705972183711912),(1367,6862900449930568392734),(1368,15503794326),(1369,14563418203),(1370,1040432681274704047),(1371,125358889861314),(1372,837766299459616934),(1373,8855446057364291846193),(1374,134706416484531),(1375,1089998668475113688),(1376,8929309626194514911448),(1377,15033810990),(1378,9039985560645711282320),(1379,4722875442960160981071),(1380,15571026073),(1381,8855473062466562695215),(1382,132506721845420),(1383,67705675646060060165398550),(1384,4722888963654916227154),(1385,1585329197751697487),(1386,1044962122311000233),(1387,1612416766616059942),(1388,13208967753839285944358),(1389,133605159788725),(1390,134706416484541),(1391,15571026089),(1392,262473514573395310948597170186),(1393,15101173963),(1394,73148867559793718772531400),(1395,10551960978765486702617),(1396,1085495614979235974),(1397,127008090218643),(1398,932356736584630410),(1399,1666395090622799925),(1400,133055404171465),(1401,127007485812883),(1402,8597034021494373867689),(1403,131948912287773),(1404,114363101986891),(1405,1612398074985767010),(1406,819750800968704143),(1407,111230178262431747940425836),(1408,8892357580805304344770),(1409,72844938756707060769087634),(1410,1089973376687399081),(1411,8892357580805170102466),(1412,133605159518355),(1413,1094493470600011923),(1414,1040428282691272873),(1415,123709823779017),(1416,132506654916774),(1417,101716571013289),(1418,1288079523287638030),(1419,132506990543023),(1420,515045625707151570402731442310),(1421,127557845844085),(1422,70428415436174596618125454),(1423,125356742115463),(1424,1950085030084952078),(1425,1099005867729715394),(1426,7158124910807975280774),(1427,108864201736338),(1428,1089984919344660615),(1429,113812541137055),(1430,8523413689381267292294),(1431,101166815223965),(1432,127008760971335),(1433,1080977169931051089),(1434,8264857502583775559738),(1435,8412692693643553161361),(1436,316945295002213565533790887965),(1437,72846340947976033335263408),(1438,86447051242224486399074321),(1439,109416679050699346069438506),(1440,14094508216),(1441,1040455772629573779),(1442,109412078534791),(1443,10469777501),(1444,56826413423925238221193367),(1445,8486321992267675230262),(1446,842269348727054478),(1447,878300895263449260),(1448,68915671597550781978534031),(1449,14832705692),(1450,86869002788894),(1451,7969939295830436675730),(1452,8855274920579324182575),(1453,1040455770549117063),(1454,1044962120163614886),(1455,96768768532615),(1456,1099010265910280359),(1457,554659404142397892452449386543),(1458,1040438178832834729),(1459,8892141388778314014750),(1460,96768768688143),(1461,16309223605),(1462,16175005865),(1463,72846193360509896266252482),(1464,711627570298839070),(1465,10067058771),(1466,62569069330520607659778214),(1467,74055119180119577168830658),(1468,123705661571100),(1469,73148498561853053369696456),(1470,13355929156955920621615),(1471,86867928915998),(1472,1085495069048701099),(1473,102816619561133),(1474,12282380454),(1475,134704335896755),(1476,1080981022584717456),(1477,118759739547798),(1478,1103483076057931942),(1479,9039854957905986379926),(1480,101167351849095),(1481,8597218685024296616130),(1482,96768768655499),(1483,8929061902373466046630),(1484,8486443636193032790150),(1485,34156102444244244965580829),(1486,708171221535739103335334502422),(1487,8892344068353730928655),(1488,58639359327890676726710406),(1489,132502963716265),(1490,16174678185),(1491,8855364996965891448886),(1492,7600878300365559554063),(1493,1302623),(1494,134706416558269),(1495,1582191371073917348503010435743750),(1496,1085497267132506288),(1497,13208386729564038815782),(1498,1049448126799470726),(1499,128106460790951),(1500,8412557569709665771688),(1501,1067455378080784550),(1502,130305752514731),(1503,103366375415984),(1504,9003038052394051584183),(1505,96768767614991),(1506,62568368241635472765436038),(1507,16175112368),(1508,1859763),(1509,8929260072849483382918),(1510,1103498469489172659),(1511,9003092073048182218919),(1512,9003092073048182218902),(1513,86867861291024),(1514,711630868967972894),(1515,936862535235526801),(1516,14020034461607131578397),(1517,133056478109894),(1518,134156593717432),(1519,58639691477383589835980938),(1520,8265069165717538734161),(1521,6899798441129537486876),(1522,62266542475461257035243542),(1523,15571099831),(1524,16376406199),(1525,1026919682966675598),(1526,13087727775),(1527,13355924648408021327914),(1528,711654513434615946),(1529,74055303670081061448696002),(1530,8892272009660182266008),(1531,8412566580757278351528),(1532,132503702003885),(1533,134704738558132),(1534,38689205319407381858476058),(1535,203417369329699),(1536,1085468127255675049),(1537,124806650757288),(1538,8412557571359201657000),(1539,104579684166843116713918490),(1540,8412526040113757872262),(1541,102816686661805),(1542,134706416476340),(1543,68915745429567472613580967),(1544,109412029908202684592807978),(1545,12617900201),(1546,606663768117396128419678978248),(1547,127558852665531),(1548,8597155622533006155914),(1549,8892366574258918637736),(1550,1012654900665982928595003260938),(1552,6899906541816393212043),(1553,8412557571359201697937),(1554,101167352135827),(1555,68915671629080378624761991),(1556,6936818042713054306451),(1557,8523413691580491948183),(1558,711654509273374750),(1559,824254950485901447),(1560,599235523049830144184577097874),(1561,102816686727315),(1562,6936818046012461760659),(1563,8855148803289835233310),(1564,1040432681274720431),(1565,69823878640316744065187990),(1567,127008090218646),(1568,133056477724852),(1570,134155989704876),(1571,11437499272096421175318),(1572,810742502202212376),(1573,98967590600810),(1574,1026919682631098536),(1575,927840490828922958),(1576,8486430115490425069607),(1577,31435871654541756417302542),(1578,85765866643483),(1579,10552240223384739504142),(1580,8892371099298955641000),(1581,15975362285431414972430),(1582,1035891143395270746),(1583,1008919573410086987),(1584,1769667),(1585,837769589873303595),(1586,8264843986837359870045),(1587,1008905284121591904),(1588,6862981525173181931655),(1589,711654509138894875),(1591,6862891406993494630427),(1592,69518842685763405895426071),(1594,123707540848664),(1595,133056007389208),(1596,101167352135839),(1597,101167351980083),(1598,132506722099345),(1600,508965588342390826),(1601,86441664356074460052430873),(1602,15503917225),(1603,8265069139324829949967),(1605,1292583126337576989),(1606,8264789916150080593935),(1607,14942313113000029519938),(1608,15052993577442286829634),(1609,109415461452963107158966287),(1610,1914089222441812010),(1612,932341891634380939),(1613,1522279352187379730),(1614,1085495068646301872),(1615,1085494518890487984),(1616,1292559484488859662),(1617,1950102071441309713),(1618,4722803383716654219293),(1619,10588949045255738941466),(1620,108816532138533191453835302),(1621,6288294709540321106910483858055195),(1622,1085497266528444561),(1623,8523269561548874842287),(1625,123323641973908741550309414),(1626,103916131229862),(1627,10551947481162623344671),(1631,1103503417291497651),(1632,1089992620355592376),(1633,131956428775520),(1634,927794855592730641),(1637,10551960991960700018710),(1638,16617053857906804222867422093791944710),(1639,68915413320611903885770907),(1640,7158165463545855164550),(1641,79171347521552),(1642,1080925485300686875),(1643,1080949679992332315),(1644,4722789871266356781078),(1648,132506655064248),(1649,1932094270001618958),(1650,15571148995),(1651,4722803383716654194714),(1653,86871888846983),(1654,6863008500583537827867),(1655,355821206282387470),(1656,7969948305780215570611),(1657,123159127523403),(1658,131955220652110),(1660,1080962878159519856),(1661,132506721951920),(1662,7114334301),(1663,1094507216105832629),(1664,133606233538741),(1665,104576031436796394391986205),(1666,16309346487),(1668,1026919682966642856),(1669,108203104088588605979025455),(1670,1900697),(1671,34156102417216046910119953),(1673,1085492316847087784),(1674,8782877617357913236536398184661006),(1675,98967590600794),(1676,91281500277175285891588110),(1677,1080966172666880043),(1679,1080963428250927248),(1680,7600896314764337471503),(1681,8855364976073895190575),(1682,10551893426970099425297),(1683,103916198338713),(1686,6862837345655286128655),(1689,72846488427326089177825432),(1690,8929075414271926919334),(1691,114856808228357050339016764),(1692,264947581558443103175456276494),(1693,828761299496566952),(1698,1080992019110371496),(1699,9003092098339231432872),(1701,133056410804390),(1702,8117396149881932038292),(1705,123160135106769),(1706,1049465720864563350),(1707,1974441),(1708,133056477716630),(1709,8929151952371149709393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577461,get4 s2577461 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577461 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9d413b82111771 0x13c628a853c8423 0x2ee641f84ef0f1d 0x1e363c684ef1079) (w 0xc0a594c0071651 0x29c5e24c1f9756 0x1a0c27787ac978b 0x2e145a9870c987b)) (q (w 0x1e4a621c1a311c2 0x250a636c84309de 0x1f2c3fc872b18aa 0x1dea4a1c4ef1082) (w 0x10323bdc7cb09de 0x16420947cb82c6 0x117c24587ca98e7 0x19cc3fc47cb8082))) (q (q (w 0x6ac55784ef1286 0x250e3bd80410346 0x122c0088c730f95 0x44020845f02c6) (w 0x122446389bc8f97 0x27c4a148c78022 0x9dc4a14aaf8606 0x139424085bb05f6)) (q (w 0xe4426e8aaf00c2 0x15c463848d0a12 0x1f2c2f080110082 0x59408c8c3d0f1a) (w 0x3a463c11f0606 0x1722483cbeb120e 0x252c48345c98576 0x2892557c78d1286)))) (q (q (q (w 0x17245574c7f8b8a 0x58c4de848d0816 0x1b0c3e588c70862 0x44636878d0bc2) (w 0x46408f8303187a 0x31b22e4c1650082 0x117c4d647cb9286 0x277a463c43102c6)) (q (w 0x23f24a1c041094a 0x16e41c388ff07a2 0x1f2a47ec91b08be 0x26b41e88411013e) (w 0x17844a18c3d11fa 0x246c0b2878d118e 0x2eac02085c9135e 0x115451045c9983e))) (q (q (w 0x13bc3c847cb8712 0x13bc39548c79082 0x250e2518af091fb 0x277e42284ef0f29) (w 0x28861b5836d0819 0x30f23b6c1a30ed9 0x30da557c011002a 0x23f6636828311fa)) (q (w 0x15bc364853f137d 0x105c1c488c70a1a 0x11e42e58a27091a 0x12945128ae50902) (w 0x31b43c689df1286 0x1042f98bb90606 0x11422e4cbab0b92 0x12940204451876a))))) (q (q (q (q (w 0x13942408bc09287 0x269c4fa855509ba 0x10421e8165155e 0x1b044a44c898f1a) (w 0x3f264bca55170a 0x16bc55e40fd862e 0x28ac2c98a5500ca 0x10f44fa8c890706)) (q (w 0x17244a189a70f1a 0x148c2c643178082 0x1ef45204abd8a42 0x270c4db841111fe) (w 0x2af44a189a7091e 0xc5c08f8bed135e 0x1042e48165087a 0x17264758176862f))) (q (q (w 0xe7218bc3170605 0x2eac18b47bd8766 0x1f4c0df8990862f 0x129447fc39715d6) (w 0xe5c209836d00b2 0xc5c0b2804111e2 0x30ac2ed4943983e 0x255424885151492)) (q (w 0x292c1cb8aaf137a 0x10c418b852702ca 0x290602089430606 0x58c4de845f1491) (w 0x149c0b28a4b155e 0x250c1818431062e 0x5965d58a410082 0x2d5a18bc1a90245)))) (q (q (q (w 0x14344b749438352 0x2eae06f8b569483 0x5943be84ef0fc5 0x1fe4277877e983f) (w 0xb4096812289df 0x2bac4c884910bb6 0xc0c0b2839712aa 0x1dea096c041094a)) (q (w 0x1e340eb81e10422 0xc144c685e3183e 0x102c364853f0bbe 0x26b424681010712) (w 0x19ac28684790b96 0x14542b7812d1772 0x307c4ef85f3118e 0x31b42188417076a))) (q (q (w 0x1e342528c6102c6 0x289c4d383030082 0x4b61818041094a 0x1232364c00b155d) (w 0x289c020498d88f2 0x1f0c1e888fe955f 0x292463f4c2b91e2 0x10c40b189bd08be)) (q (w 0x104557843d086e 0x4b4364878d0606 0x2abe2528c60825b 0x1f0e47883e70f85) (w 0x27c1348c291879 0xba427782630ef6 0x25ac24785a3055e 0x11540378279120a)))))) (q (q (q (q (q (w 0x10442c986d10d96 0xfc416d852b12de 0xe1c2e6838907ce 0x16f45d68481150e) (w 0x227c60f83050bb6 0x14fc4ef850d0606 0x1e3436484a5157e 0x98a174c041025a)) (q (w 0xe1c03783f112da 0x123c4e184770822 0x241433482f10202 0x4b40f0852d0da2) (w 0x1b2460f878d0606 0x2c5a2d1c041094a 0xc0c096893b0af2 0x168c365c77b0082))) (q (q (w 0x2ee44ef850d05d2 0x2afc517853f118e 0x227c615812d0f1a 0xc0c3648041094a) (w 0x305433542e982ca 0x4b43c682e90b47 0x104252889f1856 0x1b2a174c3030d92)) (q (w 0xe24037827918a6 0xfc44e284110b26 0x14fc5dc8c1f07ce 0x4b43c689f5145e) (w 0x104252889f1856 0xfc60b283030d92 0x59422f848110e9 0x1b2e02084a5025a)))) (q (q (q (w 0x78413181ab11f9 0x25e243acc1f0082 0x177c37a81c9051a 0x5dc27946f58bc2) (w 0x25fc305804f0792 0x85c2b385690a2e 0x7740f282a9046e 0x7f400982710362)) (q (w 0xc741ae82f105de 0x178427786f5060a 0x324231848f0202 0x21d43bd809f187a) (w 0x241431c86690db6 0x171c2f487090e02 0x19ac037856f0b7a 0xf9c1f8841118da))) (q (q (w 0x1b0c17486cb070e 0x17cc44f8c2b1772 0x307c261816509ea 0x129426e830307ee) (w 0x104096878d0d92 0x67c5a94177918e 0x67c44f8122833f 0x5dc5788b0b135e)) (q (w 0x1294181812d02ca 0x292433541658082 0x10dc0b184770902 0x1b242528165087a) (w 0x10409683030f1a 0x22b2020c0410332 0x45c584412d80fa 0x4ac078803882cb))))) (q (q (q (q (w 0x2b7418440398252 0x5de5108b068257 0x152c29c820b1749 0x117c521419f98b2) (w 0x259a174c4a511de 0x12042dd43038556 0x292451243f188ee 0x12941dc84770902)) (q (w 0x13ce1168a8289df 0x12322f9c3d30829 0x28c0c4460b875e 0x10444446c9823a) (w 0x1d844c587ee8d97 0x1e944fb46db8fda 0x54e0a988408deb 0x2424494877b897a))) (q (q (w 0x2eec2c9478d8082 0x164c1ae85da90eb 0x139450f8a2b0b5a 0x2d4c55e82e914d2) (w 0x17dc3d248898a0a 0x200c3b1880514a6 0x1043bf87f90fee 0xac01384908f4b)) (q (w 0x2ce2456c1ab0156 0x1dc2463c56f0bee 0xd0c3b3876913ee 0x18c447489290656) (w 0x23f60208c550592 0x1e443ad88c70f25 0x231e02087870f0a 0x9cc080821711f9)))) (q (q (q (w 0x177c231835d091e 0x25cc4dd8c190372 0x234437e49678bc2 0x33bc42b88410ee2) (w 0x77c0ec8219043a 0x98c1f78d19117e 0x23d431888e918aa 0x8660208c570c6a)) (q (w 0x99447e82eb0659 0x23a447a82191532 0x1b6c62b86310c6a 0x31544b381610c8e) (w 0x6ac02085e1118e 0x2b9c3a14161915a 0x1c9435881a70c72 0x4f468789f10433))) (q (q (w 0x1fdc4018763100a 0x5843bf87db0ff2 0x17840cc84c31112 0xa4c11741618082) (w 0x28ac0308593048a 0x6a45ab847709ca 0x8762f0800d0a0a 0x12441498bb71729)) (q (w 0x6a40d58123015e 0x27d410e800d000a 0x5840cc8505157a 0x1e3425e8672843b) (w 0x1dea339c0411252 0x19c444886af0e02 0x1c6a36dc0410656 0x1b6c1a1876700f6))))))) (q (q (q (q (q (q (w 0x85c339863118ae 0x115423b84e500c2 0x130c0d481ab16ae 0x231c62a800d0bc2) (w 0x11545ab40618082 0x315c31881a90ce6 0x231c62a806100de 0x186020800d0986)) (q (w 0x343c529813d0431 0x1fdc4018763100a 0x1843bf87db0ff2 0x6642f08161043a) (w 0x16bc62140618082 0x1844448d0514aa 0x1ec39540618346 0x2f940208cd90e2a))) (q (q (w 0x53425e41618082 0x28fc6a942198082 0x1aa453882d0843b 0x19ce02083c5124a) (w 0x22c236dc14d17f9 0x1d742ed477b8082 0x2e4c23b85ad09be 0x2af44fa806114d2)) (q (w 0x13840d08061043a 0x19cc51e421d80c2 0x2a0442146738082 0x1aa422a82188ebb) (w 0x13f408086b7091e 0x1aa602085f90196 0x1e1441485f90db5 0x36236dc0411056)))) (q (q (q (w 0x32dc2b4806f13ae 0x18e4452872d1176 0x53435886ad0f72 0x317c3c4856f012e) (w 0x1044278839109a 0x19cc0d08b328f1b 0x130c3ae84e10986 0x1aa23aec0410bf2)) (q (w 0x1e444208869083e 0x63436d878d0eba 0x18410e84e10986 0x1c942108672843b) (w 0x1fe427084c30342 0x1fec2fc88030fee 0x1862f0821d00c2 0x1040a183430ded))) (q (q (w 0x140c030421d878a 0x2432354c90d0ce7 0x328c35845038a06 0x68404b814d0e5a) (w 0x20ac4268c5f0f12 0x130c33984e11072 0x17e444646738d52 0x125426186a98082)) (q (w 0x13ea339c0610ce6 0x1fec2fc84ed124e 0xa8c392807b094a 0x21c424a84c3129e) (w 0x200c3fc83c50ffe 0x1843fb85030efe 0x1b6e02086730bc2 0x1ffc25184db0f49))))) (q (q (q (q (w 0x1ec0d087248947 0x128c27087fb0d8a 0x140c3bf86db100a 0x1fe43fb8803078a) (w 0x130c03084950ce6 0x129426f40618bc2 0x1841bd837918c2 0x87610f821c80c3)) (q (w 0x128e1be837f09bd 0x137e02081e10dbd 0x21321f5c3eb0f69 0x1c8a270c82b0dea) (w 0x10427045038342 0x19ce0d0872c89c3 0x53431e8639149e 0x268c13846c58082))) (q (q (w 0x1b7e07086fe8db7 0x1e4a335c3b90cd5 0x4243b046f596aa 0x1bfe020870a8def) (w 0x5a385ca77109d 0x107c421475d80fa 0x104446478d9052 0x1ed61e289ea8f4b)) (q (w 0x1ee641c8cb70f11 0x147c0e685211559 0xa5614a827490e3 0x222602088fb02f5) (w 0x22363c2841f0f25 0x1cda27dc04109f5 0x2a6a37bcb150dee 0x1fe43b1877f1916)))) (q (q (q (w 0x23842ab8c1a9123 0x1d9c38f8784915b 0x1e4c66b84669163 0x17a2233c04110d2) (w 0x17a667a88350bee 0x137a463c07b08cd 0x78439148fd8116 0x1084522490d8e5e)) (q (w 0x1c4e3898b56924f 0x249a327c0410c9d 0x10469c49278082 0x259e2fc882a929f) (w 0x25b61cd81f30a79 0x1ed63c887b50f25 0x25be0ac81570f51 0xa124bcc22d0375))) (q (q (w 0x11ec50f42858cae 0x31c43c7465788ee 0x7843f7498b83c2 0x23f43c949af90ca) (w 0x20aa47ec8650fde 0x17e466149c58f4a 0x277e240866a93af 0x13a456981010fa9)) (q (w 0x1c42274c041083e 0x23ec66547118082 0x7843eac1090082 0x27d63c888630eaa) (w 0x1e424f0c04113c1 0xf144934a2b96e2 0xf1437d84ba924f 0x195c5bd46fb8082)))))) (q (q (q (q (q (w 0x5ea32bc061143e 0x1040bf417b8082 0x13fe02084fe82ff 0x5e20bec04102f9) (w 0x10445c41798082 0x12fe02084be9173 0x12ea25ec0410979 0x10427e44bb8082)) (q (w 0x130602084c089fb 0x1012201c0410805 0x10420044058082 0x101e02084068803) (w 0x251238ac0410e29 0x1044fc49458082 0x183e020860e93f3 0x282231ec0410c79))) (q (q (w 0x1042fa4a098082 0xf3e02083ce8beb 0x198a50bc041142d 0x10450646638082) (w 0x1b8e02086e2941b 0x36246dc04111b5 0x1043e040d98082 0x223e020888e8f83)) (q (w 0x1f3a51ec04114cd 0x10453d47cf8082 0x226e020889a948b 0x2b9a533c04115a1) (w 0x1043874a718082 0x28560208a148e1f 0x320253bc0411905 0x1042b04a7b8082)))) (q (q (q (w 0xd0602083408ac3 0x51240bc041102d 0x10465241458082 0x266e020899a9503) (w 0x339a45ec0411179 0x10432c4a998082 0x29360208a4c8cb3 0x110a54dc0411a29)) (q (w 0x1041f744438082 0x10e020804287df 0x2a9215ac0410569 0x1043134aa58082) (w 0x13b602084ec8c4f 0x1902164c0410591 0x1044b146418082 0x282e0208a0a92c7))) (q (q (w 0x3362556c041158d 0x1046654ac78082 0x1060208b9c95a3 0x1dea573c027185d) (w 0x18e40bd4b0999c6 0x102425f81010d62 0x362204c3bf15c6 0x7844cf86b19276)) (q (w 0x2f042ed87f10632 0x75c2ab83870902 0x2c5431986cd0a5e 0x2afc29f841100de) (w 0x4f4204840d0712 0x6643ca84db0eea 0x219c21e84c3108a 0x24ee43088271582))))) (q (q (q (q (w 0x7840068c970fe1 0xfac14987d90152 0x1b3429781d71276 0xe240378b150c66) (w 0x227c204840d0822 0x66429f8795027a 0x2b0455f88670356 0x136c3ba84c3087a)) (q (w 0x12944308827108a 0x24ee0cc87948813 0x102621e8409144d 0x102620484b11539) (w 0x289c54e8ac10cad 0x10244138861094a 0x2ce613980d8962f 0x176a555c3191555))) (q (q (w 0xd64257882717e6 0x287412a84090b1e 0x12bc5b68aab133e 0x209c4308b171392) (w 0x2db4555899f0532 0x218458b89c9095e 0x2d7c0914b55904e 0x364521849108c2)) (q (w 0x12bc413886703c2 0xe2458883890fe2 0x1a5c178840503ae 0x5fc319863511c6) (w 0x6643f887950212 0xa641af8aa9060a 0x111c5b68aab133e 0x272425781a90eb2)))) (q (q (q (w 0x20dc20b882710c2 0x111e58b8b550812 0x1cd4223807b1275 0x102441b8b17089a) (w 0xc743cb8b6c8813 0x34ea223c1cb0aae 0x278c2dd47978576 0x267e14980d89277)) (q (w 0x27ca43cc1e110f1 0x278e1dc862b0aaa 0xee463089c9144d 0x269c17449f3894a) (w 0x27cc1bf837b095e 0xd0c40042e98812 0x6644a149f38ede 0x4c00781d519a2))) (q (q (w 0x2dac5b683b90012 0x2620485db0b5a 0x2414c83eb1541 0x102417485db0b8a) (w 0x1b0c38985ba8013 0x139453485c508ee 0xee40cc81a30a0a 0xfac0048313063e)) (q (w 0x141617484090532 0xfc41c3835d07d5 0x141460180b103aa 0x278c5b683b90012) (w 0x129420482e916d6 0x75625285da8013 0x18d462886970805 0x7f2174c17f0c4e)))))))) (q (q (q (q (q (q (q (w 0x17945be44098052 0x192c47486dd064e 0x1416286821f117e 0x295451482db0e89) (w 0x2d5a2f2c3131116 0x7cc0558713801a 0x11e413882730332 0x2aac51c8ac901d6)) (q (w 0xfb459d844d137a 0x235c64f8ce50b2a 0x250e5e3854b09d6 0x247a4dec2270bc5) (w 0x31a458f89e397ee 0x7f40148273137a 0x250e5d28943178e 0x2814119831913c5))) (q (q (w 0x250c5ca8271137a 0x28124a1cbc7174a 0x9ca4dec31d0632 0x250a239c27108e6) (w 0x2f2a534c0090b32 0x14c53a4aa18246 0xd2c12b806d001a 0x113422085e3039e)) (q (w 0x242cc81a30b26 0x11e41bd8a4280a7 0x161c2838a1305be 0x1b60048599087a) (w 0x289c5438c6114b1 0xf4a12bc599073a 0x2d2216fc4110e26 0xb7c4d680a900aa)))) (q (q (q (w 0x269c0bb85e308ee 0x6a4004859904ae 0x33ac53a85e282ef 0x16542ea8177000e) (w 0xd7c0cc81ab00da 0x3164029857504aa 0x73c0e481a30a2a 0x2f1c31580090b32)) (q (w 0x3304284405394d2 0x95e61684bc80db 0xb7e0bd89ef18dd 0xdee1898b8f14a9) (w 0x195c4e1891f1631 0x2dbc0958007001a 0x152c23c84651392 0x6ac0cc85df0bb6))) (q (q (w 0x129454e83b918c2 0x2dbc1f584e48257 0x101462844e598c2 0x15d647a869704ca) (w 0x224463588bb04ad 0x85c2ba86350d5a 0x2c7c06c80530c8e 0x269c20b839d14d2)) (q (w 0x28e42728477144e 0x4ac18c835d181a 0x2a741c4845506f6 0x1294248848f0772) (w 0x16640d581a30332 0x7841c542578012 0x1043ad877d0686 0x179c25e404182f6))))) (q (q (q (q (w 0x18c447489290656 0x224410b8c6b0082 0x29a458f80d900a6 0x175c2ed858b0246) (w 0x11e45138a551472 0x38c232838508ee 0x68c0cc8455090e 0x242cc81ab0352)) (q (w 0x3162020c2570202 0x2a741ce888b0a2a 0x1664017848d088e 0xe2e12c84a50012) (w 0x7c41ce84a50919 0x29a41898aa91a6a 0xa4c5af8bc70c56 0x242cc838b01b2))) (q (q (w 0x29521c5c04104ae 0xa4c53484e50902 0x161e4d3843d157a 0x2a42088ae307a5) (w 0x161c2f28123001a 0x6a40cc802f088e 0x68c02082570356 0x242cc838b087a)) (q (w 0x3034521402f894a 0x179448f82e10b0e 0x111c189888b14aa 0x12940048599153a) (w 0x1f8c6538a768083 0x1fe409d83430082 0x203c3b4874b0f0e 0x6a40d18199005e)))) (q (q (q (w 0x29a406c402f8012 0xc141ae82f103c2 0x318441f8a430256 0x12940048599153a) (w 0x6643c387e30212 0x67a020c1a90e96 0x177c1ae85151286 0x5fa12bc4a50a96)) (q (w 0x10403d86670c26 0x242cc82571052 0x1f8c08481ab0e56 0x6a43a581990f0e) (w 0x5fc43f852e8083 0x1e40f083890a7e 0x269c06c8937157e 0x10421e889f0b0e))) (q (q (w 0x1e1c3f18109107e 0x68c0cc874b0e56 0x12941dc81ab0352 0x106004859904ae) (w 0x1b4247837116ad 0x6a40cc812b0222 0x3ac0bb406d894a 0xd741ac8d3307d6)) (q (w 0x161c4d3806d0632 0x68c0cc843d113e 0xee422381ab0352 0xbc12b84a5153a) (w 0x1bea036c0090b32 0x1d6c3c28791099a 0xf144fa87ec82ef 0xba631382e918a2)))))) (q (q (q (q (q (w 0xe242ba86350ded 0x5dc17481010922 0x2a8458f8053042e 0x118453480d90c8e) (w 0x2dbc182835d082e 0x195c22a812b144e 0x95c020806d1486 0x6ac0d481a30332)) (q (w 0x166454e83b918c2 0x278a020c4a50012 0x238436088ad00ca 0xee402083131116) (w 0x242cc84a5088e 0x17dc67c4041805e 0x1b618e831900a7 0x210a095c07b02fd))) (q (q (w 0x1e4c3998835118e 0x5fa0bbc5f70ee6 0x2aac483425780f2 0xdc6539840485d3) (w 0x21121c5c88509f9 0x126434045758992 0x26dc4d44587892e 0x47c24789c308ee)) (q (w 0xa0c65780d88baf 0x40409545e584f2 0xc345c685da8bcf 0x18e42f383008ccf) (w 0x1a7c32986ef03ae 0x14fc5f345e78116 0x11a44d245e78bce 0x13f41f085828ca7)))) (q (q (q (w 0xf8621286b70dca 0x177c2ed855514fd 0x106426384fc8d5b 0x123c16d8c0c8d83) (w 0x4ec0be46f785fe 0x1c4e08186088df7 0x1e443fcca102fd 0xc345c68bdc910b)) (q (w 0x22b631c863c9123 0x1962463c09b14c5 0xef401e4943842e 0xef610f8a16807b) (w 0x10524d4c09f0379 0x1a4420149ad95da 0x26de5a681888d23 0x2982355c6ab0981))) (q (q (w 0x1abc4fb49e39132 0x78415786f093eb 0x284e2a58ce48de3 0x293a378c50d0de1) (w 0x5a497c403125e 0x165250bc011002a 0x1aac45d4a598aaa 0x105c2014a61829a)) (q (w 0x18d426186970a12 0x29a61e2817d129e 0x1f6a539c07902f9 0x14962928801117a) (w 0x198a53fc8eb0655 0x1fe2550c6ff1282 0x17ca16fc2c905be 0x2af65748031000a))))) (q (q (q (q (w 0x17d2576c4170dfd 0x12c42ad4b118dd2 0x26164c28a08962f 0x252c0f38b950155) (w 0x2c7e09e8a709633 0x17d259dc43f0b25 0x132427d466d8cda 0x2d561e284ec969b)) (q (w 0x1fd44078b9b0d69 0x208c4058813103e 0xb743e34b6f802a 0x2dc618c8d008f8f) (w 0x283a5bec8a50be9 0x283e2b785f70d96 0x1026139840904e1 0x13f25c6c0e9058d))) (q (q (w 0x4f43314b8f885a 0x2e6e1c4889a9727 0x33825cec6990ef5 0x104a5d6cbdd0ef2) (w 0xf143364a35946a 0x2ee658089468cdb 0x1d825ddc3c50981 0x68c3be87231a4a)) (q (w 0x19e25e0c1990356 0x25c06984690096 0x643578a990f9e 0x198c3bd861302fa) (w 0x1bfc3d283a70276 0xf2e1eb83ca8f9f 0x4a2497c07b125d 0x34c066817b0c46)))) (q (q (q (w 0x135c37f40cd88ba 0x13bc1c341298bf2 0x217441183e70722 0x117666b879287cf) (w 0x104420983e7144d 0x6ac399807b106a 0x1bc20b81990f26 0x210c66b84be87cf)) (q (w 0x11ac0b544ef8986 0x13bc513446b81e6 0x81405d44ef882e 0x3cc44b8039006e) (w 0x5bc0b58345068e 0xe642d87bb1042 0x13ba05dcd1f06bd 0x5f431889290346))) (q (q (w 0x213c0cc879307ce 0xd141a3860482d7 0x1e4c66b816a82df 0x5ae42781a30332) (w 0x213c0d1819908b9 0x14240d18b52840b 0xd1642784b1082e 0xd1e51384a50cad)) (q (w 0x213c20b882307ee 0x2e4093445d868a 0x2e6079846b08d2 0x3bc2f886a102dd) (w 0x2594093855d0402 0xe9c1d5852f0a56 0x40405c83d50752 0x1664246848f0712))))))) (q (q (q (q (q (q (w 0x16f425e85a308aa 0x289c2528a250986 0x219422e83cb079a 0x217442d87bb1042) (w 0x1dcc0d58733082e 0xf5c0d487570346 0x2424494862902d6 0x18cc36686250c62)) (q (w 0x1e4c1f3820502fa 0x2e61a2884f0332 0x1074077c8f11069 0x105c07740f3882e) (w 0x3be05c816b077e 0x18c10080f1112d 0x126c01c8965024e 0xd401183750d4e))) (q (q (w 0x21b41e08457020e 0x130c4218061097a 0x3bc1fb83f9144e 0x1eec41080b901e6) (w 0x6ac399841710b6 0x6a43ab81a30ee6 0x18a40b583d7077e 0x18cc31286311252)) (q (w 0x8140be86350c3e 0x213c0cc879307ce 0x10bc1fb81768047 0x68c0d5873301e6) (w 0x6640b583d7077e 0xd6344869d109e 0xe65138b53068d 0x18e20b882307ee)))) (q (q (q (w 0x3342f8820102dd 0x210c28884bd0aba 0x130c2d185bd0b32 0x14ac51384a5144a) (w 0xea41d383a10a5e 0x18c217839f06e6 0x19f434e803510ca 0x1eec34686890cf6)) (q (w 0x1dcc20b885d10b6 0xf5c0d487570346 0x18c4484892902d6 0x8140be86330d9a) (w 0x213c0cc879307ce 0x210c1e48868806b 0x8e0b580350046 0x24a448485610655))) (q (q (w 0xd0c45d863111d2 0xd62f08869100a 0x24ba031ca7d0979 0x21a441a8b33078a) (w 0xb7417f40b98e66 0x79c42e8c0519f2 0xbd460540cd8696 0x3be06682270676)) (q (w 0x301467c830b05fd 0x79c42e80ef01e3 0x55c0ac86b281df 0x89c1898c3481e7) (w 0xa2413940cd819a 0x3343598055044e 0x217407881ef01de 0x93467c40cd83ce))))) (q (q (q (q (w 0x3be16e82711626 0x3442e88230db5 0x3360668a3a81e3 0x49e185830f19f1) (w 0x61c079805517e1 0x8440778ae70676 0x33417b82f910ba 0x1560938227039e)) (q (w 0x33408c81210d65 0x3ce08f80cc81df 0xadc077822d01e1 0x29b2078c05505fa) (w 0x294c29888350712 0x18c431989290d9a 0x21cc2448ae4824f 0x5e403d883514da))) (q (q (w 0x210c399850d024e 0xa44434813500ba 0xcec436877304d6 0x172c2e38c21177e) (w 0x302c5e78cf90692 0xbec0f881e710ca 0x3cc3c980f103ae 0x40402a80ef045a)) (q (w 0x178c02ac85d019a 0x3be5be856a819b 0x3c6421814d1009 0xca2079cc8b163d) (w 0x17dc3bd412791d6 0xca409d85c882d7 0x280402d8b1c82df 0xc3408d88c5014e)))) (q (q (q (w 0x351202dc1cb014e 0x46e44985d90396 0x5de2fb800910d9 0x21420bcc6910b05) (w 0x424563418798ee 0x84603c83ee840b 0x2852126c0791289 0x334216ec2ff054e)) (q (w 0x84c44342f58232 0x114a17cc8e105ee 0x308c0578c0d1492 0x2c44538c0b0222) (w 0xadc1608a5505f2 0x114a057c2f7129a 0x302c088848909e2 0xbec15b82c10162))) (q (q (w 0x2be05782f7129a 0x2bc17b8aa7110d 0xeec67840af8582 0xb04620855b06fe) (w 0xa2c05842f9856e 0xc2e15b8c0104e2 0x10a194c11f015d 0x2abc3d783458bf2)) (q (w 0xdce15f81bd0f32 0x9da1bac41f102d 0xca417d8373066a 0xcd623388428653) (w 0x9ba1b9c93f1095 0x25c2197c9a3065e 0x1e4c3ad84cd0dea 0x48419443a98f0e)))))) (q (q (q (q (q (w 0xc2e116830a8243 0xca665f84831799 0xadc1608bad0e0d 0x48417b894d0616) (w 0x141c4a8430b85f6 0xafc19743ab8826 0x253400882fb056e 0x47c057812105ee)) (q (w 0xcbe23c8464815f 0x210a1e0c0af01b1 0xf363c98869129e 0x1e24426894f1071) (w 0x1e221e6c3cd146e 0xf340458793146e 0x176c24a87a4879b 0x12544e289d7159e))) (q (q (w 0x130c65f83d58bb6 0xbdc1e0811f0202 0x3ea1f3c30b13ae 0x5c42ed813108fe) (w 0x4c615b82bf0652 0x2adc1c3898d0bb5 0x440ac813100d2 0x154c1ce83e7129a)) (q (w 0x310409080050ab2 0xca617b82b70582 0xf5460687790919 0xe7419489d712a6) (w 0x1408085530ab2 0xc2c1e0811f0242 0xb0415b82f71882 0x335c27489408653)))) (q (q (q (w 0x1e2444683a8873b 0xe743af83cc8753 0x18bc0bd439d8116 0x20a43b3813d0bd2) (w 0x16f44a983a9073a 0x14fc08084890bb6 0xe7628a8c410a7a 0xe740ac80670261)) (q (w 0xf9c19480b105f2 0x48417d82b70582 0xbdc4a6811f0616 0x114451340678782) (w 0x2534185835f1846 0x176c5e68383197e 0xbdc1608067094a 0x29e419785da80cf))) (q (q (w 0x19e19880668243 0x213a098cb7f0f11 0xbe2194cb3317c2 0xcc41af82131a96) (w 0x19c18582c11882 0x19e15b82f705f6 0x310217bc6630f11 0x2762185c3150aae)) (q (w 0xc5418583011876 0x19c15b82c10162 0xb060808714856f 0xc2e03788ad0df5) (w 0x249a18ac8ad1175 0x21bc126439d8992 0x1f4280424d8e5a 0xea63fd872d109a))))) (q (q (q (q (w 0x1daa16ec10105b9 0x20e4426882b043a 0xcd210ec9530ff6 0x20d43b987930116) (w 0xf061868cfe866b 0xaec2e3893b15b5 0x173c49d430d861a 0xf565098822879b)) (q (w 0x2fdc11389bd06bd 0x63453243e784e6 0x107624483aa87f3 0xa4420e871715c9) (w 0x3012217c1f104d6 0xc0417f8c0b03ce 0x27442d789d888a3 0xc4c18082ff17a2))) (q (q (w 0x6140b7878488a7 0xa9c17d826f00de 0xb243c2445d8202 0x17ac3848639023e) (w 0x11745c28bcf0b7a 0x1d9c19e824719ea 0xc4c1448b2f06be 0xb263fb84530202)) (q (w 0x1e1222ec1610fed 0x2efc148845d023e 0x79c5e78c4f05c2 0xb2422981010626) (w 0xeec278855a88bb 0x199c16d84890bb2 0x253414689a30f2e 0x2e14070880b0626)))) (q (q (q (w 0x2ccc065882888cb 0x6340d187851056 0x32d43fb83570342 0xb2422e846506be) (w 0xb2622981010626 0x117650281e71571 0x6b46128aaf0371 0x44e17d83130226)) (q (w 0x335c3b984cd0069 0x44a01ac7931086 0x9c44878099013e 0x1174597824712ea) (w 0x2ad44a686c3061a 0x44e189835f16be 0x34d45e782e11125 0xc4c55a835f0226))) (q (q (w 0x224c2e5842e8227 0xc4c4a681f1179e 0x119e1cb83aa88cb 0x24e423380271351) (w 0x38433382db0236 0xc4c2328b85172e 0x171c5f5411b8522 0x1e5c5c28bcf04d6)) (q (w 0x44c14682890236 0xc4c4a684530592 0x14d420e88e08227 0x7141c383d1082a) (w 0x46e0168313129a 0x7161b5836d0829 0xb2620a83e50825 0x16ac1c981190235))))))))) (q (q (q (q (q (q (q (q (w 0x24ea08dc1c50b8a 0x46c52a85d90a66 0xeaa08dc2fb0626 0xc4c52a85d90a6a) (w 0xeae23e88a28727 0x14d4164874f070d 0xeac47083e58aa2 0x82c60482970726)) (q (w 0xb4189894d14be 0x21ba20ec1c505f6 0x2952229c1950332 0x7144a688e107ca) (w 0x46c2e643e58626 0xf940d584af0726 0x253401681ed1812 0x2cdc063411b8626))) (q (q (w 0x10c08d8789049a 0xd7c12981c503ae 0x30241f2812f007a 0xc4c20e8101129a) (w 0xf606c802d03da 0xf40ca83ab0725 0xf6189894d07ca 0x1ccc2e680790069)) (q (w 0x6ac25787930726 0xf9401e884f0332 0x25340f68c0906aa 0xd7c01680d90086) (w 0xd5a01ac313083a 0xd451481c916b2 0x10c189841d06be 0xe4a01ac2fb01b2)))) (q (q (q (w 0x14d430b403d958a 0xc4c4a68a550bb2 0x10ec49540c7838a 0xc4c4a680c70b96) (w 0x72c0fd803d038a 0xbda01ac02d006a 0x2f4c3fd876b0276 0x2cc0d081950356)) (q (w 0x31e08f8788807b 0x40406c884f049a 0x28a40e483570346 0x3640218313086a) (w 0x1e2208dc2fb03ae 0x936427886f128a 0x7544788b771491 0x4402c824d094a))) (q (q (w 0xc4c4a681850152 0x1bc01681d70202 0x2d84170811a84a7 0x10c1898253086a) (w 0x1eba08dc2fb01b2 0x36402181ab0232 0xd408d8091005a 0x404021803c806b)) (q (w 0x24609389f8807b 0x75208cc0790e29 0x46e07083131292 0x31a093c9531355) (w 0x21bc426821f110a 0x46c3fd872d109e 0xf45c281010086 0x2e2a01ac0d9006a))))) (q (q (q (q (w 0xe4e01a803d894a 0x20e41a181431429 0x6341d5c0430ed6 0xc4c01a82ff054e) (w 0x36402183930ff6 0xa9c0d083aa87cb 0x1fec189803505fe 0xeae06c80430726)) (q (w 0x21bc03c864f04c5 0xf943c483ab0e5a 0xc040eb8393109e 0x3640218313006a) (w 0xfbc10f8832806b 0x6643c288f90c8e 0x10c41587f70346 0x44c06c80351a46))) (q (q (w 0xeae1708be88727 0xd441581ab0725 0xd608980d90086 0x44e01a81ab13ad) (w 0x82c1af81a306ad 0xe4e18781c90396 0x2aa410985af0bb1 0x2e5c0e481a306ae)) (q (w 0x275c1c98b850396 0x20d2187c30f006a 0x255c43443938bee 0x1e40be863111d2) (w 0x28321f2c73301b2 0x21a44218631099a 0x2d8403785bd02fa 0xd7c55a8b7512ea)))) (q (q (q (w 0x240c1a183e50512 0x68c0cc87730f26 0x275c41188050626 0x2f3c2e380cc87cb) (w 0x40404840cd8626 0xc4c5c28301054e 0x1c1429a89fe87df 0x2b1452a85d916c2)) (q (w 0x25343c983ef019a 0x68c3b988230626 0x275c1f28cf90332 0x44c01a8835100a) (w 0xeec38640cd861e 0xaec5b58b71170a 0xc3e25286668227 0xd601a85f70199))) (q (q (w 0x3360c284890825 0x1e2403c85051099 0x1cb43fd88511096 0x162c01780cd0bf2) (w 0xaec55482790546 0x29545ee82a7196a 0xc0407089490bb2 0xbe01a8313170a)) (q (w 0xd5412a811f1a65 0xa641af812f0777 0x252452a802f1a76 0xc4c5c2830101c2) (w 0xeec554402f806a 0x4bc1898d3b0532 0xeee070894914aa 0x46c39681190f11)))))) (q (q (q (q (q (w 0x2aa4151858b019a 0x29542ec83bb196a 0xc0407081011292 0xbc0218313170a) (w 0x162c25b402f806a 0xaec16d831117ba 0x33618982fb0572 0x2c0408f8489126d)) (q (w 0x2f742e58313129a 0x297c01683d51116 0x15ec15180cd05fe 0x2f7451440cd8626) (w 0x33455482d705c2 0x287460440cd8626 0x46617f8a29005a 0x164c5c884331579))) (q (q (w 0x34ec36b825515d2 0xc4c4a68aa90232 0x46c14c83608237 0xbc0668313129a) (w 0xd46ab803501b2 0x33609d8210805f 0x18c447489571065 0x1e1447c86470df6)) (q (w 0x6ac0d181990ece 0x46e01787f701b2 0x46c41589670085 0x139a017c0d9005e) (w 0x1d9c2c9806f082e 0x2814597825512ea 0x2f1c41485e3061a 0x2ad43618aa91056)))) (q (q (q (w 0xbc14989670626 0xb74331411b806a 0x2f7c12388c68423 0x178c1868a6b140a) (w 0x2f1c361811b0f0a 0xc4c55a8aa91016 0x2e9401a802f0526 0x46e01a802f0526)) (q (w 0xbc14983ab1551 0x178a15cc11b006a 0x27242838a550b8a 0xae450282550b26) (w 0x2f1c55481a301fe 0x202c01a802f0526 0x2f5c0d6411b8236 0x2954097848917ea))) (q (q (w 0xb841a982ff00b6 0x2ad448f816d0f8e 0x139a02dc2930626 0x1e0c3d686b50bf2) (w 0xae625580151026 0x5440981290d69 0x29542f185c51602 0x34cc20b84330572)) (q (w 0x1bc04f80a50b26 0x91c4ba8255121e 0x2f1c02d8a05165e 0x16e1498313123e) (w 0x16c0e581c908b9 0x178a02dc293178e 0xb843618a55079a 0x95407f8a0502da))))) (q (q (q (q (w 0x10f464e81a30b26 0xc4c48f8ab500b6 0xbc1498bc70236 0x2a9c17c402f806a) (w 0xc4c5548435133a 0xbf410789be806b 0xd2c198834918ce 0x24aa02dc5e10626)) (q (w 0x29615280c1018a 0xcec29a84e30371 0x9144df8253186a 0x7d405281cf052e) (w 0xd418982fd05fe 0x3552052caa9154e 0xafc6ac83010242 0x16c01a80a500ce))) (q (q (w 0x10c409882b0bc2 0xbc18989d701b2 0x15bc264870e814b 0xbdc21788331052) (w 0x99c19d81350302 0xd245df81130b96 0x7bc0f885bd1812 0x40417e81e7179e)) (q (w 0x1546058451056e 0x275c189894d014a 0x129461840a5805e 0x44c2e58267186a) (w 0x7c46048349177e 0xbf40f38bcf03de 0x2534605845100ce 0x14d438640ff8626)))) (q (q (q (w 0x2d0403382fd0237 0x177c52a86f7091a 0xc4c61984a50242 0xc02052c02f014a) (w 0xc4c033cb8500ce 0xbc2f080a4848b 0x94e2f0802e814b 0x247c52f85151461)) (q (w 0x20bc6048349177e 0xadc61382ff04a6 0xc4c4a6824517f2 0x1652017c0a5005e) (w 0x148c07540a58aae 0x94e0ae8be281d7 0x258a15cc3810c55 0x8a446342bf8bf2))) (q (q (w 0xbde2fd8b8e85bb 0x1f4a17cc5f91699 0x17ec1f0430d98c2 0xe066308a1e8623) (w 0x31fa1d5c3b9157d 0x12b407e43bb86fe 0xf361b786ac81fb 0xad21eac3931a6d)) (q (w 0x17e450542b58bee 0xaee15d893a87c3 0x168a1f2c3b915c9 0x318432b441d8772) (w 0xeee1c283ba885f 0x2ab221ac0e11191 0x171c15d44658bf6 0x119e1468b188577))))))) (q (q (q (q (q (q (w 0x362235caf10bad 0x152c566447d8116 0x120e580859488ff 0xe5c00288a30619) (w 0x126e59689910a52 0x1e22257c5b10919 0x4ec53f44b18356 0xd8417e44b78df6)) (q (w 0xbf6189894d1a76 0x288a08dc3b30235 0x5f225ec20f094a 0x2cf439944e399ae) (w 0x6643c9802f0356 0x66466a879289d3 0x33e2277c5f713ae 0x2e0c5548349097a))) (q (q (w 0x75c06c826304f2 0x1446189806700aa 0x2194296856310d1 0x8c017840303e2) (w 0x362299c1d70bf2 0x177c29f85331a36 0xd0c1f7832b094a 0x1a5c2778511100a)) (q (w 0x18d447486cd11ea 0x1ec27486310c66 0x6640d587930e66 0x5a4189802f13ae) (w 0x17dc3b941698bee 0x1dcc0d189d687df 0x1c0a0b4c1690bee 0xedc1f2855b0226)))) (q (q (q (w 0x177c01783f71712 0xb0401e44ef8626 0x1446017807b0583 0x4ec108c3430421) (w 0xc4c288871b0a67 0x14460b481ab0346 0xfdc28887830071 0x6ac0d184a509de)) (q (w 0xb0201cc02f0332 0x1c943bf807b02d2 0x6ac0cc802f0072 0x1e4c48182108073) (w 0x5a41898773100a 0x1e1a108c1a30332 0x1d6c1a185ed099a 0x1b9c31c89090256))) (q (q (w 0x16f429f869f0dde 0x29542ef85e50202 0xbc2528c61007a 0x68c0cc81690626) (w 0x362160c2110072 0x179421181690bce 0xe418982110fea 0x84601781990efe)) (q (w 0x2ad4070830f1345 0x8440f88c3913a2 0xc4c4a682c10fea 0x14cc5e940398072) (w 0xc4c01c871b0e4a 0x6ac0cc84f502d2 0x135439540398346 0x1c84323802f0e62))))) (q (q (q (q (w 0xbc1fb871b17a6 0x68c0d5819909ea 0xc4c01c806703e2 0x23845628bfa8423) (w 0xc4c03381f10bb2 0x1b9434f84e88583 0x98c32886490c26 0x8440eb81a302d2)) (q (w 0x36432382c10a7e 0xc4c01c806703e2 0xbc1fb81990356 0x2aa41a482fc8423) (w 0x9e410842c19706 0xe403381ed0582 0x3fc01a42118626 0xb0207fc2110072))) (q (q (w 0x19c07f835b097a 0x54201cc3130072 0x124a07fc72d10de 0x28a447385b305f6) (w 0x2d840e781c911ba 0x1e5c4ec41518626 0xd5a108c3131452 0x1e242f087fb0d8a)) (q (w 0x237455487af14d6 0x8440e5820b03d6 0x10c189802f02a2 0x20e40b480391586) (w 0x5a401c8ac30086 0x42c0808ace82a3 0xc4c01781510602 0x5a456180431026)))) (q (q (q (w 0x4b433941518072 0x22c0b7876b109a 0xa9c3fd81010f12 0x2e1412283010216) (w 0x204c4278313005e 0xe40b48ac30086 0x356408d84928217 0xc4c51982fb0586)) (q (w 0x42c0fa87af184a 0xc4c561804302a2 0x25ca085c03902d2 0x91449c8a891722) (w 0xc4c0f88c3913a2 0xb6c6a386668237 0x46c1898893160a 0x4b61228b850216))) (q (q (w 0x26840a8c9c11551 0x914189894d1722 0x42c08d812d0226 0x546122815083d7) (w 0x1ad20fac289169d 0x61446d80ab0342 0x107c2b781f502a2 0x1ebc3d086b30d7e)) (q (w 0x4b408981eb19a2 0x2e14122830101c2 0x46c189802f07ee 0xbd2096c10b0072) (w 0x2cbc2d782ff16de 0xb04170845d11ba 0xfdc4a6826b1552 0x2d840f781e7005e)))))) (q (q (q (q (q (w 0xe408d8313025a 0x25d455441518216 0x79c08982fd0512 0x544085811b025a) (w 0x1f0424a83e48227 0x1afc00b83770ade 0x30940dc87af0d66 0x172c1af82790522)) (q (w 0x44c46e89d905c2 0xe408d831316c2 0x42e085812d03de 0xc044918b8716c1) (w 0xbc1fb811f05fe 0x44e08580050626 0x20e462f814d125d 0x2f843c4884d07ee))) (q (q (w 0xe4427872d0ff6 0x46e089802f07ee 0x40424a837b1245 0x18e435b812b119e) (w 0xbc1fb869b124a 0x248c5c38bd0825b 0xc4c01783f705fe 0x1be20a8c10b000a)) (q (w 0x125467e85df0a7e 0x1ba435b88cf05ee 0x4040bf863510ee 0x10c561831302a2) (w 0x1ec01c81690236 0x3c405c41eb805e 0xbc08d83f71086 0x4040a840b983d6)))) (q (q (q (w 0x2ccc05c872b0196 0x10c561802f07ee 0x2e601c81690236 0x2e40b48b7f0dfd) (w 0xfdc08d8b330226 0xf143fc40b9805e 0x1409689771006 0x1ec402811b0216)) (q (w 0x2e43bf802f0e4a 0x40444e40b98226 0x10c32388dd049a 0xbc1fb8ac3158a) (w 0x42c002803902d2 0x2e40338b6103ae 0x1c2c4b840cb8626 0x177c29f8a3717c2))) (q (q (w 0x9e40d68953025e 0x79c17e82c11842 0x8b402a84511816 0xfdc085894d0196) (w 0x2d842de8039005e 0x15618980b900ce 0x79c19d835b0581 0x19c48c822d015e)) (q (w 0x2be085815d0626 0x2bc56285e111b9 0x2e40338b6100aa 0x10c02d40558626) (w 0xe40b48ac3006a 0x79c14882c0806b 0x1541898067006a 0x79c1708906806b))))) (q (q (q (q (w 0x42c047894d16c2 0x15418982911552 0x9bc114835680b7 0x2aa40d0805b196a) (w 0x1540858291011e 0x2443b5405b806a 0xa9c08081a117a6 0xc4c5c28301032a)) (q (w 0xe52048c7fb0166 0x281c0e581c90342 0x2b0c021809103f6 0x5a402a803500b6) (w 0xd608580050072 0x2d8a02ac2450121 0x213c02a805b90de 0xbc1fb8ac30086))) (q (q (w 0x246122803902d2 0x1e5c333848909e1 0x2ad45b282891346 0x25345c283010122) (w 0x42c00680110626 0xfdc02d4091806a 0x2b0c021884f005e 0x5a401a809103e2)) (q (w 0x16742e1405b8072 0x26ac2f5813f09b2 0x24244ab844b0cba 0x2be1a188e90dba) (w 0x994229808b0f11 0x87c057864b04be 0x6843b5870b109a 0x75c17387fb00b6)))) (q (q (q (w 0x2b0c021884f005e 0x5a401a809103e2 0x135441c405b8072 0x10c426802f0116) (w 0xe40b481f11586 0x5e2057c0350122 0x1cb45f08c5f00fa 0x213c01783f7032a)) (q (w 0x2b0c021884d0e16 0x9e401c816903e2 0xd404881ed0582 0x2f844d840b980b6) (w 0x1dac32481a10dca 0x1e2404580af04c6 0xb0442682790172 0x2b0c021884f00b6))) (q (q (w 0x2440eb81ed03e2 0xfdc0b48039006a 0x9e45664035805e 0x2ba408f87890b6e) (w 0x75c613802f04b2 0xadc17f810100ce 0xc4c4a6803517f2 0xa4c607891e8073)) (q (w 0xc4c0338035129a 0x2b0c1a280388087 0x287423f40398086 0x1f1c5d281188087) (w 0x253417f802d15d2 0x16e1898aa9006a 0x1e243fd808b0a01 0xa9c1d4884d032a)))))))) (q (q (q (q (q (q (w 0xcf412c802f00b6 0xe40eb83451552 0x1dac63d86fc80b7 0xbc41c87b9031a) (w 0x19e01c87fb0626 0x222c1e0848917b5 0xc4c17f8a5f00ca 0xd414c829f05fa)) (q (w 0x23a4309806680cb 0x1f4131864b0ca2 0x9e40eb802f0e5a 0xd1402d80350546) (w 0xa6414f879680b7 0x31a033c0350626 0x112c338861315a2 0xa9c0338aa9067a))) (q (q (w 0xc4c1808101170a 0xd1402d80390ff6 0x14143274067805e 0x224413c884b117e) (w 0x34d45cb885106be 0x2e14153831300ce 0x1cb403e80390ff6 0xd1402d803500aa)) (q (w 0x1561a2884d005e 0x1b4431c89f9018d 0xaec42883730a5a 0x1dac29f8a550202) (w 0x1f1c17082ff03ae 0x247c0b68cb506a6 0x2ad4361884b0ff6 0x15406c80350526)))) (q (q (q (w 0x178a02dc3130072 0xbfc033c1b90586 0x2e44409818505ba 0xbf44ba824704e2) (w 0xc4c48f8ba500b6 0xe402a80d90526 0x3f40d64091806a 0x9451f8091015f)) (q (w 0x25d412a85930186 0x2e9402d82fd165e 0xa4c48f802f07ee 0xc4c01a805501b2) (w 0x9451f80ae80b7 0x25d412a85930186 0xbc1fb81c9165e 0x15406c8293123e))) (q (q (w 0x1ad2012c0350626 0x21dc35b8c25057e 0x15406c86b902fe 0x4045c8806f00b6) (w 0x6b4047831305fe 0xbfc52a8495025e 0x247c1ab816d05c2 0xc4c01c805501b2)) (q (w 0xbf2047c025006a 0x23c0d0835308ce 0x247c01783f71722 0xc4c01a805501b2) (w 0x254c3d2408f804a 0xd4c1708a55092a 0x9cc4a58c4d0bf2 0x247c4a68025011e))))) (q (q (q (q (w 0xd402a80d90526 0x31e2012c05b0626 0x9cc4ba8c4d02da 0x6344be891f129a) (w 0x15406c8293004a 0x16e01a83130072 0x2a34227837900cd 0x5b417e82550b26)) (q (w 0x61404d82ff0602 0x6344be805b1722 0xa4c48f8025032a 0xfdc01c805501b2) (w 0x9601a8313005e 0xd1c52184410799 0x6640558011094a 0xa4c0d582b9156a))) (q (q (w 0xd44a6802f07ee 0xe61898b91004a 0x15601a829300c9 0xa6417e82fb061d) (w 0x15401a8025053e 0x16c15b803c80b7 0xc4c4a6829900aa 0x298a01ec035004a)) (q (w 0x2aa412380350072 0x2fe415b4039807a 0x15601a8313129a 0x16e252842f144d) (w 0xbc1fb85970aaa 0x68c02a835704aa 0x9401e8aa905ae 0x252452a402f806a)))) (q (q (q (w 0x1d14161802f0a0e 0xd5c01c831312fa 0x2aa416b81a300aa 0x287401a8025007a) (w 0xd416b805506ae 0xf455480250346 0x1565f38024805f 0x155c17e82e103a9)) (q (w 0x2aa4012803500aa 0x28a2012c313007a 0x10c01281c90072 0xd401e8aa9005e) (w 0x7c429e40258626 0x1d2c08487e2805f 0x4cc0d2803a806b 0x2b541098b0c8073))) (q (q (w 0x20a40a687f68077 0x1560a68bba807b 0x2aa032c1091111 0x5f2033c007001a) (w 0x4c437f408f915a 0x26e2fc8cf28123 0x19b2057c5f90f11 0x20e4415884d0e16)) (q (w 0x108437f40b993ae 0x32e0848714818f 0xbcc17882cd0481 0x35e06b865281fb) (w 0x113a085c4cb0f9d 0x2443c44113875e 0x46664387888123 0x46e3c9808b1069)))))) (q (q (q (q (w 0x242a096c4550e3d 0x107c67a412f8636 0x2b22099c5850b02 0x11ec4ef413f8956) (w 0x5a620f880482a3 0x10e2052c28f0149 0x5b61c88b0118e6 0x11dc4e1816311e1)) (q (w 0xcbc5ab41799492 0x100a033c27700ce 0x15bc2bf41cb878a 0x4f4635876283ab) (w 0x19620f3cc550ff2 0x291c4c041eb843e 0x238c31888e9188e 0x33b43f141ed8c66))) (q (q (w 0x7c603d8aa483df 0x23fa0fac04107dd 0x227c478841300b2 0x86010852a80b3) (w 0x15920fdc5991539 0x14b2105c3d707ba 0x27b2100c2090402 0x2962104c8d707da)) (q (w 0x123a108c3871602 0x344a122c45f0942 0x1434400424d8a9e 0x2d2c3f6425f9006) (w 0x9be10f88aa84d7 0x1522147ca011201 0x191411242b78db2 0xae61c68678844b)))) (q (q (w 0x116422b8bef009a 0x27dc203820b0742 0xf140e587b10a1a 0x1abc2fa88a50d2e) (w 0x14fc57d420b8ef6 0xafe58885848577 0x213c426837313d5 0x1ccc03c87928583)) (w 0x1404f84f28587 0x145178b9485bb 0x10241238233159a 0xbd648f8293174a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,16175079538),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,7261360160768999016160686343028808),(17,1080934836585889873),(18,183),(23,1040455772025577647),(25,7637699726526800527495),(26,819738701105192983),(28,534850550051423518200377278598),(29,1040455770481967273),(30,927843783054450715),(32,16175079553),(33,132506654843056),(34,702640713217318928),(41,1080962878159519873),(42,104576031409769848825667615),(43,114363102224523),(44,8523368653936427319490),(45,1035951623313670344),(48,16309264590),(49,12766119758996068589594),(50,2066283055127776673817),(51,333516933110902748596790762287203559342224),(54,131953811882113),(71,70370824765454),(72,1008893186540175390),(73,932325396946477086),(74,788217355763310608),(75,12765561280205473407007),(77,123159127793739),(82,132505111224489),(87,123155906568222),(88,1026919683100868776),(92,1080987069696442410),(93,8855283933277748314256),(95,932341339932188702),(99,576514084792033297),(101,576490990953766926),(102,17833426938439130755080209),(107,34458075608697675058839579),(108,1425454),(117,130304208887976),(118,8458230325794783869908324549107738),(119,576519582752784426),(120,1080966172666748955),(121,3357676746823233151001),(126,51509897194785923004818461721001803782),(127,6125842350033990642884361899597862),(133,2596396046595079620666413895901213),(136,132503702012077),(137,8265082710607389057168),(138,7637776301465502171283),(140,8265069173412978876431),(141,8855364983772758269967),(144,133055068438674),(147,14020534388105281364028),(148,6510215197),(149,1288072926217814033),(150,1558361475654082589),(151,16376045721),(152,123155906273310),(153,911196412063851841326263574576),(156,123615100178952994481725446),(159,1044960471567319193),(162,21269676336944938004379873687386734623),(167,1825580289944514897476308764278790),(168,1080990369238917320),(169,1711499805970874428),(176,62266542547537541495775254),(177,8412728724089973891266),(178,133605159592083),(179,102265185853575),(180,8855274878243026100282),(181,3506289),(182,72846193301955953278075019),(183,2176940997723472183310),(187,133056007512178),(188,571997215223593968314449723586),(189,157232243359766),(190,157232243359758),(191,157232243326990),(195,133048558157848),(203,8486511180284925698087),(207,1085494518957392046),(215,80273610948643),(220,873790146729820294),(221,873792345753075846),(222,873796743799586950),(223,124804368777350),(225,14905419600110310195234),(226,13893132430),(227,873797843311214726),(229,12322906976431257542670),(234,1657386792460812368),(237,2089335797133173826439968242941962),(241,8855274904080005603375),(243,837756402578743323),(244,127008761045161),(245,4722848401019082498074),(246,86746921329209985479163926),(247,837769589873172507),(248,264946674421302464850604245009),(250,123705528164380),(251,8523413684433464967302),(252,1035927981531660455),(253,132505648308339),(254,1035927981128999046),(255,132506655146150),(256,1612345298024603689),(257,891425031278863905493223014470),(258,4722776342875020189721),(260,132506654974128),(261,174243681686432774924282416076835116040206),(262,102266997956777),(264,72846193301955953479401648),(266,16376332457),(268,12765561280206010277919),(270,8265069188810168598575),(273,10994520702001000833034),(274,14905446625006609326090),(279,102266259734699),(280,95669055742090),(281,102266125508746),(282,102266259726474),(288,282270278373146871828672757766),(289,124523344187269095199424524),(290,133604958216342),(294,1085494519024484529),(295,14020210105291201019928),(296,132506722107596),(297,842260551895662620),(299,1288055334031769617),(303,1035930176594927674),(309,1035927977571672118),(311,91277847448039477437923375),(317,97318457401482),(322,14462468055461750177808),(327,936862532618076299),(330,1085463728604979342),(336,132505044066449),(345,11289920813158069854226),(346,63779258589276),(347,1837530227665338408),(348,140212952225291982600516265161573380800522),(349,1612416773058781282),(351,576522881690370096),(352,109416642148230388211515466),(353,8855148803294063091727),(354,837769598330101906),(355,1089971177462849682),(356,113813212414094),(360,12322906976431257542726),(366,8486434621845811880075),(367,1288131758478581782),(369,12765583798204147130397),(372,68916741670836644657348747),(378,8892366573709229998255),(379,1585329197751697425),(380,193520556793944),(385,156546505472354227302322950545310788698118),(387,12765628834200420605963),(388,16376332477),(389,644085119417835549),(390,118760544723082),(392,1855545175393804336),(394,576510784042164238),(395,8301854575173032886406),(404,1080987069696835665),(407,134706416476306),(410,8855364983775711592495),(415,117570471175457090184601610),(416,4722848401019082522671),(419,8486515698185587458242),(432,1026919682631073959),(440,12323397862743259406350),(441,1035951067315855456),(442,508965588275159088),(448,1035946675645563080),(453,1292603468309823568),(455,1468216364308684806),(457,131955220815950),(462,38689574267799104370499601),(469,133056478027992),(472,1035943376841785487),(474,16242057417),(476,1876184),(477,1094506666283245781),(478,4722848400468722704410),(481,1085495067505270953),(483,127007620407462),(485,12175256457150223441930),(487,827043686533867342118183862342),(489,13691871370),(490,14020606473185700462652),(492,1630361895557636173),(493,19109924334234076596652248870003597359),(495,32342344752912628957028366),(496,6510280733),(497,262473514573408822846990909467),(498,8929305122044326346952),(499,8412557567510642491534),(501,132505983885488),(503,131951865372700),(504,1094498969097773234),(505,6510305368),(508,102265252962439),(512,1504246261309063238),(513,1504246261309063182),(514,1504246261309030414),(515,1504245711217672206),(516,8486322025807343861928),(526,8929305122044661924040),(535,1035949424827285704),(538,14496981139),(541,8412670175645416308881),(545,2066283061724846432270),(546,1085484071449370769),(547,16242319529),(557,1522266157712302098),(562,62128917250127),(565,4908912645418701669328013602775199),(568,63140926230495745020704593117195075650),(569,8597218666330316988586),(574,95662813470735),(577,72846340947968886174138544),(578,1026940026213752974),(589,69823878815972524306120878),(593,15034196169),(599,1103515514604028102),(600,86871150166046),(603,2213875024314985848846),(605,1558296054712647754),(607,1558296054712582170),(608,1558295504352788506),(616,123314123386407213708361757),(621,8412728729037172129949),(622,68917073725758914401157277),(623,4722830383870988599310),(624,67707446533491137155129370),(625,10552618559841855856654),(626,72846193360507696974266524),(627,38689205305889981880049678),(629,16242237609),(630,12322861933837510909966),(636,14352080331592878678034),(637,1585337444088905816),(638,1585337444088905808),(639,1585337444088873040),(640,32340979549720044529565710),(641,100066094661648),(647,194621209362531),(649,936862535235256395),(650,1982691),(658,747785303826006048140717056014),(660,127008760782983),(675,1819511980663832616),(676,1621357445551554600),(678,132506655146185),(679,16175128745),(685,1080992019110232232),(688,7708172342584394489531290641326106),(698,133048558166109),(699,16108069036),(700,15906611372),(707,123314123386405014953541657),(712,8892375592454766067885),(717,109412103731213275081891914),(742,134706416484532),(761,932357286340444298),(762,3473536),(766,14351864145614343323654),(767,711647911263723535),(768,14499438098204019736582),(769,14647012050793696149510),(770,14315123789751604543522),(771,14942159955973048975366),(772,15089733908562725388294),(773,118761350373577),(774,31435871654542306642878486),(775,576491542320398358),(776,13024374155688110948432),(777,3514655),(778,3547451),(780,14499591230488700059682),(781,7600842272124269838470),(784,3547409),(787,1734183115005848895502),(790,932341891634348167),(795,127558852821199),(796,3547423),(797,14499591248083033849922),(798,3539072),(799,3187043),(800,10552375358860546007062),(801,3186987),(803,927828394320977935),(812,576493741612023834),(814,13355951674954057474095),(815,30226244894692669781499910),(817,70370824765462),(820,3547447),(821,1099010265910542536),(822,4722852930459380867114),(826,80273610948709),(827,3219787),(831,14942313105852063088706),(832,15052993570294320398402),(833,711649014735487006),(837,1035908187906162790),(843,3481935),(844,3514703),(847,111225898279992691517685777),(849,1089951383434608754),(852,6510313560),(853,1292583126337929242),(855,3514715),(856,8892344067255226908718),(858,702641815480746012),(861,1585329197751689233),(862,3023201),(863,80273610948714),(864,12987084341976249262157),(865,1884387),(867,222109000056931),(868,113810125045895),(869,3383424),(870,3449191),(871,247605539200129040543652315146),(878,3416427),(879,102266997989527),(881,4722852921662146830365),(884,3481969),(885,1013428677374484683),(886,13577312604388663763017),(888,2353044272575195376354240345006122),(889,3449203),(890,131951999426590),(892,13577312603838975057999),(893,1288061931101593614),(895,70375254491216),(901,131956428611680),(903,70376529690716),(904,3440768),(905,1012654900665982928595003195398),(906,70370824732686),(907,16242041033),(926,684627416971264024),(942,44131105699797614385815567),(950,15369773084),(957,3506304),(966,1080977166776877137),(974,819735405792378934),(976,837749804301860922),(978,70375254491224),(980,927821796849270862),(982,80273610948698),(983,1008886590141939808),(984,4722848418613416312911),(986,109416641823901944197537822),(990,1049465170840576134),(991,932356183070220359),(993,127008425771215),(995,15570804917),(996,247606446115881703097323814922),(997,5973368903),(998,576504186167091222),(1000,8412692695292820635790),(1002,23878351220449002249248793),(1003,14020102016151365050397),(1012,819754099772031030),(1035,62129588273200),(1066,1035926881885814886),(1080,127008962429102),(1082,8892267494516890919078),(1083,3383583),(1084,31131869222130632009891854),(1085,2941231),(1086,1026934524561440903),(1087,1771099123350428106766),(1088,8264979067335235330075),(1089,1035930175721955355),(1090,1771099123350428106769),(1092,2066283055127776673814),(1094,8855364983771751915550),(1095,70375254458448),(1098,8855473062466563088465),(1100,3481959),(1101,4722884455657577693222),(1103,118761216139399),(1104,1040456872140914830),(1105,8523422702080093708430),(1106,3481963),(1107,102816686669997),(1108,68916594069877852527411339),(1109,11142297321521979711530),(1111,1080949679992873053),(1112,104579684166878301086433358),(1113,810742502202245148),(1114,1040445325188653191),(1115,27202970889757340920266758),(1116,1585329197751664657),(1117,1288079525166702606),(1118,4722830383871055749134),(1119,11142315338119512449038),(1120,113812808974426),(1121,72846340956976084891861126),(1125,8265082710607388655760),(1126,72846193301955953345216706),(1128,2028404386284037923462673126735878),(1129,10551974489564368805902),(1130,837771247731761298),(1131,132506990731440),(1132,15570763929),(1135,3514721),(1137,3449143),(1138,2892123),(1140,3416379),(1142,707150362641645626),(1143,1094507216106094805),(1145,8929305058264664907793),(1146,3481903),(1147,67705712620638843091812430),(1149,1292563883072208918),(1150,4868347812306426716789043829792810),(1154,3547439),(1156,3416445),(1157,16376070297),(1158,8486322008206566809616),(1159,932341891634380959),(1160,14315123807345938333762),(1161,1589797059895279630),(1162,87421308977242),(1163,842260551895662682),(1165,1597590),(1166,932341340804694166),(1167,132503769120943),(1168,2580791),(1172,3416411),(1174,108203104070562660382826534),(1176,2951834874649078087697),(1177,131951596937240),(1178,15571099832),(1182,711631969956159518),(1184,1008892084880662555),(1185,770185909051547674),(1186,1771099121151404851214),(1187,8892285521011236274349),(1190,1876152),(1192,72543814295617704243101838),(1193,15033663581),(1194,1103514965116649679),(1196,132502963200105),(1197,1085469226834428073),(1198,1035927975893524519),(1199,15906472108),(1200,16926990841658739207225358),(1203,123159127793742),(1204,2170465435547780508135207559380998),(1205,3416435),(1206,127008761045127),(1207,7600900817820719300686),(1209,837765749099577482),(1210,103915594293390),(1211,12322934001327489499150),(1212,7158178969948368552070),(1213,38689205305894379926560790),(1215,29922832695026112912244742),(1217,13577312604388730871887),(1218,576524531696025650),(1219,87421509361679),(1220,13208332681418425950255),(1221,69519064483545852848431127),(1223,8264857500385557954656),(1224,127008761307302),(1225,122406174417886809864421391),(1226,69519950035413760782459014),(1227,163425616307353245215308726278),(1228,1089968428347703312),(1229,576487143736950822),(1231,16174686254),(1234,34458075586179676921987090),(1235,1085491220020134095),(1237,1711429987989159996),(1238,113812742193290),(1239,8855473083357954695207),(1240,1657386792460615728),(1241,13893181590),(1242,127007486197902),(1243,6899870504772298784910),(1244,114363102478537),(1245,14496882823),(1246,1026922431678636204),(1251,569511057688933808552142848134),(1253,133056477987028),(1254,132506722107595),(1255,16376070249),(1257,6715263390866586460175),(1258,6715398548333900587023),(1259,16107962497),(1260,8929305122042178592935),(1261,576504185093308433),(1262,1414162721406165018),(1264,576511335945879578),(1265,15680250435441118732358),(1266,53332421525578),(1267,15101214870),(1268,123615100291544634567647238),(1269,1630365194696540234),(1270,132506654998704),(1271,1288079525166702614),(1272,104576031414278396255133725),(1273,1035930179346415677),(1274,15827788350986566361114),(1275,12765628834750780792858),(1276,1288061931101593622),(1277,127007687565462),(1278,837768498281513018),(1281,262466865186225991416331452422),(1284,3408000),(1287,63779258589244),(1288,132506654990541),(1289,16175128771),(1290,576493741612089370),(1291,107212048482320),(1292,7158129430352400441490),(1293,114363102478471),(1294,132506654843053),(1296,13960339651),(1299,15101296848),(1301,86866720808990),(1302,14496194631),(1303,1049465169229701254),(1306,7674777888649905578151),(1308,134156593717464),(1310,4722780864068108902429),(1311,1008923428546789520),(1312,35063092001903540909523014),(1314,62129588469840),(1316,127008090243279),(1317,15369625702),(1318,576504185093275665),(1319,1288072926217846801),(1320,1085463728873414798),(1321,12765628834200219279389),(1323,2914918868503522131982),(1325,851282596369686674),(1326,114363102494918),(1328,3357676757270472679438),(1329,1085463729074946190),(1331,576524531696156754),(1332,557138303620693416452764680206),(1335,132506655146191),(1336,1288059732078313497),(1337,1288055334031802385),(1338,56826413423925238221193362),(1339,10551803352778528759833),(1340,133055471313042),(1341,62129588420650),(1343,1292566082363932698),(1344,576514084724932637),(1345,8486322025257252274310),(1346,14020102020550821240924),(1347,133055404212422),(1349,15503999177),(1350,132506990485680),(1351,1085466478122352670),(1352,13318999609771288756258),(1353,896312544523829383),(1354,14094483479),(1355,127008089751687),(1356,576514084724908058),(1357,1072128615400135867292757213198),(1358,133057081966793),(1359,14496194583),(1360,67705601859081566370914326),(1361,1089975026223218802),(1362,264946674421302464850604245006),(1365,14497259701),(1367,1843395),(1368,15503794326),(1369,14563418203),(1371,125358889861314),(1372,837766299459616934),(1373,8855446057364291846193),(1376,8929309626194514911448),(1379,576510784042164246),(1381,8855473062466562695215),(1382,132506721845420),(1384,1288072927291629590),(1385,1585329197751697487),(1387,1612416766616059942),(1388,13208967753839285944358),(1390,134706416484541),(1391,15571026089),(1392,262473514573395310948597170186),(1393,15101173963),(1397,127008090218643),(1398,114907555831900),(1399,1666395090622799925),(1401,127007485812883),(1402,8597034021494373867689),(1403,131948912287773),(1404,114363101986891),(1406,819750800968704143),(1407,111230178262431747940425836),(1408,8892357580805304344770),(1409,72844938756707060769087634),(1411,8892357580805170102466),(1412,576510782163099662),(1413,1094493470600011923),(1414,1040428282691272873),(1415,123709823779017),(1418,1288079523287638030),(1419,8855486620552700567720),(1421,127557845844085),(1423,10551947467966604615705),(1424,1950085030084952078),(1425,1099005867729715394),(1426,7158124910807975280774),(1427,108864201736338),(1428,133054799724679),(1429,113812541137055),(1430,8523413689381267292294),(1432,127008760971335),(1434,8264857502583775559738),(1436,96768432914478),(1437,1085497266461343889),(1439,109416679050699346069438506),(1441,1040455772629573779),(1442,109412078534791),(1443,10469777501),(1444,56826413423925238221193367),(1448,68915671597550781978534031),(1449,14832705692),(1450,100949253977952506867752974),(1453,1040455770549117063),(1454,1044962120163614886),(1455,96768768532615),(1459,8892141388778314014750),(1460,96768768688143),(1461,16309223605),(1462,16175005865),(1464,16309354677),(1465,10067058771),(1468,123705661571100),(1469,73148498561853053369696456),(1472,1085495069048701099),(1478,1089987120515678387),(1481,576510782163099670),(1482,96768768655499),(1484,8486443636193032790150),(1485,7342380665317805056038),(1486,2744448),(1487,8892344068353730928655),(1488,58639359327890676726710406),(1489,132502963716265),(1490,16174678185),(1491,8855364996965891448886),(1492,7600878300365559554063),(1493,65289742711442937448956055),(1495,1582191371073917348503010435743750),(1496,1085497267132506288),(1497,13208386729564038815782),(1498,1049448126799470726),(1499,128106460790951),(1500,72846193301955952808165549),(1502,130305752514731),(1504,10552551020138882097206),(1505,96768767614991),(1506,7637740263871517638790),(1507,16175112368),(1508,1859763),(1509,8929260072849483382918),(1513,86867861291024),(1514,711630868967972894),(1516,14020034461607131578397),(1518,134156593717432),(1525,1026919682966675598),(1526,13087727775),(1527,13355924648408021327914),(1528,711654513434615946),(1531,8412566580757278351528),(1535,203417369329699),(1537,124806650757288),(1539,104579684166843116713918490),(1541,102816686661805),(1542,134706416476340),(1544,109412029908202684592807978),(1545,12617900201),(1547,127558852665531),(1550,1012654900665982928595003260938),(1563,8855148803289835233310),(1567,127008090218646),(1568,133056477724852),(1570,134155989704876),(1571,11437499272096421175318),(1572,810742502202212376),(1573,98967590600810),(1574,1026919682631098536),(1576,8486430115490425069607),(1580,8892371099298955641000),(1581,15975362285431414972430),(1582,1035891143395270746),(1583,1008919573410086987),(1584,1769667),(1585,837769589873303595),(1586,8264843986837359870045),(1587,1008905284121591904),(1588,6862981525173181931655),(1589,711654509138894875),(1594,123707540848664),(1598,132506722099345),(1602,15503917225),(1606,8264789916150080593935),(1607,14942313113000029519938),(1608,15052993577442286829634),(1609,109415461452963107158966287),(1610,1914089222441812010),(1612,932341891634380939),(1613,1522279352187379730),(1615,1085494518890487984),(1620,108816532138533191453835302),(1621,6288294709540321106910483858055195),(1622,1085497266528444561),(1625,123323641973908741550309414),(1627,10551947481162623344671),(1634,927794855592730641),(1638,16617053857906804222867422093791944710),(1639,68915413320611903885770907),(1641,79171347521552),(1643,1080949679992332315),(1648,132506655064248),(1650,15571148995),(1658,131955220652110),(1661,132506721951920),(1662,7114334301),(1665,104576031436796394391986205),(1668,1026919682966642856),(1669,108203104088588605979025455),(1670,1900697),(1675,98967590600794),(1677,1080966172666880043),(1679,1080963428250927248),(1680,7600896314764337471503),(1683,103916198338713),(1686,6862837345655286128655),(1701,133056410804390),(1702,8117396149881932038292),(1707,1974441),(1709,8929151952371149709393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577461 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22fc45589930d8d 0x137c28742fb843e 0x18140e1863f1326 0x197417d827d0502) (w 0x243b542fb843e 0x29143c940098bf2 0x108c03e81ca85fb 0xebc257854c85ff)) (q (w 0x23bc51c8251070e 0x284c5e38209156e 0x300c0ff42518a96 0x162c51a430186c2) (w 0xc3e1cb86371322 0x2cb457e802d10f9 0xb241c343139322 0xd163e180608637))) (q (q (w 0x123c2ed86df0b75 0x1b0c583845f0b8a 0xf0c2ef4361956e 0x182c1c043778aae) (w 0xe4608b89fa86f7 0xe421cac2c50b75 0x28c04e81bf08c6 0xc6a1c8c51f1146)) (q (w 0x117c18dc3971496 0xc459343a19492 0xd6c5fb43a9936e 0x4741fc8188875f) (w 0x91c50e84728783 0xf362a582f48787 0x6cc0db8bef0f6d 0x14dc205811287af)))) (q (q (q (w 0x102406185e10a2a 0xfb40e4822714c6 0x942c78595159a 0xe5c13689ac8227) (w 0x89c4de43dd9322 0x152c1d78409123e 0x44c5e38025174a 0x8cc00289948227)) (q (w 0x2e942a583c30812 0x44c012891f19f6 0x1d340a6806487f3 0x1963c487fb0fca) (w 0x102e2fc84c90dfd 0x9b41e0841700ca 0x83418281d703fa 0x92c2c9831f0226))) (q (q (w 0x26f4012854b08e6 0x5c2032c3f9178e 0x28fc22780fb07d6 0x2843168167035a) (w 0xe5207dc0c3000e 0x178c1b0836f002a 0x44c01280ab0866 0x1b0c1fc8319178e)) (q (w 0x1ef424840c38186 0x3ec06180a7030a 0x9242c9806512e6 0x11cc1e182290496) (w 0x26f42ea85d10632 0x942a58555063e 0x1961fc8113178e 0x30e0d981b70acd))))) (q (q (q (q (w 0x214207dc0250fe1 0x139c42241678332 0x8a60d28758841b 0x926141891305ed) (w 0x784124844710d9 0x2a8c27584d710ce 0x1e5403c80250fe2 0x9445e87f08493)) (q (w 0x219c28a819e86c3 0x1e5403c802506c2 0x9241af82790bf2 0x1cd40c981a910a2) (w 0x1f640ce8775034a 0x10b41064249863e 0x21442fc824910da 0x64c3ca80790352))) (q (q (w 0x6740d287750e6a 0x32c3f8420d8fb2 0x1cd2124c759004a 0x237c17b8361832a) (w 0xdc2a343958ef6 0x2f445e85850cfe 0x10b424c846f0622 0xe541b088b90506)) (q (w 0x1b2c31088df0dd2 0x209431e877b0bea 0x1d6401287f110be 0x66442882490f2a) (w 0x21b410682490f2a 0xde43685f70fb2 0x1dd205ec4cb1089 0x17e41ca80bd031a)))) (q (q (q (w 0x2112124c86d02ce 0x21443ba85f91726 0x42439a81ab0342 0xdc124879500f2) (w 0x1d6401287f10fb2 0x6843ba4037841a 0x211401287f1163e 0x6543ca863d0c72)) (q (w 0x1e406542498eb2 0x1d6401287f10197 0x1f6410682490e6a 0x266c2af802086c3) (w 0x164c2c682790a7e 0x11c4433856d03c2 0x125c28a886b14de 0x1b34484842b084e))) (q (q (w 0x1c4450486ff0f4a 0x943f8885f104a 0x2bb442883f70eb2 0x1e540cc8851017a) (w 0xdc124873506c2 0xde3ba87d9041a 0xdc0c680cb0f29 0x1cd43ac80250fe2)) (q (w 0xde3ec820d0492 0x13f205ec1090f99 0x21440ca8d5b0992 0x237c05e87950332) (w 0x211401b88370ef6 0x1d6401287f10fb2 0x5dc4284037841a 0xde01b80bd8bf2)))))) (q (q (q (q (q (w 0x6643ac82050f29 0x211401287f10352 0x32e01b80bd100e 0x943f882050451) (w 0xdc4038795017a 0x1e418a4205908a 0x1f643ca82050e6a 0x2f44228037100e)) (q (w 0x26940008ae0840b 0x109c21587a508d2 0x132c51e8a8105c6 0x6340ca87750e6a) (w 0x63bd86af10be 0x1e9423482ad1349 0xb8c213842b077a 0x1cd40a184cb1502))) (q (q (w 0x217c0c681950eea 0x1dec35780250fe2 0xf02000c8450002 0x410240a38146) (w 0x2f401b88070fb2 0x356a000c0cb10a2 0x6343ba8a81032a 0x32dc403420587ee)) (q (w 0x1dec3098845006e 0xde05e87d90002 0x401b82050f29 0x211405e80cb10a2) (w 0x1c544528c928003 0x42456840378bea 0x131420d86808197 0x1b042c387a5111e)))) (q (q (q (w 0x1302102c77b11be 0x1abc0a3866301a6 0xa4c13a420d8ef6 0x9262ba86fe8453) (w 0x1d62089c2930225 0x26641394361963e 0x10441df8569042e 0xe5600087350132)) (q (w 0xd0c000894304e5 0x2f43ba87950276 0x135c0c343c1900e 0xd6c3f880ed14ee) (w 0x18e40128beb06ba 0x4430863d1412 0x1e5405e83c10276 0x1e5418588070eea))) (q (q (w 0x3b64038775017a 0x105c21e812910a1 0x4d408a8bb4830f 0xc432c86a30b2e) (w 0x9d410b8057177a 0x104c05e880704e6 0xa4c00080a70822 0xd0c000886d030e)) (q (w 0x45607688070eea 0x66442884d705ed 0x436586b71332 0xc2e0a18844830f) (w 0x61e3ba80bd030d 0x9cc10b830b0cb1 0x40538115030e 0x201c3ba8343017a))))) (q (q (q (q (w 0x135c0b3411581da 0x15b465641679356 0x4a42f784171ab6 0x21b40cc885109ae) (w 0x21ac365870102ce 0x3b408a80bd0002 0x2f640387750686 0x1d413a81d701f9)) (q (w 0x209438a806f008e 0x3f638888e30002 0x44cc829311e5 0x105402f89ac822b) (w 0x61e389858682cf 0x922185c54b1701 0xebc07642498bf2 0x26f448f81a1032a))) (q (q (w 0x27b42c984730496 0x44308595014a 0x15bc1ca40ed804a 0x21b420f883710d6) (w 0x17d4452873501da 0x92408a84170bf2 0xebc1a980bc81db 0x92c07589bd123e)) (q (w 0x2944f6859308e6 0x3b4216886d0b2a 0x45420b800110c2 0x104a05ec0250492) (w 0x3b62ca8275176e 0x9e4149881710d9 0x45620b886b0002 0x3f6331813b01f9)))) (q (q (q (w 0x1e5403d8aa51089 0x5dc07e42498eea 0x1e543ac87350212 0x6640d481ab0eea) (w 0x3f605e88510346 0xa4c07e4115822a 0xd843ca40018002 0x5ac30981990352)) (q (w 0x218426e8775108a 0x45405e8851104e 0x2144252800110da 0xefc4dc4001817a) (w 0x24a44f884bf106e 0x1e5458f813d0c62 0x3f605e88510332 0x21ac07e84c3161d))) (q (q (w 0x6a43ac81a30eea 0x3f642280bd10a2 0x68c3ca81090491 0x20dc20b886b0332) (w 0x1d642248735086e 0x214400080fd0352 0x1ec1b84001817a 0x407d40bd8256)) (q (w 0x3ee0d187368003 0x207ec0250e81 0x2e6c00041158bc2 0x1cf20b5c5e10922) (w 0x5b20bbcb0b02da 0x12d4201416d86fe 0x63c39c807b149e 0x1d520c7c4cd0e6e))))))) (q (q (q (q (q (q (w 0x18e434b818f0f62 0x11543a5863d0bea 0x11341bd80410e32 0x1d242528a27082e) (w 0x10bc0308a9c831f 0x2a72030c4a5031e 0x1d1c3a8837f02ee 0x1cfc45e80fc82ef)) (q (w 0x2a207ec06f013e 0x3f439e81650526 0x2b8c13c84110182 0x1043a9838709ca) (w 0x227c0bb89a709b6 0x1843a3843d094a 0x1b0c1f8418f8ea2 0x9242f086de8493))) (q (q (w 0x11dc24089e70bb6 0x129403089a7031e 0x312430686b0831f 0x94555874103fa) (w 0x176c0808389060a 0x11dc24089e7091a 0xddc4d3889f0ea6 0x1d02124c4a5087a)) (q (w 0x1cfc05488bd08d6 0x1bc06080fd0526 0x139457182790822 0xeac29f8249070e) (w 0x1040bb84db031e 0x1844d3843d113e 0x12943a387510ea6 0x10f41cb805880c3)))) (q (q (q (w 0x14241a28ac081fb 0x5de25280610ea2 0x4f403d8a690ea9 0x3f43a481990e72) (w 0x1c643a384a500c2 0x18607d8177089a 0x1d2a07dcb9d05a1 0x4b43a5406180c2)) (q (w 0x276c0bc874881fb 0x1d2c5a9813d083a 0x17dc25287470ea2 0x68c39b80610eae) (w 0x66439c81ab0e32 0x89c624412d8bc2 0x18dc06c831d0812 0x14fc13c82830bbe))) (q (q (w 0x1d5428a8a45102e 0x2f43a481631556 0x18f43bd86390d32 0x17dc01287470ea2) (w 0x142420b80610eae 0x66439c81ab0e32 0x4b62f084a5025a 0xe2449480fd0919)) (q (w 0x4ec52789310c62 0x66439b87190e72 0x1d0c25281a30356 0x3f620b8749025a) (w 0x123422a82190e95 0x24c431883891252 0x108c03d813b0df6 0x66439b87190e72))))) (q (q (q (q (w 0x14240d184c30356 0x1d5c252874901fa 0x3f6096874300c2 0xabc2fb83431429) (w 0x1c0412741778002 0x1cdc2fb83430d96 0x129428481a30986 0x4b43a180610eae)) (q (w 0x1d5c1dd817682f3 0x4ec0b180250e82 0x68c39b81990e72 0x1d1c03080fd02f2) (w 0x18609687430ea2 0x18cc18288e3188d 0x117c16f81210002 0x2bac61f8a490202))) (q (q (w 0x68c0cc873900c2 0x1d4407e817902c6 0x943a084a50e8e 0x2442030c12d0e86) (w 0x51207ec4c5098e 0xab417d4145843e 0x241445282af0552 0x5de31e85f5028a)) (q (w 0x1f820bcc0610e99 0x1d320c7c72300f6 0xc6417242498bf2 0x22e402284fa849f) (w 0x21340208868808b 0x1fea172c5f70bf2 0xb9410f82fb8bf2 0xd862fb8732868b)))) (q (q (q (w 0x77c15882ab12d1 0x77e17882ef03b2 0xdc601285f70fdd 0x208a1bbc5f918cd) (w 0x2eac5a443958bee 0x1334079806308aa 0x1e4c3ab884319ae 0x2ee18c80ba80c7)) (q (w 0x18a079c1df0229 0x4240bf86311252 0x17dc3ab87930586 0x85c12c80bb004a) (w 0x17dc3c9406386e2 0x18e25280628177 0x17c20efc1090259 0x2194296855f15ee))) (q (q (w 0x16f401285f7135e 0x177c2ed8c850a7e 0x68c0fa82e5094a 0x18cc36686311212) (w 0x66405d807902fe 0x14c0ef81ab06c2 0xcf41a583590692 0xdc40fa80bb00c6)) (q (w 0x6640d581a30352 0x17dc68d406393ae 0x1041a2406380c6 0xf062f083bb80c6) (w 0x2d721e1c5f91095 0x7841e1854b1426 0x17e440843eb83ae 0xfe603183f18082)))))) (q (q (q (q (q (w 0x186220ec5f9108d 0x32a417986d5059a 0x212c1b981970402 0x17840008515033e) (w 0x6cc12c802501e6 0x238c2bd82e50436 0x18c020841d0d9a 0x6a4096442b8bf2)) (q (w 0x18cc1fc842a825b 0xfe61dd807902fe 0x14521f5c3eb00c5 0x940cf842b8bc2) (w 0x10de2fc872c885f 0x18c1a4835f0546 0xddc14f8ba28873 0xeec1fc81110872))) (q (q (w 0xc14079443980c6 0x107417288e30872 0x3ce03183bb07e2 0x32a42988545071d) (w 0x67c1e18d0b0a1a 0x428a86d30d0e 0x178444c85fd0c12 0xbc453a86650192)) (q (w 0x9418283590632 0x88410b81b304b2 0x18c1f8857b05ca 0x10e61a483768193) (w 0x10dc15182a106be 0x97409a80c90222 0x5fc0bd8967010a 0xfe4079863315a2)))) (q (q (q (w 0x18c02080630776 0x3ce2fc87e48193 0x2088c0250082 0x11541c485e11482) (w 0x123c24885bd0786 0x12b4485842f0a7e 0x17e43a6831f11b2 0x424080812d0777)) (q (w 0xb9403181110192 0x31d41a243f984b2 0x444064810907f2 0x326172821f00c6) (w 0x6221fcc04100c5 0x175424143b18762 0x5424783b1093e 0xc641638b8d1692))) (q (q (w 0xcdc1988bc706be 0x941e08515033e 0x2bc1a2821704b2 0xcde1fc80c900c6) (w 0x1b342b289591a15 0x143434986950dba 0xd2c21c43b18002 0x56c0c08b268873)) (q (w 0xe2422384390676 0x10f41d88406887b 0x4444b3809b00fa 0xf0c0ca843705ca) (w 0x941e08515033e 0x18c057833704b2 0x85c1fc83450192 0x15c41d282b88763))))) (q (q (q (q (w 0x342c298814108ae 0xdcc4fb84bb0aca 0x449486dd0d9a 0x26c2f0864b0c9a) (w 0x98c1e189531072 0x1f413c83eb085e 0x8840d989670762 0xd1412c82e50222)) (q (w 0x65421b841d07e2 0x324057818d0ed6 0x2cd215cc06307f2 0xce0c181810066) (w 0x98c0c0c98705e5 0x342c36889050cd2 0xddc16d85d90a7e 0xa9c13c835d0532))) (q (q (w 0x65c019833b066e 0x67c21c83c303f2 0x428a8447007e 0x44415c85e10e2e) (w 0x96410b82e5043e 0x2bc0ca8193068a 0x941fc80c900c6 0x17e442640338bf2)) (q (w 0x22ac43d8d0a807f 0x32601280f280c7 0x124a079c9cf00c5 0x14fc29783890b72) (w 0x404079800116e2 0x193447186cd05e6 0xf0c06488ab03c2 0xddc18c82db17ba)))) (q (q (q (w 0xa6414f8279054e 0x3ce0208033007e 0xbbc088c10900c1 0x1e4130864d11c6) (w 0x4240ef87428307 0x2ec1b08885019a 0x68c0cc81ab07de 0xcc4eb83710352)) (q (w 0x1d5a079c0f304f2 0x60c03c82830886 0x1041b880bb06c2 0x60e0d481990356) (w 0x18342b483890a25 0x27b429f856d0786 0x10fc63e8b3b114a 0xbbc4b384370cca))) (q (q (w 0x424037808b00f2 0x7e606489d70886 0x17841e9800d11a9 0xe2400082c9082a) (w 0x9429f852f1a16 0x78417686651132 0x2c8a15cc305054e 0x159c28680010b8a)) (q (w 0x16442c782110ada 0xbb433288a50572 0x74406483c303c2 0x71416a831d06ee) (w 0x10dc03e896713ae 0x9240fc80af032a 0xc140c1803f063e 0xcc15380f306be)))))))) (q (q (q (q (q (q (q (w 0x2f240cf41f980de 0x96401281f90423 0xd7c182818313ae 0x7e601982a701e6) (w 0x25840f082110785 0x60c4eb80c903f2 0x964012835f060a 0x3ce07982a70066)) (q (w 0x44443f816f03c5 0x6a40d181ab03ea 0x21920b7c0bb06e2 0x3a44f341838bee) (w 0x941988a5b01c2 0x9541bb40e181e6 0x10dc15182a11676 0x2bc045807912ce))) (q (q (w 0x38407982d701d3 0x78450e83c283f3 0xcf4190850106ae 0x4241dd42118192) (w 0xf0c43c82b98202 0xcc12c84390a9e 0x32401f80f3054e 0x153c1bb42e581c2)) (q (w 0x8440f083550786 0x2bc17282fb0a02 0xcf415381f90192 0x38401f80f305ae) (w 0x6060c0850083f3 0x8462a78a1d06ed 0x39419389210301 0xa9c0128a5b05f6)))) (q (q (q (w 0x111a072c0c9067a 0x3940c0c4390bc2 0x32410883c303c2 0x38401f89d703f2) (w 0x38601980f305ae 0x2ee2072c5f90439 0x1bc03e8967038a 0x31845dc838081e7)) (q (w 0x17142d685cf06ee 0x3920fcc5550b8e 0x71a10ec9471602 0x3940518b01051e) (w 0xdbc231821d06ee 0x176c2dd848708ea 0x3844a68cfb03f2 0x355c21c85270d86))) (q (q (w 0x28e0c6835906b6 0x2264685853f19f5 0x415783270cde 0xfc019835b0146) (w 0x10e417d80c9067a 0x1f1c10840a39aae 0x28e05183c30a96 0x152c0cf8b710a29)) (q (w 0x61448d40e5804a 0x172c04d87d1119a 0xe240e985d90bbe 0x78432686cd0a62) (w 0x4286856b077e 0x192c36e803f16e2 0x96407283c31156 0x28c18c835f04f2))))) (q (q (q (q (w 0x3e204dc0330192 0x93c2dd847501ba 0x18c00085c716d6 0x1b0c1e1809b0a7e) (w 0xd7c13c819301ca 0xcc12c8319031a 0x28c064803f01c2 0xdbc22f821c8137)) (q (w 0xa6407085bb0bc2 0x4140da830281f3 0xbb4082c07700e6 0x2414334826505e2) (w 0x18c685827f0da2 0x174412480f90002 0x10dc1f88193060a 0xa640ca818d06be))) (q (q (w 0xf0c1bb81e1046e 0x14842a585570d86 0x107401f80330a7e 0x18e04d80a30192) (w 0x4120fccb3f007d 0x99417882ed04fe 0x1b8448286691156 0x64c182824903f2)) (q (w 0x14341af843707e2 0x8dc14c819503c2 0x111c0cf83770786 0x96401285990a2a) (w 0x32420e803f0066 0x18e031809b0146 0x41608085ad091d 0x199447a80f304c9)))) (q (q (q (w 0x17142e9810505e2 0xd7c21b830501f2 0x74414c8195031a 0x7846ab86c306ee) (w 0x28c06480330a4e 0x28e03180010136 0xf0c0cf824d04a1 0x9403180010146)) (q (w 0x2cea031c09b04b2 0x4d421b833b01d6 0x189c444896700f2 0x92417d81090faa) (w 0xc1418c831f07b6 0x384019835f07e2 0x2bc20e803f0af6 0x406481e100c6))) (q (q (w 0x684004409b888e 0x222403c813b086e 0xc7c12481090c4e 0xbec064835f060a) (w 0x78403180af0066 0x178404d85990192 0xae44a240098136 0x1e4064803f04b2)) (q (w 0x26e03180af086e 0x2512051c5f90ed5 0x2079c2490212 0x93c2de85c70de2) (w 0x33405180f301ee 0xddc03c809b05f6 0xa7c1518299086e 0xcc0f0800904f2)))))) (q (q (q (q (q (w 0x2bc064803f01c2 0x94428a400980c6 0x940cf80e5049a 0x78407486268137) (w 0xcc04d83c30012 0x324124810904b2 0x29da066c063015e 0xbec051813b14fe)) (q (w 0xcf4064834906a6 0xf0c0048249019a 0xcc03180af0136 0xc7c69340cd84b2) (w 0x26c1e18009019a 0xeec17d40e184b2 0x29cc05181010276 0x6940ce84370c4e))) (q (q (w 0x3a413286510c26 0x24066812501c2 0x2bc04d83c303c2 0x96401f80c900c6) (w 0x12da004c0410066 0x21c4189406380f2 0x31ac603409b84b2 0x17dc40240a38f0e)) (q (w 0x2ec1f786fb019b 0x3864eb81990346 0x382072c5f710d1 0x189c32881df0c26) (w 0x275c1b8803304ca 0x210a070c0090176 0x66407040e98bee 0x1df2070c00913ae)))) (q (q (q (w 0x1e405d40f38332 0xd0c03140f786c2 0x5bc175888503c6 0xfbc1b083710066) (w 0x3dc07080bb0346 0x275c0d481ab0332 0xc4c19a40638012 0x1784141851509d6)) (q (w 0x21c403181df110a 0x3dc07081e10306 0x68c0cc83610176 0x96401281a90356) (w 0x244eb83710066 0x7340e880528013 0x108c011403383a6 0x18e1a4835e8047))) (q (q (w 0x2dac5558a9d070d 0x3de1518b3a81c3 0x204a07cc5f91071 0xc641bb41058bf2) (w 0x4ec0f64125863a 0x129410a416f94ee 0x73647d817e8307 0xa441b085f90045)) (q (w 0x8e00480d90526 0x7464eb81990175 0x74e00480d90526 0x27b20efc0e713cd) (w 0x10220f1c2091196 0x243c0f181f9974a 0x1040578195030a 0x940e981d104e6))))) (q (q (q (q (w 0x7e20e8c00901b2 0x2406c8293004a 0xc14021835e83a7 0x5fc31988e305e2) (w 0x82409f82490212 0x2f1c0e881d30a96 0x9cc037827103ae 0x32400480d90526)) (q (w 0x102209fc041020a 0x2406c8025063a 0xa4517893483a7 0x940e9827104e6) (w 0x4fc4eb800901b2 0x16b45db848c8053 0x9425283090bbe 0xebc06682af0002))) (q (q (w 0xbc4179830506be 0x1bc0bf863311c6 0x2c34138827303ae 0x3640d481110052) (w 0xdc44eb81d10012 0x275a014c13f0066 0x4fc144806d126a 0x74e00480d90052)) (q (w 0x4fc0f1c4a513ad 0x2dac5558a8683f3 0x940e98bb703f2 0xa3409f828900a6) (w 0x84600480d90052 0x12942ed895500cd 0x7440b980250352 0xa24036829113ae)))) (q (q (q (w 0x2406c8029027e 0x12945b540678422 0xa2402989d700ce 0x2406c8029051a) (w 0x2c5c5b54067827e 0xa2402989d716e2 0x364014828d027e 0x7e454380670012)) (q (w 0xa342ad83b306fe 0x19c00480d90052 0x2014c1d3027e 0x18c5b580cd02de) (w 0xd5a029c3710212 0x24cc05d80530666 0x6a40d181f50332 0xa4123806d06b6))) (q (q (w 0x8c0f8405393ae 0x2a1c2ad83970726 0x2aac2ef80e916a6 0x2dac07281ab06c2) (w 0x444609835f1a12 0x68c0fa81990176 0x14c4eb83710352 0x2406c80290066)) (q (w 0x3a40f883928047 0x8c2848163082e 0xd7c68480e51556 0x68c0fa8c13072a) (w 0x2ec08881ab06c2 0x6a401480330332 0x2406c89d700a6 0x794468402386e2))))))) (q (q (q (q (q (q (w 0x23a44ee403383ba 0x3344fc813b0c62 0x444011806d044e 0x68c0fa81990176) (w 0x3644eb83710352 0x8e01482170012 0x16ec07c8455060d 0x419682a70066)) (q (w 0x18c40f688e91252 0xfc410b817b1112 0x89c17d8237083a 0x163c2e88305007e) (w 0x92c46b86c30786 0xc7c12481090526 0x3640148247123e 0x8c02080c90012))) (q (q (w 0x14c0a680f880a7 0x2406c822705f6 0x14e01180410052 0x176c5b682e106ed) (w 0xa4c020812506be 0x18e00480d90046 0x1040c0405380a6 0xa4123806280cf)) (q (w 0x14ac51685a880c7 0x1994330889912d6 0xbec157858f0a7e 0xf0c28680c9044e) (w 0x304c18c80eb11ae 0x247c092803f0526 0xa400480d900c6 0x2e6201fc0230082)))) (q (q (q (w 0x75c24882750056 0xfc62382ed0202 0x164c18280c9055e 0x89c17d88d7151a) (w 0xc640758041024a 0x247c14980291826 0x2406c802300c6 0x2c0c4dd89c68057)) (q (w 0x14c057810502ca 0x494012802b0002 0xc6407588d70082 0xa40318c13123e) (w 0x8c00480d90526 0x92c5d8891e8047 0xa400480d9048e 0x10c17a40298046))) (q (q (w 0x4941af8067004a 0x10400480d90052 0x78a014c02303c6 0x36401180290526) (w 0x22c04740098012 0xdd440240238012 0xafa014c8030fee 0xe2c095402b8012)) (q (w 0x1ea201fc0090842 0x1f462840418eba 0x2a043c34053921a 0x1e4c5ea81ab0232) (w 0x240d0875b0f0a 0x12641888ccc80c7 0xf843658663092e 0x1d9c3a481090012))))) (q (q (q (q (w 0x202441687a7106a 0x464031808b010a 0x2ea40d081ab034a 0x9e401282a3032a) (w 0x19e56b85de80c7 0x338432f80531062 0x125c24c86cd084e 0xf843888129092a)) (q (w 0x1ca403b8749105a 0xc6401287670012 0x1b63238193031a 0x338402980670e5d) (w 0x4a424a86cd07fa 0x1f438d83e10e22 0x63418c802500da 0x20aa036c0090c8e))) (q (q (w 0x191c0cc806d191a 0x18e03182591a3e 0x2036c5c70001 0x16642e6407d8b76) (w 0x2be2cc8514811f 0xb1a05dc5b50001 0x2427f40c98b32 0x39600484fa819b)) (q (w 0x160a074c45f0001 0x242c040f98012 0x49600485ea820b 0x17b209dc00909f9) (w 0x16642f1413f8012 0x5be2e2800082c7 0x272a0bdc0090e29 0x2430741818b32)))) (q (q (q (w 0x74e2cc8a8683a3 0x18f20eec0090d95 0x2438841e38012 0x7c60048a0883db) (w 0x17d20fac0090ef5 0x243d841f98012 0x85600486628423 0x11c210ec0090dc5)) (q (w 0x16641da42478012 0x9362cc87168493 0xf92127c009111d 0x166456e427f8b32) (w 0xa7e2cc83aa851f 0x299a15cc0091135 0x2434f42bf8012 0xb5e00486fe858f))) (q (q (w 0x1c3a170c59909d5 0x242b042e58012 0xbee004834085eb 0x2a02181c59913b1) (w 0x244cd43078012 0xc9e004897a8627 0x1f32196c0091179 0x2454c43318012)) (q (w 0xcde0048658866b 0x1f5a1a0c0091499 0x2456343458012 0xd562cc8b2886a7) (w 0x137a1abc5991795 0x244f043598012 0x5960b2800086c3 0x23f20b0c00902c1)))))) (q (q (q (q (q (w 0x166422343718012 0xe2e004852486ef 0x21c9c59916f5 0x24550439596d6) (w 0xec62cc8c0c8757 0x21dac0091611 0x2407743bb96e2 0xf06004866c81df)) (q (w 0x2bfa085c0090215 0x166462043c38012 0x4862cc812087b7 0x26121f2c59914f1) (w 0x16646a543eb8012 0xcbe2cc832e87df 0xef21cec0090739 0x2454243bd8012))) (q (q (w 0xc56004831487e3 0x4ca048c0090121 0x240f541338012 0xe461c8800083d7) (w 0x82a1fcc00909c1 0x24063420b8012 0x8160048204818f 0x21d0c3a10001)) (q (w 0x16645c64245848a 0x61288000883b 0x83201bc009006d 0x240b5420d8012) (w 0x3ee00480fa82d7 0x5da0a2c0090289 0x2402241778012 0x11605388a08013)))) (q (q (q (w 0x10e1498043123d 0x1fec452859b0229 0x87415a821103f2 0x20ac426870b18be) (w 0x7b2128c839109e 0xea215ac2f311c6 0x286050811d000e 0x2f1c5fb8af519f5)) (q (w 0x7244ad43a98526 0x924053844e8847 0x16542c783ed07ce 0x108c0ca8199178e) (w 0x108e14983a9123e 0x152c4de822708e5 0x108c1498bc7004a 0xea61d4891f022a))) (q (q (w 0x29c48e82dd1741 0x1daa211c0a11656 0x6344a982d704a2 0x9460cc81950652) (w 0x77438044278752 0xc6c4a882e8885f 0xb841cb8b251496 0x2bc0ca85271516)) (q (w 0x4542118199022e 0x109c59580a7123a 0xba601280a10752 0xea626689f503e9) (w 0x1afc48b8253026a 0x2840ae8bc50f52 0xcaa050c2e902b6 0x50c266834305ea))))) (q (q (q (q (w 0x2f1402f890e85d3 0x325217ac0a7136a 0x20cc195c1f90a1a 0x31742b344239062) (w 0x109e0fc88a50782 0x2b3221bc2170ada 0x941498b95145e 0x10dc2114439800a)) (q (w 0xe0221bc56d042e 0x213455983938726 0x10dc420881f068e 0x257c1f6838306fa) (w 0x943f643478496 0x10f6057819e886f 0x10f2220c90503c5 0x58c2bb822d004a))) (q (q (w 0x44a116c3470496 0x3d40b8443d8356 0x28421e80aa81eb 0x14e42c48b5b04ea) (w 0x8c41198577015e 0x10f61a3822d0496 0x10f4221c2670615 0x92c11682310aee)) (q (w 0x110c0ff422d868e 0xd1c2a58c44868f 0x8bc05280eb00da 0x92c2bb895f07da) (w 0x8cc21c822d022a 0x92c2bb8115045e 0x278c0fc406d845a 0x8b61c488411182)))) (q (q (q (w 0x8be3b78b150f1d 0x143449e83b50ee1 0x18e444c822f0a56 0x3ac07a81e303f2) (w 0xe241fa8579014a 0xccc19c81bb00de 0x14fc50d822d014e 0x8c42088269159a)) (q (w 0x10cc02b8233022a 0x148c1c183e9119a 0x1b4125895f06f2 0x8c408a80af07ba) (w 0x257c21980570466 0x2002036c06d0496 0x15da052c8030572 0x442036c24b00da))) (q (q (w 0x342c3ed40f58352 0x1fda116c8031002 0x8be40287fb08ca 0xf82118c2af0779) (w 0x12943f28761092a 0x1104131424b8346 0x1bc0bd433983ae 0xf7631c81e286f3)) (q (w 0xcb21c9c2490725 0x89c20443ed80f2 0x105c16b43f58392 0x1f8c18a877c8867) (w 0x45c4c7443d8fb6 0x110e252866a8883 0x1f92223c417049d 0x12543f1824b07e6))))))))) (q (q (q (q (q (q (q (q (w 0x1126472813a8497 0x26aa225c29313d9 0x15bc195442f885e 0xe142528180889b) (w 0xfcc41e41818a42 0xe1424a83b8870b 0xee613c832c870b 0x1db21f6c28307d9)) (q (w 0x774380883d05d2 0x7c449481e30c2a 0x452227c3851092 0x212422787ff0302) (w 0x23320c0c859070a 0x5b60c0816d1152 0xe821c2c14d0d55 0xe8629383ef078e))) (q (q (w 0x10521c2c38513dd 0xfbe0bd83c780de 0x95e3c882570e61 0x2fa1bcc3790825) (w 0x26b2227c06f02f6 0x122c0718683004e 0x132c0ce875a88a3 0x115420a83bf0976)) (q (w 0x122c0fa86af0f0e 0x114400281230f12 0xcb2229c0e3004a 0x27c04980d9186e) (w 0xc142ee409380de 0x1144049845288af 0x943be878f01c6 0xbc429f84568127)))) (q (q (q (w 0x2fc06c81e11a16 0xcbc4f283bf082a 0x19a43c3879108aa 0x11460f686cd03c6) (w 0x5b4580889f0d05 0x1e3c049845101d2 0x121c071836f0202 0x1e24012877d0916)) (q (w 0xc9427c40938302 0xbcc06a80fd059a 0x19a426084bb05e2 0x7d40f180ef0d5e) (w 0xe7c1db86370a16 0x26d418d81d7077e 0x1e043c584550742 0x3a429387870f12))) (q (q (w 0xce406c432586de 0x14ec29f802a8673 0x2fc06c8c370672 0x10ec3c9832500de) (w 0x38c08080e91602 0x105c3c880250efa 0x24c245848700b2 0x1e42015c18106de)) (q (w 0x326217ec41705fa 0x2fc0b382fd061e 0xc34016853f165a 0xac05789910a6e) (w 0x38c1b7809300b2 0xae2458487004a 0xfba016c1671505 0xe0c1e9802b0202))))) (q (q (q (q (w 0x166243848b03a6 0x254c1d5841714b9 0x1640028123033a 0x38c08081d30706) (w 0xac2458487004a 0xde2049c11500b3 0xb406c41678202 0x5ec309806f0c82)) (q (w 0x18da016c00503ea 0x27c18d83b70176 0xdbc21d802d0a4e 0x1902016c18101d2) (w 0x10ec01680d907ba 0xac080809302ce 0xdbc245805901d2 0x1caa016c181004a))) (q (q (w 0x26b202cc7250432 0x122c080817b00de 0x113a015c02d0056 0x122c4d680e30202) (w 0x103c37583d2805b 0x24c21885f28127 0x48c0d380a88127 0x38c0168093004e)) (q (w 0xac2458487004a 0x9c0028316804f 0x1601580e3004a 0x47c00240278332) (w 0x26c435e86ba8057 0x1d8426582f6805b 0x1f943f787230fc6 0x63410e876a8127)))) (q (q (q (w 0x11043fd816d0e16 0x454013836f1072 0x14243848b03a6 0x6142198412813f) (w 0x6344a9848b000a 0x141df8027013e 0x58c064833a804f 0x17402f8aab0612)) (q (w 0xe0c23c80e907a6 0x121c01580e3004e 0xae308813a804f 0x9c24581850829) (w 0x10b40164005800a 0x1afc0f082b8804f 0x1f2016c79d0d16 0x14c590405f8d86))) (q (q (w 0xe1a029c31303c6 0x6043e8409f8302 0x4e0c080128153 0x2ada007c181001d) (w 0x60443e40bb8302 0x38e0c088a08193 0x1212058c1810161 0x604580411f8302)) (q (w 0x5b60c08b5082cf 0x333a0c2c18117ed 0x60462641a78302 0xbf60c088cc843b) (w 0xf9a186c1811379 0x60424d430f8302 0xc060c08300862f 0x382192c181075d)))))) (q (q (q (q (q (w 0x60402240e18302 0x6061748838808b 0x18540c683398ed6 0x7740f186af0e02) (w 0xde63fd884d03ea 0x945d2830b03f9 0xce01982f0870f 0x1c0405081810ff5)) (q (w 0x78c0ee86af0c2a 0x21340c6876b03ea 0x238c0a480328303 0x1fec0f681d1042a) (w 0x211c408884b07ea 0x732019c2370fca 0x298c138806f03ae 0x1d3408480330616))) (q (q (w 0x1f94182830d063e 0xa4c0c08789004a 0x33ec19283cc8067 0x945d28033123e) (w 0xd7418640338526 0x736012835d07ea 0xcf41a68953085d 0x2134019884f06be)) (q (w 0x16f41e14271839a 0x1443e48a0f0617 0x150c08a82c1089a 0xc84423870b020a) (w 0x77437282cb1096 0x213442781f10dba 0x9e4146835b18ce 0x9640e68c0b04e2)))) (q (q (q (w 0x4240bd41cd8066 0xc74187874d00de 0x943f2835f063e 0x7a419242718f12) (w 0x7340c080af04e2 0x14fc60b4271822a 0xa4408288170652 0x774372827104f2)) (q (w 0x1c2c0e6884d109e 0xd4c41c40338066 0x67419c41cd8ff6 0x1c040e681090e9a) (w 0x78c0ee86af0c2a 0x213401287e503ea 0x60401987890ff6 0x327c07d88088067))) (q (q (w 0x112c1498113082e 0x4540578c59101a 0x6062a782e706c6 0xd9406c821f01dd) (w 0x30fa0e6c7f306d2 0x2032138ca49000a 0xd9c1b28101070a 0x2984406428d8f02)) (q (w 0x1e0414680e300de 0xbd2146c36706ca 0x1fcc1468045022e 0x101a022c293116a) (w 0x3bc34c821716d2 0xa4c022880903ea 0xd941b18181039a 0x2ec138404586d2))))) (q (q (q (q (w 0x20720e6ca110303 0x22640fc4045808a 0xb060f08531051b 0x14fc2b682930b1d) (w 0x1b34452852b0aca 0xd941b181ed03f2 0x11440c881d06d2 0xbd416087c485eb)) (q (w 0xda41b180451032 0x7e445289ea808b 0x20841b48365103a 0x943ee4045808a) (w 0x12740544045808a 0x5f2054c39704e2 0x3072160c0810296 0x85217ac0450206))) (q (q (w 0xc3e3a687890212 0x1ea43418b2508f9 0x2ec2ef432580de 0x8c026833e8673) (w 0x8041774363808a 0x8f44cb86cf021e 0x167c25c80ef0aca 0x238c0f886dd0a1a)) (q (w 0x51c0a581ed0d9a 0x15bc01542ef808a 0xb0419f80fc8057 0x93c35486130836) (w 0x3ea1b2c04503ea 0x11427b80fd0746 0x31c25a84ec86cf 0x9c21b4c1f50d32)))) (q (q (q (w 0x943f74385895a 0xe862868868873f 0xb8a1d5c8af01c9 0x210c42783ab16e6) (w 0x7d435b86af0ee6 0x6340cc811703ba 0x34003861a85c7 0x28408b815b0312)) (q (w 0x21a21d7c2e3100a 0x30fc43289af02d6 0xebc0c683ab092a 0x213c17381dd0d6e) (w 0x201405080d9022e 0x5ae0cc839f05c6 0x1e4c0d18cd70429 0x5ac3c980f502d6))) (q (q (w 0x6743ab42e3873e 0xebe0228968873f 0xa1dbc0450c05 0x1143034003808a) (w 0xf3602286088787 0x1a021eec0451221 0x11431d43e7808a 0x101e02285fc87df)) (q (w 0x91a218c0450c01 0x1144f44247808a 0x10ee02289968867 0x4e20edc04503b5) (w 0x1146474139808a 0x113e0228c908897 0xcfa228c0451325 0x114468433f808a))))))) (q (q (q (q (q (q (w 0x115e02284d088a7 0x9020a7c045029d 0x1142c34241808a 0x42e022810a88bb) (w 0x82a22fc045175d 0x114102420b808a 0x5de0228176840b 0x61a07ec04501f9)) (q (w 0x1140a24187808a 0x5160b981e6808b 0x2f020f3c0250a05 0x31a455c4463804a) (w 0x586190816088cf 0x27ea234c0850799 0x205a235c27107ca 0x7240fe4471882e))) (q (q (w 0x11d6094875a8393 0xae439744778f12 0x1c9223dc731121a 0x29cc4ea87310462) (w 0x3640fa861302fa 0x11fe15882f288fb 0x1d843ed8343066d 0x8f421d448198c6)) (q (w 0x8f61e28bef0aca 0x1812146c28d1765 0x173c6304483880e 0x8cc0e782c500fa) (w 0x6ec1b781bf19ca 0x1216080891a80fb 0x7b4471848785e6 0x14f40eb87a1055e)))) (q (q (q (w 0x12260df81bb06d6 0x1224245c0250fbd 0xbc11a44898376 0xdac0df848900fa) (w 0x1684243402f8376 0x8440f680ef11c6 0x7143d483c5022a 0x14f435f81d704da)) (q (w 0xdac0df821703ee 0x943ce802f0376 0x1f63d687af0992 0x246c63084a70245) (w 0x5cc0dd802504db 0x7da03ec07d090f 0x6fc03e87830142 0x9401781bb06d6))) (q (q (w 0x1afc60887ac805f 0x1bc1ac848a80fb 0x1f43d441bf838a 0x85c0fc88a5037e) (w 0xbc34580d90376 0x1f408a823480fb 0x1a0c242817a80fb 0x6ec03e880b1656)) (q (w 0xdb41b5880b078e 0xb9c13641bf8376 0x66c3a341f782e6 0x83435a83cd040a) (w 0x6bc35f83c51a06 0x6ec0fa86af0cea 0x121c3d787ad037e 0x1ec04380810e4e))))) (q (q (q (q (w 0x25ca0cdc1bb037e 0x1f20d7c2330392 0x6bc03e41c98142 0x1bc5f681c9005e) (w 0x66e0dd819b0f06 0x1a6427681a10e4d 0x1a0c1ef86b503ea 0x66c0df83c50142)) (q (w 0x1eb403e81bb0d7e 0x13b404a87828393 0x6bc26483c5012e 0x1a640cd80250d7e) (w 0x7243d081f50d5e 0x6fc0dd807d0f5a 0x664409402f805e 0x1a0a03ec1bb005e))) (q (q (w 0x943ce807d03ee 0xbe0dd802f1026 0x1f610480bb1471 0x25618281d705d9) (w 0x11641f383c90799 0xd8419a84bf0032 0x1abc09e83b5042a 0xf34102409783ea)) (q (w 0x41c081879b0fce 0x184c16083310196 0x51c1e640cb83ea 0xbd40bd8215010e) (w 0xb043cd87e7040a 0x101a081c1f50c26 0x5ec10a8087028e 0x7d430982c105ea)))) (q (q (q (w 0xe8c20380fc820f 0x12d42008403003a 0xad20cdc2c1028e 0x10c434241af832e) (w 0x16666980588377 0x21343fd8c5b03c5 0x12441f28492837f 0x7de2de866a8393)) (q (w 0x17e074816f00bd 0x124a04cc09901b1 0x2102074c491023e 0x2a7c1b0411f860e) (w 0x4f4265816f842a 0x8d6420819d0ee2 0x8d2136ccfd0d51 0x64c3c8826d092a))) (q (q (w 0x29c46987908327 0x1d5401287ed00de 0x3ac20442358326 0x19400083950b1e) (w 0xa4c5d2811302c6 0x1e42032c841004a 0x1dc407e8107031a 0x107c102811f05ae)) (q (w 0x210442b87b71066 0x1d5403288690932 0x13d413684950326 0x28bc56f81fc81fb) (w 0x1cc2083c0251376 0x41c13a82910d76 0x7d435b8613046a 0x21a407e827103ba)))))) (q (q (q (q (q (w 0x13d4136849500ca 0x33f407240659082 0x4240bf88770d6e 0x1bc05783910f22) (w 0x125424f82c9062e 0x207c13883970302 0x64c3aa80250fda 0xe2403340fd80ca)) (q (w 0x14178848d060a 0xf8c4f240058202 0x14247845506c2 0x102c24a84970932) (w 0x19a43668cfd07e6 0x215c42081e303da 0x7841fb81930eaa 0x19406c80fd10c6))) (q (q (w 0x1cc2033c0250fda 0x1dc408f8421032a 0x21040658791031a 0x20cc0c98755004a) (w 0x19603280d900ce 0xae2033c1470429 0x3ba00dc01b003a 0x36200ec04d009e)) (q (w 0x89c06c40cb8516 0x41e1ff89ea81fb 0x20e2089c0651099 0xa2c1fa411f9102) (w 0x6cc0d8826482c7 0x1d8408587e28327 0x42e3f3879b0fb6 0x7f616b83fb097d)))) (q (q (q (w 0x2f2085c10b0fc9 0x114432d40bd892a 0xb3c06882278566 0x9b619f8604846b) (w 0x4ea145c24b04e1 0x2f2159c41909a6 0x7d412786390d32 0x260a05ec42103c6)) (q (w 0x5fa15ac5190a36 0xfe441c42f5821e 0xc5e2138422860f 0x7f21b6c1670825) (w 0x7f60fa86af0996 0x13241f9849502dd 0x147428d81248723 0x5a60b487f6824b))) (q (q (w 0xe8c1d681d5079d 0xbd20eac67707de 0xb042034087810e 0x184c1b3838d041a) (w 0x93c07d82d7078a 0x1fdc0b4880303ea 0x3ee3fe879f1002 0x279217ac06d0b25)) (q (w 0xc35283f31936 0x184c10682c1010e 0x1f6c40181f5078a 0x123a106c79f0fee) (w 0x82403e80bb0762 0x7ee25481fa80fb 0x246c63084ad0245 0x1eda104c00b002a))))) (q (q (q (q (w 0x6de0d981b714f6 0x184c0d180f505bd 0x118c3ed436783ea 0x7d430983670fc2) (w 0xba43b34367804a 0xbe43c6438d9066 0x68439540cd819a 0x201216fc9ef05be)) (q (w 0xa5c00081690056 0xae1ca8c8513fa 0x125419381a10ec5 0xfc39281130056) (w 0x1fec3fc84c90fee 0xac392403f86ce 0x44c3a1839d095a 0x1fdc264803f0212))) (q (q (w 0xae1b387fb0ff2 0x184c0b080b305bd 0x69402c403f83ea 0x15441c8035017a) (w 0x1abc012848f08aa 0x1d3202ac10103ea 0x1254256803507e6 0x20ac264821880b3)) (q (w 0x123c02a84551052 0x404084811300b2 0xac0fa86af007e 0x362015c367004a) (w 0x6940c740558066 0x1f6c08183150e82 0x2f63f287e30fc2 0xae1b380250056)))) (q (q (q (w 0xd43a6814d0721 0x169c2de85db063e 0x9402c848f08aa 0x42408081ed0de6) (w 0xac1b3803f055e 0x1660d28742807f 0x4ac1e68725040a 0xb043cf87fd00ce)) (q (w 0x482081c1f50c26 0x123c54b803901ba 0x1254558831f190a 0x40408483650e86) (w 0x1fe43fb80870206 0xfc3fe879f0ff6 0xac0fa861306ce 0xac01280bc8057))) (q (q (w 0x111c08f402b86ce 0xe5c05484950826 0x5ec10a806f04e2 0xd445d87428073) (w 0x9c407184ad00de 0x9401c81010212 0xe60fa86130056 0x149c138849f0635)) (q (w 0xe4145403f838a 0x512015c02b004a 0x23a41c64039833a 0x732054c9091252) (w 0x318c53d40bd9426 0x37613587ed0fde 0x6c40f088530089 0x11615782311956)))))))) (q (q (q (q (q (q (w 0x7b4471821f01ba 0xac01281e3120a 0x214c0bb40dd8226 0xa0413e845281c7) (w 0xef411a81ea8207 0x1e6c0b9843d06a6 0x44c01281ef0fc6 0x5da06ec0d901ba)) (q (w 0x53407887ab1076 0x146428b852c8257 0x7b436680e30206 0x38e10f8313036a) (w 0x213c081c3911085 0x43c175807f01c6 0x4ac10a83bd02fa 0xac06e81f50c26))) (q (q (w 0x2a0a06ec0d90226 0x1d02071c4151526 0x22e40388187033a 0x1adc00c81a10e46) (w 0x42c21e8353066a 0x374019817303ba 0x1f8c3f7879b0fce 0x116a00cc02503de)) (q (w 0x1c62d485a508da 0x2b4c19183cb0ad1 0x1a3c227815305ae 0x1b740ee87010d6e) (w 0x42e2b7883b03e2 0x43c0bd807505bd 0x15bc376810b0866 0x52444180f10f56)))) (q (q (q (w 0x3740198113029a 0x7d430981dd0dca 0x20fa078c02b0032 0xbdc046410b8722) (w 0xf3430e844f15a6 0x1242b4408d876e 0x1bb441d808d0096 0x1b9435b856f0722)) (q (w 0x5f40f886dd03ba 0x6dc095c1f50c26 0x43401982590226 0x42c0818215021e) (w 0x6406e803301e2 0xe443f140198056 0x123c1d8866a81bb 0x7ba078c37f1556))) (q (q (w 0xe401a4103804a 0x10e41194039804a 0xbc4182891f12ea 0x1bc139827503ae) (w 0xa4c0f688e302f6 0x640a680390056 0x247c2ea89ba8073 0xcdc2c7833d145e)) (q (w 0x9cc13a821700da 0x7d4309817d00de 0xe40158293004a 0x9406e40398032) (w 0xcaa01cc0390206 0x119c1c340dd92b2 0xbc4182891f12ea 0x1bc14a8a5103ae))))) (q (q (q (q (w 0xa4c0f6817b11c6 0x238c10f80448217 0xac0f1890503da 0x5d41ac883e808b) (w 0x87c0a686410293 0x36401581f50c26 0xe2456b88c282c3 0x3a40648279048a)) (q (w 0x42403783130e32 0xbac39787290202 0x8c539821502fa 0x184c10f8161077a) (w 0xac0f686cd03ea 0xf2022c0d9008a 0x5240fa861315a2 0xf6015821f029a))) (q (q (w 0x10fc59d856d006d 0x87c0a68149007a 0x3a201bc2a30056 0x20fc414852f0712) (w 0x8fc14382070722 0x1fc19f83130caa 0x6d4175810100de 0x8c0f5821502fa)) (q (w 0x1140598037077a 0x7d40f686130d9a 0x36410f802b0af6 0x11f407b87e0806f) (w 0xcac2b681030046 0xdc3f580d9043e 0x40a01ec0250056 0x89c0be4045806e)))) (q (q (q (w 0x85430980d1059e 0x1140fa83bd03d6 0x36401b879b007a 0x6401281130072) (w 0x5ec5e182f28033 0x47a01bc1ed11c6 0x69439640398032 0xc3c06c861314e6)) (q (w 0x1f940b9803303ea 0x6601c8019004a 0x53c20283a308ad 0x3ec0b4822f15a6) (w 0x1adc3fd87fd0fee 0x20140fa869903ba 0x43408783cd02ea 0x200c12f801d0fb6))) (q (q (w 0xe941c740398f3e 0x20040528bb3007b 0x10ec07740459006 0x1c417784b90382) (w 0x11417585a50b52 0x1a94342803907ee 0x43c08680030862 0x1f6c400879f0ffa)) (q (w 0x740f686f30d9a 0xa12001c80304be 0x1be40ea82390a86 0x200c3fe8029089a) (w 0x7d434c81dd0dca 0xf640b487f7100a 0x8bc569834108de 0x1adc3fd87f701f6)))))) (q (q (q (w 0x20140f886dd03ba 0x64400880304be 0x1aec22f40298056 0xa41fb87f900ce) (w 0x74001817b0036 0x1fec400879f04be 0x940ee86b71006 0x96400c88050056)) (q (w 0x1bb421282468007 0x15bc20583f30992 0x1fe40ee87010dca 0x1fec40087fd0006) (w 0x6440288030056 0x43c086812a8007 0x1e7c12c8003042a 0x200c3fd87db1002))) (q (q (w 0x64402802b004a 0x4340dd838e8007 0xaac1d74029821e 0x5ec17980850562) (w 0x1d0a01cc1ed11c6 0x113401c81091a1a 0x1ff4116853f0a86 0x7840f686cd1006)) (w 0xac40080250fb6 0x73 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,132506654736498),(1,1080987068354912287),(2,886458767849278178574245224486),(4,12987210468605815431256),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(12,123157785042975),(13,517972787932028935),(14,58830448975883),(16,7261360160768999016160686343028808),(17,43433863667738),(18,183),(19,4169446099150908555281),(20,193140409412957761349448032266),(21,15503671327),(22,569507429583138232027809628207),(23,94018043199622),(25,15033819232),(26,819738701105192983),(27,6494042074120477466646),(28,6862706771503400476703),(29,1040455770481967273),(30,1468231208118312966),(31,127007486181518),(32,62265066808017147323080719),(33,132506654802095),(41,69520835506133846121111594),(42,15033172014),(43,114363102224523),(44,102264312643608),(45,1035951623313670344),(47,126458132840562),(48,15100739608),(49,927841040919289871),(50,868449),(54,1941675),(62,72846303901340757157658739),(67,1288072927828500487),(70,479136349998602960988286626357102025719814),(71,134704402956403),(72,123155906166814),(73,106394327572149130518200374),(74,1396217600518053938),(75,156547669236556464984392350905939741892637),(76,113809185431598),(77,8523413689381267243055),(79,116561924391106),(80,12550791327),(81,104579684166878301153353758),(82,8486340006663701348390),(84,15385512384765018882107),(87,1859699),(88,98968060395688),(92,1080987069696442410),(93,14564294850),(94,16175128783),(95,932341339932188702),(97,199018853261347),(99,53332488609809),(101,132503030833198),(102,1585399024054968408),(107,34458075608697675058839579),(108,1425454),(110,72844274403668141605183530),(112,1085486271143887029),(113,69520872489714885332385934),(114,193520556802136),(117,130304208887976),(118,72845455409661261185933454),(119,58830449360938),(120,8855473102056431206515),(121,123707272380446),(122,123698749366295),(124,1657386792527724592),(126,102815948431406),(127,6125842350033990642884361899597862),(130,1657386792527921200),(131,109411956121223640170160143),(133,72844643608786480803340310),(136,1013393482733314071),(137,1835114),(138,1532018),(140,8265069173412978876431),(141,8855364983772758269967),(144,116010825957491),(146,25502195772),(147,14020534388105281364028),(148,6510215197),(150,15101026328),(151,16376045721),(152,123155906273310),(153,111230030769504917283151920),(156,15089589791726120427526),(157,193520556802128),(159,208914994659388),(162,102265050619931),(167,222846737750257574251306500102),(168,1080990369238917320),(169,1711499805970874428),(177,8892366574258851537069),(178,118757927313522),(179,1085484072456282306),(181,131952066846832),(182,6899879516919020281999),(183,972828103154065434),(188,10201333784),(189,2080555022),(190,157232243359758),(191,157232243326990),(192,127007486214338),(193,16376406185),(194,851283145722814632),(201,166029410197518),(203,8486511180284925698087),(205,3724613747799689189566023328769629919654436891),(207,1085494518957392046),(211,6641602578040927518875),(215,569520124632220564321810636822),(220,873790146729820294),(222,873796743799586950),(223,8264979067332349779982),(225,14905419600110310195234),(227,873797843311214726),(228,108861718675571),(229,12322906976431257542670),(232,30790016974870),(233,118761484501107),(237,255045873156951779398740230154),(238,413),(239,123705461227667),(241,432),(243,10536534032),(244,127008761045161),(246,420),(248,416),(250,428),(251,1080990368903266421),(252,424),(253,16174882931),(254,3579078221298399395855),(255,132506655146150),(256,1612345298024603689),(257,891425031278863905493223014470),(258,15052993577442152669209),(260,13087719582),(261,2332742054721878788405404268511246),(262,510087517951317060035281371167),(264,481935743771099215),(266,2080587798),(270,98967590625448),(273,10994520702001000833034),(274,14905446625006609326090),(276,132502896558222),(278,886434588225968631786351575087),(286,60149737269758787654810196241998233606),(288,34456525915544701768908806),(289,124523344187269095199424524),(290,117108257243250),(292,14027399283),(293,14564114486),(294,13893181555),(295,6510280784),(296,16107815071),(297,842260551895662620),(299,10552249258074939187222),(303,1035930176594927674),(309,1035927977571672118),(310,2028377149487147582856308617043978),(311,91277847448039477437923375),(312,15503917263),(317,97318457401482),(319,8855473102056364507251),(326,517972787999858726),(327,134704403030131),(335,127558181650547),(336,132505044066449),(345,193520556695629),(346,1657386792058101839),(347,1837530227665338408),(348,517972787932479526),(349,1612416773058781282),(351,63779392733266),(353,8855148803294063091727),(354,837769598330101906),(355,13577312602188029493265),(356,113813212414094),(360,12322906976431257542726),(363,6510313552),(366,8486434621845811880075),(368,15503532147),(369,131956496031856),(370,7785513052),(372,114860719424477891580616733),(378,132505111232683),(381,481918149437308975),(382,8892285520462017511618),(383,100949475383917387656323089),(384,1085494515870302376),(385,8855473084461963599987),(387,1008919572671856666),(388,16376332477),(389,13577650416143098060908),(390,101716638163116),(392,1855545175393804336),(393,26391433527334),(395,8486430078658799296554),(402,62266837758503016538882063),(404,1080987069696835665),(405,517973337956999210),(406,463901001410535438),(407,134704335569011),(408,43433863667734),(412,127557040619704),(415,14351814606019314769930),(418,1711427238203187229),(419,1085494518957334699),(426,113809520910451),(427,8486430097902803140723),(428,463901001343385614),(432,50583642456090),(433,963141228878316783730038136855),(434,2028481148239097785172451578339351),(436,3579078221298265104398),(438,8892285520461749043342),(440,594280738806936846278479700010),(441,1035951067315855456),(442,508965588275159088),(443,16174620787),(444,123157785862240),(445,1035946675645587662),(448,1035946675645563080),(450,15503843481),(451,1085464278696517766),(453,91282385720947998554710030),(456,53332421107738),(457,8486475167988165754995),(458,14496997490),(463,131951932342296),(464,1080927140004552803),(468,481935193209544730),(469,12987588777571517210712),(471,264949393471234821048244518918),(472,134704335847539),(474,50029859676174),(476,797193762584780814),(477,15570739314),(480,486447589735653418),(481,1823976541990764550),(486,1841990940500246534),(489,13691871370),(490,14020606473185700462652),(491,199017712181283),(493,127555698327667),(494,1747451636638908488),(496,6510280733),(501,63779392602162),(502,4169428061659701960721),(504,1711431637659377756),(505,6510305368),(515,1751918947952836614),(516,8486322025807343861928),(517,6510305360),(526,950359589014364275),(529,8486430078658799058986),(533,1859771),(535,62129588371516),(538,14496981139),(539,868406),(541,17531121683048928624328710),(544,1008893737839968352),(545,1099010265910616264),(546,1085484071449370769),(548,190771777732688),(549,1824012831176761416),(550,517976086736068650),(555,15052993577442286829597),(558,15052993577442018426905),(562,62128917250127),(564,123614399202678192780468234),(565,1040445323443585139),(568,114906549280816),(569,8597218666330316988586),(570,711654509541720094),(571,1008893188419223582),(573,69519949891265580780347408),(574,56221766010628594618064922),(575,11437499269896189689875),(576,6863008536317665861658),(577,247603725516224686323537100806),(581,1597494),(593,15034196169),(600,86871150166046),(607,1558296054712582170),(625,10552618559841855856654),(630,12322861933837510909966),(660,127008760782983),(676,1621357445551554600),(679,16175128745),(685,1080992019110232232),(767,711647911263723535),(777,3514655),(778,3547451),(795,127558852821199),(796,3547423),(801,3186987),(803,927828394320977935),(820,3547447),(821,1099010265910542536),(833,711649014735487006),(837,1035908187906162790),(844,3514703),(852,6510313560),(855,3514715),(861,1585329197751689233),(863,80273610948714),(868,113810125045895),(870,3449191),(871,247605539200129040543652315146),(878,3416427),(886,13577312604388663763017),(889,3449203),(890,131951999426590),(901,131956428611680),(966,1080977166776877137),(974,819735405792378934),(980,927821796849270862),(983,1008886590141939808),(986,109416641823901944197537822),(991,932356183070220359),(997,5973368903),(1012,819754099772031030),(1035,62129588273200),(1066,1035926881885814886),(1082,8892267494516890919078),(1094,8855364983771751915550),(1098,8855473062466563088465),(1100,3481959),(1106,3481963),(1107,102816686669997),(1112,104579684166878301086433358),(1113,810742502202245148),(1115,27202970889757340920266758),(1129,10551974489564368805902),(1135,3514721),(1137,3449143),(1142,707150362641645626),(1146,3481903),(1147,67705712620638843091812430),(1154,3547439),(1158,8486322008206566809616),(1159,932341891634380959),(1162,87421308977242),(1163,842260551895662682),(1167,132503769120943),(1174,108203104070562660382826534),(1182,711631969956159518),(1184,1008892084880662555),(1187,8892285521011236274349),(1193,15033663581),(1196,132502963200105),(1198,1035927975893524519),(1206,127008761045127),(1207,7600900817820719300686),(1210,103915594293390),(1211,12322934001327489499150),(1212,7158178969948368552070),(1215,29922832695026112912244742),(1220,13208332681418425950255),(1221,69519064483545852848431127),(1224,127008761307302),(1231,16174686254),(1237,1711429987989159996),(1238,113812742193290),(1239,8855473083357954695207),(1241,13893181590),(1254,132506722107595),(1257,6715263390866586460175),(1266,53332421525578),(1267,15101214870),(1269,1630365194696540234),(1273,1035930179346415677),(1275,12765628834750780792858),(1278,837768498281513018),(1281,262466865186225991416331452422),(1287,63779258589244),(1289,16175128771),(1291,107212048482320),(1292,7158129430352400441490),(1294,132506654843053),(1296,13960339651),(1299,15101296848),(1301,86866720808990),(1320,1085463728873414798),(1321,12765628834200219279389),(1323,2914918868503522131982),(1336,1288059732078313497),(1337,1288055334031802385),(1338,56826413423925238221193362),(1341,62129588420650),(1345,8486322025257252274310),(1351,1085466478122352670),(1352,13318999609771288756258),(1354,14094483479),(1357,1072128615400135867292757213198),(1367,1843395),(1373,8855446057364291846193),(1381,8855473062466562695215),(1382,132506721845420),(1385,1585329197751697487),(1387,1612416766616059942),(1388,13208967753839285944358),(1399,1666395090622799925),(1401,127007485812883),(1404,114363101986891),(1421,127557845844085),(1423,10551947467966604615705),(1426,7158124910807975280774),(1429,113812541137055),(1430,8523413689381267292294),(1432,127008760971335),(1434,8264857502583775559738),(1436,96768432914478),(1437,1085497266461343889),(1441,1040455772629573779),(1442,109412078534791),(1443,10469777501),(1444,56826413423925238221193367),(1450,100949253977952506867752974),(1455,96768768532615),(1459,8892141388778314014750),(1462,16175005865),(1468,123705661571100),(1487,8892344068353730928655),(1490,16174678185),(1491,8855364996965891448886),(1492,7600878300365559554063),(1497,13208386729564038815782),(1513,86867861291024),(1516,14020034461607131578397),(1528,711654513434615946),(1535,203417369329699),(1539,104579684166843116713918490),(1541,102816686661805),(1544,109412029908202684592807978),(1545,12617900201),(1573,98967590600810),(1584,1769667),(1586,8264843986837359870045),(1598,132506722099345),(1625,123323641973908741550309414),(1634,927794855592730641),(1643,1080949679992332315),(1658,131955220652110),(1669,108203104088588605979025455),(1675,98967590600794),(1679,1080963428250927248),(1680,7600896314764337471503),(1686,6862837345655286128655),(1702,8117396149881932038292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577461 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xfb4392810900b1 0x943ed802b1002 0x64402800301b2 0x1661668240808b) (w 0xbcc178808500fe 0x114033c21502f6 0xc06c81e10072 0x7b447187db1002)) (q (w 0x64402802b004a 0x14bc1c482fc8007 0x164c04f853f07d2 0xe60b389b30b2a) (w 0xe2a022c20d0ff1 0x241413c82a31a5a 0x1c6015802503c6 0x1143a182450071))) (q (q (w 0x1fec3fa81010212 0x1f6c0f081ed0d9a 0x1c40158801004a 0x78403380190006) (w 0x7b447187db1002 0x19e01580250032 0xe40b381d710e9 0x4240228743048a)) (q (w 0x1f6c40087f50202 0x640f686cd0ff6 0x364149802b004a 0xbc201cc00300ce) (w 0x1c940eb807500b2 0x1bc023810b04ea 0xe410a817b006e 0x1f6c03380d90526)))) (q (q (q (w 0x9400c81ed11c6 0x52c23e40378006 0x1e7c1fb8c7d0052 0x72a01cc0250fb6) (w 0x34841b2820b09ee 0x1ff40b980390fee 0x1a6440187fb0f3e 0x14fc12c800303ea)) (q (w 0x1f6c0f080a5074a 0x7b4366822d1002 0x640158037004a 0xa400e847c8073) (w 0x200c3cf83f718fa 0xe9429f825904be 0x20043ed81e1014a 0x940f686cd045a))) (q (q (w 0x115c06340458056 0x53c1e68655050e 0x7410d8363040e 0x34840118359065a) (w 0xe9401c80450fee 0x5cc0f0822d014a 0x1fec400879f0ffa 0x15ec0f686cd1006)) (q (w 0xac01b825f0006 0x643ed810d021e 0x105c0944039804a 0x1441e6404590ea) (w 0xb5c195856508ae 0x16542c784170ada 0x2945d983a50a7e 0x6743b1804503ae))))) (q (q (q (q (w 0x1d0c01c80d90526 0x1ff40878109021a 0x1fec3ed88010f3e 0x1b740f686cd1006) (w 0x97c001802503e2 0xe600c802b006e 0x1e429f8c7d0e49 0x5cc012822d1a42)) (q (w 0x3745d940458056 0x9d413981d7042e 0x1bc02280d90526 0x200401b803902f6) (w 0x640f686cd1006 0x892001c0030056 0xcb402682390786 0x434087817506b2))) (q (q (w 0x5f402789768033 0x14078402b8102 0xe607a8002806f 0x852022c0250fb6) (w 0x247c06c40398072 0x13e0d18002809b 0xd43f682e90ec1 0x1abc30a8701008a)) (q (w 0x78c0ee82150072 0x6a40a2802503ea 0x852001c04f0006 0x2a4414403981ea) (w 0x9bc05b8358808b 0x1aec4d7404f843e 0x27342064059921a 0x20044c4853f0712)))) (q (q (q (w 0x1e4a033c25f045a 0x1c63c3871d0d76 0xb5a013c283004d 0x1e2203ac88d0262) (w 0x1fda040c00306f2 0x102c3f14045808a 0x29624a8c60813f 0xeaa054c1a100e1)) (q (w 0x135c1a240098012 0x4a205bc56f0167 0x20143928763085a 0x37603a87888193) (w 0x1e4c05b80a90eb5 0x1da2054c0030efe 0x2da074c71b0d76 0x237c07481dd0e02))) (q (q (w 0xba442140b783ea 0x63406480b70ee6 0x185438080a9032a 0x78c0ee86af11be) (w 0x25fa054c11303ea 0x76415482ad0486 0xbec05a807700e6 0x6fc40b831314f6)) (q (w 0xd0c3fd821f03ba 0x2aec396876b0e16 0xcc0ca818d01b2 0x2a43c487fb109e) (w 0x8a2019c0030226 0xbd42044073814e 0x12545b680d9133e 0x2441f98417009e)))))) (q (q (q (q (q (w 0x2414012871d0f0e 0xcc089877f03c6 0x2ca03bc0030f1e 0x68459d875b0ada) (w 0x77438080770546 0x1de01980030efe 0x3b2054c293121d 0x29e0128293014e)) (q (w 0x105c03380b381b2 0x1b3401287630252 0x127c248406783da 0xe1c0b38b5f0062) (w 0x2cac03980a9014e 0x9e44ac40318526 0x87c1378d0b0656 0xc406c82fb13e6))) (q (q (w 0xcc0898067055e 0x78c4828077031a 0x17a033c1ed0d9a 0x59414c8947058a) (w 0x2db41ca802513fa 0xba4395405f892a 0xba441f40738e36 0x17c039804f0ede)) (q (w 0x1aa416b84171442 0x19c0188b4701b2 0x1abc48286150e02 0x44c0fa81e303ba) (w 0x1dc0c681950066 0x13e00180908063 0x6843ad84d70145 0x1abc02784210e3a)))) (q (q (q (w 0xc3bf878503ea 0x1084094404f8062 0x17e39287630fee 0x2d1c03980c70089) (w 0x1c040f1861503e2 0x7d4357805f03ba 0x13c0ca818d008b 0x10a018c1130062)) (q (w 0xabc0cf81ff012a 0x2021c025015e 0x152c02183bb151e 0xc3bf81e30cd2) (w 0xca000c0330062 0x44c0228031017a 0x204000818d032a 0x1e1c1748b788003))) (q (q (w 0x1abc001877f0f22 0x1c040f1861503ea 0xa4406c403183ba 0x40cc80308067) (w 0x10e0f980d88063 0x362022c2590159 0x9a406c404f84ee 0x19e13380d880bf)) (q (w 0xa92039c28901b1 0x25d406c407784b2 0x25654180d88103 0x2cb2051cb2501b1) (w 0x286406c40a784b2 0x2b60b680d88153 0x36205acc1301b1 0x2fc06c40b79816))))) (q (q (q (q (w 0x2fe52880d8817b 0x347a063c18501b1 0x9640cf40c984b2 0x3b60f480d881d3) (w 0x362078c96d01b1 0xc3406c40f788e6 0x40e20480d881f7 0x3fa085c25904f5)) (q (w 0xec06c40ff84b2 0x47e16e80d88077 0x362095c97901b1 0xd1c06c413182c6) (w 0x28605080d8828b 0x3620a4c2591575 0x421b40d981c6 0x105c05987ee81c7))) (q (q (w 0x38c094842f0902 0x50c3f284d70686 0x1df40c687610fc6 0x9400087db0006) (w 0x132c22489f68167 0x1f8421087e30286 0x1d8439180e30166 0x1df43f2818d032a)) (q (w 0xc01280010fb6 0x401880f28003 0x1692000c0250006 0x2c6a001c51d0a2e) (w 0x115429783eb0a7e 0x404248848f0712 0x1b340f1866905e6 0x11e413f403183da)))) (q (q (q (w 0x2192059c9e70886 0x2a442a440e38742 0xe2456b89cc81e7 0x50e0b3836d0822) (w 0xfe0c0837d007d 0x1042052c0a5049d 0xe24209414d939a 0x20ac1f08766829f)) (q (w 0x58e190800082c3 0xcaa08ac1150001 0x596426884b0e16 0x20b3c2bd0001) (w 0xd3c00041698692 0x5760ae800082db 0x20acc1590001 0x56c000415582aa))) (q (q (w 0x5ce1a6800082b7 0x20abc1570001 0x58c11141778676 0x61619980008303) (w 0x207ec0fd0001 0x8ac00041878696 0x67e1a88000831f 0x20d8c16311d9)) (q (w 0x229c00041b7922e 0x6fe0b1843a8377 0x20e0c1631669 0x29d400041c59692) (w 0x2b60568000839b 0x1b3a05bc0b70001 0x31c00041d582c6 0x75e0b188b6818f))))))) (q (q (q (q (q (q (w 0x20f4c2530001 0x47c00041eb92de 0x4b60968000823f 0x2095c12b0001) (w 0x28400041318262 0x621580008143 0x620f7c1630479 0x9ac2d4401982c6)) (q (w 0x34608680d101a6 0x26b2069c44d0fd5 0x26420841638732 0x7fe15a882c83e7) (w 0x2e204fcba7013d 0x304441a40b9842e 0x66a106c8651086 0x107c2328ad307ae))) (q (q (w 0x77435b81e30c72 0x7e445281f50d32 0x77437281ff0337 0x10b409481d68433) (w 0x5ec39580cf021e 0x364037809902fa 0x27ac10b8051077e 0x20fc420850d089a)) (q (w 0x78c31c87e31086 0x6fa028c1f9114a 0x280c226842f0476 0x123c22a89e517fe) (w 0xfcc2648425092a 0x5ec080810f0816 0x51c0f686f307ee 0x24b417940cf8296)))) (q (q (q (w 0x2341df81e513ca 0x10a43db88570822 0x85c205844d082e 0x26b41c48399012a) (w 0x47c067806f02ea 0x77435b81e30cd2 0x52c0a381f91132 0x12540fb408d80a2)) (q (w 0x15bc1f984c905ca 0x7cc39140cf90c6 0x102c35d83bf082e 0x2343f6826b13d6) (w 0x22940ee86b7019e 0x236126805103f2 0xa4067c6d30405 0xe2406740d9867e))) (q (q (w 0x1bc00d89ad080e 0xfcc1d380d902f6 0x1fbc07188690816 0x2343dd885b10ca) (w 0x47c1fb81470296 0xe4402881f91132 0x26457c405180a2 0x1c449e84170aca)) (q (w 0x1e3c04887910dea 0x7e445281dd0d6e 0x602028c11500a2 0x1bb411c83dd0c86) (w 0x11342b78375099e 0x21041598ad30056 0x20a441d8843107e 0x1b9435b81e30c72))))) (q (q (q (q (w 0xae0fa869903ba 0x21a2038ccf50845 0x236038841f041a 0x16fc0ea85430041) (w 0xb94286823b05a6 0x20c467a883307aa 0x1b940ff8219084a 0x7e444c81dd0e02)) (q (w 0x860a584c90816 0x20d4434808703dd 0x51c0a5802101c6 0x22940f186390722) (w 0x102c1d3808d03f2 0x1adc45280cd0056 0x1d40ee81f9013e 0x8602a8051022a))) (q (q (w 0xae09880f71599 0x2e9407d80c70099 0x146098804d933e 0x71a010c0250042) (w 0x104a03ac15902ae 0x1434043c14d0576 0x6dc1d487a8811b 0x56c0ae813503d2)) (q (w 0x8605080208133 0x184c0bf83b50069 0x11343c8403583ea 0x1134420409f8f1e) (w 0x4443b040cd907e 0x3360668842819f 0x184c0bf8035019d 0x267c015403583ea)))) (q (q (q (w 0x1e1c37a83c08057 0x1f82067c7910f0a 0x68c3f6876114a6 0x34c3f740f78fc6) (w 0x27c3c940d38fda 0x3ee226872e813f 0x252073c0e7065d 0x3da04ac11f02c6)) (q (w 0x11343b840398072 0x85466b813d0ede 0x33404f80d301ea 0x85c07e81a3009a) (w 0xcf405a41318042 0x2b42668103085e 0x1e1c05e87930eb6 0x25403780350f22))) (q (q (w 0x2560d181a90056 0xd6c1ae830302ed 0xd40378b39009e 0x1ed201ac1a30352) (w 0x1e3c3c28787127a 0x229404a8035015b 0x84098802b03f2 0x2fc40ef402b822a)) (q (w 0x8408f81a302be 0x1abc01c40358056 0x229401a80ad03ea 0xac09a802103f2) (w 0x2ca010c11500a2 0x5ec252824d0202 0xe4c23c84428057 0xd6252824906f6)))))) (q (q (q (q (q (w 0xdfc14f83b303a5 0x129401a805b144e 0x335c1f88770806b 0x9405080208073) (w 0x1d8409e83a88043 0x1df43f687e10fc6 0x16e05580a280a3 0x61404ac31906bd)) (q (w 0x2bc07680a3843a 0xfa055c0fd0042 0xfe01080ab00be 0x210c16880330651) (w 0x1b940998869106a 0x7d40ee80b90d32 0x2c7c395405f84f2 0xb1c019812d0e36))) (q (q (w 0x184c372810519ea 0x7d40ee80cf00a2 0x17c17181a304f2 0x14f429f8389007e) (w 0x4ac05580670a72 0xfe01080af042e 0xfc05780f10041 0x11ac1c28122807f)) (q (w 0x2da033c02100bf 0x4c05780211686 0xfc01080af0076 0x5a40bb40ab80ce) (w 0xfc03380ab02ce 0x2ae0b981cc80cf 0x5c426186a900a9 0x129424a806b00ab)))) (q (q (q (w 0x36c0cf848f0176 0x67c0bb81c5083a 0x2bc01d80ab0026 0x16a035c03f0042) (w 0x31c0198187001e 0x25040cd8cd68067 0x1bc0be8153024a 0xf5401980130102)) (q (w 0x1c040fa8613067a 0x16e06e895303ba 0x394040c941060d 0x71420e848f092a) (w 0x254c06e805b02ee 0x84057803b00d6 0x19c0fa88df007e 0xcc0c3801280b7))) (q (q (w 0x4e01080af0076 0x5dc0e2841d13cd 0x19c01f805b0026 0x129403480548027) (w 0x12540bb81bd0176 0xb6416d82d50bb6 0x4c0b6817702ce 0x1aa40404033807e)) (q (w 0x1254252895301ba 0x5dc16d82d50bb6 0x19c009803302d2 0x2bcc02f4013807e) (w 0x295a019c0130042 0x1afc19283c51662 0x6c40f581b90d06 0x4d4010815702b2))))) (q (q (q (q (w 0x1bc0398b3880ab 0x16e0fa861302fa 0x1e1c3ad84cd180d 0x7d4357805b00bf) (w 0x2bc01d8055034e 0x4c01981350042 0xe443c6403b807e 0x1564a9830705ae)) (q (w 0x279c03080e7025d 0x854080810900aa 0x7d4357805f026a 0xec03a813500a2) (w 0x14a2009c0130066 0x4c021804f0002 0x608a8021007e 0x1f40e280df0151))) (q (q (w 0x153c1808a1d0196 0x8408a80af028a 0x4c0e7804c8027 0x605080250002) (w 0x4e4ae8059032d 0xd64431856f062d 0x8603883710116 0x19ac09e85bd0071)) (q (w 0x774380824d02de 0x5944a986a9092a 0xce06681ab0342 0xc4c161844d1595) (w 0x237c089801304ca 0xe60fc88f503ea 0x95c161807901f5 0xe40d481110056)))) (q (q (q (w 0x85c04f80d30066 0x8400081f50c26 0x410b80d3013e 0xae09381128043) (w 0x312c68b8bd91165 0xcf40d5802a8067 0x6943ab403982e6 0x1e4c3f78cd714e2)) (q (w 0xd7a01cc1730072 0x74201dc31d053a 0x7b447182ed1316 0x16fc3768096807f) (w 0x1b942b783f10186 0x7e445281dd0e02 0x1f8c3f287610fde 0x254c01f87eb0efa))) (q (q (w 0x6ec18281ab0226 0x68401d80b1052e 0x5dc0d282a70006 0x1c040fa86130072) (w 0xe0f686f303ba 0x110a01cc3b10305 0xd41268a0f0b7a 0x7d4309810104ae)) (q (w 0xcc015803913ce 0x61c19e81dd0e02 0xb0c271403382e6 0x184c0b980330f26) (w 0x84c1ed403383ea 0x176201ac31d06be 0x128c0a8855b011e 0x1fba01ccd4d0346)))))))) (q (q (q (q (q (q (q (w 0x1f9439187ed004e 0xc1401f81a30fc6 0xfc2013c19d0072 0x44c4a9856f0616) (w 0x6b201cc31f0352 0xee4432403b93ce 0xe40dd82c30fde 0x2c4013803b063e)) (q (w 0xa9c20e80db006a 0xcc0bb81cd038a 0x77437287010006 0x5f2001c0010042) (w 0x184c0c9817b0032 0x660fc88f503ea 0x81c11083cd1965 0xcb41ac80d1021e))) (q (q (w 0x14b40f686f302f6 0x860fc889903c2 0x120a013c43f029d 0x3bc00d85730096) (w 0xc200dc3590656 0x78417683050176 0xc600081ed11c6 0x7844c4803d0a59)) (q (w 0xec41c48ad88067 0x40405d848f0922 0xce201ac00103c2 0x7e444c852f0a7e) (w 0x20c4150872e8077 0x24201ec08b00f2 0x1434010403f973e 0x7e447a81930032)))) (q (q (q (w 0x1cc4013803a8033 0xf3434380330a1a 0xbc40da82b1060a 0x50c1c180350062) (w 0x7b447181f91132 0x22c042806f03c2 0x86000807900fe 0xb3410083af0035)) (q (w 0x85417882f301aa 0x342c15c83a501b2 0x20cc41687a70a1a 0x214045807f0042) (w 0x22642bd81e10032 0x40f688e303f2 0xec418f85da8033 0x4243a984ad091e))) (q (q (w 0x6e00c817b0202 0x3ac0e6800d07a5 0x10442c9838304aa 0x215421f829b088a) (w 0x1e401e88310e5e 0x6400d806f0116 0x86c079401b8002 0x861968359040e)) (q (w 0x22640468417007d 0x1e3c3c8800103f2 0xfc2cb402780de 0xffc1fe85650ada) (w 0x9c323878516ce 0x14fc1d28aef0042 0x1e4449e8d0b1312 0x6c3bb878b0f1e))))) (q (q (q (q (w 0x7b444c88a50de6 0xc2bd800103f2 0x4fc25987e28037 0x17042d282bf059e) (w 0x1c043f3823703b6 0xc60f686f303ba 0xe9410383cd056d 0xae41468263003e)) (q (w 0xc41bb87e8803f 0x5f4068801d003e 0x184c3cd857b02f6 0x1bcc0fc88f503ea) (w 0x1fb413587eb03da 0x274c21f808c803b 0x7400fc06f1752 0x1df40fc88990fda))) (q (q (w 0xc000801b0fd6 0xae40a780628007 0x25413c81e1065a 0x11a422e401b82d2) (w 0xc444698047026e 0x212c3b78a7107c2 0x1ecc42988650ea6 0x6ac0d081130036)) (q (w 0x32406080c5034a 0x7740b4809504f2 0xa200ec1f50c26 0x31400d4031874a) (w 0x5a404a80c90182 0x743c787910037 0xb6c16a85da803b 0x5a4069821702ee)))) (q (q (q (w 0xc000801d0496 0xd60f08312803b 0xee0fc88f504c1 0x25201ec10d08fd) (w 0x764136403f82d2 0x98c0bd821b0442 0x10e0fc88f50076 0x1cbc023c2a3007d)) (q (w 0xb2c000804300f2 0xfa021c8530f66 0xc021804b84f2 0x10e431878f003a) (w 0xcc28680470e61 0x22c03c83cd0d0e 0x6cc0f0803d010a 0x11c32340338092))) (q (q (w 0xd41968033004e 0x238c0fc88990006 0x74000804303da 0x76a013c0030096) (w 0x5ec110821b01a2 0x7e447a803b04c6 0x7a019c1ed0de6 0x1fb43be81f91132)) (q (w 0x7c0258032803f 0x1df43f587e70596 0x400e80270fda 0x6943a940038006) (w 0x8540848a730e5e 0x4d400081f50c26 0x6405d80e0803b 0x7e444c81430706)))))) (q (q (q (q (q (w 0x14b200cc00103c2 0x1eec07189890062 0x7e0f081f91132 0xa424884ad0e75) (w 0x342c15c85410712 0x42408080f50226 0x226400c801f03c2 0x1bc10a802303f2)) (q (w 0x7d4309817d00fe 0x4001801d026a 0x342c01882b88033 0x78400c88330f4e) (w 0x8c0fc8899003a 0x184c0be807f042a 0x4001813503ea 0x1bcc57780208033))) (q (q (w 0x78415c83a503da 0x760fc88991a16 0x1741e9401f8af6 0x7c03784150592) (w 0xe2449e878b0eee 0x860f087910572 0x15f4258844b0275 0xc09a832d1536)) (q (w 0xe940fa88df03c6 0x86c0e181e10572 0x24f4577878b013e 0x150c3bb81ed0de6) (w 0x22643c88d0b0f26 0x400c878f03f2 0x96c238840e804f 0x27ac1df802700de)))) (q (q (q (w 0xc0108793013e 0xe2449e81f9114a 0x1e3c0f087910572 0x11d2010c0010032) (w 0x17fc1fe84b10342 0x1e2c3bb857b003a 0x7600081e10572 0x743c98107004d)) (q (w 0x7e445280210f0a 0x7843c882b9127a 0x6600080190f1e 0x3e41df87bf0a61) (w 0x15bc4f5825d04b6 0x77437287ef01a6 0x7c436e81ed0d9a 0x1bc3f687eb04d6))) (q (q (w 0x7421f8086803b 0x5f439187e100de 0x1df43f58a730046 0x18e4366801904d6) (w 0xc09a81e303da 0x8643a540038002 0xcf4015401982f2 0x1b9400c819d0072)) (q (w 0x335a00cc1dd0e02 0x5f407a8019073e 0x5ec08481f50c26 0x115445888288033) (w 0x1d24256848f033a 0x5ec08081090032 0x117200cc1f50d5e 0x29c409c8129084a))))) (q (q (q (q (w 0x1d243b3811902c2 0x1e9c0d281a10356 0x214045811b105a 0x7d430980190c8e) (w 0x2bc00180e90002 0x25dc5e940198002 0x43c38a2b05fe 0x1e4c0fa86990f22)) (q (w 0xc07480190f0a 0x11da00ec001015e 0x12c427a888d0342 0x400c801d0c8e) (w 0xc00080af01d2 0x18dc107809a8033 0x4057801d9322 0x79a00cc0030032))) (q (q (w 0x2ea43f1805106d2 0x863f0877d0046 0x1abc01080f70fc9 0x643be800103ea) (w 0xc00c824b04e2 0xe6c0e44003804a 0x110420589148033 0xc00080450312)) (q (w 0x8e08e83548043 0x722013c0e90001 0x1e003811d168a 0xa601683890391) (w 0xae036810b0b25 0x6608e815b0031 0x63c17080770145 0x73c0c381cc8063)))) (q (q (q (w 0xfc0074033804a 0xb84018803300ee 0x40ca83290042 0x2bc01280270006) (w 0x9e0ca80028043 0x4c42780ff1055 0x7d446f895305ae 0x63419481e3120a)) (q (w 0x840018001004e 0x2d5448a4027804a 0x1ea43d78041002e 0x8740258052802f) (w 0xc60128217031e 0x125412586a9035d 0x4840bb8381054e 0xcc007831902d2))) (q (q (w 0x5c0c689530062 0x7ec1bb83570202 0x6540fa86990226 0xc0108025004e) (w 0x65402240178002 0x5c00681170312 0xa00bc0030002 0x192003c017000e)) (q (w 0xc00381c10132 0x11ec1b08cc4802f 0x724247838908aa 0xc1c35482d7092a) (w 0x6408e819512a6 0x55409a80250002 0x5c001800702b6 0x225401b827e800f))))))) (q (q (q (q (q (w 0x237c00482d7092a 0x1b340f1866903ea 0x732004c24d03da 0x26ac10b801b067a) (w 0x240b2884b109e 0x4c4a981dd0e02 0x44c0fa88df0126 0x405780a7004a)) (q (w 0x1b240c68195004a 0x382004c003000e 0x274007841107a2 0x1a2c0f08004801f) (w 0x1b340f186690052 0x1b2405780a703da 0x15c019800e802f 0x3c00b879c801f))) (q (q (w 0x1aa416b8495082e 0x9400186c90002 0x127c002400f86ee 0x65c42581890286) (w 0xfdc00787e511ee 0x7b436681e30cd2 0x2bc053818d12a6 0x1c36480250002)) (q (w 0x342a002c0090006 0x52456582d70afa 0x5ac049801304c6 0x78c48281f511be) (w 0x264a981ed0d9a 0x11840bb828f0611 0x3424784350056 0x1aa416b8495082e)))) (q (q (q (w 0x212c1b9801e801b 0x2400688470fca 0x254c0c4806f0326 0x654002818d022e) (w 0x44c05381e3120a 0xc00086c9015e 0x1aa2002c007004a 0x319401683610f96)) (q (w 0x57409a81b70382 0x2bc00e815b02aa 0xc00080050046 0xa000c007004a) (w 0x608a80010332 0xdbc00040038016 0x1e1b58000800b 0x2004c0110001))) (q (q (w 0x1e8c000400b802a 0x3e40a8000801b 0x24001800b005d 0x417382088023) (w 0x4e12880010916 0x285a00aca130001 0x2a541984017817e 0x400380051016)) (q (w 0x5ea00cc0010f06 0x1c0028783152a 0x1ec00b40058002 0x4009880b00de) (w 0x6400280110006 0x1aa2002c0010f06 0x82c10884bf01ae 0x540c5881b18ca))))) (q (q (q (w 0x72c20c841b0d5e 0x7d434c84ed142e 0x207c002880f078a 0x3c409880b0026) (w 0x2c0018009001a 0x5041e640078002 0x1d1c3b2820503fa 0x203c40581910316)) (q (w 0x3c0068813000a 0x10404180890002 0xc004880b000e 0x140cc80010016) (w 0x2001c0050142 0x160008813014a 0xc00284171441 0x8aaf0002))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h31 h55 h59 h61 h62 h80 h95 h96 h107 h109 h111 h117 h123 h124 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577461 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4059,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z972 18),(R Z1979 u55 55),Z3319⟩,⟨Z315,Z1189,(R u98 Z2160 98),Z3641⟩,⟨Z512,(R (R Z1392 u95 95) u123 123),(R Z2461 u16 16),Z3873⟩,⟨(R u80 Z751 80),(R u98 Z1737 98),(R Z2881 u55 55),Z3967⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4095,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1039,Z2020,Z3399⟩,⟨Z343,Z1227,(R u107 Z2253 107),Z3697⟩,⟨(R u107 Z558 107),Z1447,(R u98 (R u82 Z2583 82) 98),Z3900⟩,⟨(R u96 (R u80 Z817 80) 96),(R u34 Z1800 34),Z2932,Z3986⟩⟩,⟨⟨⟨Z194,(R (R Z4128 u109 109) u117 117),Z194,Z194⟩,(R u18 Z1095 18),Z2051,Z3496⟩,⟨(R u80 Z387 80),Z1274,(R Z2302 u61 61),Z3764⟩,⟨Z625,(R u62 Z1509 62),Z2653,Z3923⟩,⟨(R u18 Z894 18),Z1854,(R u62 Z2972 62),Z4017⟩⟩,⟨⟨⟨Z244,Z4148,Z244,Z244⟩,(R (R Z1153 u31 31) u55 55),(R u107 Z2094 107),Z3574⟩,⟨(R u65 Z446 65),(R u82 Z1332 82),(R (R Z2378 u109 109) u126 126),Z3809⟩,⟨(R Z667 u109 109),Z1659,Z2710,Z3944⟩,⟨Z935,(R u34 Z1922 34),(R u127 (R u125 Z3163 125) 127),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4079,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z985 18),Z1985,Z3327⟩,⟨Z319,(R u96 Z1210 96),(R u107 Z2205 107),Z3661⟩,⟨Z518,Z1402,(R (R Z2482 u111 111) u128 128),Z3879⟩,⟨(R (R Z776 u95 95) u111 111),Z1746,Z2898,Z3972⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4104 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1052,Z2028,Z3452⟩,⟨Z347,Z1236,(R u124 (R u107 Z2257 107) 124),Z3733⟩,⟨(R Z588 u16 16),(R (R Z1470 u31 31) u61 61),Z2598,Z3906⟩,⟨(R u96 (R u80 Z822 80) 96),(R u34 Z1811 34),(R (R Z2938 u59 59) u61 61),Z3994⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4134,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1108 82),Z2055,Z3536⟩,⟨Z406,Z1286,(R u62 Z2332 62),Z3784⟩,⟨Z632,(R u96 Z1527 96),(R Z2673 u60 60),Z3928⟩,⟨(R u82 Z906 82),Z1872,Z3001,Z4022⟩⟩,⟨⟨⟨Z282,(R Z4158 u117 117),Z282,Z282⟩,Z1158,(R u34 Z2119 34),Z3579⟩,⟨(R u65 Z452 65),Z1343,(R u63 Z2390 63),Z3829⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),(R (R Z2724 u55 55) u61 61),(R Z3951 u109 109)⟩,⟨Z950,(R u98 Z1937 98),(R u62 (R Z3198 u61 61) 62),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4085,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1007 82),(R (R Z2008 u111 111) u119 119),Z3335⟩,⟨Z330,(R u96 Z1216 96),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3680⟩,⟨(R u107 Z545 107),(R u96 Z1426 96),Z2513,Z3883⟩,⟨(R u80 Z808 80),(R u107 Z1777 107),(R Z2908 u119 119),(R Z3976 u117 117)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4108,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1072 u117 117),Z2039,Z3462⟩,⟨Z351,Z1251,(R u124 Z2266 124),Z3741⟩,⟨(R u80 Z604 80),(R u125 Z1480 125),(R (R Z2620 u55 55) u59 59),(R Z3913 u117 117)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),Z2946,Z4003⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4138,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1115 82),Z2060,Z3542⟩,⟨(R u1 Z420 1),(R u18 Z1297 18),Z2342,Z3792⟩,⟨Z645,Z1534,(R u124 Z2681 124),Z3933⟩,⟨(R u82 Z912 82),Z1882,(R u124 Z3112 124),Z4027⟩⟩,⟨⟨Z302,(R (R Z1177 u95 95) u119 119),(R u34 Z2131 34),Z3595⟩,⟨Z471,(R (R Z1366 u31 31) u59 59),(R u63 Z2402 63),Z3835⟩,⟨Z722,(R u98 (R u65 Z1695 65) 98),(R u62 Z2761 62),(R Z3956 u117 117)⟩,⟨Z961,(R u98 Z1948 98),(R u62 (R Z3202 u61 61) 62),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4091,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1025,Z2013,Z3343⟩,⟨Z336,(R u96 Z1223 96),Z2241,Z3686⟩,⟨(R u107 Z554 107),(R u124 (R u96 Z1433 96) 124),(R u34 (R u18 Z2557 18) 34),Z3895⟩,⟨(R u96 (R u80 Z813 80) 96),(R u107 Z1790 107),Z2912,Z3982⟩⟩,⟨⟨⟨Z159,(R Z4124 u109 109),Z159,Z159⟩,(R u18 Z1077 18),Z2043,Z3467⟩,⟨Z366,Z1264,Z2294,Z3759⟩,⟨Z620,(R u125 Z1493 125),(R (R Z2642 u119 119) u123 123),Z3919⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1838 98),(R u125 Z2957 125),(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4144 u117 117),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1129,Z2083,Z3553⟩,⟨(R u1 Z426 1),(R u82 Z1322 82),(R u62 Z2348 62),Z3800⟩,⟨Z652,(R u96 (R u80 Z1644 80) 96),(R u124 Z2693 124),Z3937⟩,⟨Z922,(R u34 Z1910 34),(R (R u124 (R Z3119 u123 123) 124) u128 128),Z4031⟩⟩,⟨⟨Z308,Z1182,(R u98 Z2151 98),Z3632⟩,⟨(R Z507 u66 66),Z1375,Z2456,Z3854⟩,⟨(R Z746 u16 16),(R u98 Z1731 98),(R (R Z2804 u117 117) u126 126),Z3962⟩,⟨Z965,Z1959,(R u63 (R u62 Z3267 62) 63),(R Z4055 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4060 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z974 18),(R Z1982 u55 55),Z3321⟩,⟨Z316,Z1192,(R u98 Z2163 98),Z3642⟩,⟨Z513,(R (R Z1393 u95 95) u123 123),(R u80 Z2474 80),Z3874⟩,⟨(R u80 Z752 80),(R u98 Z1739 98),(R Z2883 u55 55),Z3968⟩⟩,⟨⟨⟨Z113,Z4096,Z113,Z113⟩,Z1044,Z2021,Z3432⟩,⟨Z344,(R u96 Z1228 96),(R u107 Z2254 107),Z3701⟩,⟨Z559,Z1455,(R u98 (R u82 Z2586 82) 98),Z3901⟩,⟨(R u96 (R u80 Z819 80) 96),(R u34 Z1801 34),(R (R Z2933 u59 59) u61 61),Z3990⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4129 u109 109),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1100,Z2052,Z3517⟩,⟨(R u80 Z388 80),Z1277,Z2329,Z3765⟩,⟨Z628,(R u62 Z1510 62),Z2654,Z3924⟩,⟨(R u18 (R Z900 u2 2) 18),Z1860,(R Z2989 u60 60),Z4018⟩⟩,⟨⟨⟨Z261,(R Z4153 u117 117),Z261,Z261⟩,(R (R Z1154 u31 31) u55 55),(R u107 Z2106 107),Z3575⟩,⟨(R u65 Z447 65),(R u82 Z1334 82),(R (R Z2379 u109 109) u126 126),Z3823⟩,⟨(R Z668 u109 109),(R u34 (R u1 Z1663 1) 34),Z2719,Z3945⟩,⟨Z936,(R u34 Z1924 34),(R (R u125 (R (R Z3175 u109 109) u117 117) 125) u126 126),(R Z4040 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4080,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z997 82),Z1991,Z3328⟩,⟨Z320,Z1212,(R u107 Z2211 107),Z3663⟩,⟨Z520,(R u96 Z1421 96),Z2488,Z3880⟩,⟨(R u80 Z805 80),Z1752,Z2904,Z3973⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4105,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1057,Z2029,Z3456⟩,⟨Z348,Z1239,(R u107 Z2258 107),Z3735⟩,⟨(R Z590 u16 16),(R (R Z1471 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),(R Z3908 u109 109)⟩,⟨(R u96 (R u80 Z823 80) 96),(R u34 Z1812 34),(R u125 Z2943 125),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4135,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),Z2056,Z3538⟩,⟨(R u1 Z408 1),Z1288,Z2333,Z3786⟩,⟨Z633,(R u96 Z1528 96),(R u124 Z2678 124),(R Z3930 u109 109)⟩,⟨(R u82 Z907 82),Z1874,(R u124 Z3007 124),(R Z4024 u109 109)⟩⟩,⟨⟨⟨Z293,(R Z4159 u117 117),Z293,Z293⟩,Z1161,(R u34 Z2122 34),Z3589⟩,⟨Z455,Z1355,(R u63 Z2392 63),Z3830⟩,⟨(R Z693 u16 16),(R u98 (R u65 Z1689 65) 98),(R (R Z2726 u55 55) u61 61),Z3952⟩,⟨Z951,(R u98 Z1942 98),(R u62 (R Z3199 u61 61) 62),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4086,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1009 82),(R (R Z2009 u111 111) u119 119),Z3337⟩,⟨Z333,(R u96 Z1217 96),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3682⟩,⟨(R u107 Z548 107),(R u124 (R u96 Z1427 96) 124),(R Z2537 u117 117),Z3884⟩,⟨(R u96 (R u80 Z809 80) 96),Z1778,(R (R Z2909 u119 119) u128 128),Z3977⟩⟩,⟨⟨⟨Z139,(R Z4109 u117 117),Z139,Z139⟩,(R Z1074 u117 117),Z2040,Z3463⟩,⟨Z353,Z1259,Z2283,Z3756⟩,⟨Z615,(R u125 Z1482 125),Z2624,Z3914⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),Z2948,Z4005⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4141,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1119 82),Z2063,Z3543⟩,⟨(R u1 Z421 1),(R u18 Z1306 18),(R u62 Z2343 62),Z3793⟩,⟨Z646,(R u96 Z1538 96),(R u124 Z2682 124),Z3934⟩,⟨(R u82 Z914 82),(R (R Z1903 u109 109) u117 117),(R u124 Z3113 124),Z4028⟩⟩,⟨⟨Z303,(R (R Z1179 u95 95) u119 119),(R u34 Z2137 34),Z3596⟩,⟨Z472,(R (R Z1367 u31 31) u59 59),(R Z2404 u43 43),Z3837⟩,⟨Z724,(R u34 Z1720 34),(R u62 Z2762 62),Z3957⟩,⟨Z962,(R u98 Z1949 98),(R u63 Z3235 63),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4092,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1027,Z2016,Z3375⟩,⟨Z340,Z1224,(R (R Z2244 u43 43) u60 60),Z3688⟩,⟨Z555,(R u124 Z1436 124),(R u34 (R u18 Z2560 18) 34),Z3896⟩,⟨(R u80 Z814 80),(R u107 Z1792 107),Z2920,Z3983⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4125 u109 109),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1081 18),Z2044,Z3488⟩,⟨(R Z374 u16 16),Z1265,(R Z2297 u61 61),Z3761⟩,⟨Z621,(R Z1494 u95 95),(R (R Z2645 u119 119) u123 123),Z3920⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),(R Z2962 u123 123),Z4009⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4145,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1132,(R Z2086 u43 43),Z3560⟩,⟨(R u65 Z440 65),(R u82 Z1323 82),Z2368,Z3801⟩,⟨Z656,(R u96 (R u80 Z1646 80) 96),Z2696,Z3940⟩,⟨Z924,(R u34 Z1911 34),(R (R u124 (R Z3120 u123 123) 124) u128 128),Z4034⟩⟩,⟨⟨Z309,Z1185,(R u98 Z2154 98),Z3633⟩,⟨(R Z509 u66 66),Z1381,(R Z2458 u16 16),Z3861⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1732 98),Z2859,Z3963⟩,⟨Z966,Z1962,(R u63 Z3272 63),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4061,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z981 18),(R Z1983 u55 55),Z3323⟩,⟨Z317,(R Z1203 u32 32),(R u107 Z2198 107),Z3644⟩,⟨Z515,Z1394,(R u80 Z2476 80),Z3875⟩,⟨(R u80 Z755 80),(R u98 Z1742 98),(R Z2884 u55 55),Z3969⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4097,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1048,Z2025,Z3434⟩,⟨Z345,Z1231,(R u124 (R u107 Z2255 107) 124),Z3703⟩,⟨Z565,Z1464,(R u98 (R u82 Z2587 82) 98),Z3902⟩,⟨(R u96 (R u80 Z820 80) 96),(R u34 Z1802 34),(R (R Z2934 u59 59) u61 61),Z3992⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4130 u109 109),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1103 82),Z2053,Z3524⟩,⟨(R u80 Z399 80),Z1282,Z2330,Z3769⟩,⟨Z630,(R u62 Z1519 62),Z2657,Z3926⟩,⟨(R u82 Z902 82),Z1866,(R u124 Z2994 124),Z4020⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4154,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1155 u31 31) u55 55),(R Z2115 u109 109),Z3577⟩,⟨(R u65 Z449 65),Z1337,(R (R Z2380 u109 109) u126 126),Z3826⟩,⟨(R Z669 u109 109),(R u34 (R u1 Z1666 1) 34),(R (R Z2721 u55 55) u61 61),Z3948⟩,⟨Z937,(R u98 Z1932 98),(R u62 Z3192 62),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4083 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z998 82),(R (R Z2005 u111 111) u119 119),Z3331⟩,⟨Z323,(R u96 Z1213 96),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3665⟩,⟨Z524,(R u124 Z1424 124),Z2499,Z3881⟩,⟨(R u96 (R u80 Z806 80) 96),Z1765,(R (R Z2906 u119 119) u128 128),Z3974⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4106,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1063,Z2031,Z3458⟩,⟨Z349,Z1247,(R u124 (R u107 Z2259 107) 124),Z3738⟩,⟨(R u80 Z597 80),(R (R Z1473 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3909⟩,⟨(R u80 Z825 80),(R u34 Z1813 34),(R u125 Z2944 125),(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4136 u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1113 82),Z2057,Z3539⟩,⟨(R u1 Z415 1),(R u18 Z1290 18),(R u62 Z2339 62),Z3787⟩,⟨Z634,(R u96 Z1529 96),Z2679,Z3931⟩,⟨(R u82 Z909 82),Z1875,(R Z3016 u126 126),Z4025⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4162,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1167,(R u34 Z2125 34),Z3591⟩,⟨Z459,(R (R Z1363 u31 31) u59 59),(R u63 Z2396 63),Z3831⟩,⟨(R Z694 u16 16),(R u98 (R u65 Z1692 65) 98),Z2753,Z3954⟩,⟨Z952,(R u98 Z1943 98),(R u62 (R Z3200 u61 61) 62),(R Z4045 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4089,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1011 82),(R (R Z2010 u111 111) u119 119),Z3339⟩,⟨Z334,Z1218,Z2223,Z3683⟩,⟨Z550,(R u124 Z1429 124),(R Z2539 u117 117),Z3885⟩,⟨(R u96 (R u80 Z811 80) 96),(R u107 Z1780 107),(R (R Z2910 u119 119) u128 128),Z3978⟩⟩,⟨⟨⟨Z146,Z4110,Z146,Z146⟩,(R Z1075 u117 117),Z2041,Z3464⟩,⟨Z357,Z1260,Z2285,Z3757⟩,⟨Z618,(R u125 Z1491 125),Z2630,Z3915⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),(R u125 Z2955 125),Z4006⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4142,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1120 82),Z2064,Z3545⟩,⟨(R u1 Z423 1),(R u82 Z1316 82),Z2344,Z3794⟩,⟨Z647,(R u96 Z1540 96),(R u124 Z2690 124),(R Z3935 u117 117)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1905,(R u124 Z3117 124),(R Z4029 u117 117)⟩⟩,⟨⟨Z305,(R (R Z1180 u95 95) u119 119),(R u98 Z2145 98),Z3613⟩,⟨Z491,Z1369,Z2435,Z3848⟩,⟨Z735,(R u34 (R Z1729 u2 2) 34),Z2795,Z3958⟩,⟨Z963,(R u98 Z1950 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4093 u117 117),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1037,Z2018,Z3385⟩,⟨Z341,(R u96 Z1225 96),(R u107 Z2250 107),Z3689⟩,⟨(R u107 Z556 107),(R u124 (R u96 Z1438 96) 124),(R u34 (R u18 Z2561 18) 34),Z3897⟩,⟨(R u96 (R u80 Z815 80) 96),Z1795,Z2921,Z3984⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4126 u109 109),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1083 18),Z2045,Z3489⟩,⟨(R Z378 u16 16),Z1267,(R Z2299 u61 61),Z3762⟩,⟨Z622,Z1500,(R (R Z2646 u119 119) u123 123),Z3921⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1840 98),Z2965,Z4010⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4146,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1141,(R Z2088 u43 43),Z3561⟩,⟨(R u65 Z441 65),(R u82 Z1325 82),Z2370,Z3803⟩,⟨Z658,(R u96 (R u80 Z1649 80) 96),Z2706,Z3942⟩,⟨Z926,(R u34 Z1917 34),(R u124 (R Z3121 u123 123) 124),Z4036⟩⟩,⟨⟨Z310,Z1186,(R u98 Z2157 98),Z3637⟩,⟨(R Z510 u66 66),(R (R Z1389 u95 95) u123 123),(R Z2459 u16 16),Z3866⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1735 98),Z2878,Z3964⟩,⟨Z967,Z1965,Z3317,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4062,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z983 18),(R Z1984 u55 55),Z3325⟩,⟨Z318,(R Z1208 u32 32),(R u107 Z2200 107),Z3651⟩,⟨Z517,Z1397,(R u80 Z2479 80),Z3877⟩,⟨Z761,(R u98 (R Z1745 u66 66) 98),Z2897,(R Z3971 u109 109)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4098,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1051,Z2026,Z3445⟩,⟨Z346,Z1235,(R u107 Z2256 107),Z3729⟩,⟨(R Z587 u16 16),(R (R Z1469 u31 31) u61 61),Z2594,Z3905⟩,⟨(R u80 Z821 80),(R u34 Z1810 34),(R (R Z2935 u59 59) u61 61),Z3993⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4133,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1107 82),Z2054,Z3527⟩,⟨Z402,Z1285,Z2331,Z3773⟩,⟨Z631,(R u62 Z1520 62),(R Z2671 u60 60),Z3927⟩,⟨(R u82 Z903 82),Z1867,(R u124 Z2995 124),Z4021⟩⟩,⟨⟨⟨Z281,Z4155,Z281,Z281⟩,Z1156,Z2117,Z3578⟩,⟨(R u65 Z450 65),Z1341,(R u63 Z2385 63),Z3827⟩,⟨(R Z670 u109 109),(R u34 (R u1 Z1668 1) 34),(R (R Z2722 u55 55) u61 61),Z3949⟩,⟨Z948,(R u98 Z1936 98),(R u62 Z3193 62),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4084 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1000 82),(R Z2006 u111 111),Z3333⟩,⟨Z329,Z1215,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3670⟩,⟨Z529,(R u96 Z1425 96),Z2512,Z3882⟩,⟨(R u80 Z807 80),(R Z1768 u43 43),(R (R Z2907 u119 119) u128 128),Z3975⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4107,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1071 u117 117),Z2032,Z3460⟩,⟨Z350,Z1248,(R u124 Z2261 124),Z3739⟩,⟨(R u80 Z598 80),Z1478,(R (R Z2619 u55 55) u59 59),Z3912⟩,⟨Z830,(R u98 Z1826 98),(R u125 Z2945 125),Z4000⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4137,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1114 82),Z2059,Z3540⟩,⟨(R u1 Z417 1),(R u18 Z1293 18),(R u62 Z2341 62),Z3789⟩,⟨Z643,Z1532,Z2680,Z3932⟩,⟨(R u82 Z910 82),Z1877,(R u124 Z3111 124),Z4026⟩⟩,⟨⟨Z300,(R Z1176 u95 95),(R u34 Z2128 34),Z3594⟩,⟨Z460,(R (R Z1364 u31 31) u59 59),(R u63 Z2398 63),Z3832⟩,⟨(R Z695 u16 16),(R u98 (R u65 Z1694 65) 98),(R u62 Z2755 62),Z3955⟩,⟨Z960,(R u98 Z1944 98),(R u62 (R Z3201 u61 61) 62),Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4090,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1023,Z2011,Z3341⟩,⟨Z335,(R u96 Z1222 96),Z2236,Z3684⟩,⟨(R u107 Z551 107),(R u124 Z1430 124),(R u34 (R u18 Z2551 18) 34),Z3886⟩,⟨(R u80 Z812 80),(R u107 Z1789 107),(R Z2911 u128 128),Z3981⟩⟩,⟨⟨⟨Z158,Z4111,Z158,Z158⟩,Z1076,Z2042,Z3465⟩,⟨Z363,Z1262,Z2291,Z3758⟩,⟨Z619,(R u125 Z1492 125),(R (R Z2641 u119 119) u123 123),Z3918⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),(R u125 Z2956 125),(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4143 u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1126,Z2070,Z3546⟩,⟨(R u1 Z424 1),(R u82 Z1319 82),(R u62 Z2345 62),Z3799⟩,⟨Z650,(R Z1551 u126 126),(R u124 Z2691 124),Z3936⟩,⟨Z917,(R u34 Z1906 34),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4030⟩⟩,⟨⟨Z306,(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),Z3620⟩,⟨Z497,Z1370,Z2446,Z3849⟩,⟨(R (R Z745 u16 16) u31 31),(R u98 Z1730 98),(R (R Z2801 u117 117) u126 126),Z3961⟩,⟨Z964,Z1958,(R u63 (R u62 Z3266 62) 63),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4094 u117 117),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1038,Z2019,Z3395⟩,⟨Z342,(R u96 Z1226 96),(R u124 (R u107 Z2252 107) 124),Z3690⟩,⟨(R u107 Z557 107),(R u124 (R u96 Z1439 96) 124),(R u98 (R u82 Z2577 82) 98),Z3899⟩,⟨(R u80 Z816 80),Z1799,Z2922,Z3985⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4127 u109 109),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z1087 18),Z2047,Z3495⟩,⟨Z386,Z1273,(R Z2300 u61 61),Z3763⟩,⟨Z624,(R u62 Z1507 62),Z2647,Z3922⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,(R u62 Z2971 62),Z4012⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4147,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1151 u31 31) u55 55),(R u107 Z2093 107),Z3572⟩,⟨(R u65 Z443 65),(R u82 Z1329 82),(R (R Z2376 u109 109) u126 126),Z3806⟩,⟨(R Z666 u109 109),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2707,Z3943⟩,⟨Z934,(R u34 Z1918 34),(R (R u124 (R Z3122 u123 123) 124) u128 128),Z4037⟩⟩,⟨⟨Z314,Z1188,(R u98 Z2158 98),Z3639⟩,⟨(R Z511 u66 66),(R (R Z1390 u95 95) u123 123),(R Z2460 u16 16),Z3868⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1736 98),(R Z2880 u55 55),Z3965⟩,⟨Z969,Z1971,Z3318,Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
