import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2575207 : Store4 := (node (node (node (node (node (lf 90119) (lf 131953275027600) (lf 190221686292506) (lf 3457359)) (node (lf 96216999387275) (lf 1414163272303001626) (lf 128108608413863) (lf 95667175669776)) (node (lf 12282159239) (lf 13490512009) (lf 1990771) (lf 15435874339)) (node (lf 10773348927599370633250) (lf 1744981) (lf 3187075) (lf 2064451))) (node (node (lf 2617368583) (lf 1482805) (lf 1135030266232471756) (lf 3375457)) (node (lf 114910844559503) (lf 1135011022429913244) (lf 108807751488355205353373736) (lf 10939990040)) (node (lf 972878684850667656) (lf 7315497035) (lf 66528306159669) (lf 123156980039726)) (node (lf 3288670247) (lf 1540279456911474758) (lf 3227925) (lf 133055940280416))) (node (node (lf 9740205152083120300038) (lf 30239992635415) (lf 123709823844560) (lf 3539307)) (node (lf 12013723795) (lf 11953940565911115726914) (lf 1062978719843958954) (lf 10469269532)) (node (lf 1286173) (lf 183623811153934) (lf 13872528070710125068344) (lf 126456051843126)) (node (lf 102816082649227) (lf 66526963769431) (lf 3440943) (lf 133056342933606))) (node (node (lf 11476885643) (lf 66524279136297) (lf 860261) (lf 3375481)) (node (lf 47830433718291) (lf 5839052807) (lf 62129722695729) (lf 16912711708)) (node (lf 1228942) (lf 1008921229187940496) (lf 1925307) (lf 136351925076026)) (node (lf 1360113478899417102) (lf 119311441666201) (lf 3277117) (lf 1360113478899417102)))) (node (node (node (lf 1138823) (lf 32439284424723) (lf 6510321749) (lf 3424599)) (node (lf 11745222791) (lf 846779546229620890) (lf 1044962122311188646) (lf 117657408552976)) (node (lf 31338296188951) (lf 15638143177) (lf 1666395641519816754) (lf 16107044899)) (node (lf 1368103) (lf 14564368595) (lf 3350935) (lf 15369683030))) (node (node (lf 10134560903) (lf 7852236853) (lf 1135028616360984732) (lf 3162467)) (node (lf 936828446616682632) (lf 1540280) (lf 136905372803273) (lf 10201096216)) (node (lf 1946378259) (lf 100344827939109294114947084) (lf 136905641320661) (lf 128654538260526)) (node (lf 7046832169) (lf 119311441748119) (lf 3490073) (lf 15704342629))) (node (node (lf 1138699) (lf 1396146124410372118) (lf 123709823844560) (lf 3342701)) (node (lf 15944596496403) (lf 1679561) (lf 62129722466349) (lf 102265050841116)) (node (lf 121508719730837) (lf 6510223437) (lf 136905641107641) (lf 136351656640566)) (node (lf 1053937981793255562) (lf 66526963769429) (lf 3309875) (lf 133056611369066))) (node (node (lf 24740957921293) (lf 136901614297269) (lf 1908965) (lf 3219847)) (node (lf 47832446984199) (lf 127008023044231) (lf 13577380161132188991536) (lf 12215148598)) (node (lf 53328528777233) (lf 63227757764691) (lf 16980549821) (lf 15033172035)) (node (lf 97318524477583) (lf 136903762026649) (lf 3195205) (lf 97318524477583)))) (node (node (node (lf 1204363) (lf 102816619602099) (lf 6241755165) (lf 3178841)) (node (lf 44532435656719) (lf 1423171020843745308) (lf 66528037642343) (lf 126453501706256)) (node (lf 84628054252196339615170568) (lf 7181279307) (lf 16443662547) (lf 16644333688)) (node (lf 56628540203047) (lf 16443449557) (lf 3547567) (lf 133055269191766))) (node (node (lf 11208351879) (lf 16443154611) (lf 53332555735073) (lf 3424615)) (node (lf 1204243) (lf 581699) (lf 1925227) (lf 10201374744)) (node (lf 3959644179) (lf 15906513101) (lf 136905641074869) (lf 16912859182)) (node (lf 58827026571307) (lf 118761685926038) (lf 3178789) (lf 16241279077))) (node (node (lf 2885902347) (lf 828762948696850582) (lf 106994141352965631956762658) (lf 3482023)) (node (lf 99516339626131) (lf 1876173) (lf 132507057873101) (lf 123155772080156)) (node (lf 990895282651873428) (lf 6510223377) (lf 136905573990584) (lf 117660227125306)) (node (lf 7315234859) (lf 66526963769369) (lf 3506487) (lf 136355548954736))) (node (node (lf 112159850864778) (lf 16711622837) (lf 57731273482311) (lf 3408255)) (node (lf 10268893319) (lf 5973286983) (lf 132507057856689) (lf 1335363)) (node (lf 319523) (lf 5839151123) (lf 139104664395965) (lf 1876163)) (node (lf 96768768688270) (lf 136903761928345) (lf 3342661) (lf 96768768688270)))) (node (node (node (lf 1597587) (lf 6863008549520194945170) (lf 123709890863261) (lf 3473755)) (node (lf 97316511015053) (lf 12685058205) (lf 66528037642313) (lf 136349106503696)) (node (lf 119309428007061) (lf 7181262859) (lf 16309182643) (lf 102266258800686)) (node (lf 127005875298439) (lf 16443416725) (lf 3326221) (lf 15369764960))) (node (node (lf 13356032135) (lf 12685058197) (lf 12987084341976316444704) (lf 3309929)) (node (lf 5570453523) (lf 1630403) (lf 1630362445917274154) (lf 131951596797976)) (node (lf 12550643867) (lf 15906480269) (lf 2039929) (lf 117659958689846)) (node (lf 58827026554891) (lf 53332287348821) (lf 3326245) (lf 2064485))) (node (node (lf 11476770955) (lf 100617260679318) (lf 8929260084949279064226) (lf 3277173)) (node (lf 954862087250813074) (lf 5839069255) (lf 1135039063399366860) (lf 128653330300956)) (node (lf 10335993998) (lf 123709085556881) (lf 2072811) (lf 126456320278586)) (node (lf 7315365933) (lf 123709622509769) (lf 3440955) (lf 16913465464))) (node (node (lf 3154255887) (lf 1531963) (lf 1612345848116068390) (lf 3539327)) (node (lf 118209782161559) (lf 7047028745) (lf 132506990739632) (lf 15033172003)) (node (lf 1368227) (lf 118211795902611) (lf 8658034801) (lf 16241279043)) (node (lf 62125695688721) (lf 9150593986187708924056) (lf 3375437) (lf 62125695688721))))) (node (node (node (node (lf 286727) (lf 1466419) (lf 190221686226970) (lf 3490127)) (node (lf 9731956871) (lf 1414163272302936090) (lf 127558852821190) (lf 100065222246416)) (node (lf 14429642887) (lf 14564335817) (lf 64329148555347) (lf 15436374118)) (node (lf 1482915) (lf 7852433491) (lf 3260675) (lf 2064579))) (node (node (lf 4764852231) (lf 7852171315) (lf 1008927826794610844) (lf 3440993)) (node (lf 97316510998665) (lf 12685090993) (lf 136905372803303) (lf 95667712540696)) (node (lf 972878684850651272) (lf 6241787981) (lf 13724904574675183108148) (lf 11677769774)) (node (lf 3825541159) (lf 1540279456911474710) (lf 3277079) (lf 136354475212896))) (node (node (lf 84122371432583) (lf 1396146674501828646) (lf 15101296856) (lf 3178861)) (node (lf 14161207443) (lf 1646787) (lf 1941613) (lf 10940022812)) (node (lf 103914386186389) (lf 183623811121166) (lf 13872528070709319761976) (lf 128655075131446)) (node (lf 129205167055019) (lf 53332287348761) (lf 3457327) (lf 136354877866086))) (node (node (lf 13624369291) (lf 66524279136281) (lf 893029) (lf 3424633)) (node (lf 30238247673863) (lf 6912794631) (lf 70926084186193) (lf 11677319203)) (node (lf 10335993998) (lf 1080978823225868432) (lf 138554707361978) (lf 16912957498)) (node (lf 1360113478899384334) (lf 136903762043033) (lf 3350935) (lf 1360113478899384334)))) (node (node (node (lf 1204359) (lf 63225878470707) (lf 6510321741) (lf 3473751)) (node (lf 783705509597364358) (lf 1548349) (lf 127558852591782) (lf 123154966773776)) (node (lf 48930482233367) (lf 14564270217) (lf 1666395641519685682) (lf 16107462768)) (node (lf 30239724216359) (lf 14832804051) (lf 3449251) (lf 126458199326806))) (node (node (lf 11208302727) (lf 12416622771) (lf 1843297) (lf 3309923)) (node (lf 936845489248256140) (lf 1540272) (lf 1080992019110461640) (lf 13087473688)) (node (lf 32437539397643) (lf 14027432139) (lf 136905641320629) (lf 131953073193006)) (node (lf 7046897705) (lf 119311441649815) (lf 3522841) (lf 15705350250))) (node (node (lf 1812062219) (lf 101717107957911) (lf 1859683) (lf 3285391)) (node (lf 46731190542357) (lf 1745097) (lf 13429720636300764741676) (lf 10469531676)) (node (lf 121508719730829) (lf 5436448785) (lf 136904835801273) (lf 16912924726)) (node (lf 1053944578863022218) (lf 53332287332377) (lf 3408183) (lf 136355146301546))) (node (node (lf 42333143965709) (lf 12416639129) (lf 1941733) (lf 3416479)) (node (lf 10256777027746147745798) (lf 963880284776317062) (lf 13577380161132188794928) (lf 12482723875)) (node (lf 53328528744465) (lf 7718215763) (lf 16980484317) (lf 15033983072)) (node (lf 96218744414351) (lf 136904298930377) (lf 3227973) (lf 96218744414351)))) (node (node (node (lf 1335435) (lf 100617462112403) (lf 139103322218709) (lf 3359067)) (node (lf 44533509529617) (lf 12685107381) (lf 62129454243913) (lf 128652524994576)) (node (lf 84628054252200188107210760) (lf 876619) (lf 16443662515) (lf 2064419)) (node (lf 100617059360903) (lf 14564368533) (lf 3383707) (lf 136353804124246))) (node (node (lf 13355835527) (lf 12685090997) (lf 70925010313249) (lf 3457383)) (node (lf 1812127763) (lf 614467) (lf 58830516477995) (lf 15369175064)) (node (lf 3959644171) (lf 14027432077) (lf 9150688575524852891828) (lf 102266795671606)) (node (lf 58827831877675) (lf 118761685827734) (lf 3227941) (lf 16242221170))) (node (node (lf 80396297311661228071944203) (lf 101167352135846) (lf 106994141370980030466244642) (lf 3391859)) (node (lf 117108525670547) (lf 1876181) (lf 139104396091597) (lf 10469810204)) (node (lf 990895282651873420) (lf 7583965201) (lf 136904768684216) (lf 123157785346106)) (node (lf 4094042157) (lf 103972048137830297449857048) (lf 3522871) (lf 16913399920))) (node (node (lf 112160656171146) (lf 136901614280857) (lf 57731273482279) (lf 3441023)) (node (lf 12282175639) (lf 7047028807) (lf 132507057660081) (lf 1597603)) (node (lf 352291) (lf 63227757748243) (lf 139104127525053) (lf 15436636262)) (node (lf 96768768655502) (lf 9150593986187843240136) (lf 3162439) (lf 96768768655502)))) (node (node (node (lf 873787397950750854) (lf 8929061901273753084066) (lf 139103322218653) (lf 3490139)) (node (lf 114908697059469) (lf 16980091061) (lf 66528037642281) (lf 16912613392)) (node (lf 828746454143238280) (lf 112163810721930) (lf 1099011914909499570) (lf 11677491246)) (node (lf 819750800901554310) (lf 9003002018649834406036) (lf 3375377) (lf 126458870415456))) (node (node (lf 13745036271623) (lf 16443220149) (lf 12987084341976316379168) (lf 3342697)) (node (lf 10134659219) (lf 1663171) (lf 1630361895557480490) (lf 133051108442136)) (node (lf 12550627475) (lf 5436432455) (lf 66528306077785) (lf 123157516910646)) (node (lf 58827831861259) (lf 66526426882133) (lf 3244331) (lf 2064613))) (node (node (lf 10403045515) (lf 1515577) (lf 8929278099347788546210) (lf 3309941)) (node (lf 954862087519248530) (lf 6912811079) (lf 1974385) (lf 131951865233436)) (node (lf 10335993998) (lf 132506252353737) (lf 2072763) (lf 128655343566906)) (node (lf 1433647) (lf 136904298930391) (lf 3473723) (lf 1433647))) (node (node (lf 3154239499) (lf 33539064487963) (lf 1612345298024710182) (lf 83572547584016)) (node (lf 12282159251) (lf 14027399367) (lf 132506990543024) (lf 15033720928)) (node (lf 1400995) (lf 133605092909203) (lf 8658034785) (lf 16241942642)) (node (lf 11879702673) (lf 6241804363) (lf 3359055) (lf 11879702673))))) (node (node (node (node (lf 548871) (lf 32439284441139) (lf 190221015138330) (lf 3539279)) (node (lf 11745239183) (lf 1414162721943142426) (lf 127558852821158) (lf 102264245534736)) (node (lf 14429905047) (lf 15638077641) (lf 64329148424243) (lf 15704342563)) (node (lf 1876149) (lf 6241853525) (lf 3293443) (lf 123159664394326))) (node (node (lf 4764917767) (lf 4094107701) (lf 1135030266232471708) (lf 3490145)) (node (lf 114910844559497) (lf 12617973936) (lf 132506789404873) (lf 100065759117336)) (node (lf 1269787) (lf 7315529805) (lf 13724918087123332661300) (lf 15369355310)) (node (lf 7046766631) (lf 1540279456911376406) (lf 3293463) (lf 16913268832))) (node (node (lf 109960827576454) (lf 1396146674501828630) (lf 15101296848) (lf 3244397)) (node (lf 12013756563) (lf 1679555) (lf 62129722712141) (lf 95667980976156)) (node (lf 121506572230805) (lf 183623408467982) (lf 136905641238745) (lf 131953610063926)) (node (lf 129204361715851) (lf 66526426882121) (lf 3506479) (lf 16913317990))) (node (node (lf 15944059559947) (lf 11511308765289616048152) (lf 958565) (lf 3449251)) (node (lf 47832447000599) (lf 98531217821732469624815622) (lf 70926084153393) (lf 11678277678)) (node (lf 18143888220177) (lf 1728595) (lf 16980549869) (lf 14362001475)) (node (lf 1360112928808026126) (lf 136904298930389) (lf 3547567) (lf 1360112928808026126)))) (node (node (node (lf 1335431) (lf 63225610002451) (lf 6510321693) (lf 3490135)) (node (lf 1187857) (lf 33539064504349) (lf 127008761233574) (lf 9664503824)) (node (lf 48932092911641) (lf 1663051) (lf 1666395090623021106) (lf 16241279011)) (node (lf 56628540153895) (lf 14295916693) (lf 3482023) (lf 128657222615126))) (node (node (lf 13355786375) (lf 12685058227) (lf 53332555800657) (lf 3342691)) (node (lf 936845489248256136) (lf 1507504) (lf 1117020816129425608) (lf 117657945423896)) (node (lf 1946378251) (lf 14832738507) (lf 139104933028053) (lf 133052584837166)) (node (lf 1400875) (lf 118761685926086) (lf 3178785) (lf 16107044965))) (node (node (lf 2885804043) (lf 101717107859607) (lf 63229100089443) (lf 3375473)) (node (lf 10182981059645553156114) (lf 1876169) (lf 13429734148748914294828) (lf 13087506460)) (node (lf 846763051944411276) (lf 6510223433) (lf 136905574121688) (lf 12482797626)) (node (lf 8633913991695749628042) (lf 66526963769417) (lf 3424567) (lf 16913350762))) (node (node (lf 9887797121271134814221) (lf 16711622839) (lf 2007269) (lf 3359103)) (node (lf 10268893331) (lf 1035937878814244998) (lf 13577380161131920359472) (lf 12483584058)) (node (lf 1297089471455658000) (lf 63227623530515) (lf 16980484285) (lf 1876035)) (node (lf 792729753094504590) (lf 123709622395033) (lf 3260741) (lf 792729753094504590)))) (node (node (node (lf 1597579) (lf 133602945179827) (lf 123709890928797) (lf 3391835)) (node (lf 82209907429036952849072140) (lf 12685107357) (lf 62129454243881) (lf 131951059927056)) (node (lf 101715094462601) (lf 614411) (lf 16309313747) (lf 2064547)) (node (lf 127005875364007) (lf 16443482325) (lf 3227913) (lf 16913186902))) (node (node (lf 11208417415) (lf 12416622741) (lf 53332287299617) (lf 3211625)) (node (lf 5570224147) (lf 680003) (lf 1630362445917470794) (lf 126454038577176)) (node (lf 10537361555) (lf 15906611405) (lf 9298262528114529304756) (lf 12214362166)) (node (lf 32438747488267) (lf 118211594469526) (lf 3260709) (lf 16643981413))) (node (node (lf 9597722763) (lf 101167352135830) (lf 133606435250403) (lf 3424627)) (node (lf 99516339658901) (lf 1026937276964864194) (lf 1080994218402152652) (lf 15369207836)) (node (lf 990895282651824268) (lf 62128917192721) (lf 1121530463204868280) (lf 12483076154)) (node (lf 7315267629) (lf 123709622509781) (lf 3277113) (lf 136355683172466))) (node (node (lf 1171471) (lf 16711622809) (lf 1612345848116297798) (lf 3473791)) (node (lf 14429659287) (lf 5973352521) (lf 132506789224625) (lf 14362001443)) (node (lf 417827) (lf 7718199315) (lf 1139544861982818492) (lf 15705071722)) (node (lf 96218677297294) (lf 8265118743802991411352) (lf 3211591) (lf 96218677297294)))) (node (node (node (lf 1105927) (lf 8929043885775664726162) (lf 139103053717661) (lf 3539291)) (node (lf 97316511015049) (lf 16980091037) (lf 108807456308923179341512744) (lf 85772107743256)) (node (lf 972861642219094152) (lf 1679437) (lf 2007157) (lf 13087653934)) (node (lf 1035923583015338118) (lf 1761367) (lf 3457297) (lf 128657893703776))) (node (node (lf 22541666230281) (lf 16443154581) (lf 12987084341976047943712) (lf 3391851)) (node (lf 10403094675) (lf 1728707) (lf 15906726115) (lf 136349643374616)) (node (lf 12550627467) (lf 5436399631) (lf 66528306077753) (lf 12214640694)) (node (lf 90067113590792198824411146) (lf 48934106603545) (lf 3359023) (lf 128658296356966))) (node (node (lf 11476787339) (lf 66524279136309) (lf 1876069) (lf 3342709)) (node (lf 1237015) (lf 47833655336967) (lf 70926084186217) (lf 133051376877596)) (node (lf 1261718) (lf 123709085524113) (lf 1990891) (lf 131953878499386)) (node (lf 25841409253391) (lf 123709622509721) (lf 3506491) (lf 25841409253391))) (node (node (lf 3154239495) (lf 32439015923739) (lf 128108608643271) (lf 85771570872336)) (node (lf 14429642899) (lf 14564270279) (lf 132506722107568) (lf 1335397)) (node (lf 1466531) (lf 963886882651390098) (lf 8657969249) (lf 16643981379)) (node (lf 16174686383) (lf 5570650139) (lf 3408207) (lf 16174686383))))) (node (node (node (node (lf 9518817198302440800262) (lf 63225475784723) (lf 1810525) (lf 3408215)) (node (lf 11745222795) (lf 12550758555) (lf 1044962122311188646) (lf 13087408144)) (node (lf 7896026202252887867526) (lf 14027399305) (lf 1666395641519816786) (lf 15704809578)) (node (lf 15302295714) (lf 7852499029) (lf 3326211) (lf 14362124374))) (node (node (lf 9597689991) (lf 7852204085) (lf 1135030266232406172) (lf 3514795)) (node (lf 792713258540826760) (lf 12617973936) (lf 136904835915977) (lf 102264782405656)) (node (lf 32437539397651) (lf 7315628109) (lf 139104933028083) (lf 126455514972206)) (node (lf 3825606697) (lf 1540278906820018198) (lf 3375385) (lf 15436914790))) (node (node (lf 109961364447366) (lf 1396146674501730326) (lf 15101264080) (lf 3309933)) (node (lf 14161240211) (lf 1745091) (lf 62129722712109) (lf 100066027552796)) (node (lf 121508719730843) (lf 1712209) (lf 136905641238713) (lf 133053121708086)) (node (lf 837765199679471754) (lf 66526426882073) (lf 3522863) (lf 131957099724906))) (node (node (lf 24740957888523) (lf 12416639157) (lf 1876195) (lf 3187075)) (node (lf 47832446984211) (lf 127008023060679) (lf 13577380161132188991568) (lf 12214255651)) (node (lf 53328528777241) (lf 5839167571) (lf 16980549853) (lf 14362894422)) (node (lf 97318524510351) (lf 123709622493337) (lf 3178821) (lf 97318524510351)))) (node (node (node (lf 1597575) (lf 92487031319405306755432466) (lf 6241820701) (lf 3539287)) (node (lf 26940249612303) (lf 33539064438813) (lf 1908841) (lf 15369109520)) (node (lf 84628054252200188107210772) (lf 630859) (lf 16443662563) (lf 16241680498)) (node (lf 30239724199943) (lf 14832836821) (lf 3514795) (lf 131955757547606))) (node (node (lf 10134610055) (lf 12148170901) (lf 53332555800609) (lf 3408231)) (node (lf 936845489248239752) (lf 1597507) (lf 1117024664621449416) (lf 123155503644696)) (node (lf 3959660571) (lf 14832771277) (lf 139104933028021) (lf 136351119769646)) (node (lf 32438747504683) (lf 972895731106496662) (lf 3244321) (lf 16108003440))) (node (node (lf 5033287691) (lf 100617327796375) (lf 106993846205060452603936802) (lf 3457393)) (node (lf 86321931657363) (lf 1745101) (lf 139104396091627) (lf 117658213859356)) (node (lf 990878240020267148) (lf 7584096337) (lf 136905574121656) (lf 13087752250)) (node (lf 4094009387) (lf 53332287234073) (lf 3473719) (lf 133057014022256))) (node (node (lf 86321394720907) (lf 12416622745) (lf 1892455) (lf 3383707)) (node (lf 118207768879251) (lf 1646665) (lf 132507057856721) (lf 1597475)) (node (lf 1335331) (lf 7718232147) (lf 16980353213) (lf 1597541)) (node (lf 96768768688294) (lf 136904298930329) (lf 3293509) (lf 96768768688294)))) (node (node (node (lf 1335443) (lf 133602945163411) (lf 139103322218701) (lf 3440987)) (node (lf 82209907429036952849072136) (lf 16980091067) (lf 66527500754985) (lf 133050571571216)) (node (lf 119309428007063) (lf 7181262859) (lf 16309313715) (lf 100067235512366)) (node (lf 127005338427527) (lf 14832803989) (lf 3490059) (lf 15033213024))) (node (node (lf 13355901063) (lf 16443187381) (lf 12987084341976316444752) (lf 3228009)) (node (lf 3422773267) (lf 811075) (lf 1630362445917470762) (lf 128653061865496)) (node (lf 10537361547) (lf 14832738445) (lf 9298276040562678857908) (lf 13087719478)) (node (lf 58827831894059) (lf 1777753) (lf 3309861) (lf 16644874360))) (node (node (lf 10403029131) (lf 101167352037526) (lf 8634112179769926238370) (lf 3178869)) (node (lf 117110136348821) (lf 1630279) (lf 1135037413930598604) (lf 126454307012636)) (node (lf 10403111055) (lf 132506252353741) (lf 2072819) (lf 15369453626)) (node (lf 4094009357) (lf 136903762043093) (lf 3391803) (lf 16913416306))) (node (node (lf 1140973575) (lf 1116994424628740248) (lf 1612345848116297766) (lf 3506559)) (node (lf 118207768879239) (lf 7047094345) (lf 132506990739664) (lf 14362632278)) (node (lf 811043) (lf 133605092925651) (lf 3129472) (lf 16107724912)) (node (lf 1450033) (lf 9150562459341049888920) (lf 3342663) (lf 1450033)))) (node (node (node (lf 1543626759) (lf 8929061900174174208146) (lf 139103053652125) (lf 3318163)) (node (lf 114908697059465) (lf 139100905971869) (lf 108807751456828358694338600) (lf 10200834072)) (node (lf 972878684850667668) (lf 6241755211) (lf 66528306159701) (lf 117659421818926)) (node (lf 1035927981061849222) (lf 48934106488855) (lf 3522833) (lf 131956428636256))) (node (node (lf 40133852274697) (lf 1499191) (lf 123709890961617) (lf 3457387)) (node (lf 10403111059) (lf 1859779) (lf 15772442795) (lf 16912678936)) (node (lf 837755303000948874) (lf 183623811153990) (lf 13872528070710125199448) (lf 15369420854)) (node (lf 90068884478223274941366282) (lf 53332287348809) (lf 3408175) (lf 131956831289446))) (node (node (lf 13624270987) (lf 31339772715033) (lf 827491) (lf 3252619)) (node (lf 30238247673875) (lf 6912925767) (lf 62129722695761) (lf 136349911810076)) (node (lf 1261710) (lf 132506252353681) (lf 1990843) (lf 133053390143546)) (node (lf 1360113478899417126) (lf 136903762043081) (lf 3522875) (lf 1360113478899417126))) (node (node (lf 9731956875) (lf 1414163272303001642) (lf 128108608643239) (lf 10939924496)) (node (lf 118209782145171) (lf 15638012103) (lf 1085497268139327664) (lf 1876131)) (node (lf 1859747) (lf 1089987672217763986) (lf 3162371) (lf 16644595832)) (node (lf 16174686353) (lf 190221686292554) (lf 3440975) (lf 16174686353))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f6e34581f90e41 0xcfa3eec4630995 0x5dc23b47df869e 0xc0c16a47e182e2) (w 0x1f9633285c08fc7 0xf4435a47e78c62 0x1e7c1e886b88fd3 0x1fa43cd47eb8fa2)) (q (w 0x199433147e98f86 0x16f633785bc8fdb 0x10f433186650c45 0x198e248853e8c47) (w 0x164e2c9866d0aed 0x19b23f7c66f0c41 0x15dc31087f18cde 0x18ca3fac43d0fe7))) (q (q (w 0x1fde23d86338b1a 0x15dc3f8c7f10cc1 0x1fee19587e28ff3 0x13b4336866f0c99) (w 0x197c32247fd8aee 0x132e16084cb0bd6 0x1b6a3ffc19103bd 0x19dc2bb4801881a)) (q (w 0x15dc2c886789007 0x201e0db81e0900b 0x14da404c10502c5 0xac023480b846e) (w 0xbec18183b2901b 0x20461158218901f 0x1682409c4cf09ed 0x9bc0c345a18cbe)))) (q (q (q (w 0x205e1f68446902b 0x57240cc0f502c1 0x207638f881b81ea 0x57407980f50e71) (w 0x1d9c37b801a903f 0x1cc4043801a9043 0x1892411c7150f06 0x194430046258c4e)) (q (w 0x9d41f78554904b 0x209e234846d0f6e 0x180a414c35b088d 0x20ae2e286038c4e) (w 0x184a2c5c58b0b99 0x1772309c6210cde 0x19ac2eb482d8b1e 0x20b6416861a905f))) (q (q (w 0x20c638a87830035 0x20ce37d876b0035 0x20d63a786ed0035 0xaa241bc135026e) (w 0x19cc2bb48398542 0x201640285d28ce7 0x20ee20b841305a9 0x6a41ec58d0b85)) (q (w 0x20fe16a86ff8dfe 0x18222c7c58f0ba1 0x1ba400d46098cca 0x194433a48418e6e) (w 0x78c2e1c5770b86 0x9ac079811a9087 0x171e2c885c6908b 0x1542423c6090bfd))))) (q (q (q (q (w 0x1c540c3484987c6 0x1ba440a47158f76 0x1bdc0c346e98e7e 0x179c16046f78f12) (w 0x212e2ad8714902b 0x1d5c0c3484d84de 0x16242dc46ed8dda 0x21c0af45898302)) (q (w 0x213e076815c8b73 0x149c2a848518276 0x16f62de862090a7 0x21560bc817d04b1) (w 0x215e15c82bd0769 0x17ea42cc82f0b95 0xd6c41d45fb8cde 0x216e33586148cdf))) (q (q (w 0x7f43e946078c0e 0x19bc3a2485d8e62 0x19be39b873f0e96 0x1e8a42fc5270a99) (w 0x1d22430c5790afa 0x61a431c73b0af6 0x173237dc6fb0f32 0x8ec0c345cd8fca)) (q (w 0x5f412947e58aa2 0x209c3f2886582f2 0x9ac154853907de 0xe5c0a480da8fcb) (w 0x8b412941498472 0x21a605d814890cf 0x21ae09181210886 0x21940ca8867030d)))) (q (q (q (w 0x2f40a180da90cb 0x21ac0ae83930472 0x9ac15480f3108a 0xae415f848c908b) (w 0x21ae248847890cf 0x1b96372871d0035 0x215642b88550035 0x2f41cb814501b5)) (q (w 0x21b6226879c828b 0x21be3cd857b0f85 0x87a0cec1790339 0x19da438c2310a26) (w 0x15ec3e846778c4e 0x153a430c8610f3e 0x13f2439c46908da 0x193a43ac3030612))) (q (q (w 0x193e276858d8b1a 0x21de38f83c10e5d 0x21e6235833109b1 0x29a32ac6650ca9) (w 0x172a02cc05900ba 0x8cc150487b8cd6 0x21fe330854290fb 0x792440c46b09ad)) (q (w 0x199c2bf48838b9a 0x60400385b1110b 0x6c60d881b9110f 0x1502444c51f0a81) (w 0x19ac329488b87a2 0x223e0db81e4911b 0x1a448c30b0089 0x18ba2bfc5810afe)))))) (q (q (q (q (q (w 0x19ac2df4581905e 0x1cba449c5d70c5f 0x91a44ac761036e 0x16442ef48978322) (w 0x177e131888a8b23 0x11ea445c0dd02c5 0x119c22c48998322 0x2164121445982fe)) (q (w 0x226e105850c90b3 0x2276030805d02bd 0x14ca44fc0c302b9 0x18bc32948a18722) (w 0x18fe328863e8c5f 0x12e2329c20b0501 0x19ac31e48a3836e 0x1352452c5cb0c7b))) (q (q (w 0x164413f48a789e6 0x22ae25284f69153 0x2ba456c1910485 0x624123430b8616) (w 0x18c63328630915f 0xec4332c38f05a9 0x13da458c32f101e 0xe4416a44ad895a)) (q (w 0xf541ec82d49167 0x22de1f582d4916b 0x96230ac87b0c29 0x8dc29a487b8406) (w 0x57245cc54d0aa6 0x123c2a948bb818e 0x22fe255854c917b 0x12e2460c1c503e9)))) (q (q (q (w 0x20f40f048c38c7e 0x1a8400d48c58bb6 0x8cc15546a18d56 0x232610088c7855a) (w 0x232e03f80470151 0xb0400388850bcd 0x32401f803b0bcf 0x59408781130196)) (q (w 0x32611682a8807f 0x221a065c8110432 0xaa2087c2050412 0xd6c16a420584ee) (w 0x233603f815e910b 0x233e223832f0885 0x234616482cf07ee 0x582469c48f0a9d))) (q (q (w 0x110a46ac15f017e 0x111a46bc4450606 0x4bc36748d9860a 0x115e233845691b7) (w 0x109a46ec2fd05d5 0x952212c425059e 0xd6422242138426 0x15dc3f88540884f)) (q (w 0x1fc63f984388a83 0xffc46fc85b0ce1 0x185412248e18aee 0x18561b7820b0802) (w 0x238e18783150bcd 0x239618282fb0915 0x143226bc33509ad 0x11a473c4bb04fa))))) (q (q (q (q (w 0x179a180c02d0602 0xb521b8c37106ce 0x13f2474c3ed07ce 0xf9445b48eb891e) (w 0x22161ab8884916f 0x1302476c4d709ed 0xc0c3fd82d50662 0xf4431185428ff7)) (q (w 0x9c02346238922 0x10ea057c0af0156 0x201412248ef869e 0x163e2c7860c900b) (w 0x19d42bb48f1848a 0x180630086510ceb 0xd3c27348f3868a 0x23de1a6843c91eb))) (q (q (w 0x19de2bb86770c19 0xb02338c6710aed 0x45405345f18be2 0x19b43f7843691f3) (w 0x1836313860c8cdb 0x19e23f7c347067d 0x23ee2bb82850b22 0x174a47ec2ed0759)) (q (w 0x98c40245d38bca 0xdc1d848ff81ca 0x96c1564901875a 0x24162e982489207) (w 0x22fa47ec90111f9 0xf6c220490787b6 0x1fe63fc86629213 0x94c12a80350339)))) (q (q (q (w 0x24360a886c49217 0x1102487c2df0741 0x196a220c3350662 0xb0429185ef0c3e) (w 0x244624884748cb7 0xbaa2f5c5eb0581 0x244e24184850072 0x19c248ac4af0905)) (q (w 0xa0c2ebc5d70cd6 0x245e251854c8cd7 0x1cc248cc3db11f9 0x12ac2a9491b8aae) (w 0x247e1a38444923b 0xb02224c3470891 0x69425045ef8bde 0x15da490c47508f6))) (q (q (w 0x189c30d466d8cda 0x175e2eb82808c37 0x1002491c7f30875 0x111a46fc57711be) (w 0xcfa492c445071e 0xb7c3ef492785be 0x57402d81609253 0x24b613685509257)) (q (w 0x115a22cc2bf08b1 0x5f410f445782fe 0x66e0bc819a843f 0x14ca1bec2bd06f9) (w 0x11b429a453388da 0x116e0bf845a8a6b 0x872175c2b905d5 0xaf41bf421d82fa))))))) (q (q (q (q (q (q (w 0x71e0bd81c686ff 0x7220e5c17b0395 0xaec18d41c982f6 0x67e0bc819e8637) (w 0x86a176c2b905d9 0x5f410c421b82fa 0x202e236880a8433 0x73229bc46d0a6d)) (q (w 0x11ac26a41cd82f6 0x24be23484aa89ab 0x1362257c469095d 0x5f440844d988d6) (w 0x21c60be88709023 0x2372450c46d1141 0x5cc0df48dd8572 0x198e2bc8662837f))) (q (q (w 0x148a24ec4610939 0xac4172452388ca 0xb96230849e8563 0x149224fc4610941) (w 0x5d410744a188ca 0x133623184cc841f 0x11420dec1730379 0x5dc227445182ee)) (q (w 0x114e0bb8452889f 0x177a292c26b0dd1 0x11ac45345df8af6 0x229e04388c08dd3) (w 0x2192065c17d0195 0x215c45848658546 0x6c60b981b09163 0xdc2460c2b311c5)))) (q (q (q (w 0x15ec3114371856a 0x16162c280068c47 0x1a2c3c587000d 0x165c02940078b06) (w 0x160e2d8818080a7 0x6022cbc5b30301 0x16dc0c045b18b6a 0x16ce2f482c08303)) (q (w 0xca2160c5ed0581 0x19e42bb43298bf2 0x1676328859c8aef 0x14a2d4c6270b51) (w 0x17942cf40538c4e 0x16ae2f285aa8b3f 0x17ca2dac6670c51 0x19a42d945b78cce))) (q (q (w 0x165632f85948b67 0x165a2f2c65f0c6d 0x197c2f545978cbe 0x1e32580068bd3) (w 0xb022d8c64b0b61 0x187c2d242c18c96 0x161630f85848b4b 0x16622f5c61f0bdd)) (q (w 0x178c2c345998bc6 0x5e60bc801a8b0f 0x6a0c1c1830035 0x5bc00d417f82fe) (w 0x5ee0bd801a82df 0x6a0bec17d0035 0x1bf400d45e38de2 0x17be381801a8bdb))))) (q (q (q (q (w 0x6a2f9c70f0035 0x1b0c00d45f98e16 0x189e388801a8c3f 0x6a314c7070035) (w 0x340c3401b8cfe 0x4e0098186801b 0x61a00bc017030d 0xadc22841878de6)) (q (w 0x113e15b844e88a3 0x1142229c2b708a5 0x117c227445188be 0x114e22f8452889f) (w 0x115a31bc7710dfd 0x119c22d4457857e 0x5fe15f817e88b7 0x178a0b7c6ef02dd))) (q (q (w 0x1dbc2f642af855e 0x61e3b881868bc7 0x17ba2f6c3310dd1 0x1dec2f945ef8ee6) (w 0x17e63bb85f88be7 0x189a30fc6cd0c3d 0x1dd431446278efe 0x6e343801a8c53)) (q (w 0x17f2325c313124d 0x340be465190b6 0x101c222465f8026 0x19a618984048ccf) (w 0x238233cc85b0ce1 0x8ec154467f8626 0x1ba601781068d87 0x1722377c3a904a9)))) (q (q (q (w 0x4940af45c98b0a 0x13da379c0750de3 0x18fc33a46fd9102 0x4bc33c84028dff) (w 0x1c0e01b81608cf3 0x179a383c529122d 0x53a385c2e105b2 0x1c3e09b815f00aa)) (q (w 0x362388c0c306f9 0x53c0a980bb0472 0x161c316476f82ba 0x238e300834091c3) (w 0x1b92493c419084d 0x24c60098017001a 0x24ce39282a904de 0x24d624781890915))) (q (q (w 0x4fa49bc1251115 0x1d40b049398016 0x85c07d82549277 0x24f61b283a2842f) (w 0x7dc49fc28b0555 0x250e07e817a9283 0xcfa4a2c3751181 0x96c154494785ae)) (q (w 0x1c9413889309293 0x240e0fb89029297 0x1c9416a84130e61 0x4bc46f494d8e3a) (w 0x213642682a8929f 0xd941fd89470759 0x254607283a2928f 0x23024a9c03102f1)))))) (q (q (q (q (q (w 0x255e170895585b2 0x18e24acc51d0a0d 0x2384227495b8bd6 0x2576041816091c3) (w 0x5824afc94d0885 0x258e03a896181ba 0x209430483410746 0x54230bc6190c2e)) (q (w 0x49409786c5053a 0x1c641898617080a 0x1cc42ac855b0e52 0x11141a38393076e) (w 0xf5438f836f129a 0x1c7439282d512be 0x13b230bc91b0e5a 0x96c29e82ad03ee))) (q (q (w 0x186610082ac8a7b 0x1934330853d0a85 0x57229ec6610a7e 0x257e092894d81ba) (w 0x5424b2c28b0551 0xd941d84967824a 0x25ae1f2844292d3 0xed24b6c8cf0c2d)) (q (w 0x124429e496f8066 0xcfc16b89150e4e 0x1cac40185930c06 0x116c1a383570626) (w 0x1c742ac84450e52 0x105c48d872f0e4a 0x25b41db87310c2e 0x25ce1b283ac92e3)))) (q (q (q (w 0x12ec25a81d10999 0x24c6392893092eb 0xac24bbc0b30b0d 0xd043ef82b18046) (w 0xd3c3364979869e 0x14fc0d5849c92f7 0x1fb422685030a82 0x18d432289750ce6)) (q (w 0x19fc1b585b30bd2 0x1276338863d0626 0xd4427d81ff0d01 0x25d621b8635868e) (w 0x1ca4189844d0969 0x17da4bec4c3099e 0x1442fbc0230b0e 0x1f7c1a0897906ea))) (q (q (w 0xc4c33f84b90806 0x180c338863d10b6 0x17da028c34f1006 0xd044bc83750096) (w 0xd3c1ff84030fbe 0x17de07a83b08973 0x113c283897f86ca 0x12e418785eb0c56)) (q (w 0x139c29d849100a2 0xf34371871b0e46 0xf4435183c90782 0x19c442d86730caa) (w 0x164c32688030c06 0x107c16a4051869e 0x25fc33f4981883a 0x1f7c23884e692ff))))) (q (q (q (q (w 0x180c32684b512f2 0x19c440185930c7a 0x19262c4864888e3 0x179a473c8e70809) (w 0x6ec473836b06ea 0xb6c27384bb098a 0x24543938491089a 0x1f7c1a082d70046)) (q (w 0x1c8c392872b069e 0xc4c39786e30e36 0x54c02a86e49307 0x1b14069890102be) (w 0x494097839b0e3e 0x19fc201836506de 0x34e338885b0626 0xd0419f85f50561))) (q (q (w 0x1b961e6842d0b66 0x35e1cd80d71261 0xd941c689670809 0x103436280d7071b) (w 0x15ac26982d501a6 0xc4c39285650ada 0x180c33a858d1306 0x19c442d863d1006)) (q (w 0x156c38c86730caa 0x1564394871d08b6 0x1a8a069c5570e5a 0x49440e897507a2) (w 0xc4c33f840306de 0x200c312867110b6 0x251c22688e681af 0x102c189842d0dca)))) (q (q (q (w 0xcfa1cdc39d0812 0x10b61d682d70c6a 0xdfa1c6c29d0719 0x1014092838d113e) (w 0x216c189842d06ca 0x101c40186030ce2 0x1cb406b840d0d8a 0x10144af83a281af)) (q (w 0x1c7c43b836f071b 0x260c06980d6885b 0x200c30186750b1a 0x1c7422d86550c7a) (w 0x1824338885b085a 0x1ca4189872f0ce6 0x1cb42ad87190ab2 0x4bc48640d38aae))) (q (q (w 0x25242a040d7824a 0xe4c06b84050a06 0x15ac26984b505aa 0x1c9438e84c30ada) (w 0x156c38c85590e52 0x1cb4338863d10b6 0x127206bc3b70aae 0x10b621b834d0692)) (q (w 0x12761c8829d0ae9 0x554247833309ed 0x1474450823d0a7e 0xb5414e83b70aea) (w 0x101c20686c5093a 0x34c1db80d7085a 0x18942c6898309b6 0x1fb442d863d0c06)))))))) (q (q (q (q (q (q (q (w 0x19c440186750caa 0x116c38c83130ce6 0x15642ad872d0e52 0x1c9438e87310aae) (w 0x1cbc390871b0e46 0x14206bc42b01a7 0x25cc2834051876e 0x14ec393844f05ce)) (q (w 0x1f740ea84ed0922 0x17a42f586450c56 0xedc177871b0e46 0x127616b8972847b) (w 0x8f418787df07fe 0x21dc1e483b7069e 0x186c301897f0e5e 0x200c06b86730caa))) (q (q (w 0x1441e886a3076e 0x19d42c6897b10ee 0x156439440518e5e 0xdd4473423d8e62) (w 0x12ec02681bd0b0e 0x1b9426382e3089a 0xc4c23887df0682 0x180c37183c1047a)) (q (w 0x18f433986550c36 0x16cc2fa85f10ce2 0x1c8c20585e90b76 0x200c06b82ef0e36) (w 0x144204872f069e 0x140e14e82aa837b 0x13b429081a10301 0x1244226866308ee)))) (q (q (q (w 0xd3c2388979098e 0x163433987ed0c62 0x12c4bb41a18cea 0x6841b783a3080a) (w 0xc4c3ef83410046 0x17c42fa81bd047a 0x102c20485b30bd6 0x186c06b82ef00a2)) (q (w 0xd3c40186030c1a 0x1cbc371871b0e46 0xeb4061837e80a3 0x156439840d78766) (w 0xb9c25284828343 0x1a8c4bf823c837b 0x1cbc1db887707a2 0x6842168728847b))) (q (q (w 0x1c8c4018625047a 0x8f6028872f0e36 0xa74216c1ff0555 0x5ac0b386810d8a) (w 0x14ee227850888e3 0x156c394839b0e31 0x186c32a863d0ab2 0x200c33986710c06)) (q (w 0x1cc4397871b0e46 0xe6e43b83b7047a 0x116c39381bd01a5 0x10ac38e84cf12fa) (w 0x24ca0dec7310a02 0x13ea2b2c731053a 0x18d421e458d83fe 0x6f42b286a308e2))))) (q (q (q (q (w 0x6f640186250e62 0x12942ac845b0905 0xb7c16b872701a6 0x6f438f836f0742) (w 0x200c338860d0c7a 0x1b14280842b0e3a 0x1cac11e8731081a 0x13e2028c39b00a2)) (q (w 0xcfa069c4fb060a 0x13f20dec3410562 0x246c396423d83fe 0x96c4b2405180a2) (w 0xc8c18f833e8563 0x13c00f85868647 0x120a1cdc343067e 0xa74154456585ae))) (q (q (w 0x17d614c80128b67 0x12d231ac1ff0559 0x1912331c327063e 0xbfc24245e58bca) (w 0x8ec29b4681891a 0x1b9617483b28a6f 0x1f7618183091025 0x1112409c0c504a9)) (q (w 0x21a4091481d910a 0x110a434c2a90242 0x35a43bc81d07aa 0x35a44fc2cb05f6) (w 0x111a486c2cb05ce 0x129437e4933913e 0xf6449949478592 0x259646b89709267)))) (q (q (q (w 0x23023eec7dd1051 0xe8c1d383bb05c2 0x494094815d01ba 0x182442d840107fe) (w 0x1c8c1b786730ce2 0x4a6177872f0dc6 0x1b1409489330e3d 0x2594203883b0836)) (q (w 0x1c8439887250e3a 0x1cc42ab872d00a2 0x4a628e854e80a3 0x6fe2cb85bb037d) (w 0x57a2cbc1030dc9 0xe40cd45bb80ea 0x87a372c4850906 0x24ce12c82570456))) (q (q (w 0x15424b2c1010332 0xb524b3c25b076e 0x244a1ebc3df07ae 0xb521efc48305fa) (w 0xab21f4c3f107d2 0xe5445c43f184ea 0x1f8a45cc4a3122e 0x13da3f1c38f065e)) (q (w 0x120412b491789a2 0xd4126819a92e3 0x153a126c3b30912 0x141a244c52f04d2) (w 0x15424bac6730caa 0x8ec29a497784d2 0xb2c167861692f3 0x12c09885868c2f)))))) (q (q (q (q (q (w 0xdbc16c84050be2 0xa7c498497d8046 0x15d429680d692ff 0x1c644be871f12fe) (w 0x102420686c50ab6 0x1b8c38d8723080e 0x12e24bec2d70e5a 0x19fc4bd836f05e2)) (q (w 0xd0426184c512fa 0x1cac1a787df09ce 0x1b8c38d846f0946 0x1cc4390831300a2) (w 0x180c2c9864d091e 0x68439488030c36 0xdd42c342f18e5a 0x17c438c88e70376))) (q (q (w 0x1c8c20584090ab6 0xdd625d86e30e36 0x1c7c1ba89730cfd 0xb5c16f82e305b6) (w 0xbc4393844d08ea 0x186c31886550c7a 0x1cb440186730ce2 0x1c840d087290626)) (q (w 0x24c2178c48f0e62 0x12e6398854d0a5e 0x1c7a178c2f100a2 0x1b8e16b82df01ae) (w 0xbc238cc83b0885 0x1c6e02884a712da 0x101c2248565067d 0x200c301836f0cfe)))) (q (q (q (w 0xc4c178871b0e5a 0x1c740d0845b0e52 0xb5c3f789088893 0x1c7c486824d1076) (w 0x1c9440186030892 0x1ca4189871d08b6 0x1c6c2a987310342 0x1332126c05105e2)) (q (w 0x137c0e889210bca 0x12d425d82f7064a 0x18c431e833f08ea 0x200c33986710c06) (w 0x934393844d0dc6 0x1ca418982f10c2e 0x14429c87230342 0xdac4a2424d8e5a))) (q (q (w 0xc964b883b485e3 0x130c362897f0ae9 0x25ec2738407081a 0x164c395864d069e) (w 0xedc24785450946 0x11260288731049a 0x1cc402884891261 0x68422d86e50892)) (q (w 0x24da224c4490e3a 0x39c46044df80ea 0x112439044e785b2 0x25ec238872a8893) (w 0xdbc48744718872 0x188423887208acb 0x1c7c1f186a30b26 0x1c9c401860d0aca))))) (q (q (q (q (w 0x93439683b70892 0xdd2238c0510e62 0x113418982e305b6 0xd3401083748bcb) (w 0x179419f834508f6 0xc4c226873108e2 0x195431e81a10e52 0x19c4301861b0c62)) (q (w 0x112439388030ce6 0x245a1bac72d0e42 0x19dc2b24449910a 0x183430d838c88e3) (w 0x68439483131006 0xdd41ed871f06de 0x144396824d076e 0x686295897680a3))) (q (q (w 0x142126c303128d 0x14c42a840519236 0xb2c29688be86eb 0x143411184a0871b) (w 0xf0c4a845318a0e 0x185e14d89308bcb 0x2132211c2cb0845 0x63423b46e3852e)) (q (w 0x9b4154418d892e 0x1c6e13a82a8892f 0x24f2391c48f0915 0xe241fa47df81ba) (w 0x21361bd83b08fdf 0x862031c06302bd 0xf0421e48e7845a 0x248604e8044922f)))) (q (q (q (w 0xe8a49bc38906fd 0xdbc1d0493d86de 0x254607d815c928b 0x94a416c82d0505) (w 0x185c154496d8406 0x25ce27b854b12e3 0x25de2b6894b0551 0x15ec397873112e6)) (q (w 0x15424b9c57d0e56 0x25cc4a5897d8a5e 0x1cc42bd872f1262 0x24c429785749297) (w 0x1c9438e87e30c2e 0x185c155497392ee 0x12e64b984b909ea 0x252a4b9c39505a9))) (q (q (w 0x1cac2bd872f0972 0x12e639087310afa 0x252e072812f0c29 0x111c22283eb1075) (w 0x12e4392871d12ef 0x1442bc872f0e62 0x185e30b857492ff 0x211c32549838a8a)) (q (w 0x116c48987270aca 0x1c7c38e85590e52 0xcc44c187278e5a 0x22dc1ed87e31236) (w 0x1c9438e83b70606 0x1c7438c4729868e 0x15e439787290e4a 0x110a4c1c0510e56))))))) (q (q (q (q (q (q (w 0x15e4397854d0ace 0x1ca44c1830500a2 0x1cac2bc872f12fe 0x1ca639880510972) (w 0x1c74184883b0889 0x15ac222472b8e4a 0x12e4223872b09ee 0x1cae394873100a2)) (q (w 0xf5439384ef0c2d 0x104c1a383b70722 0x246c392871d110a 0x2214209844306b6) (w 0x1c7439887290e56 0x14602884b90e4a 0x12e616a833509ed 0x120a30ac0e50c29))) (q (q (w 0x151427b46178946 0xaa41ca89788e3b 0x13042b147258aa2 0x1ca60fb82a68e4f) (w 0x14d2395c309095d 0x153a397c54f0722 0x3ec10f47318476 0x13b24bcc25304ae)) (q (w 0x27430c497f869e 0x10024c1c12102c2 0x30c0bc4985825e 0x4d442040c3806a) (w 0x26261ee83b2930f 0x7ca4c5c1db0115 0xc4c201498d83f6 0x261e09b8986931f)))) (q (q (q (w 0xb524c8c3d10fe1 0x21024c9c419082a 0x265639f80170026 0x66a4cbc3510d05) (w 0x7ba4ccc03103d2 0x344ca499b83fa 0x3360668110932b 0x7d2088c38906f9)) (q (w 0x72c0f7499d8396 0xf9422488b6933f 0x268609c815e8893 0x12ea388c3890e21) (w 0x1cfc4ca49a38626 0x269613782a8932b 0xa6415449a78532 0xc0618080a89353))) (q (q (w 0x26ae0b080330765 0x7d24d6c3350959 0x30c1d949af8312 0x171c0f040c3875a) (w 0x26ce49b83b29363 0x5f24dac1031065 0x1844ce417d8182 0xbf417649b783ea)) (q (w 0x221a4dcc3b50762 0x65412b49bb839e 0x5ec0bc81f4937b 0x27060cd848c937f) (w 0x5824e1c1b70f39 0x270c3a949c58206 0x216642c82809387 0x1a824e3c0fd02b9))))) (q (q (q (q (w 0x17ba4e4c6ad01fa 0x87c12a49cb8322 0x273e0ce8932939b 0x1eda4e8c1f90d09) (w 0x223428549d390e6 0x275e2e381de93ab 0x221a4ecc20b0485 0x78a4edc2b708be)) (q (w 0xc449949dd80f2 0xcc24649cf939e 0xd543e749df8062 0xde41c783b093c3) (w 0x40407d882086f3 0x24008810693c7 0x278e4f1816293cb 0x77c13f818912d9))) (q (q (w 0x5f24b6c5c70b22 0x279e12b82530202 0x12124f4c1910f35 0xd1c47549eb8946) (w 0x194034888691d7 0x1a616f834280cb 0x7924f6c35309d9 0x64442145c38b86)) (q (w 0x27a64f4873a93df 0x1424f8c3530d15 0x4e40ae48ad915a 0x27d61a7834093e7) (w 0x15da47ac57d11e9 0x7ec34b48a99152 0x4c00685f293ef 0x5ec0f749f98f66)))) (q (q (q (w 0x5e40c38013001a 0x27ee0c38013001a 0x27f6078808902c1 0x100c328c6510681) (w 0x7bc02d895293ff 0x157c10e495383e2 0x5c4fd421d8512 0x28061c5837e93f7)) (q (w 0x13e427e83311101 0x280e14381f49103 0x281604380890305 0x2542503c68105d5) (w 0x572504c259018a 0x2240b14a0b818a 0x283e2ad874a941b 0x7d2508c40d0dc1))) (q (q (w 0x4ec41941938326 0x5a509c753027a 0x58250ac13b0eae 0x59c3514a17820a) (w 0xb4c00b46a38d8a 0x1b7c1e8869c8d8b 0x13f644284fc9433 0x1b2201ec03d00c9)) (q (w 0x13e2032c753081a 0x2240cf4a1b899e 0xfa50ec1f103de 0xc4c19f4a1f81c6) (w 0x28861898340867f 0x2366257872b11b1 0x552511c135138d 0x289620c84450666)))))) (q (q (q (q (q (w 0x271a513c1350299 0x41442a49c78276 0x28ae138800c9453 0x41403f808310a9) (w 0xe242af837e945b 0x10a2517c3b50766 0x9da518c443119e 0x8ac1444a338466)) (q (w 0x28de16f8740946b 0x29c056833300e5 0x28e614982a8815b 0xc3e18a830f06e1) (w 0x1c251dc13d02bd 0x28f60a68151066e 0x7d251fc3b7088d 0xb2c2144a418112))) (q (q (w 0x79c15544298592 0x291650887a49487 0x28fa523c42911ad 0xd7416a4a3f868e) (w 0x157422c4a4986b2 0xc242554a4b8982 0x2472255c54f0aa2 0x12ac29a83910596)) (q (w 0xb0c44289468a6b 0xc4c471491d8596 0x251e31e84b691c7 0x2936338885b131d) (w 0x293e22183951461 0xdfc06b800b05d9 0x294e0db84b694a3 0x27b252ac82b03c5)))) (q (q (q (w 0x15ec3ec4a578c9a 0x9b41294a598f4a 0x11343fb867494b7 0x1d841e386a68fef) (w 0x30e01c80c294bb 0x279a52fc26d0aa5 0x4c00b8a6182f2 0x1aba531c00d030e)) (q (w 0x1e8a532c3c1078e 0x299653286bd0786 0x299e3c283d10d59 0x25ca504c0fb1411) (w 0x111c4678443060a 0x29a616f847892e7 0x299e5328a670f25 0x2082535c3130f99))) (q (q (w 0x31c1d84a6d90aa 0xeb417f88fc94df 0x1e741e186b685ff 0x1aec1e187a094e3) (w 0x29d602e81ee94e7 0x11253bc2ed0765 0x29d40f94a79860e 0xb24474882894eb)) (q (w 0x4c00b862894f7 0x29f613887ab1456 0x1d0253fc34f0e89 0x22d42234a818922) (w 0x221452482009507 0x2a1e06a8122950b 0x2a2607680f11081 0x1c4222dc2bf08b5))))) (q (q (q (q (w 0x31c50047118752 0x135e23584d69403 0x197a544c0f31511 0x3c44ae465f802e) (w 0x227e181889e9517 0x276a404c80913c5 0x15f447749db82ee 0xe36169838c91df)) (q (w 0x25ca4b2c00b12c9 0x21cc255497388d2 0x1fe62bc87f88957 0x25ea465c0091195) (w 0x15e429e497b8afa 0x197e0c3865e8a7b 0xb7c1a880790685 0x25be017896e93c7))) (q (q (w 0xab4155823313f5 0x2a3e13889fa951b 0x4d451e4a91855a 0x346008829901a2) (w 0x25c04a803b0079 0x15643a5403d8b3e 0x9c439882a88b3f 0x2a4e4f2813e947b)) (q (w 0x24e254ac44d08ed 0x2a660b18a978012 0x2a6e133829b054d 0x24b254ec3510d35) (w 0x22dc2234a9f916e 0x84e07d82129543 0xc6a551c62d08a5 0x8b412a432b8656)))) (q (q (q (w 0x2a9e1338930954b 0x2aa6234846b09f1 0x2a32555c26d0559 0xb7c3e24a8d9552) (w 0x2abe2b684f8955b 0x2542558c02f04ad 0x6542554ab3826a 0x4c0c38178956b)) (q (w 0x2ae60308952956f 0x2aee2428681095d 0x1f6255ec213002d 0x254255fc7c50922) (w 0x57a409c0fb1026 0x2b060438951826e 0x25a561c08502c1 0x232a01dc03b00ee))) (q (q (w 0x128c2a7407780ae 0x2b162ab8978812f 0x67400581011399 0x8c412a49cd92f2) (w 0x12443e54ac78a9e 0x5c4df4ac98f7a 0x2b2e0c3800d0026 0x3400980170bdd)) (q (w 0x4c00b8626959b 0x2b463db8acf801a 0x94a503ca070919 0xce437e40c98192) (w 0xdbc28346fd89ee 0x2b4e20c88b48a0f 0x34009801702fd 0x84432f4ad588ce))))))))) (q (q (q (q (q (q (q (q (w 0x2b5e00b81788423 0x199256cc3530d2d 0xec41da885705fa 0x2b6e1e3893c8ccb) (w 0x154a558c0311561 0x94a56ec3050606 0x1cbc52f4adf832a 0x2b8616f847a8e5f)) (q (w 0x2722571c20b0489 0x1a824e4c39d0206 0x343598013002e 0x343144ae58d66) (w 0x2b9e3d580170026 0x2ba600b800d02f5 0x201a575c0790d09 0x128c3724aed80f2))) (q (q (w 0x142431781de95df 0x142424781288c5f 0x644319865508ee 0x17bc2ed85d9089a) (w 0x76c0db8aef04fe 0x24c2094c20b047e 0x156457381291336 0x5ec14b86ed0516)) (q (w 0x5e456a855713f2 0x274c00b8013001a 0xaa414d81870a72 0x4a412989948253) (w 0x197c00b800d02f2 0x61c29c89d30026 0x153a094c2a90536 0x229412145278a4e)))) (q (q (q (w 0x82c226819114a6 0xc841c1895a914b 0x142417981a9093e 0x11dc23d84bb0a1a) (w 0x11340db88a503be 0x173c31f8633107a 0x82c12185cb111a 0x156453e449f8322)) (q (w 0x156c376895b893e 0x17bc4cdc55713f2 0x14e426d85e3055e 0x9c4136899504b6) (w 0x256c4fc42af8252 0x96c29c84db0aae 0x4a4138826d132a 0x256c2ad875692b7))) (q (q (w 0x3422e876d0f4e 0xabe0948271055e 0x11743b6899b0f4d 0x14e426d82af0026) (w 0x9c4136899504b6 0x127c57342af8252 0x1bb42ab87b30ab2 0x11743b687a70ab6)) (q (w 0x14e426d82af002e 0x9b4138899504b6 0x9b40ed8aef0252 0xabe094827115aa) (w 0x7f422ecaa913f5 0x4a413882af1262 0x6240d681ee8253 0x1ccc0db8742855f))))) (q (q (q (q (w 0x256e19783608edb 0x18940b4840d0875 0x5542bd88030c3e 0x20cc038801b0c4e) (w 0x5c00682cf0732 0x228429984430026 0x7fc1a3846d046e 0x4a427c84f70aea)) (q (w 0x15ec49143998aae 0x1d2424f87c28a67 0x1ed456782670dca 0x1f543b0877d0f96) (w 0x1df612d845b09b6 0x229452988630dfd 0x15ec4c8499b889a 0x2b3e3a986a71323))) (q (q (w 0x1e6c3f4886f0fe1 0x1e844c886ba8fd3 0x1e744c886b695e3 0x2b3c3f48af11336) (w 0x27e44cd85ee8fd3 0x5c0068ae70dda 0x1b943f4826f0026 0x1443be825b08b6)) (q (w 0x344c888328fd3 0x99c5728013002e 0x1443be87e904d6 0x187c20688328fd3) (w 0x26460098017001a 0x1b7436c899b0dad 0x1e6a567c065081a 0x1e743d0873b114a)))) (q (q (q (w 0x99c3728065159e 0x14412d845b1322 0x5c0068832914b 0x594357826f0026) (w 0x6a4c8c68b0da2 0x34567c61f02d2 0x19ea578c013002e 0x1b22579c16902ce)) (q (w 0x1b7436c86d71336 0x9bc13386e515e6 0x22943f4899115e2 0x1fa6028825b08b6) (w 0x5540a8805700e1 0x294c2bd86fe914b 0x12142f7844d1066 0x61c37689f902f2))) (q (q (w 0x4c00b800d15ce 0x1df43f488a5046a 0x7f42f6844500a2 0x130c235845b03fe) (w 0x2400780c28fd3 0xc40e581f08187 0x1d0a4c8c19f0012 0x1fa4155499b9442)) (q (w 0x1564094839909a6 0x2aba1ccc5570ab6 0x4c00d47e98546 0xd84166807915e3) (w 0x1d40b080fb0202 0x15ec21b40fb865e 0x16f40f0436187a2 0xf442bd80fb086e)))))) (q (q (q (q (q (w 0x3ee1a384070856 0xc4c097807913fd 0x106c41d86d50d1e 0x2b4407d86fb06b6) (w 0x61c3768ae5036e 0x9ac1338aa715ce 0x101c2ac855b0252 0x13e40fe81ff03ee)) (q (w 0xe642b584f7068e 0x162c2ff40fb8fd2 0x6441a082430b7b 0x1e9c189820b00f2) (w 0xd6c41d87b30d1e 0x2b324ffc3470aae 0x77c0c88aa78f4e 0x1bec2bd8675107a))) (q (q (w 0x24c456881b713fe 0x265457381870dda 0x2762498c55b0ab2 0x1aec35286b50322) (w 0x174c31283610d4e 0x1df42bd85771006 0x27621b0c25b00a2 0x6dc0c881df0b9a)) (q (w 0x1cec3a9879d0f36 0x252c41a45cd8f42 0x187c06b85f31042 0xae400a80190d56) (w 0x104c337883b001e 0x136c1ad843f0836 0x19be20385570ab6 0xd8433785cd0e41)))) (q (q (q (w 0x1b94498818504de 0x7fc0fe834701f6 0x15ac27c84f703ee 0x96c3f48399080e) (w 0x156422d855b0252 0x2abc15340fb8aae 0xa6c154436181f6 0x13e600b89f88733)) (q (w 0xd022e6c8c50505 0x4fa337c1e11056 0x23540af868f0026 0xc4c337807500f2) (w 0x1bb427b81b7068e 0xaa414e829b0ada 0x7dc0fe897103fe 0xd862ad80fb06c2))) (q (q (w 0xd842b6c39915cd 0x242a07dc0fb0ab2 0xe6437d43618406 0x1fa64eb85768efb) (w 0x20ae3a481910f85 0x78c0ef804d1375 0x202e1c8880a809b 0x922462c02f02b9)) (q (w 0x25c605989318412 0x11940d182270301 0x15444b985529377 0x27c022497387de) (w 0x11a42a6409f860e 0xc4c3de49d788da 0x27e61a1834105be 0x1d0c4ffc1910f79))))) (q (q (q (q (w 0x293a557c1e3100e 0xaaa2b3c4430ace 0x133c2c64a4f83f6 0x16364168402899f) (w 0x1622416c3cd11ed 0x213a47bc26104ba 0x2140af4acd826a 0xc9e19384ca95eb)) (q (w 0x1a0424689df05d5 0x1a0620685328997 0x15424efc1371199 0xd3c3fa4af787de) (w 0x2bee1af84fa95f3 0x2bf622184151491 0x249c4748aff888e 0x2c0e4d386f69603))) (q (q (w 0xab2582c8c70ded 0x1542583c2ab10fa 0x2c2e2958b0984e2 0x26a2586c0351339) (w 0x299c3f84b0f84e2 0x2c4e52484469623 0x47c08d802b1121 0x2012015c2330472)) (q (w 0x10344c2427b84f6 0xe0e1c184a0962b 0x82c250c5570f21 0x25ae4b5881c962f) (w 0x292258cc13311f5 0x2c6e221844507ce 0x55258ec20b0bad 0x8d42ba88a50672)))) (q (q (q (w 0x2c7e14d85b3046e 0x2c7c36781690d01 0x1a243c283550f26 0x1ab40b585328d03) (w 0x101c34483551606 0x1b3c0b485329607 0xd5434084071606 0x7ec34486f70f0a)) (q (w 0x14ce3c981fd0f1e 0x11142ba85590bd9 0x1564526878c8d03 0x1a04203841b11b6) (w 0xa6c29982a9046e 0x7f43c786f70af2 0x2c143c987950ea2 0x2c0e13882a88a67))) (q (q (w 0x248a58fc6f70536 0xa6c37b4b21881a 0x1e5458f85329647 0x2c262978b088a67) (w 0x175a58fcb030ded 0x15dc2e9820912e2 0x21d419a82d492e3 0x62c1214b2589f6)) (q (w 0x26ec29d4b2784c2 0x63c0c5810e8a77 0x10da4ddc1af036a 0xa2c58f43cd879a) (w 0x22a60db88a8963f 0x43c2c38aa30319 0x106445b418d8412 0x922551c445088e))))))) (q (q (q (q (q (q (w 0x20bc2c5865312be 0x2ca610585bf0b82 0x18ac0d7853b1009 0x5742c2827f01ba) (w 0x4c409985910caa 0x175c2bb8673024a 0x63c10586f50eca 0x2cae50d878e8a77)) (q (w 0x1432596c5570f29 0x113c1c1c5090706 0x16242da8b2f8cba 0x6d458c4b318b06) (w 0x223428680b50b0a 0x2c8c1534b198ce2 0x137c123825b1667 0xa0c0ef81e503ee))) (q (q (w 0x2caa59bc191166b 0x11e40fb848f0922 0x2cae00f802503c6 0x1e3c0f181f71435) (w 0x11ec24784910046 0x23dc316845308ee 0x6bc0c68b2b048e 0x1d943c68b37036a)) (q (w 0x6360c886f50f0e 0x221a23dc1b71669 0x6d40d7825d1656 0x9fc59382430492) (w 0x64437a87870eca 0x974105818c84bb 0x174c318847b0f1a 0x19cc4b8882f0b8e)))) (q (q (q (w 0x6360c886710aee 0x137c0f181f71665 0x22aa12ec24904b6 0x9744ec447b91ca) (w 0x1484284425d8416 0x221e3158181089e 0x201447bc25b0b65 0x161409380b30d9e)) (q (w 0x6bc12e818f110e 0x22a413f8b27036a 0x155c3c8820b0ca6 0x20bc44685c70ba6) (w 0x1d940c686710aee 0x1ce43a886f50f0e 0x15ec3ca85330e3e 0x1e320c6c7850f26))) (q (q (w 0x82c454825d8ab2 0x1ce43a88b2d0f22 0x1e3c2be85330e3e 0x1e143ca818d0252) (w 0x74c0d781de831b 0x23ec26f81e492e3 0x276250dc5770b8e 0x15dc2e98b279292)) (q (w 0x2cae14587930af6 0x992599c57d12fd 0x16c402685d501be 0x78c00f8b33092a) (w 0x96c39482250322 0x19344b889d90492 0x15dc2c985c70ba6 0x14e4094878f0afa))))) (q (q (q (q (w 0x2cb43c8820b1656 0x1bd43c387650322 0x14cc38f87390ea2 0x63414587850f2a) (w 0x1362ef80ea803f 0x1e140c68b2b0941 0x9963ca87510e72 0x49e2f081270521)) (q (w 0x3ac2c482290bbd 0x169458c844f0c5a 0x2cc0f081d3110e 0x1bd43c3876509be) (w 0x15dc2e38671111a 0x82c47d86730fda 0xac413d40eb8af6 0x82c47d84b101d6))) (q (q (w 0x8a402640eb8af6 0x15fc0e985a30b06 0x137c0598807000e 0x1bd43c3876515c6) (w 0x1fb42bb85d30b8e 0x4cc158857b0ce6 0x15ec47d80eb0f1a 0x1622003c7910416)) (q (w 0x113c285862d0a42 0x22344438b19016a 0x2524402404d8ce2 0x6bc4438585009a) (w 0x82c00381b7036a 0x63c0c585570f22 0x15ec338888d04ca 0x1bd43c387650f26)))) (q (q (q (w 0x14cc38f87390ea2 0x63414587850f2a 0x2c5c39c4007803e 0x3ae3168b2e8167) (w 0x16240d381ab12fd 0x89450d81b701d6 0x1e1c4b882430492 0x171c338888d0dea)) (q (w 0x164c32685770ba6 0x7dc15540eb8afa 0x1b3a0d3c4df03c2 0x1e1c2c4828f0b66) (w 0xbdc17242658dea 0x74c0ec84eb09d2 0x16c409389da83a7 0x19741c1813303a6))) (q (q (w 0x96c11282650c76 0x1e1c47d81a704f6 0x14e414587390dea 0x171c44681290f1e) (w 0x2cc2c9864d0aee 0x2d457141278ce2 0x113c3168587044a 0x2cc411485090a16)) (q (w 0x49c0db81b5035e 0x1e44075818f0316 0x22342e980b3165a 0x1e1c3b286710aee) (w 0x63439c87510dea 0x14cc38f801f0a72 0x1c094878f0afa 0x1112003c7850f2a)))))) (q (q (q (q (q (w 0x2c5c3ca401f86be 0x2c92059c7510e72 0x6dc12e40b5871e 0x49e417828501d7) (w 0x63613f894103bd 0x7dc155829d11b5 0x4940af807503c6 0x20bc075818c834f)) (q (w 0x90c2e785cb107a 0x14ea075c71f0e72 0x221a0c6c1911152 0x6d40d7804d0b0a) (w 0x4940fb88fb100e 0x5840ae82ab00ea 0x22342e380dd0516 0x19c42bb8805031a))) (q (q (w 0x1e4c37a87870eca 0x62c0c781910f22 0x221c06f8584809b 0x6362c58655048a) (w 0x1c7c39c804d01d5 0x216459481a6809b 0x4c42c240eb8e72 0x6dc0da81af110e)) (q (w 0x172c417888d04fe 0x4940ae80dd048a 0x69e37a87870eca 0x74e59189a50ded) (w 0x201c0da81af0319 0x1ab458281f703c2 0x3740b0807503a6 0x176441e858b048a)))) (q (q (q (w 0x62c0d382810bb6 0x1d940758191031e 0x1e4439c86f50f0e 0x2bb20c6c7930e3e) (w 0x1f74093878d0b7e 0x1a0420d883b11b6 0x7fc37b8689046e 0xa2c15482ab03ee)) (q (w 0x1342bc878f031a 0x1e4c38f87670f12 0x49e5918948809b 0x1d440598b2d009a) (w 0x13600387950a66 0x110a059c27515ed 0x20ea0c6c6810a92 0xaac154818d11ca))) (q (q (w 0x6240c8878b1646 0x1e244bb820b01d6 0x2c7c3c887390ece 0x63659182a881d7) (w 0x134596812701d5 0x1e54299871f0ea2 0x6dc13f4007800e 0x3ae1b088a8809b)) (q (w 0x49e25582310a69 0x267a0d3c44d0a19 0xc2449741d394ea 0x8c642985270453) (w 0x14bc49783090aa1 0x192426642438912 0x49443d828484bb 0x77c03a818902b2))))) (q (q (q (q (w 0x171c2c881b7100e 0x8b4119825282b3 0x94e04281f083bf 0x110a132c3131145) (w 0x11141ac827b916e 0xa441ae883a8523 0x221455142f792ee 0x6dc2e64361882a)) (q (w 0x12261ae88168707 0xae116802b04a1 0x94600382670ded 0x9b425181fd1215) (w 0x636128818c892b 0x83a128c07903c1 0x2de0ba80b70b92 0x18c4107c2df1131))) (q (q (w 0x1f6454e89168943 0xd441a7869489bf 0x3c0cd886689d3 0x61c0098ae88a17) (w 0x14bc13985508a4f 0x64416f87f68a5f 0x13e63d984f88a67 0x13ea29dc0790d2d)) (q (w 0x1a22d1c0d312b6 0x14fa2d2c19114aa 0x154a29fc46508c2 0xae424145538946) (w 0x5c57845c9857e 0x14b42a845cb801a 0x173644a87ca8a5b 0x175600782b91381)))) (q (q (q (w 0xf322f0c2df1221 0xbc420043cd869a 0x64453442f18806 0x192611d85508c77) (w 0x4c00680170c3d 0x3400b85f88cbb 0xdbc28646898026 0x4dc31446ad8416)) (q (w 0x1c7e32587408deb 0x1ca609881330b09 0x179a39cc52b0a9d 0x224c0f2476586d2) (w 0x1e4e0c88a948f0b 0xff625d83fd0a19 0x1f343e381290f95 0x1fb64f186848fbb))) (q (q (w 0x2b5240bc4910c75 0x15f43e948538536 0x1d740db87c690b3 0x221e14d89a490f7) (w 0x224e0db896d0aed 0x1a2244ac9d10eb9 0xb7c3df46898f5e 0x22a61e887609147)) (q (w 0xd4434c83d10cf5 0x25f246dc4390876 0x1a3c2e548e584d2 0x1a740b5867c8b97) (w 0x59c32e491795e6 0xf443ec494195ca 0x1fcc46d49498d7e 0x10ac52287f08fe7)))))))) (q (q (q (q (q (q (q (w 0x22a645486a691b7 0x1e524adca9d0879 0x1a224b8c6bf0786 0x25244ad497f83fe) (w 0x10ec1a787ea9293 0x1afa4adc42b0872 0x1b6a4cfc69b02d6 0x25ec4e8c6b902ce)) (q (w 0x2b940b386d493c7 0x77c4bc49419282 0x54c1cb80d89437 0x274c32f40d9829a) (w 0x1464377892c872f 0x11fc28d46ef8a22 0x15142414a558a9e 0x120452f4545875a))) (q (q (w 0x295428785450756 0x1206377825514b6 0xc9412783ab0919 0x145c289892d0a9e) (w 0x2ada127c6ef0902 0xfe2192c2a90532 0x2b1c3974481859e 0xd4434b450f84da)) (q (w 0x1d8c0db87cc8a27 0x24cc0cc8a6c8a2f 0x1bbe57c86888a8b 0x4c0c3800d15ad) (w 0x21fe2c9887e9267 0xfe2534c4f101f5 0x29b61d883b505fa 0x93a53ac49110fd)))) (q (q (q (w 0x269c344424f84da 0x5c0bc8a5a956f 0x61c32f800d158f 0x237256bc9a70026) (w 0x125a1d5c0370756 0x21cc56b48dd8476 0x297e2518a5e95af 0x224e57388930dd9)) (q (w 0x1e5229ac8730a69 0x2ba62c9862109be 0x1e5232ec6d50cb9 0x7dc4494aed8782) (w 0x26a415482ad0516 0x14a41fa48938aba 0x297c04b824f049a 0xb4c536424d8aba))) (q (q (w 0x95410a85190cbe 0x2914588424f820a 0x224c48b85198856 0x936215824d049e) (w 0xa2c37680eb15cd 0x3ae0ed89a90552 0x242c10a8539072d 0x2022127c24d03b6)) (q (w 0x20260048ab1027e 0xe740828257033a 0x76c1278ae9042e 0x157412680eb122e) (w 0x9364d4871481d7 0xbf445584bd0c2d 0xe4408283f515ba 0x297c25180970a1e))))) (q (q (q (q (w 0x291448b87f2849f 0x10ac075824f049a 0x236a127c0eb0ac6 0x21c448b892d076e) (w 0x273448582131352 0xbf612780eb03b6 0x20221c8c9a91399 0xe744e6819d0426)) (q (w 0x245c28c810504ae 0x3ac0ed82fd0722 0x3ae0ed8619049e 0x84e35c83c30f1d) (w 0x1d42127ca710f19 0x71a17ec6a70786 0x76c30c4391913a 0x4dc5588a608a1f))) (q (q (w 0x215c3f9c15d02c2 0x2982404cab3020a 0x1fce10b87f30202 0x1fcc438c9a9030d) (w 0x129c1fa47f393be 0x6842a78a550712 0x29144bd41a1842a 0x299c28c89d10856)) (q (w 0x95408281a10856 0x8540ef823b1216 0xaa415681ff0542 0x3ac3f9842b03b6) (w 0x29840cc89e68343 0x18e03f80628a33 0x29823f9c10112b9 0x2acc3f989df10e2)))) (q (q (q (w 0x18c393487181d6 0xb1c1678a6109b2 0x414253847f07ea 0x2a9448585510a9e) (w 0xe4411681df0476 0x125c15681ff0542 0x1b82031c8130fe6 0x299c35f87f102ce)) (q (w 0x2a94082842b148a 0x21c403182a90542 0x76c21580eb0342 0x3ae5168a1680c7) (w 0x4820d0c9e30fe1 0x2b5c15043f5808a 0xb1c1fa83f3092e 0x298410a88550586))) (q (q (w 0x16c10b82551562 0x85e079815d02c2 0xb0c16383f3023d 0x2984404821f045e) (w 0x58402d82551562 0x2b5c55980f302ba 0xaa401582a0843f 0xae0798217043e)) (q (w 0x58402d88131061 0x3cc0158a8b02ba 0x22a015c42b00c6 0x16c49c806380b6) (w 0x282210bc15d02c2 0x4fa10fc00b033a 0xc1c023422f80b6 0x17e2023c0a70156)))))) (q (q (q (q (q (w 0xfce2f7862714ea 0xac1fac2670e29 0x57403181608057 0x582404c1050e4f) (w 0x87e082821f139e 0x272204fc027013d 0xb3448e487181ea 0x22761618a7a9127)) (q (w 0x2a921e6c57b0799 0x118c19348ab8466 0x236e0ba89ba864f 0x43a12ec46304b9) (w 0x9b4397410f82ea 0x49e43981268e5f 0x20b244ec2cd1139 0x2aa405a482d8af6))) (q (q (w 0x24761a88340816b 0xaa449cc2930e29 0xae01589bb87ea 0xaaa4e4c0130a31) (w 0x26415549cf8402 0x26ca504c0d913c7 0xaa4d9c96f0066 0xa6c3774a178ab6)) (q (w 0x260a516c02b0552 0xab41db8a6701e6 0x3cc0ac85769307 0x28b44a086ed15ce) (w 0xab414d81f71306 0xac21585b30552 0x273a4c1c1db142e 0x299c3774a2d853a)))) (q (q (q (w 0x5ac35346ef8856 0x28b448b4a558d0a 0x5e455d83f2945b 0x61c4a08ab313be) (w 0x299c3778a2d0fe6 0x260c12d826704d6 0xac21581db08b6 0x201a1f9c02b0ab2)) (q (w 0x19ac2e381250b76 0x1bb457381b70aee 0xab4145829b03ee 0x123c07d46ef8552) (w 0x96c568887f1307 0x1bbc1358a6704ce 0xac50b83f30ab2 0x2af44e443f38856))) (q (q (w 0x125c14d89cd030e 0x285c1f9826d10e6 0xe621f9c02b03b6 0x7dc281439984ce) (w 0xac2ab83f28ddf 0x2726500866487e7 0x31c13586c514d9 0x156c10f85451026)) (q (w 0x58402d8399073a 0x21522a2c10502ba 0x58402d88131562 0x1512362c10502ba) (w 0xfcc362826d0aae 0xae0ed842b0056 0x6dc43d81f90d25 0x1466409851887e7))))) (q (q (q (q (w 0x1e922a2c9df1065 0x24941fb48558056 0x23441b18925888e 0x1afc33b8ada942f) (w 0x28b61fa850e8cef 0x273a52eca5d0ea1 0x19dc3ec4a5f83b6 0x58404e82ac94c3)) (q (w 0x29b6079826b108a 0x2732538c12f0dc1 0x1fcc0ed819d03be 0x67651682a91376) (w 0xa840c389df0a31 0x1f5c53087948fe7 0x1fcc116825501ba 0x28b453689bb033a))) (q (q (w 0x6761fa88550552 0x5840138a6d0089 0x3ce079889d108a 0x18a3f9c3f50551) (w 0x3740b0815d1562 0x1bdc401860d15b6 0x3cc0ed8ae515a2 0x2116304893c80c7)) (q (w 0x1f6445580dd0ced 0x1fcc07980630f2a 0x7fc3eb8855033a 0x18e0ce83f5055a) (w 0x111a0cecabf10fd 0xf9c40e467791d2 0x2b1a516c4431157 0x61c1cb800d0026)))) (q (q (q (w 0x9b443985390526 0x3400b832494c3 0x1e52150c2a112f2 0x19cc3048325927a) (w 0x15441db825501ba 0x2984150822d0476 0x18c136849710e6 0x292403b88cc94db)) (q (w 0x204c536877b0be6 0x15440cc84a707ca 0x8ec0ef890b0a9e 0x1f9430c82a1045a) (w 0x298443981db10aa 0x77e031826d092e 0x8b411d84950a9d 0x128c4e642a184da))) (q (q (w 0x29840ef82a10e5e 0x18c1368497055a 0x1564573406383b6 0x1974097866b036e) (w 0xa2c14b829d0dda 0x110c450868083bf 0x156c4a786ec892b 0x101c20d865d06de)) (q (w 0xac37d82ab092a 0x1bdc0ef839909f2 0x25e20efc0630732 0x125c14b872f9266) (w 0xe640ef826d10e6 0xd4c034406380c6 0x146c3ef825883bf 0x964125816084b3))))))) (q (q (q (q (q (q (w 0x20f40c4880700ea 0x19d43f4851d0c12 0xf1c0db85410ce6 0x2b5437b86ed15ce) (w 0x9ac0fb8ae515a2 0xaa4155825b04ce 0x966031855d0abe 0x1f7e031855f0ec5)) (q (w 0x1f7c2bb851712d9 0xa8c2af81f70516 0x18c2ae806304b2 0x9641fa82ac84b3) (w 0x111c18580ae84b3 0xc2e09786d6815f 0x18e031855704b1 0x1d4a12cc1951575))) (q (q (w 0x1ad23a8c7510782 0x1a6a3c5c78b078e 0x1f7e248859314ae 0x22860ca845b1575) (w 0x2b5443282670551 0x1c5212cc25908ce 0x231c38a494f934e 0x7ec3ef87d292db)) (q (w 0x1f14031805103ee 0x1f64031805104b2 0x111c53c812284b3 0x6760ce87d28fbf) (w 0x2a3212cc25912d9 0x295e02889cd83fa 0x1e9212cc06304b2 0x1b1412c4a6d95da)))) (q (q (q (w 0x1efc0fc869084b3 0x9661fa825894f3 0x263a1fac1f70559 0xd8c2234a7b825e) (w 0x24fe49f866a951b 0x25a2404c9651011 0x99c4d44965876e 0x4940fb893e954b)) (q (w 0x6dc082815d02b2 0x9620accae70aee 0x87c031493f8ab6 0x9642ab893f00a2) (w 0x2af622685e0843f 0x113433986310bc1 0x1bdc573868915a2 0x9641cc8aa709f2))) (q (q (w 0x9642ab82590ab2 0x1d463a887608bc3 0x12442c9834f0a79 0x1bec5538ad10d12) (w 0x21aa55fc2590732 0xecc12b82d70312 0x263a563c0f904d6 0x4bc20688ef0c26)) (q (w 0x1fdc2ab87ce8c27 0xecc12b82d70312 0x1f1c3f580f904d6 0x2b1a07cc3b70f7e) (w 0xf4457286730c62 0xe6437d8aa715a2 0x156455f83b701f2 0x2a5207cc2590bc2))))) (q (q (q (q (w 0x25e457384f90312 0x3fc209837e8fd7 0xedc1d983ad0886 0x96c488887f05ae) (w 0x2b9c27c87eb089a 0x155c33986310922 0x24fc1cc8aa715a2 0x3e412c85e10ab2)) (q (w 0x3fe1cc868881f3 0x27ea07cc25901f2 0x7f455485e19536 0x3e612c80f9043e) (w 0x57407581591429 0x18c1cc81051012 0x3e412c855900a2 0xa7424a82aa80c7))) (q (q (w 0x156c03141598836 0xc4c337406384b2 0x9642ab8062843f 0x18c2ab88a080c7) (w 0x3e612c80f90ab2 0x11a403181fd0bc1 0x18e12c80f901f6 0x1a207cca0512a1)) (q (w 0x21c51d4259869e 0x17861a7833e892b 0x46a3f5c55b0eb9 0x202a404c11f1122) (w 0x189a405c51b0aae 0xe2453b489193be 0x14321c4c37f0596 0x69a0bac17502ee)))) (q (q (q (w 0xe244dc41a786de 0x22861a886848713 0x23f249fc0c71371 0x11344d14979871e) (w 0x1d961b987649373 0x26ca50ac45b0919 0x14a448349b38016 0x28ee1ed89d6920f)) (q (w 0x29de15e82b90759 0x2a6e234846b09ed 0x2b8a55fc4d709f5 0xb52563c0dd04b6) (w 0xf6c1ec87b70efe 0x60008a1e8eff 0x5724aec10312b9 0x3f44264a1f8206))) (q (q (w 0x5e60bc8aba909b 0xddc2a888110a35 0x128c1ef48118a52 0x231c13b82ac87bf) (w 0xeb2574c1f715af 0xc1417d854d0a22 0x1c1c1bb891895db 0xe5428d437787b6)) (q (w 0x41c0b047078716 0x40c4d5491991aa 0x2bc617d83ac9357 0x2bce3d7877705a9) (w 0x2382582c0f102c1 0x3f41bc48e1856e 0x20fa1bcca31027e 0x60c1024b118066)))))) (q (q (q (q (q (w 0x58440c81050206 0x203c58883b2962f 0x4d40a38b1702ae 0x51e1978379082a) (w 0x18400881fd12a5 0x145c03c821e901f 0xd7c10fc7cd0d36 0x203c0288ae9068e)) (q (w 0x2ba62bc87d2901f 0x216c588c98f0f99 0x203c3ec8ae90ce2 0x16c0b08819020a) (w 0x15742ab8407028e 0x51e22381250abe 0xeb423e81051021 0x241c2a680111162))) (q (q (w 0x159c1bc838b06ee 0x275c576899305aa 0x155c223832f028e 0x40c41841478abe) (w 0x155c0ae837781fa 0x7dc10f4379828e 0x32c383847d1102 0xe2c48d88fd075a)) (q (w 0x16e41a38363020a 0x111c467815d1462 0x157c2ae85570852 0x51c1bc88cd0022) (w 0xc4c0db866e88fb 0x1eac3ab81f70acf 0x203e1a388851552 0xab412d88970e95)))) (q (q (q (w 0x162c10f81f714f2 0x1443ec8ae90ce6 0xeb428a848315da 0x203c1b1830505f6) (w 0xd1c06e810500a2 0x111c0ae85b900ea 0x11f420a89510832 0x155c0a38379119a)) (q (w 0xeca082c55f0aba 0x2afa0a3c033005e 0x87c42e437983fe 0x2a7426b85a303ee) (w 0x20c21d6c7a509b6 0xeb44ef89ab109a 0x414212855f0aba 0x1c1c41f43ad8aae))) (q (q (w 0x4c069865f065e 0xde400b800d15aa 0x7fc55488c709ae 0x87a069c55d0aae) (w 0x254434d882303f2 0x21344d5883113be 0xd3c2af855d0aae 0x10941d687a50fa6)) (q (w 0x1872082c557020a 0x1a6c4c780791362 0x1443e681b714e2 0x264c0fb81ff03fa) (w 0x10fc1ec8a9b016a 0x4142ae8557080e 0x269c2a583f8843f 0x23b437d83799352))))) (q (q (q (q (w 0x10843cc82c9065e 0x15742ab821f084a 0x293210fc105071e 0x1f343ec8a7115d2) (w 0xeb43dd8992875b 0x1e9420383db07b2 0x4142ae8557043e 0xd4403c866e843f)) (q (w 0x4c18981b70036 0xde4573800d002e 0x2d40fb81fd00a2 0xb242ae80d311da) (w 0xe3c210832f05a2 0x34e2ab842b084a 0x2adc1fc8b0f0d11 0xedc336842b069e))) (q (q (w 0x109420380d310b2 0x87c21584210592 0x34e082838f0aae 0x34c2af85570ec5) (w 0x170a069c5570f06 0x29343ce41058322 0xde619789ac843f 0x22fa1d6c35d088d)) (q (w 0x2ba43ec43f993ae 0x3ae55980ea8843 0x2a9a23ec0790035 0x8ac15444d7961e) (w 0x119c23486e48a2b 0x108e16484228a97 0x168e3e585790f8d 0x170e37d857b15a1)))) (q (q (q (w 0x6dc2e6857b0f39 0x1efa383c27900a2 0x20ea3ddc7c30af2 0x644341480f87b2) (w 0x4e440d48118d22 0x225e0e0817a9047 0x1e92458c38b12f1 0xe541fc48bf90b2)) (q (w 0x241e1db897a872b 0xffa464c8c90409 0x95248dc3130ca2 0x22c452849798e22) (w 0x64a458c0d311fa 0x4b405b4193805e 0x1f3c09487d6816f 0x2c3c27c412d8afa))) (q (q (w 0x26c60f88050935b 0xe921bac27106e9 0x23c41d14a518c1a 0xe5e10a839691e3) (w 0x22ea4bcc9790a35 0x142088c1110e22 0xae41ef48bb83fa 0x4bc2c643df8c2e)) (q (w 0x61c467883e8b1b 0x185e00680170026 0x169253cc0e511e1 0x1d40344a9d80f2) (w 0xc4c4fc878c956f 0x2afe138871493f3 0x26ca576c55b0f29 0x2741f84b17805e)))))))))) (q (q (q (w 0x3d440c81210c32 0x17c204ec27507c6 0xd0a090c3cb079e 0x3f42f943cb85ae) (w 0x2c664a881610206 0x10ea05ac0b5088d 0x1f5a58fc3490816 0x1fc2f94b238ab6)) (q (w 0xf043364b258106 0x26b43ea466d8af6 0xa743eb4b298cda 0x2ca420381531657) (w 0x144c35d80f50f22 0x4dc34b805502d6 0x17ca0a9c9df12a2 0x1f02289c0f101da))) (q (w 0x1f3c53a8559142a 0x96c515842d0faa 0x10cc3eb85b3053a 0x1aec0b586970f66) (w 0x10ac58c879114e6 0x867 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(3,117660227911766),(6,15302295687),(9,15302295691),(11,15302295699),(13,657604719695413264),(15,132506252443793),(21,100613904670767),(29,82209907429036953385967623),(30,39553003206428811355513983346237819938774190268430),(31,3122240455364105195389349438561857214248787978),(35,6493938540813246103686),(38,11585037196439035723823),(40,1425454),(41,129660024460957366941220875),(44,792727552393306248),(49,16644497536),(50,1008908581582118970),(52,1504258906229702670),(59,7674746339811000459403),(75,1121530463808970936),(78,1121528263040417945),(79,14026924169),(86,6493956555211755569288),(87,8301971678659016269964),(89,136905574064281),(90,8892344074954157342896),(91,282270278373146871828807114758),(97,118761685573767),(100,101167352160422),(101,102266796662930),(102,381162111102365694651421744963710412275720),(104,99516339609744),(105,16309264599),(107,1089989871509602502),(108,56826155056903920744022156),(117,118209782194321),(121,132506252140697),(124,7158151948349664805003),(125,16980517096),(127,139104328540272),(130,4722830383870988599310),(135,2028404386284037923462673126735878),(136,14564376787),(144,123314123386405014953541657),(147,76171514204273412018733235),(148,16980582641),(150,1121529356780191841),(162,121508115734677),(163,118761685377159),(164,121508719665298),(169,73145805044444177311211553),(172,9335169527060628930717),(183,80273610948643),(186,203417369329699),(188,614090803558139176332473483398),(189,873792345753075846),(190,873796744135131270),(191,124804368777350),(192,14905419600110310195234),(193,873797843311214726),(195,1597620),(198,139102583734358),(201,824254950485975175),(205,100067236438150),(206,623996742056120819229735452728),(207,126456052375686),(208,72541305245646266477281368),(211,13651108587333000814642),(216,2170465435547780508135207559380998),(222,100957333674372041076719688),(223,2150183021712667094620374800023562),(227,102266259726474),(228,128654538793098),(229,128655344099466),(230,1053944579064422538),(233,1053944579198673062),(239,12322934004626560786446),(258,1116996073896181912),(263,13208332681419566800943),(264,125356876423347),(265,8855401009271242760281),(267,837765198672740496),(268,837769598330101906),(269,1089973376620331187),(270,56826413423925238221193362),(271,8634085103187788529690),(276,131957033582809),(279,837755303000948879),(280,9335174031211019157688),(286,132506722107537),(289,76473745650164369412513973),(294,16912941213),(295,8634085150470546735193),(296,1360113478899417105),(297,96768768688273),(300,12322934004627232448526),(302,33853944681719847509622818),(306,1630362445917151279),(317,9187505493132220924098),(328,9187505493132220842129),(336,9187564020133684224177),(343,96768767647783),(344,499769),(352,14794739153262386675778),(370,13282196222757367775272),(373,117661167575174),(374,126457260597382),(376,856689267492560256311295688710),(379,9335174022963675021457),(382,7896044216647773003834),(383,8597218685024632193218),(384,7674741834561635860620),(389,1035913683047768091),(391,30226355597674560419545094),(397,13691871370),(401,183624683593798),(402,12618707971178893082646),(403,32947139713123221101887532),(404,124523344331401877609070604),(405,14027415690),(415,183625623142470),(432,75264524628598619060584605),(440,247614305056154502556540813318),(442,136903694917813),(443,138552894742666),(444,74962293182703810289180872),(446,117661972979858),(447,133055135768722),(449,32340979549718945017839630),(452,8929260077797285707910),(454,9335174029561080512725),(456,12483674283),(458,75264487744115471537578184),(459,1094475876803174520),(460,16980041909),(461,1012735900393173226457181380626),(469,14564253847),(470,123709555286161),(485,183631797157902),(486,1585333595798208585),(491,9187505488733838868674),(495,9187564043226314383574),(500,9187505488733100589209),(504,16711549081),(505,594281947880267333963476230187),(506,1507377),(508,9187577558973267247304),(510,916185041101089603358413897755),(528,138555110064257),(529,123160135016604),(530,138553499295900),(531,123709823754385),(532,138553297805468),(534,16174776465),(537,329426232939632862623334517721726125318177),(544,130307229155533),(548,616566986015765833424005963970),(551,194620672491619),(552,194621209362531),(553,194621209395299),(555,15705358563),(556,16242229475),(557,16242262243),(558,132503232184495),(568,576523981134954583),(573,1085497268072161446),(574,5387097863744825712655),(576,9150593986187239162008),(580,123708548259985),(586,12550791307),(587,16711647415),(590,118761684885575),(591,163354646046384696539016463816118745096239),(592,15532622434706970304559),(597,1121530463741853880),(598,74962293209726508034818248),(599,136355549880520),(604,596757225045801650684908077250),(613,1040455773099180175),(614,1639371844329504812),(615,1139543212648169617),(618,131957302051020),(619,136904633983078),(620,138554573168844),(623,871585959133777084448523345952),(627,2028456387322212241866639072747526),(628,131951059804241),(636,16241819762),(638,72846340947976033335263408),(641,16979984541),(643,1666395641519816791),(645,127006680727726),(647,131953744543791),(649,1089955232597753970),(650,12617949363),(651,1135035761440448555),(652,1040438178900009098),(657,1675403390463148084),(658,12416393270),(659,15302295723),(662,1139547609419653304),(663,1139547609419391129),(664,112443752355270242096283730),(665,38689869460746877603864623),(666,76171514204273412018733236),(667,1135043461982617789),(669,1089950282311655439),(670,15200662114420969373776),(671,1693423836756484184),(672,576527280542253112),(674,8264848490437457002592),(677,127008962429102),(681,1121528813870317752),(690,1540294301392240727),(691,3947963552182848315406),(694,139103925895274),(699,3539072),(703,14351864145614343323654),(704,2941243),(705,14315123789751604543522),(706,14942159955973048975366),(707,15089733908562725388294),(708,15089887040847405711394),(709,3449143),(710,3394534208924291514397),(711,2810167),(712,3547451),(713,3383424),(714,3252489),(715,127008090284167),(716,3350797),(718,3481873),(719,15772074038),(720,3252501),(721,1117024664687747178),(722,31133049948863736691679246),(724,3514649),(725,3547417),(728,14794739135668052885538),(729,16980050077),(730,3187043),(731,3187015),(732,11745312907),(733,1261583),(734,2744631),(737,136354475704449),(739,3547439),(740,15571148995),(741,12080775184),(742,9150639005139001606187),(745,3547447),(746,1040455771824242862),(747,576493741612089370),(751,13872496542762679066649),(752,1504264405130158150),(753,80273610948709),(754,12618009843415447429145),(755,2028448957264014187361744988487686),(756,14647165200672710262850),(757,14942313105852063088706),(758,130307833077937),(759,1035908187906162790),(760,15052993570294320398402),(761,1089951383434608754),(762,125357010428043),(763,118761685926041),(764,1080944184179867760),(765,3383631),(768,2744448),(769,3514703),(771,2842967),(772,3449175),(774,3514711),(777,4169446099148760940573),(778,284754017539487811691310432281),(779,8412728726289198416052),(780,131953744789648),(781,3514715),(783,702641815480746012),(785,299615645461932312132019552281),(786,3514721),(787,1116972981198831736),(788,1053922586415644778),(791,287236849347309189185243791398),(792,3449191),(793,3481959),(794,16174743697),(795,125903880405126),(797,13208337187767973240879),(798,3416427),(799,3481963),(804,1121515067156136117),(805,1504261106326757456),(807,15680308985534809243696),(808,190770636734478),(809,11585073225236054728730),(810,3449203),(813,289712427268365160154757873716),(814,12080873500),(815,15302295731),(817,1630361895557636173),(818,8412710711340798935190),(819,15101198429),(820,190222692925466),(821,576493741612023834),(822,544988887400505424),(823,2951812344557387202574),(824,3408000),(825,3440768),(826,3473536),(827,8412728721890614984857),(828,576511334804840477),(831,70375925579858),(832,9335151503315935133873),(836,16107602032),(848,684627416971264024),(849,6420169582762187407393),(854,13651108582384124518455),(865,16443179189),(866,14429913271),(881,16980074649),(882,1044962122311057582),(884,7896026202252887867535),(886,12483723322),(887,16979828785),(888,1163291),(889,221199),(890,8633783376859517468778),(891,14362771542),(893,15033860192),(894,9298244509318241714317),(895,2973824),(897,13355827335),(899,74962034901235487602073643),(901,2028456387322249135360833805762570),(903,120956816359563),(904,14564352151),(906,2064564),(908,9335079445721628868802),(909,16711647385),(910,9187582063123053093072),(911,100953792259809404374351926),(913,127006881923177),(914,9298280542512569057464),(915,95667579125894),(916,14942159969718018203654),(917,136355549880537),(919,8929251054657394368692),(920,1121523863249158325),(924,1121529913448792245),(936,9150593984536695742522),(946,19109680895795185690677187267669344262),(950,8633913996085943459883),(951,8117522241875204046988),(958,139103254806624),(959,8302012232500166361208),(962,1418659723963842574),(965,8486466127797655748697),(969,108203104088588605979025455),(989,1117024664419311718),(1005,8264925050529462878257),(1006,128650914431082),(1007,68010047175509187612508294),(1008,196819561537571),(1009,1026942225639678146),(1010,136904298651801),(1011,2941231),(1012,576487143736950822),(1013,139104327958586),(1014,827000166606372321211361738799),(1015,8265118743802924302488),(1016,576514084792107040),(1017,16912974007),(1018,576514084523606048),(1019,4722884455657577693222),(1020,544999334170386520),(1021,581900735574752482063663251626),(1022,576522881690370096),(1023,11142297321521979711530),(1024,1080949679992873053),(1025,3506304),(1026,576491542320398358),(1027,11142315338119512449038),(1028,6789090952341408055430),(1029,74962366951659658565591218),(1030,109962371203209),(1031,76472970819354333613318338),(1032,8486322008206566809616),(1033,12349530259),(1034,14315123807345938333762),(1035,108203325476538537428312111),(1036,14429659278),(1037,14429667481),(1038,8892357587952868163778),(1039,84672663699510),(1040,963850593868234838),(1041,118210050629785),(1042,3481935),(1043,125909182128248),(1044,132506252411081),(1045,9150620988537844391975),(1046,1585333595798052896),(1047,3416379),(1048,138548264124550),(1049,1008886590141939808),(1050,837749804301860922),(1051,837755852756664378),(1052,1135009373028253852),(1053,9335079445721964413122),(1054,3481903),(1055,64080595611984007657504902),(1056,819735405792378934),(1057,576487143736918030),(1058,1896078670947868694),(1059,2810191),(1060,1121530462063755417),(1061,1532084),(1062,133605160050835),(1063,10336018579),(1064,12550611091),(1065,16980402365),(1066,1135030263681646639),(1067,14430003350),(1068,138554572284001),(1069,3416411),(1070,138550344286254),(1071,1139547611231748312),(1072,136355549806721),(1073,1117015865105063990),(1074,8523422686684984516783),(1075,15503745190),(1076,995414277253963912),(1077,13208413754460270542886),(1078,8634085096041432768608),(1079,1117019166458519654),(1080,118207634554904),(1081,16711983288),(1082,132505715417264),(1083,8892357587952868188354),(1084,138554573168849),(1085,8855491099955487432747),(1086,1135011022429954204),(1087,576527279736946744),(1088,1135039612953886896),(1089,1400645325454360590),(1090,8892357587952331268290),(1091,16980025497),(1092,113643749955256794804297784),(1093,10335928343),(1094,3416435),(1095,11142315338119445266446),(1096,9150292205975515480184),(1097,9298244509318174744777),(1098,8855274904080005603375),(1099,7158178969948368552070),(1100,13208332681418425950255),(1101,13651108582383788974135),(1102,132506252288153),(1103,133055337078985),(1104,837748702038335546),(1105,1080990361923018823),(1106,8117486230120816607376),(1107,129204361674891),(1108,9150422813660022513722),(1109,72846193360509896333213849),(1110,11437765008663691845682),(1111,1396207697464320022),(1112,8486497688185728467138),(1113,9039931536143424225474),(1114,8412728726839155589314),(1115,9187505493132019597506),(1116,623997044361412295409798979800),(1117,16174686254),(1118,136903694680169),(1119,138554573062273),(1120,30226244881179669325561862),(1121,1914089222441615402),(1122,10335936647),(1123,1482928),(1124,74962256100039186598527120),(1125,7674746338161263214731),(1126,10335953035),(1127,15101264077),(1128,1117016417008984216),(1129,136905573728361),(1130,1204366),(1131,15101296841),(1132,136355549880545),(1133,247607957310063223079140941863),(1134,136905640829109),(1135,70374918864922),(1136,32040297801453765893636102),(1137,70375925481486),(1138,1139547609419407541),(1139,851282596369686674),(1140,8412728726838417309849),(1141,132502963167313),(1142,76171219020335037466517712),(1143,1585329197751697440),(1144,26599578134316626766872598),(1145,70373710807054),(1146,1657386792527921249),(1147,16979828793),(1148,55919313100224310939861132),(1149,576493191252230170),(1150,8486475169637500256450),(1151,4722911466257004249113),(1152,118761685926023),(1153,466993),(1154,1950088878576943126),(1155,119304595710044),(1156,1121520017039089872),(1157,1035929081647349934),(1158,1089998117913944265),(1159,1540287703315832914),(1160,13208413754460270772294),(1161,8560329705974331408578),(1162,74962256293719262832951494),(1163,702645114417979425),(1164,963870386017124486),(1165,481935743167102990),(1166,1504255606821888014),(1167,15101296721),(1168,900817241850847366),(1169,576514084792041504),(1170,9150598488137800417432),(1171,123708816728209),(1172,12322934004627232448586),(1173,1228939),(1174,136905573990583),(1175,131957033582792),(1176,11437247068317056942099),(1177,15302295719),(1178,127006881423399),(1179,133055471313042),(1180,16912982203),(1181,1228815),(1182,1540294300385599510),(1183,8486470633048497086598),(1184,810733705034997793),(1185,7932973744041195815046),(1186,1540294300385599558),(1187,1878060425422848042),(1188,871585959133813122043715788832),(1189,284754017539487811691310456857),(1190,1261591),(1191,16912720025),(1192,10537255051),(1193,7158129430352400441490),(1194,247614305093043486554576797702),(1195,30226355602178159979806738),(1196,1666466560019808338),(1197,871584749912845593437014818848),(1198,14429593735),(1199,221207),(1200,1163287),(1201,188431),(1202,118207567044691),(1203,136905572950073),(1204,118761685434451),(1205,9187564041576979857602),(1206,2064560),(1207,118211594018951),(1208,1135024764042879065),(1209,1121520015294005401),(1210,576524531696156754),(1211,9335174022963675136194),(1212,73753441132045027646038194),(1213,62128917282904),(1214,1139547609419415733),(1215,98967925956720),(1216,9335079443521531822237),(1217,16980516969),(1218,1558296054108479517),(1219,819741454247182390),(1220,1013428126947156118),(1221,648596970684858415),(1222,96218408689806),(1223,190222693007386),(1224,70730646787499311175688359),(1225,8412728729037172129949),(1226,12215287862),(1227,819734303528853558),(1228,100067437764751),(1229,12323478983611712454670),(1230,8633913992245169733770),(1231,1134990678645547041),(1232,12550643854),(1233,199018786078762),(1234,12617949337),(1235,12147990681),(1236,12349513885),(1237,14497276039),(1238,136905439289458),(1239,96218677100583),(1240,96768432914478),(1241,1089989317391147143),(1242,8265109701964690702432),(1243,8633913992245169840270),(1244,1630366294208208938),(1245,16912965815),(1246,1040432681274695830),(1247,7158124910807975280774),(1248,8523413684433464967302),(1249,8634085135073625366571),(1250,14429569159),(1251,14429937811),(1252,73148424797396405465604246),(1253,69518621698681120282239015),(1254,1974447),(1255,131954013225104),(1256,8855139800492855271457),(1257,15369437304),(1258,1878064824006098994),(1259,16711983320),(1260,11437499272096421175334),(1261,29922832695026112912244742),(1262,1360113478899384337),(1263,10537279627),(1264,8929305058264664907793),(1265,103363824967821),(1266,963870386017198219),(1267,873799495061913738),(1268,8486511180284925698087),(1269,1121528813870399654),(1270,13577380161131920097297),(1271,4722830383871055749134),(1272,1008885488952279121),(1273,12550643862),(1274,1504264404458881038),(1275,1089968428347703312),(1276,100953940049993599566831630),(1277,125356406603951),(1278,11745304711),(1279,8634112112688173015079),(1280,133055739748507),(1281,842269348727054478),(1282,873797845257437327),(1283,1040455773099180166),(1284,465519862226156918735029543055),(1285,12013715603),(1286,96217603424391),(1287,12550848566),(1288,138548934877277),(1289,1008891537675518010),(1290,1089999768187879590),(1291,74962256266689966742110352),(1292,9150287705671201398812),(1293,8929075414271926919334),(1294,1035927981665935530),(1295,14429667463),(1296,183625623142414),(1297,14429692051),(1298,1013422628717961364),(1299,846763051541749900),(1300,968374534997622918),(1301,136904499994759),(1302,8892357587952868016281),(1303,968382784086392978),(1304,1135030815652741276),(1305,1116996623853338776),(1306,6936818046562083356826),(1307,1035927975692394550),(1308,12550865077),(1309,136904567431383),(1310,16712007861),(1311,15100223569),(1312,96218677297287),(1313,103365838463119),(1314,138553498763357),(1315,138553566240924),(1316,8412728724089973784721),(1317,1062978720112394410),(1318,70375925579802),(1319,12617900177),(1320,1932092624492609558),(1321,13355929156955920621615),(1322,6862873421734660751393),(1323,1974318),(1324,138555109933185),(1325,136901480038566),(1326,9150548933144977547322),(1327,131954012979247),(1328,136901882765495),(1329,125356675096756),(1330,1117015863091470423),(1331,1117015867252736089),(1332,139104396091569),(1333,16913350731),(1334,1135030265761964121),(1335,972895727415115923),(1336,138548934565915),(1337,8929233021562488823895),(1338,4722911480553876947000),(1339,14497276099),(1340,26599578134316626766872601),(1341,1558304301116776477),(1342,136904902647914),(1343,1080963972637270070),(1344,8486321995566612815926),(1345,8412728725739174199490),(1346,68917073707745065244696750),(1347,7969822201690302128264),(1348,84122774093878),(1349,10268844167),(1350,8855450584057690783888),(1351,1121521663957401775),(1352,136904499921071),(1353,529894558580072327507948527762),(1354,13208386729564038815782),(1355,102265051635847),(1356,837755302665371783),(1357,16175112400),(1358,31133049948863736691679249),(1359,75264635309063060177043639),(1360,9187505493131415617730),(1361,9187505493131415535773),(1362,12282405021),(1363,15436513382),(1364,16175112368),(1365,16711606448),(1366,138553900851271),(1367,747786514375139103323181146126),(1368,101167351849095),(1369,12282208403),(1370,75264635363083714307678375),(1371,1504280897536057424),(1372,7158129430351393734795),(1373,1117024664487215270),(1374,108203325485551235583762519),(1375,16913473721),(1376,11745337483),(1377,11745280145),(1378,9334890271995076182182),(1379,11437814574651831443511),(1380,9150639029324163661929),(1381,125356406595726),(1382,10537345171),(1383,47153494062834282639663137),(1384,16644472952),(1385,68917073748281861346967709),(1386,1859764),(1387,136351657099416),(1388,1089950282312196177),(1389,12618117945200002408470),(1390,136903225057464),(1391,1040432681274720431),(1392,1612345298024849446),(1393,11437499272096421175318),(1394,12080840728),(1395,15704948842),(1396,138554572284025),(1397,837748699420811279),(1398,14362828886),(1399,9187564043226314096814),(1400,972895731106586825),(1401,1080980472493310064),(1402,11745312913),(1403,1121530462734844057),(1404,576522881220673568),(1405,1085497267669303441),(1406,68917073725759463754014865),(1407,8412728726287990104209),(1408,8412728714190879137937),(1409,16711647413),(1410,10268819591),(1411,138550948790428),(1412,139104932790453),(1413,136905506881717),(1414,70729023424464184121835655),(1415,16711590045),(1416,1558384025239519258),(1417,8412728726289198366865),(1418,1558298802887548957),(1419,133055336538247),(1420,1089989317860900978),(1421,8412728728487013326993),(1422,4722884429816101527578),(1423,1585337444088782880),(1424,576514083986341917),(1425,16241877106),(1426,1089951383904444530),(1427,11437828065655746125862),(1429,133053591822450)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575207,get4 s2575207 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575207 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29cc216897b0f9d 0x2cac2158b190f22 0x17cc01a80370866 0x1aec0b58697164a) (w 0x532219c1530a26 0x2fc0af8b2b13c6 0x5ac34b84330176 0x54e0a985130d76)) (q (w 0x10ce0ff88f90c69 0x13e44d2829b0fad 0x1b740b386bb0a27 0x9bc27c415382a6) (w 0x278e0a9815c91f3 0x23e4594c5b30fad 0x47c48387ce965b 0x2f420688f90c6a))) (q (q (w 0x1b740b48697164a 0x54c4f18161165a 0x4d45928160817b 0x1a5c36e89e382ba) (w 0x2f435d816b02ce 0xa8c0a640bd82a6 0x231c27c40998132 0x2c9405d809902a7)) (q (w 0x33204ccb2902ae 0x12641d1804106ce 0x16a430682090936 0x15e4401880510fe) (w 0x8141e387cf0442 0x1d1c59587d5085a 0x1d7c00e81011456 0x23544d087910be6)))) (q (q (q (w 0x2ca412d80991632 0x16542d089e301ba 0x1ecc0b689df0b5e 0x2340a086bb017a) (w 0x26614c82768083 0x237c30d830f0805 0x17cc092801d1006 0x34450280f902be)) (q (w 0x26415582050402 0x18c594870d0f62 0x136c574899305de 0x1dec55187d50836) (w 0x10422284070f66 0x2b4c3c880bd0f42 0x1e843bd87b3088a 0x26cc2f94099817a))) (q (q (w 0x1dbc09a813702ae 0x2c6445a83d50666 0x2643f180bd0f42 0x1e8205dc7b30ef6) (w 0xc0c26d80bd142e 0x26b405d80410132 0xe4c59588a48133 0x1ecc43b881d11a2)) (q (w 0x2643e789ad0ef6 0x10602080bd0f42 0x10404cc41b0fad 0x1e82020c0bd0f42) (w 0x10422180bd0132 0x2da020c0bd0f42 0xb841878403025e 0x186c11183a50746))))) (q (q (q (q (w 0x23fc40185410c1a 0x1e443a3826301ca 0x203c3ea806305de 0x25dc1db84071076) (w 0x1dec3d98447088a 0x1e8438687790f62 0x10436e86bb017a 0x104426483288133)) (q (w 0x16c41608067062a 0x196417080b90afe 0x148c1d283a30cae 0x183424d84990446) (w 0x200c2c9887f0a82 0x1d1c13180e511fe 0xf543ea80630f22 0x104c22183b707ca))) (q (q (w 0x2641a38a490702 0x1de43d8877b0f66 0x1a5c05e87a10e1a 0x1aec02086dd02ca) (w 0xbdc3eb40678fae 0x1dec3d985790faa 0x1a5c03380bd0f42 0x1aec02086dd02ca)) (q (w 0x2662b984fe80cf 0x19c3e781ff02a5 0x10436e81650d2e 0x20ec3eb40418d76) (w 0x19e3bd87b3088a 0x2de22181450239 0x2e63eb829b09f1 0x144c02040bb8552)))) (q (q (q (w 0x2f60088ab88083 0xeba066c1b711f5 0x4b43ea40f98796 0x194420241018af6) (w 0x4b60ca848c823b 0x268a0a2ca0302c5 0xdbc46f415788a2 0xca61b784048447)) (q (w 0x1d721d7c6fd02a9 0x9cc2aa43cb8416 0x11461b78a7884e7 0x13260c8820b0c5d) (w 0xa0a289c4a30b91 0x11120e8c1d903a2 0x101c1ff4523882e 0x165610588f08ae7))) (q (q (w 0x1f1a2d0ca490889 0x106c22145af8ab2 0x18be1d687188b63 0x1c62328ca770ecd) (w 0x12c2bf46579052 0x1bf62ac87748d2f 0xd022e4c5c91225 0x27bc399470d868e)) (q (w 0xe9a38ccaaf0eb2 0x18341d348ff86de 0x26b64fc83409227 0x7a4d9c9d50ce1) (w 0x1e524eac35f016a 0x19d20c6caed031a 0xa5410e48c39186 0x4e446289a0843b)))))) (q (q (q (q (q (w 0x1e5768006918b 0x278e44e89931459 0x1cc24fcc3131239 0x9c439c47318466) (w 0x280e13882a68e73 0x20ea21dc3550875 0x1b92244cb1b0912 0x2abe2b08a7988b6)) (q (w 0x13f255cc40d0805 0x129641d8413094a 0x150227ec1fd1439 0xc4c4614aed84c6) (w 0xe2c063837c9187 0x19a61b7866886fb 0xfcc44a4b198e86 0x17c21f9c1e303ca))) (q (q (w 0x192a1dcc3b9077e 0x4bc20148958c02 0x2ae60978ab8964b 0x200a594c19f03e9) (w 0x2cae16f8a5194a2 0x2712597c98702b9 0x203c2104b318112 0x111c3d7877707b6)) (q (w 0x157c5574b33888a 0x1ddc4bb87d2955f 0x82c3f54b358f5e 0x155c3e7836f11e2) (w 0x3fc3a2826301ca 0x108420b88e90d72 0x111c1db8b350fa2 0x1ddc599878f088a)))) (q (q (q (w 0x3fe3cf83470f5e 0x12ea3f5c9690801 0x24142bb46ff8dfe 0x241610588fa91e3) (w 0x25a633d82630d31 0x1fa2530ca61092d 0x1c342224b33836e 0xaa411b84f88e1b)) (q (w 0x17e02f832a966f 0x1e6a195c34f0c45 0x249c13d462390da 0xb7c47f427b9326) (w 0x92c439821090db 0x84e109879e8423 0x1e7a125c3e50a59 0x1c82296c4e913e2))) (q (q (w 0x7f455446a38d46 0x2ce60fd82ac8e43 0x268a59dc3d112f5 0x274c5314b3d8c7a) (w 0x1d4a531c53904da 0x1c1e2e687070af6 0xd0a589c9d71625 0x3941d24b3f86a6)) (q (w 0x286a5a1c3c31683 0x9b429c8497072e 0x15e45684a1b94b6 0x10841cc8b458d12) (w 0x2c2c1148738968f 0x32613380c88453 0x1a625a4ca5900c5 0x170a5a5c68b0af6))))) (q (q (q (q (w 0x84412b4b4d8732 0x1dfa108c26d14b6 0x5405e477f87aa 0x2d3e20d8444817b) (w 0x286a21dc57d0875 0xa5c49c4a1b94c2 0x23b654d88ec96a3 0x23f2256ca9b0959)) (q (w 0x29dc17f48fd94ee 0xde6164837885ff 0x22c20dfc173037d 0xad43b248b194ee) (w 0x25e610a89788ecb 0x672000c0030001 0x2afc210400395d2 0x29d62bc8a74833b))) (q (q (w 0x90a1bcc2d106f1 0x15f457c424384d2 0x14ae295897884d3 0xa000c0050001) (w 0x9bc00640038a72 0x25e60788a0c800b 0x1b42506c9a70a4d 0x2d345a44ae9825e)) (q (w 0x1e40344af980c6 0x104420785ea9693 0x235402b813e8823 0x1c545a8829d02be) (w 0x7fc21680ab118e 0x2ae57c8b4706be 0x1e434d83990b95 0x2d1c03a80ab14ae)))) (q (q (q (w 0x1fc0394b4d80c6 0x2bc055814b066e 0x2be41af801f00c6 0x7fc156826b085a) (w 0x110c1db832480e7 0xdbc3ca40ab880e 0x216c30480ab0802 0x3740f185bf0b82)) (q (w 0x1f5c06482550312 0xe0c36287cd0aba 0xa2c3b181f714e2 0x26ec13388c7045a) (w 0x2d3457c87150fe6 0x209438640ab94ae 0xa0c2c685db080e 0x199c4c740af825e))) (q (q (w 0x201c1a385bf10b6 0xaac0fb814b8ace 0xc4c0db80af0516 0x1bb42ac812f15ce) (w 0x2ac1cc865d0ab6 0x2ae52b8b4d15f2 0x2d340a586ef0e29 0x2be40558aa514ae)) (q (w 0x99e2ac8714815f 0x362135c0ab154a 0x22c14e80d980aa 0x57c0ae802f0e2a) (w 0x2bc09280f31566 0x1cc376826b15ce 0x2ac5528a5703b6 0x2ac552884b15f2))))))) (q (q (q (q (q (q (w 0x1b7c2bc86da80e7 0x1d742bc87608157 0x1cc5a38062815f 0xe64118872e80c7) (w 0x9b429c89d314c2 0x3ce237807380c6 0x125c41c823b0955 0x9b423780f314c2)) (q (w 0x1702079c14100c6 0x3740f187d7108a 0x11fc0c483b70a56 0x324496825500a2) (w 0x8b40fb88650e62 0x125c15688390476 0x9b429c89d314c2 0x3cc3e2814100c6))) (q (q (w 0x8c6531806281e7 0x3ce079826b8732 0x24b2192c55b117d 0x1e5441c83db0476) (w 0x125c530826d0f4a 0x504079826b00c6 0xcdc2d040f38afa 0x1864542880d0152)) (q (w 0x2a7c55a830907ca 0x32411d8731125a 0x1e943c188390fca 0x274c24b82ad04d6) (w 0x15f4031826d0a72 0x18c0798a6100ea 0x9b456240a98282 0xf945428b3481e7)))) (q (q (q (w 0x32411d892d156a 0xab413588bf1072 0x2a43bb8a61092e 0x9b429c89d30282) (w 0x2a9437040a980c6 0x2a6054826b0462 0x3ce031821101e5 0x90c10a83ab1429)) (q (w 0x9b412b8a5b12fa 0x1d941d1421580c6 0x19d419e864e8487 0x2a1403b425794a2) (w 0x95c3b3815f0a32 0x2a429c89d300ea 0xc2424781f70fca 0xedc116825501ba))) (q (q (w 0x2ad430c83e507b6 0x24b439880c90956 0x9b415682310476 0x1444218063092e) (w 0x3240c4823b156a 0xab40fb84970462 0x1de054806304da 0xb6430681b50485)) (q (w 0x294440187e905c2 0x1f3c579878f063a 0x1dc3d687090eba 0xf9423f80510a56) (w 0xc2406e83b707b6 0x95449684ab156a 0x8b411d87310312 0x298405482310192))))) (q (q (q (q (w 0x125c13682ad03ee 0x12fc4ce407780c6 0x18a064c193091a 0x156410a41939556) (w 0x277210ac1950462 0x1ca121c68b0fb6 0x6245994073842a 0xe642ac80f30f3a)) (q (w 0x1cc028802b0ea6 0x64c0fb80770152 0xe5c09340738ab6 0x18c13685391216) (w 0x9b44f340f380e6 0x144015876b00c6 0x20ca093c0770152 0x3cc09381991026))) (q (q (w 0x18c13680510056 0x322015c0770152 0x219c0be8ab1006e 0x65456f89bd0422) (w 0x8c2064c06304da 0xac06480630452 0x3cc46e853481e7 0x32413684ab00e6)) (q (w 0x77a015c02b00c6 0x8ec00940c98c02 0x125c29c89d30956 0xae015806304da) (w 0x142079ca1b00c5 0xac079819510aa 0xae03980770152 0x64c11882a1092d)))) (q (q (q (w 0x292a015c02b00c6 0x25c421e405f80be 0x27d44f84073873a 0x98c19540778682) (w 0x9242c783a68153 0xe3c3f184b881e7 0x1d0407286b4824f 0xe520c9c90f0746)) (q (w 0xd3c3ae4195871e 0x3c401381608333 0x2a8c1ae827a8423 0x2a0c45a8afc842b) (w 0x15ac4764229924e 0x49c45c423189ee 0xf6c45841278946 0x1e40fc85a484ab))) (q (q (w 0xc1427a892e84af 0x156422084d484d7 0x194412d894a84db 0x25f439b874f0d56) (w 0x17cc472855b0a5e 0x640c386cd0aae 0x106c41d800f002a 0xa8c2ba427b880e)) (q (w 0x92c30b42a18a8e 0x11a413d82a112fa 0x35c3c8424b894e 0x1b54366883a84f7) (w 0x1d3c41d42a18836 0xfbc2a9432b8eae 0xe0e0db866a86bb 0xe56015829d0409)))))) (q (q (q (q (q (w 0x1f3c3e381a70f7d 0x181c4c243978f1e 0x2caa1ccc36f127a 0x9c451c443d81ca) (w 0x6d403d81048883 0x125e073893088ff 0x68e0d581a308ed 0x11de3ad844d0eb1)) (q (w 0x1282253c9930889 0xd1408286730966 0x2302250c2df0c02 0x236c33544ab85b6) (w 0x5ac3fa44b38bae 0x141c3c344b986a2 0x12fe232845f0f62 0x1f72283c60d0745))) (q (q (w 0xdbc2ca45198af6 0x3060608a0a8a57 0x14be1a980791441 0x14d61a389090a59) (w 0x40c438816b0035 0x2b544f5454781fa 0xf6c223456b9266 0x163e57888fc8b1b)) (q (w 0x146a2cac0790d25 0x16c09f837b018a 0x281a062c15d02c2 0x7d401b81c11286) (w 0x3c454c4037891a 0x67c0f941c18112 0x2c01581fb010a 0xab45548a8e86f7)))) (q (q (q (w 0x17ce0cb8a408b4b 0xa2204ac59d0129 0x149a2cec295141a 0x8d40a646079606) (w 0x106c59b86808c2f 0x52a281c29d0a06 0x54c0fb81ff0a76 0x1f5c28186dd025e)) (q (w 0x52e3af81010f42 0x1cb40a585590f91 0x13e20a5cb230fae 0x1f5405c82a904e2) (w 0x2e60a587cf0af2 0x268c03d81d113b5 0x1bc447d82091186 0x63c0c580750442))) (q (q (w 0x7dc3f481e109f2 0x6dc015874702a6 0x15dc2c885c70ebe 0x1f5a03dc6750c7e) (w 0xac4402414b8ab2 0x78c46d84b30413 0x140e2bb85c703c2 0xa2c12d84b3048d)) (q (w 0x7dc29dc2ab055a 0x140e2bb85d30a06 0x2e403d814b0f91 0x85a03dc72d1646) (w 0x174c29d40b981ba 0xd342f842178aee 0x4843f887f50812 0x4864018625163e))))) (q (q (q (q (w 0x288205ac0b50889 0x98c123453b80ea 0x199e01587468c9f 0x1ea362c3c71681) (w 0x7f40a946ef83fa 0x7f44f0470d80f6 0x35a396c07b13ee 0x6f416b846f071a)) (q (w 0x20542db8313067e 0xf441e787910faa 0x1f2459686bb14e6 0x10343eb86dd0296) (w 0x10ac3d887790816 0xe141db8675104a 0x10408087f51246 0x1c343e7404189b6))) (q (q (w 0x1cb40a940418082 0x92c25740418082 0x1caa080c90d04da 0x40608081bd87b6) (w 0x20ec22183ab02c1 0x120c24282e703d2 0x1f5c2ac845b0202 0x1e843bd87b30dde)) (q (w 0x92e3c8807b0082 0x9b602084430f41 0x209419f8ac315b1 0xeac3ea85790cea) (w 0xb9c41d826d07b6 0x1dec3d9848305ae 0x1f243e7879108b6 0x1ec02087a10ab2)))) (q (q (q (w 0x243441d826c85cf 0xb9c0de87b30ef6 0x6f602087a10f22 0x1ecc0de84a510ed) (w 0x1e4402087a10ef6 0x2b5a0dec7d70496 0x96c05d424b8056 0x174c457848684db)) (q (w 0x15e4528857705ae 0x1f5446c80e5078e 0x2ec47c82710d76 0x1d1c3e784f904da) (w 0x1043d0802b03fa 0x52c22d81bd00f6 0x2cdc2ba40bb82a6 0x13e43eb829b1076))) (q (q (w 0x1e843bd87b30bda 0x10f43c841bd8082 0x54e0de815284db 0x54c02080670f41) (w 0x1f04325827a80cf 0xb2c3e481538176 0xc0c1a388030c06 0x9b20dec06705f6)) (q (w 0x1f042238a83076e 0xb2433b86bb0176 0x1ecc3bd80410f42 0x21d205dc067037a) (w 0x1f542bc87cf03fa 0x1dec3d9844712ee 0x1043d087d700f6 0x263c097875e80f7)))))))) (q (q (q (q (q (q (q (w 0x54c2fe885b1646 0x235c203841b0dba 0x1ec1a3830305f6 0x19c16580bb0fae) (w 0x52c02087a10f92 0x19e1318a748083 0x12b203dc1f7160d 0x199a05dc2c909a6)) (q (w 0x3640af40418082 0x81c1b6850c81b3 0x190c322857f0bd2 0x6a427084cd04ba) (w 0xbcc027802303aa 0x171c54a81e50fd2 0x223433a86330aee 0x113437f83210ce2))) (q (q (w 0x52e2ac86be809f 0xcfa0a9c55b0d7d 0x245433a82d7104a 0x6a626d857906a6) (w 0x116c0d488770d71 0x22d4213867b0aae 0x52c35b83db0d7a 0xf6435986ab1076)) (q (w 0x6a622d81a8837b 0x1afa0dec1bd0d7d 0x6cc25b41d58aae 0xb6c2f88589098e) (w 0x68c28f863f1222 0x1fe433a8631044e 0x54c353867310fe 0x12440ea8041089a)))) (q (q (q (w 0x1aa434f86b90af2 0x22d418e83b70d62 0x52c35b86b30d56 0xf6c35e81bd0d6a) (w 0x2ee05d86be82a7 0x2ea0d1c0d310ed 0x6f40a983d5110a 0xf6c35986ab116a)) (q (w 0x54e2af80408177 0xcfa0dec0bb0885 0x195c35f41d58c02 0x81e05d86ab0d66) (w 0x89e05d80d30885 0x976197889f06c5 0x9741d6883b0d7d 0x1aac3598227037a))) (q (q (w 0x2ec22382070176 0x2764157827e837b 0x277c51186a0840f 0xd2421b422792ba) (w 0x1574020426d8816 0x1af409486b884f7 0xabe35f857b0afa 0xb2e2ae8a4d0d6d)) (q (w 0x10410582091639 0x1a9c01586a50596 0x584092813d01ba 0xabc350807f02be) (w 0x8264ae86af081a 0xc4c58e827b0d6d 0x1a9421686790516 0x3e2165c12f0056))))) (q (q (q (q (w 0x200c0d08603076e 0x31c16586b9069e 0x1a9c0b0815d00ea 0x103410489c701fa) (w 0x3e635782af0d3a 0x8263a2857d0e75 0x2322157c2af0d5d 0x98c35a42cb8056)) (q (w 0x1d12173c82b0322 0x281a179c6b901ca 0x15f44e143038012 0x144383812910f6) (w 0xcbe2be85188643 0x21da1b6c5390fb9 0x14aa1d5c657101e 0xeac00383cf81ca))) (q (q (w 0x1eac3ba8657076e 0x1d0c131832f0f3a 0x155c020443d8056 0x22aa21ec43d090f) (w 0x1adc44e86571076 0xdb42e68517087a 0x1eac3ba81db0eb6 0xdb63e3832f0f3a)) (q (w 0xdb421ec55b0f99 0x29f42b687cc86db 0xdb61b684db0b46 0xc860ed83210a2d) (w 0x17fc3048adb090d 0x1a9c03c80e51442 0xd1c1af83e70d0a 0x1c32b8445103a)))) (q (q (q (w 0x1d3c3ab802b0756 0x2794017808a894b 0x12be015815d02be 0x2a5c39380bf020d) (w 0x262263c02b095e 0xc24263842d03fe 0x106c41d843f11d2 0xeac32b84a5082e)) (q (w 0x1db40ed85cd015e 0x6dc3ab874f0056 0xdbc48d409986da 0x1e40208007094b) (w 0xbec342885f01ae 0x20ec21f8a49060a 0x1d5c3a784070826 0x211c49e44e1868e))) (q (q (w 0x155c07280411442 0xfbc03c80070d4e 0x110c34283b707b6 0x25dc1a384e10522) (w 0x1db43a787570132 0x156c1b681b70056 0x13860c287148133 0x40c580df0361)) (q (w 0x171c2d581e3007e 0x2c44370861d00f2 0xac3dc87810e96 0x4941b681b902e6) (w 0xaa412d822b0512 0x1c545a8869b0442 0x101c27d81f703fe 0x21dc18e8419066a)))))) (q (q (q (q (q (w 0x1e0c27088b5110a 0xf7405d83d50842 0xedc04c81ad07b6 0xfdc18482308003) (w 0x10fc1c78293134a 0x1c5205dc4210e2a 0x26405d84410132 0x2a743e240bb8002)) (q (w 0x13d434d8aaf0e96 0x11140ce834706be 0xa4c46382a903ee 0x1c540d8c1db0056) (w 0xac00080070176 0x129402040018132 0x1a6c1a3855f00f2 0x6c42168447080e))) (q (q (w 0x2641b6871516a2 0x34c09340bb8002 0x6e632889d71162 0x231c27a8aaf0b1d) (w 0x22141c5802b0e2a 0x111c221878309c2 0x76c01580bb000e 0x1c9205dc0010132)) (q (w 0xdb62108231833a 0x110a1fbc02b0e95 0x405d855f06da 0x604c85170132) (w 0x26609484410e29 0xc9404c855b14b1 0x1d22000c0010642 0x26601587450af2)))) (q (q (q (w 0x1e4a05dc32f0f39 0x234c190c7ff0fce 0x156c2ab821a864b 0x86e01582a90456) (w 0x86c154822b0e29 0x30606088e68437 0x8ae10d822d0e29 0xac11582970181)) (q (w 0x15ec3b040c18436 0x1fbc2a8421b8ea6 0x240c4ec422b8a22 0x176441e858b0ffe) (w 0x644105827f0bb6 0x7944b18246845b 0x176c2ec883d0b16 0x1d4441824683cb))) (q (q (w 0x4940ae815f01ba 0xab412d81e50506 0xa2c49c87630322 0x3120f2c00107ee) (w 0x146c254822b0e22 0x8ec14c87311616 0x1040f282a30e2a 0x29640608001045a)) (q (w 0x11bc22b828b07ee 0x442062c9390ec6 0x8ec585851b1092 0x9d411687150082) (w 0x115c49c8763018a 0x2964060800108de 0x1c52062c28b07ee 0x3143e284a30e62))))) (q (q (q (q (w 0x2c0c52c40c594b2 0x158a062c715018a 0x68c00341118a02 0x72400489c08347) (w 0x4941a2828905ae 0x180c015898f0626 0x7842df85c510b6 0x13d4222840700f2)) (q (w 0x1f3434d802b155e 0x31400081ff03ee 0x25b45a8855f08b6 0x16fa060c0c103b6) (w 0x1f143ff844d167a 0x42af80410182 0x1f341fb896d03ee 0xb7c0d180408183))) (q (q (w 0xc4c4d18345089a 0x18f430180790056 0x1f143ff85bf0b8a 0x1e0c00080c503ee) (w 0x7fc34d84e107ee 0x263a0d1c7cd12da 0x1e0c203899314e2 0x79448f856683cb)) (q (w 0x1e40f085bf10b6 0x1a6c270800103ee 0x1d8c3e6896d03fe 0x3140d188930182) (w 0x31623480fa8183 0x82c54a858104fd 0xaa413785c28347 0x98c29541e58252)))) (q (q (q (w 0x218c1578a6701ca 0x170a115c02b000e 0x4a40f282838536 0xaac0ff8b4a83cb) (w 0x2714115432f80f2 0x270410d81e51332 0xb5c3d1855b091a 0xac1898345123a)) (q (w 0x1040ff8b4b0176 0x796094855708b6 0x79443789830641 0xac43180bb03b6) (w 0x7dc0f085c50c06 0xcbc2ab80410002 0x79606081290506 0x79409482830555))) (q (q (w 0x4fc0af41e58182 0x30453482aa8437 0x3ec27a82aa8457 0x142c41d432f8182) (w 0xac2238309095a 0x76c54d80fb0252 0x8ac060832f03ca 0x8ae0f2832f088a)) (q (w 0x207443b83e7098d 0x76c062801f0886 0xa7414d856f030e 0x794060822b052e) (w 0x1d742be8752803f 0x1b6c2be86d08183 0x4ac14789da818b 0x96c11285b3018a))))))) (q (q (q (q (q (q (w 0x924122818b031e 0x7c10485c10b16 0x20bc13f82850056 0x31600081e10b7e) (w 0x1afa095c4e301fd 0x1bea0f2c3f701ca 0x2462112c6890afa 0x2bdc2a883db152e)) (q (w 0xaa4587823b0526 0x57c015819d0e2a 0x96c28e83248457 0xacc26e849f0992) (w 0x118431e84bb096e 0x1ffc22683210b7e 0xff414242b38a72 0xc26417863d111a))) (q (q (w 0x19042c886f10509 0x16fc0f080751346 0x1040fb80010612 0x7c2ad80c10aae) (w 0x1042ad80c10416 0x312190c01f0aae 0x57c0ae807501ba 0x82c0fb81250262)) (q (w 0x155c020855b0182 0x258412240c5803e 0x82c154807504b6 0x155c020855b0182) (w 0x20f42c581e1003e 0x31414285db0bb2 0x4060820b0642 0x7c2ab804103ee)))) (q (q (q (w 0xf6c26340c18ab6 0x4c60ed8200818b 0x28ac4998101140d 0xacc553854b0dca) (w 0x30415482710dda 0x155c020845b0ab6 0x40ed802b03ee 0x273a060c2ab003e)) (q (w 0x105c41d88b7075a 0x7c3d5877503b6 0x802080c0c10176 0x2ec08082ab0522) (w 0x76c06087750f56 0xbdc4e740bb803e 0x2ec39f87370412 0x2ee00f81db0056))) (q (q (w 0x25dc1a380790acd 0x1ccc17b868303f2 0x1cdc10487430e8a 0xa5c00f802b0e7e) (w 0xfbc06240c18176 0x9d42aa40c58886 0x97421f8305098e 0x155c06285711076)) (q (w 0x76c4bb829d052e 0x1e9a062c0bb003e 0x7e402082b30a96 0x1ebc3ab868f0aae) (w 0x40ed802b0f56 0x30405d8297003e 0x4040c380c48203 0x7c11280bb0536))))) (q (q (q (q (w 0x892062c0bb0536 0x40605d829b003e 0x64415984e50345 0x1dd43a787730347) (w 0x82600f80010eee 0x1ebc3ab81a30f4d 0x410482f70f56 0x2ec14b828b003e)) (q (w 0x2ee08080c50182 0x2ec2a585d505ed 0x76c015850108b6 0x2ee2438101018a) (w 0x1ffa060c1851689 0xa2c2df82ab03ee 0x82c226822d0612 0x156c37280af0f76))) (q (q (w 0x26400081db0056 0x121c280845b0b46 0x7c05d886111b2 0x31614d8b448177) (w 0x67400f808d0a1d 0x2a32080c01f0176 0x153c21041a3919e 0x251a104c01f0176)) (q (w 0x281c2df812b0896 0x266404181e10cde 0x824497822b00ea 0xac1ed83eb14d6) (w 0x10843e688590002 0x1a6c15681f7117e 0x674154823b0202 0x154405d801f0e2a)))) (q (q (q (w 0x67438a82a90476 0x600f80bb0842 0x3ca00fc8d50435 0x2ee07282df06de) (w 0xaf416183db11f9 0x3cc05d800681e7 0x1043b9820b0322 0x15842ae89c10e9e)) (q (w 0x3c15c87370d56 0x40ed802b057e 0x1040c880ba8203 0xac00380010aba) (w 0x1042ac820b0f8a 0x15643a580010aba 0x8f205dc02b0002 0x18ec263848f06be))) (q (q (w 0xd841d3860b0c66 0x25ac072836f05be 0x2ec3ab87330eb2 0x1042b0810103b6) (w 0xac00380010aba 0x112445c896a8177 0x76c01584a30a96 0x4ae000855d0ab2)) (q (w 0x110a05dc1010176 0x2ec1ed88291162 0x110a05dc1010256 0x8261ed812b8462) (w 0x8541458a710501 0x183c30c82a90b22 0x1384295893d04b6 0x4ac1db83f70416)))))) (q (q (q (q (q (w 0x1d8c104800703ca 0x15642ae80410176 0x40ed802b0ac2 0xd4c07f40bb8202) (w 0x405d814a81ff 0x18ec0fb88ea8177 0x209431981e300d2 0x644307860b0b8e)) (q (w 0x1d8c105827a8203 0x91c12d82a90526 0x162c1fb80010492 0x157458b87268257) (w 0x3740728161000e 0x76c01585c10256 0x231c21081ff0002 0x277405d83f70d7e))) (q (q (w 0x231c0fb81ff0d36 0x1ae2095c0bb0842 0x1564000414b8af2 0x1e0a095c12b03cb) (w 0x2b8a104c4b10dfa 0xb5c06e83430b7a 0x10fc1c5848b0762 0x1041a3888509ea)) (q (w 0x7840da803e8437 0x173c2e8883d0b52 0xc7405c803f95c6 0x86c2238a83076e) (w 0x264c37084c700f2 0x157423d87630082 0x8240ed81f70ac2 0x98c3dc87810002)))) (q (q (q (w 0x231c34d86bf07ee 0x5c40c480b9830a 0x10b41fb81910f8a 0x173c03580948437) (w 0x6c43b18ae3007e 0x39445286e102ca 0x110c00383b70726 0xd1c1ab888510ee)) (q (w 0x61400082090056 0xfdc13187b90f02 0x7dc020869b0d7e 0x86c21682ab088a) (w 0xfe000855d02e2 0x110c00383b7079d 0x98c104802b10ee 0x7fc57d406b87ee))) (q (q (w 0x1d8c05c806a812b 0x6240c2803f0526 0x157402086bf02e2 0x2541fb81910f8a) (w 0x25434d80790002 0x1ae0ff89d4807f 0x2d627784f10169 0x2d425e802b0dc9)) (q (w 0x410481db007e 0x4ac1fb81910f8a 0x7943ec403f83ca 0x108201fc03f0176) (w 0xfc05ac0010ab2 0x79438a403f8176 0x52c35e403f807e 0x2d4516803e8173))))) (q (q (q (q (w 0x1c5205dc0010412 0x1f7a095cb51134a 0xdbc00383dd1202 0x177430d840106ca) (w 0x29c42ae80410ca6 0x26944d3828b0472 0x1d8c04a83f70056 0x79400080b50256)) (q (w 0xfc13780bb080e 0x25b204ac1e50e2a 0x1344270867709e6 0x410484e1012a) (w 0x2560f280b5007e 0x2c0148149023d 0x21a40528307008a 0x1c6c1f88443088e))) (q (q (w 0xfc04a827507de 0xfe13882248053 0x1c540948abf0d85 0x2afc2a740958252) (w 0xbc2052c129012a 0x2c3c3708a45025e 0x186c3dc82e305b6 0x64410582490ba2)) (q (w 0x11e43f0802907ee 0x82c12485cf0c66 0x1f140c885610ec6 0x1c5424783f7012e) (w 0x2540948abf014a 0x2d6000827b0002 0x243c34d80790201 0xac003836f0c6a)))) (q (q (q (w 0x1041db87c507ee 0x25455f80970aba 0xa0205dc1290002 0x1fec14581ad0f0a) (w 0x40600084fb054e 0x11e43f0836b0955 0x216c31889850806 0x7dc0f185bf0b82)) (q (w 0x1e0c3dc893b0202 0x4bc1fb820b0322 0x1b8452285610ec6 0xabc07180df161e) (w 0x10422c80bb1092 0x416784d10aba 0x2afc04b87c507ee 0x1c54234848f012a))) (q (q (w 0x37405281290052 0x3941574097816a 0x25c1eb83e9000e 0x1e0c1fb802b016a) (w 0x29423480290252 0x2540948abf0aa2 0x2542ac88be812b 0x296204ac0010052)) (q (w 0xa404a80010ab2 0x21840fe82aa8003 0x1a014c00100a2 0x374072815d1392) (w 0x100c30e85d315c6 0x106c055812f0626 0x8dc3408407082e 0x26401582a904b6))))))))) (q (q (q (q (q (q (q (q (w 0x2d1444380b90182 0x168c2ad80af0052 0x7f42ab80410ab2 0xa600080510556) (w 0xedc1ed893d000d 0x2c242d8865c812b 0xfc15440978052 0xa8201fc0290252)) (q (w 0x1a0407284070732 0xf6c1f58549000e 0x20ea04cc995076e 0x1854003889f13ae) (w 0x110c2238407025e 0x26543768099012e 0x104572855b030e 0xaa42ab825b04e2))) (q (q (w 0xac01f871b0556 0x281c13540298052 0x153c499800d07b6 0x15a44398443088a) (w 0x214c06282a30ade 0x402881fd044a 0x1a01fc0290536 0xedc1ed825b08a2)) (q (w 0x1acc10589d710e6 0x155c4fd8041104e 0xa6c00080510056 0x25e29c803f0052) (w 0x4028845d0189 0xfc04b80290536 0xfc1418028807f 0x6ec18b84ba812f)))) (q (q (q (w 0xfc0948224814b 0x2654014829b012e 0x1bb4014829b0056 0xa6014829b052e) (w 0xa421081fd12d9 0xfc401fc00100a2 0x8e44fe87de812f 0x22fc38a83ef0e36)) (q (w 0x9d404b81fd03f6 0xfc014800100a2 0x8ec2a8803e812f 0x216407f40ab8552) (w 0x1440fe81fb0d36 0xf2057c0290002 0x47430282b50e26 0xf60b280290682))) (q (q (w 0x11542c886530081 0x21e43fd860f1496 0x101c1fd84450746 0xedc27083f70f06) (w 0x22fc1ed800707ca 0xc34015803f0052 0x2d41cc827a816b 0x1ee4097803d14d6)) (q (w 0xf6c00380e5076e 0xfdc015803f117e 0x281405880af0052 0x7ec34d81f700ea) (w 0xa2c4d486e10442 0x1e0c15482930ec6 0x7f438a819d0156 0xf6014800100a2))))) (q (q (q (q (w 0x58448c803503e9 0x67405583db007a 0x7f445f86bf0e2a 0xa400080510056) (w 0xab201ac097007e 0xd4014803d833a 0x2aa4548803e812f 0x14404b80350157)) (q (w 0x192429340358002 0xd40ce84e1007e 0x138430340978052 0xfc0148097006a) (w 0x1440fe80aa812f 0x25e04b80ab8002 0xf601480ab0079 0xa4c0b089e5003d))) (q (q (w 0x22fc1f7802b0532 0xaa4014803f012e 0x67401a852703ce 0x25c45f83db09c2) (w 0x14401e81fd007e 0x2cac000c0290002 0xd61a982568053 0x2c6a01ec55b0fb1)) (q (w 0x5ac350403f81a6 0x2ae03a89ac812f 0x1ff2057c0011005 0xccc45240b58002) (w 0x2e611a823302aa 0x1f1a05dc5370551 0x255c1a040c19592 0x82c0ee88f0818b)))) (q (q (q (w 0x29e207fc001120a 0x146c02041018ab2 0x4ae22a8040823b 0xdfa0a4c50108b5) (w 0x421c414b8a02 0x6c60008542833b 0x10da0eec00109d5 0x14a402041e58002)) (q (w 0x86e00084ec83cf 0x2222112c50108b1 0x43f8422b8002 0x8c60008804845b) (w 0x164a06bc50101ad 0x42a042338002 0x9160008576847b 0x19c212bc0010ce5))) (q (q (w 0x433a426b8002 0xa0e000867e8503 0x11c2142c501113d 0x140439242918002) (w 0xa9e00087f48547 0x238a157c5011401 0x43fb42b38002 0xb8e000897485b7)) (q (w 0x248a182c00113d9 0x42eb43098002 0xc8600088f2861b 0x1fa2192c0011641) (w 0x429f432f8002 0xdae00089ee86af 0x137a1b6c0010cd5 0x4299437f8002)))))) (q (q (q (q (q (w 0xf3e000895a8717 0x25221f2c0011639 0x443f43e98002 0x68600081a087d7) (w 0x2c5a1fbc80b0081 0x14041c443fb8a02 0x56628081588713 0x412069c0d30081)) (q (w 0x446f41058002 0x1006426804087fb 0x1c62111c0010445 0x448244198002) (w 0x10de39c80408843 0x1ca21cc0011129 0x140449b40738002 0x112600089b2887f))) (q (q (w 0xe5a064c0010191 0x406643978a02 0x11460008aec819b 0x49a22ac00108fd) (w 0x410b41278a02 0xe0e0008382842f 0x87a22bc0010965 0x4250421f8002)) (q (w 0x116e28084be88b3 0x140a090c0010241 0x425c445d8002 0x13e000804e88e3) (w 0x7520d4c5010351 0x140412e41d58002 0x6000826c84bb 0x40201fc03f0081)))) (q (q (q (w 0x156c3d240418a02 0x9b6522821e8203 0x2c0a28039145d 0x2882005c0890206) (w 0x17e405783530c06 0x21c4e3801b0c52 0x2c0af8af500ea 0x20c20a2c9cd0ac2)) (q (w 0x2c09e84798ab6 0x9aa005c1450276 0x714594414590b6 0x2d20e2c009010e) (w 0x82c118447b869e 0x1d643c9873288ff 0xdec1c4449f8eb6 0x3742e58b31090e))) (q (q (w 0x121c1058231115a 0x128612b858b04b6 0x1d4a252c95d0a89 0x332254c75d04d2) (w 0x2a2459744ab8416 0x1a0a256c9df1516 0x108c238898712ba 0xf641f086a50e76)) (q (w 0x133c3a14423876e 0x5a43a2898f0d06 0x2bc116897b0c36 0x101c092873b084a) (w 0x1cfc39b87e3076e 0x105c3a544258d8e 0x18941e682f08967 0x1a0a178c0af0c36))))) (q (q (q (q (w 0xed41fd830108e2 0xbc43a483e30d4a 0x1cec2128987003a 0x1cf416a83370966) (w 0xedc20381250dce 0xe3c39f87370fc6 0xec421182af0762 0x88c00342f1855e)) (q (w 0xbc6203812505e2 0x1a0c0ff81170559 0x59c0b487450d4a 0x45e1db822d12f6) (w 0x105c40788e91525 0xbc405f81170e76 0x101c39f87370d8e 0x4bc11141178e96))) (q (q (w 0x59c40f86a485e3 0x1d2c407873b045a 0x101c39b873f022e 0x45e363839d076e) (w 0xc0608183fb02c1 0x2a0208bca0f022d 0x15643a1853d0352 0x11143a283470e96)) (q (w 0xf541ec83b7103a 0x1a0c1ed82330e92 0x1cfc45a8117084e 0xb2424041178e6e) (w 0xe3e206822c866f 0x45c39d8167076e 0x18d43a243cd8d8e 0x5a43418525069e)))) (q (q (q (w 0x1884206819d03ca 0x1cec1e686a50466 0x45e36383b7022e 0x1ccc09785591631) (w 0x1b1c057861b0ab6 0x1d2c08bc117000e 0x1d0c0d4871e879b 0x1d241ee80070ab2)) (q (w 0x1a0c4f1874507de 0x180c25383471602 0x1cdc39f83ed015e 0x1dba0d4c74b079a) (w 0x1c2199c2d50666 0x53c0ad80550136 0x4944aa83288137 0x9406e80e10136))) (q (q (w 0x183430d83a10746 0xe4c00380af06de 0x1cf4167838107aa 0x6a435283b70dce) (w 0x95a012c3cd088a 0x38649e809b8c12 0x53e06e8103000e 0xa4405a87230e81)) (q (w 0x1440fc83fb000e 0x58404480310066 0x1d142d08683068e 0x53c2228025103a) (w 0xf3439f8737130e 0x11140128333076e 0xf3439b873f11ae 0x106c3a540258352))))))) (q (q (q (q (q (q (w 0x1352012c3cd004a 0x156407d8525066e 0xfac28e848f0aea 0xa74154825b047a) (w 0x1c742ba4031876e 0x1b1c0b3873a829f 0x1cdc39f89811076 0x2c3c59d874882b7)) (q (w 0xa7421689950e8a 0x5ac0b386830d8e 0x45c24341a9880e 0x59434183ad022f) (w 0x6a439d841b0d8e 0x26520adc6a502b6 0x6a629282a90536 0x45c317415b82b6))) (q (q (w 0x1cfc36381670e76 0x6a60d486a50e6e 0x5542ac833909a9 0x265411b82350aea) (w 0x56c14e85b3085a 0x4641ca41a98352 0x1a045128549046e 0x265208cc29d0886)) (q (w 0x1cea1c9c6a5134e 0x56c1c9816b0232 0xaac2d981a90d06 0x22cc3404119853a) (w 0xe4e14e88d70886 0x1cec0b585250d49 0x16cc15581190726 0x56c39b873f053a)))) (q (q (q (w 0x110a08cc1a90d06 0x1b1c0b4873b022e 0x56c0d486830232 0x79208cc74b022f) (w 0x27c582415b8c42 0x111c4348307008a 0x2102022c3ef04ea 0x1d2a04fc07f0106)) (q (w 0x2bfc01281a9890e 0x9ea183c73f0e6e 0x28dc0034393804a 0x2d3c3a28ad31126) (w 0xd1c1a98445094e 0x2bc301899b068a 0x1cfc1c987430626 0xe8618386830e6e))) (q (q (w 0x26841c98b0d130d 0x1c5c0b0815f12a2 0x1a0c1d0807500f2 0x16c43a54307860e) (w 0x22f410d4307860e 0x1d4c03283088727 0xf6603c836a8743 0x48a1f1c12f0dbd)) (q (w 0x66a021c0050086 0x257c11841238056 0x96c353820b0446 0x246048880687db) (w 0xac2d983ed022d 0x29543a943ed8ab6 0x2b8c1e187528847 0x9142e988f701c2))))) (q (q (q (q (w 0xac2ad811701ca 0x101c20d818d07da 0x109608680e087db 0x82c11880dd0cc9) (w 0x257431b855b106a 0x288c0a5841f13be 0x12062d9825b083a 0x584253c5471065)) (q (w 0x25bc25344b3938a 0x107c20d84b30cca 0x120420e8a230296 0x52e1f6802b022e) (w 0x1e64359816b0d1d 0x15430b80d8883b 0x10740a5813712a2 0x106c51185b30902))) (q (q (w 0xac08b829d07da 0xfb607e89b48297 0x634111895f01c1 0x101c31783b7116a) (w 0x4341cc441b882e 0x43609780e50c2a 0x814020809907f1 0xaac52782a9085a)) (q (w 0x4bc105830d0516 0x1acc36a855b0dda 0x614166846d08d2 0x10601581170296) (w 0x3743bf82630461 0x26615c885701ae 0x6342ad810d0655 0xe660158117080e)))) (q (q (q (w 0x264105855b0655 0xe6416184170826 0x106c16186cd0d56 0xac08b814b0082) (w 0x156c08686848083 0x5940158117031a 0x4361428a828133 0x1a3c343883b0132)) (q (w 0x26620b840702ca 0x1b3436a84170219 0x43604c82a10296 0x82c07284250461) (w 0x4340c6855b0d92 0x10401581170132 0xbc435340418296 0x6f434e818d0ab6))) (q (q (w 0x1060a584070082 0xa6c154825b0461 0x250401581170133 0x394086c6c90416) (w 0x682195c18d0ab6 0x1174145810b085a 0x1d404286a3061a 0x5740b0820b024a)) (q (w 0x1b4c4e380fd0d92 0x432085c1670d96 0x57c0b0813d01ba 0x2574085861f00fe) (w 0xcac0b3802b022e 0xac08b840702ce 0x1bea085c14b0082 0x3943a9820b0132)))))) (q (q (q (q (q (w 0xac08b818d0ab6 0x87a04cc0410216 0xfb40ae81250ab2 0x1a8c07f845c821b) (w 0x1da43cb802b022e 0x3fc0fd81f081ff 0x4940308a1301ba 0x43403f815f02c2)) (q (w 0x101c085809912ba 0x68204cc14b0082 0x10b4572827114ce 0x2502085c6af0552) (w 0x1abc07c810b0536 0x52c02084070132 0x1abc0b286d08133 0x10404c89170d16))) (q (q (w 0x5a434240418296 0xf742fb40998d92 0xf7c2b287408217 0xd3c3a285590292) (w 0x1c012873b076e 0x1d2c39f873707ae 0xda41c382e2821b 0x46408682a6822f)) (q (w 0x1824012873b076e 0xc41e6410d84ae 0x4343a4822d080e 0xedc012873b0e96) (w 0x12b41e640318232 0x265c0188025066e 0x1cec08c83b7054e 0xa7c4ca410d804a)))) (q (q (q (w 0xd3c3a284d3029e 0xf3420f80250e76 0x1d2c08683470062 0x1cec08c83b7054e) (w 0x11a42e44025804a 0x123c23d4031859a 0x7dc0ff873113a2 0x43613888c70552)) (q (w 0x95a0a5c0e501c1 0x82c103414f8caa 0xc62338030840f 0x9c63a982fd0951) (w 0x18a214fc36f0bc9 0x49409d83290626 0x65c01b4145828a 0x12540a48145001e))) (q (q (w 0x57c0b0802b000e 0x15840a440378ac2 0x281c0f482aa828b 0xdc5a88089028a) (w 0x8ec41c403780a2 0x8cc29e41458552 0x4740a9821883d3 0x8662368467030a)) (q (w 0x121414e8189164d 0x69c58a87a70daa 0x82c2e9865510b6 0x95c13587ab06de) (w 0x1bdc2ac8487048a 0x1d5c39f846908ce 0xcae0c2802b0ab6 0x1e9c24182d70bc1))))) (q (q (q (q (w 0x1eda19bc46908ce 0x35c4eb82d71222 0x1284154438785a6 0x15d420381e506aa) (w 0x1d5c39f846b08da 0xedc23782330c42 0x209419b844d070e 0x18c42ac87ab0502)) (q (w 0x614015855b04ae 0x121c23480fb0f5e 0x4bc36a40fb8656 0x3ec145829d07ca) (w 0x1d5c015873f090e 0x3ee0c287150ab6 0x79612d828b040d 0x91c51d80e50ded))) (q (q (w 0x1cfc0c2825b04ee 0x1acc01580fb0f32 0x2d419e836a840f 0x274c1fa849110d6) (w 0x1cfc12b86310322 0x1e22195c02b00a2 0x21ac31d82d71312 0x91c41380dd0922)) (q (w 0x18c4195825b040e 0x64412282570ba6 0x3ec3cc80510e7e 0xf6434742078056) (w 0x13dc554835f03ee 0xac39f846b08d2 0x81c3d780fb0f32 0x1b943d3420780a2)))) (q (q (q (w 0xac2338469040e 0x2ce41ee8276840f 0x2cfc1a385cb088e 0x1ebc16b88250686) (w 0x61439084830502 0x81c015846908ce 0xcae07d87991476 0x7b405682950395)) (q (w 0x2b610381fb149e 0x111c2fd83b70a79 0x1a3c1b18353167e 0xe4019802d015a) (w 0xb3416b82ed0012 0x124426d84b105a2 0x3ec3cc8a3b0f6e 0xb60c2832b154e))) (q (q (w 0xd4c22383b703d1 0xb44166868f06c6 0x3ec3cc8a3b0f6e 0x1640f8403389b6) (w 0x3dc08a883f0102 0x7ec13b898901de 0x124401680331672 0x1dc416982d1059a)) (q (w 0x28ec3db82070056 0xcac55380fb0f32 0x1c84103402d830a 0xcc01687ae8067) (w 0xb413387aa805b 0x1d440c402d830a 0x86202cc02d0073 0x1d5c09283a907ca)))))))) (q (q (q (q (q (q (w 0x2c0af816111aa 0x2ce41458363088e 0x61402c8277040a 0xac39f82d1059a) (w 0x1e640198a3b040e 0xb6016807501f6 0x37456140318062 0x172c22383b7074a)) (q (w 0x81c01987af03be 0xd1c16f82570c12 0x1bdc0188aa700d2 0x1e641408825030a) (w 0x7ca02cc02d01f6 0x7ec13d81531322 0x1d401882070056 0xdf410c408180b2))) (q (q (w 0xd8c0af88d5088a 0xac16882cd0102 0xcc01680fb0f32 0xa2040c05900ea) (w 0x58422380dd076e 0x1e6416882cd06c6 0x2a9c01686f701f6 0x1d401981850062)) (q (w 0x374436403380b2 0x95c30486f71586 0x6140188aa7005a 0xb610380330102) (w 0x1f62018c913015d 0x103421d403394da 0x1cec3a286830d8e 0x20601685f480b3)))) (q (q (q (w 0x27ea056c02d0451 0x52c3a540ef805a 0x2e41d740f78d7e 0xb416a40b9846a) (w 0x616016883a81f7 0x24520f4c02d1169 0xb444241ed805a 0x7ce01688e883e3)) (q (w 0x4a00bc02d002d 0xb40064013805a 0x81e0168876801b 0x1f8a10cc02d1039) (w 0xb44bb4229805a 0xb36016865e84cf 0x2b2a168c02d1491 0xb455142d3805a))) (q (q (w 0xbb60168b0085ab 0x203a195c02d0a4d 0xb45694337805a 0xdf6016899286d7) (w 0x195a1c3c02d0c5d 0xb44f14399805a 0xf5e0168a82875f 0x24ca1ecc02d0911)) (q (w 0xb400243df805a 0x8560168214800b 0x1672093c02d024d 0xb42b543f5805a) (w 0x106e016896a8827 0xeaa20ec02d1459 0xb417b43ab805a 0xfe016803e85ef))))) (q (q (q (q (w 0xd8220fc02d1541 0xb433b4361805a 0xcce0168332884b 0x862016c02d0085) (w 0xb1416782c906fa 0x9142e382508087 0x7fc028868b036e 0x1d4c3ce81f703fa)) (q (w 0x946072864e8433 0xb2614581250705 0x86610c88c70df5 0x21403bc31300ed) (w 0x1e74057860300ea 0x10ee24387a4859f 0x162c4db818913b2 0xac39d875304ae))) (q (q (w 0x156c09c826c88cf 0xb3c3cf426d824a 0x9b6136821908ce 0x2bc3cf860300ed) (w 0x1e7403a8085139a 0x1df203bc26d02be 0x1de3d2807704b6 0xc3c19d80e90749)) (q (w 0x10c41a683fd0806 0x9b6057861b0c1a 0x1e02062c0c50685 0x269c07742cf8ab6) (w 0xadc44d40ef83fa 0x1d320a7c14f056a 0x1e020a7c14f059e 0x1cd20a7c14f090e)))) (q (q (q (w 0x259a0a7c14f0056 0x112411880e10a3a 0x288c4ae8890856b 0x102c204865a856f) (w 0x109c0f442cf829e 0xcee17e8752861f 0x179a1a6c00b00a1 0xffc202804b0646)) (q (w 0xf141dd88c10642 0x1842025c14f06de 0xf4c1a284050d2e 0x1c021ddc14f1182) (w 0xf160b8817715c2 0xe9a1e9c14f0e15 0x11c2120c2db0482 0xe9e35c879f0426))) (q (q (w 0x57a1fec26f0d11 0x180c06243ff8116 0x1e3c49d8409815e 0x110c22283dd068e) (w 0x101c400840f0f3e 0x3b43d687090162 0x102e42781350db6 0x56e119826d02b5)) (q (w 0x186c4c785af0fa5 0x102c4278125015e 0x20044e8819c84db 0x103e3cf82130817) (w 0x191c1b681d90999 0x21ec2f5813304ca 0xd9c16c83d30f8e 0x2d0c49e800104f6)))))) (q (q (q (q (q (w 0x1c243cf82130bca 0x188413c86b90f5a 0x18fc057860d0466 0x8fc3c782f30502) (w 0x24d44514001829e 0x1b140d8825105ae 0x8543e883c704c6 0x6457a80510002)) (q (w 0x198409a86b90162 0x183412285d30466 0x9b4511878f015e 0x6ec2da81568003) (w 0x1f1c1a583d3102a 0xb641b3827b0812 0x24f41d283a30052 0x2bc30687ad0e12))) (q (q (w 0x4ce0a782810c7e 0x1f44204834705a9 0x1d409983c7077a 0x434a83a702be) (w 0x64511878f05e6 0x1ae43d687090162 0x611f813504da 0x60008ab30e89)) (q (w 0x103c20589651629 0x1f4a09ac6db0f3e 0xd0c1a38445082e 0xec41da81e905ae) (w 0x57400f80c700ea 0x6407e80af0c06 0x55e00082790022 0xef422383470811)))) (q (q (q (w 0x21434a8133076e 0x7c03a845d00a2 0x440ab878f05e6 0x1ae43d687090162) (w 0x1b6c097827904da 0x53c01587450002 0x1e7c109838e8267 0x188430d813482af)) (q (w 0x55c07e8233015e 0x1b6c099879f13a2 0x1d72000c26d0002 0x54a099c001138e) (w 0x84c01582f301c2 0x1d7413681330f1e 0x64412841338002 0x40a9875c826b))) (q (q (w 0x111c1a380c482af 0x55c49e83b7077a 0x1e3c05786030c1a 0x57403a89c701ba) (w 0x1eb438480b102be 0x1d7409d826d0d72 0x110a000c1330002 0x14d401d40c581a6)) (q (w 0x4ce29183d68077 0x2b740f382d106c5 0x9d40598447119e 0x53c2c240b387de) (w 0x6ee0a7858682af 0x17aa0ecc14f0581 0x53c2f841e7829e 0x9960a7857e8427))))) (q (q (w 0x43a136c14f0735 0x53c193410f829e 0xb460a787288583 0x1042179c14f0771) (w 0x53c10b4327829e 0xd2e0a78456842f 0x1172090c14f0241 0x53c027439b829e)) (q (w 0x32e01580ca809f 0x24620a7c02b0409 0xd8420d42058056 0x36600880d886c3) (w 0x1a4c40882db0d21 0xee613487d2874f 0xe7c136832305e5 0x2f381ce)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16107331696),(1,9298240003512141021240),(2,12416393351),(3,14362787926),(5,14429937839),(6,1474695),(9,1474699),(11,1474707),(13,657604719695413264),(15,102265051529354),(18,119309226369078),(20,56630755123222),(21,183),(22,972861642084851847),(24,47834259308566),(25,1135043460573347929),(26,4169428079252425007121),(27,1040449174217056302),(28,14429659151),(29,370268592299672917233457855718733432102919),(30,16644530296),(31,8302003213752079622258),(32,1139532211961094177),(33,132506252320925),(34,1121520017105690768),(35,6493938540813246103686),(37,471006293541859172148321352053680551116806),(38,11585037196439035723823),(39,19109863487005265641663488428377161762),(40,1425454),(41,129660024460957366941220875),(44,871582331471045677205097463840),(47,8707921675161204768911),(49,2031799),(50,1008908581582118970),(51,4464621029226359218201),(52,1504258906229702670),(53,132506252230801),(57,106394769969700992501547040),(59,128657894269024),(61,138550948626481),(64,12684861579),(72,747748125482682656079890096145),(74,103372345069028727178813462),(75,45944568216195854193926161),(76,6862891436133170233377),(77,343),(78,1121528263040417945),(79,819735406262214710),(82,1630361895557357579),(84,36574175471427282517884953),(85,12323479010008984838224),(86,1013428126678753425),(87,428),(89,9187559536326004121714),(90,62129386946608),(91,68010047157495888950247560),(92,41875570507365394249551881710435803280),(93,1135043461982617784),(94,96768768565387),(96,9150666053128802877545),(97,118761685573767),(98,123709555400818),(100,508963388580306958),(101,12483715218),(102,481917599077490714),(104,99516339609744),(105,14832820338),(107,972895731240714355),(108,6936786505969716887691),(112,63227824889878),(117,118209782194321),(119,132502896484505),(121,1121522766153703619),(123,9297978751852397396055),(124,8265109704713872482328),(125,116561924391106),(127,344402977237397256940448430602091401265174),(128,15033917536),(130,463901001343385614),(133,123709488251033),(134,75262310695010463468232737),(135,247605841542286926641138581510),(136,138554170097779),(139,517967839459205205),(140,12214255649),(142,1099002567986659442),(144,1837523630058373145),(145,11678310534),(147,623997044324473765766668763251),(148,16980582641),(149,129208120270962),(150,1040455772025577647),(152,131953274781743),(153,1139534415212970178),(154,93696215596118192817561625),(162,1135041808755523740),(163,118761685377159),(164,15705333875),(165,517962341498150937),(167,136352059785368),(169,1532018),(171,1823976541990764550),(172,9335169517711760007283),(173,2028481148541329276104905890996250),(183,80273610948643),(186,203417369329699),(188,614090803558139176332473483398),(189,873792345753075846),(190,873796744135131270),(191,124804368777350),(192,14905419600110310195234),(193,873797843311214726),(194,1139534415615557826),(195,1597620),(198,1753174),(201,103371643899063401802555474),(202,9187559539076595622088),(204,1080966171660525626),(205,100067236438150),(206,1585320401323098144),(207,126456052375686),(208,8855139800491848597592),(209,1080987620124197008),(211,13651108587333000814642),(212,12214747190),(216,1693419987324829752),(220,623997044324428727022622670934),(221,1841990940500246534),(222,123709487775768),(223,262473513392659557448776220682),(224,837765748428578951),(226,1058472368484507787),(227,102266259726474),(228,128654538793098),(229,128655344099466),(230,1053944579064422538),(232,1414190210337841178),(233,1053944579198673062),(234,7181303878),(236,1805998431794724936),(238,1657386792527724592),(239,12322934004626560786446),(242,6369444195499552513718124802433079),(243,1824012830304206920),(244,1013429227600052418),(246,9150666051479267770566),(248,1085491219483205826),(249,1013429226861772953),(258,117657945882758),(259,1085491220020125890),(260,1925315),(263,13208332681419566800943),(264,10268778631),(265,1837523629186318408),(266,1121520015293784209),(267,53196425677601043336347670),(268,1085496168090648672),(269,1657386792259289136),(270,56523997492568146146705554),(271,1053965464550211610),(273,63228093325338),(274,15436898419),(275,968360241749172248),(276,121510599205058),(277,13872496542212319518776),(278,53332488683552),(279,837755303000948879),(280,30790016974870),(281,413),(286,66528238829624),(288,6936868843000473018281953585455155),(289,747783489994383623398969696294),(290,432),(293,16644440216),(294,16912941213),(295,8634085150470546735193),(296,11437526309087280939033),(297,96768768688273),(298,9187514500331542864072),(299,420),(300,12322934004627232448526),(302,8855432569109760573555),(306,1751918947952836614),(307,1139547610023592130),(308,62128917250080),(309,416),(310,123624987840963526472687634),(312,72543814282095357401186336),(313,9187577554574280925337),(317,1925234),(320,424),(321,7181402194),(322,118211527385203),(328,63228831531095),(335,12618090913706633781273),(336,1139534415615557660),(337,9298280530967361159283),(339,53332220182560),(343,121510196109427),(344,499769),(345,7181303822),(346,75259875414005870571700246),(347,1117010915625148536),(352,4021867640762111950892),(356,851265548905308207),(357,9150666027836277719184),(358,1474739),(359,35365286531790004430635060),(360,1823990286959992838),(361,12081029262),(362,1121520016233611421),(365,517972787932479526),(369,63779392733266),(370,13282196222757367775272),(371,614087779435475878840921088039),(373,117661167575174),(374,1013416579323601041),(376,517964540521439261),(377,55497297305169081291358455222612803607),(379,1139547610023477393),(382,7896044216647773003834),(383,1049465171511795922),(384,14429511795),(385,1040455773099180171),(386,1657386792259026961),(387,123707273224246),(388,53332488618016),(389,1035913683047768091),(390,32989308665882),(391,8302025744398761345169),(397,13691871370),(400,4966629390),(401,183624683593798),(402,53331682918429),(403,1824012830908153885),(404,1558308698827866138),(405,1474731),(407,26391433527334),(409,544757698065646745701106008216),(411,9335065932723790733506),(413,8265105217606919069754),(415,183625623142470),(421,30225359365397192252907546),(422,14429937710),(427,206716307021912),(430,9187564043226247004313),(432,1121528813467484317),(437,8302030247998388715677),(438,32989308600346),(440,247614305056154502556540813318),(442,136903694917813),(443,138552894742666),(444,1117025214175879373),(445,126455582449809),(446,1013431425616593053),(447,106394770402072395923513376),(449,481918149437284378),(451,1139534415279964305),(452,8486470630299449475187),(453,4243233078744013266991),(454,9335174029561080512725),(455,53332219789341),(456,12483674283),(457,111230362855973273595412528),(458,1139547057247461528),(459,916148173254470453241662275634),(460,1139543211977146562),(461,30225322453890246868385806),(464,8264979100319846187040),(467,579425458335449234233570484240),(469,1139543211977138370),(470,123709555286161),(471,1085491218274820249),(476,1135039054002978848),(477,258938448241304237175183733156194077513816868351262726),(482,196828017123363),(485,8855274888140710928435),(486,977381185167450166),(487,106394622792095407274688544),(491,1013428127618662594),(492,1139534413803233425),(495,1474727),(497,1116978477548396571),(498,517946946456313882),(500,106394770402076797124223008),(501,66527433523256),(502,1008924524165546080),(504,16711549081),(505,747788327911460538984306098190),(506,842270997390508185),(507,74961739721824905826025586),(508,9187577558973267247304),(509,118207097659507),(510,131953811726448),(511,783711007222612102),(512,118761685409906),(519,106394327572166722704310384),(521,136905372786868),(524,747786514375157185341655736334),(525,1121528813467697346),(526,1085491220019953817),(527,1121520016233693378),(528,517946396431958042),(529,8264979098125117898785),(530,1013424279059447961),(532,138553297805468),(534,16174776465),(537,8892019777293851410572),(539,136904768397426),(540,58830785011792),(541,15033319520),(542,15705006186),(543,119311172780147),(544,16711639221),(551,194620672491619),(552,544999332492271641),(553,194621209395299),(554,463903200903553035),(556,3948067150367910387726),(557,203424013377637),(568,53332219731985),(571,8634112156672665083962),(572,102814136221830),(574,5387097863744825712655),(575,517946396499173398),(579,2072690),(587,11437373171306787553299),(590,118761684885575),(591,7261682063565781206096727329161263),(594,8265109705263225643104),(596,8855446063957603205152),(597,4243233054552609906714),(599,963865988104913040),(601,67707778655975648854622241),(613,1040455773099180175),(618,131957302051020),(619,136904633983078),(620,138554573168844),(627,2028456387322212241866639072747526),(628,131951059804241),(638,1085493966248730794),(643,1932092624492707862),(647,131953744543791),(649,136905372786883),(650,12617949363),(658,12416393270),(662,131956428898385),(663,1504264405129748497),(664,112443752355270242096283730),(669,183628039282768),(675,7932780074412939157537),(681,1121528813870317752),(691,3947963552182848315406),(697,190230343336010),(705,14315123789751604543522),(709,3449143),(710,136904298914000),(712,3547451),(714,1053921484755820559),(715,127008090284167),(716,3350797),(719,15772074038),(722,136905372336303),(728,139103322177693),(729,16980050077),(732,11745312907),(733,1261583),(739,3547439),(740,1044962122311319752),(741,12080775184),(745,3547447),(751,13872496542762679066649),(753,80273610948709),(759,1035908187906162790),(761,127005338452103),(763,118761685926041),(764,1080944184179867760),(769,3514703),(772,3449175),(774,3514711),(777,4169446099148760940573),(779,6936809037162194616460),(780,131953744789648),(781,3514715),(783,702641815480746012),(785,8634112177563386011744),(786,3514721),(787,1116972981198831736),(788,1053922586415644778),(792,3449191),(794,16174743697),(797,13208337187767973240879),(798,3416427),(799,3481963),(804,1121515067156136117),(808,14497112150),(809,11585073225236054728730),(810,3449203),(814,12080873500),(817,1630361895557636173),(820,1558308700170149914),(822,544988887400505424),(836,16107602032),(854,13651108582384124518455),(866,12618117929805699014681),(881,16980074649),(884,7896026202252887867535),(886,12483723322),(888,1163291),(889,221199),(890,8633783376859517468778),(897,13355827335),(903,120956816359563),(906,2064564),(913,127006881923177),(915,95667579125894),(936,9150593984536695742522),(946,2332724718724998253256490438705158),(951,8117522241875204046988),(959,1013429227600052344),(965,8486466127797655748697),(1006,128650914431082),(1007,68010047175509187612508294),(1013,12766119794734088814618),(1014,827000166606372321211361738799),(1027,11142315338119512449038),(1028,6789090952341408055430),(1035,108203325476538537428312111),(1036,14429659278),(1037,14429667481),(1040,963850593868234838),(1041,118210050629785),(1044,132506252411081),(1046,1585333595798052896),(1048,138548264124550),(1049,1008886590141939808),(1050,837749804301860922),(1051,837755852756664378),(1056,819735405792378934),(1064,12550611091),(1069,3416411),(1070,138550344286254),(1078,1540294301392232470),(1080,118207634554904),(1084,138554573168849),(1086,1135011022429954204),(1088,1135039612953886896),(1091,16980025497),(1093,10335928343),(1094,3416435),(1095,11142315338119445266446),(1097,9298244509318174744777),(1099,7158178969948368552070),(1100,13208332681418425950255),(1104,837748702038335546),(1105,1080990361923018823),(1107,129204361674891),(1108,9150422813660022513722),(1112,1035949424827359432),(1117,16174686254),(1120,30226244881179669325561862),(1122,12550643847),(1123,1482928),(1125,7674746338161263214731),(1126,10335953035),(1127,15101264077),(1128,1117016417008984216),(1130,1204366),(1131,15101296841),(1132,136355549880545),(1136,32040297801453765893636102),(1143,1585329197751697440),(1146,1657386792527921249),(1150,1035946675981140168),(1151,1540294300318351382),(1155,119304595710044),(1159,1540287703315832914),(1163,702645114417979425),(1168,900817241850847366),(1170,9150598488137800417432),(1171,123708816728209),(1172,12322934004627232448586),(1173,1228939),(1175,131957033582792),(1182,1540294300385599510),(1183,8486470633048497086598),(1184,810733705034997793),(1186,1540294300385599558),(1190,1261591),(1191,16912720025),(1192,10537255051),(1193,7158129430352400441490),(1194,247614305093043486554576797702),(1196,1666466560019808338),(1198,14429593735),(1200,1163287),(1204,9150269686871960772624),(1208,1135024764042879065),(1209,1121520015294005401),(1212,96217603448967),(1213,62128917282904),(1215,98967925956720),(1219,819741454247182390),(1221,648596970684858415),(1222,96218408689806),(1223,190222693007386),(1229,12323478983611712454670),(1230,8633913992245169733770),(1231,1134990678645547041),(1232,12550643854),(1233,199018786078762),(1234,12617949337),(1235,12147990681),(1236,12349513885),(1237,14497276039),(1238,12323479010008984322062),(1239,96218677100583),(1240,96768432914478),(1243,8633913992245169840270),(1244,1630366294208208938),(1247,7158124910807975280774),(1248,8523413684433464967302),(1251,14429937811),(1253,69518621698681120282239015),(1254,1974447),(1260,11437499272096421175334),(1261,29922832695026112912244742),(1263,10537279627),(1266,963870386017198219),(1268,8486511180284925698087),(1273,12550643862),(1276,1504261105923530766),(1278,11745304711),(1279,8634112112688173015079),(1281,136901815607472),(1283,1040455773099180166),(1284,465519862226156918735029543055),(1288,138548934877277),(1289,1008891537675518010),(1291,74962256266689966742110352),(1292,9150287705671201398812),(1294,1035927981665935530),(1295,14429667463),(1296,183625623142414),(1297,14429692051),(1299,846763051541749900),(1300,968374534997622918),(1304,1135030815652741276),(1305,1116996623853338776),(1306,6936818046562083356826),(1310,16712007861),(1311,15100223569),(1313,103365838463119),(1314,138553498763357),(1315,138553566240924),(1317,1062978720112394410),(1319,12617900177),(1321,13355929156955920621615),(1323,1974318),(1326,9150548933144977547322),(1327,131954012979247),(1330,1117015863091470423),(1331,1117015867252736089),(1333,16913350731),(1335,972895727415115923),(1336,138548934565915),(1339,14497276099),(1341,1558304301116776477),(1342,136904902647914),(1343,1080963972637270070),(1347,7969822201690302128264),(1349,10268844167),(1355,102265051635847),(1363,15436513382),(1366,138553900851271),(1371,1504280897536057424),(1372,1558298802350678045),(1373,1117024664487215270),(1374,108203325485551235583762519),(1376,11745337483),(1377,11745280145),(1379,11437814574651831443511),(1382,10537345171),(1383,47153494062834282639663137),(1384,16644472952),(1386,1859764),(1387,136351657099416),(1393,11437499272096421175318),(1395,15704948842),(1396,1008892084880891931),(1397,837748699420811279),(1399,9187564043226314096814),(1402,11745312913),(1411,138550948790428),(1412,139104932790453),(1415,16711590045),(1417,9187491977384999534737),(1426,1558296053571608605),(1428,8486322025257252274310),(1432,14429839495),(1436,12349464721),(1441,12618009843414642122777),(1444,12322888959833724542993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575207 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131417281e70c71 0xb9610d81dd0356 0x9d415486490e29 0x2bc2828506873f) (w 0x98c07284510462 0x3744d78246878f 0x1d2c2dc806102c2 0x95c2c580870056)) (q (w 0x1a6c0d5830487a7 0x7ec42e81bf13b2 0x1934147828d0b16 0x8cc18682570842) (w 0x49402481db0f72 0x7dc0c484b10dc2 0x9ec3a587630416 0x229c09b813d0056))) (q (q (w 0xb740f340bd817a 0xc74087818106ce 0x7cc13083a50746 0x1f7c3ca87d9076e) (w 0x1e0c3dc881912e6 0x96c0b080dd0e26 0x43c01d87d88357 0x59412f826301a6)) (q (w 0x6cc0d586bf020e 0x8e41f2830d06da 0xf4c12d82a90516 0x4400487b902c2) (w 0x1d8c09280870092 0xac3a581370dc2 0x1a6c0fe80bd0f9a 0x166c38a822103f6)))) (q (q (q (w 0x4f411980af0c1a 0x5a41aa83248077 0x4dc370803b0f4a 0x7ec34d81db10ba) (w 0x443c189528077 0x7dc01d401180c2 0x25c00d40118022 0x12613285828077)) (q (w 0x172a030c1ff15ad 0x9ec0e540978532 0x162c4458248817b 0x6b42108257024a) (w 0x7ac0c488350416 0x5fc0bd82b9091a 0xae40bf823f1382 0xac39b410782f6))) (q (q (w 0x2f40bd81070357 0x4b40e48561017b 0x41e0bd817f0572 0x27040ed800b006d) (w 0x5ec15c817f02a6 0x18a205ec107017a 0x18fc0e385611372 0x2f42f781ad0502)) (q (w 0x9ec0a981cc820f 0x67c4ce4107820e 0x2f4083823f04f6 0x54c03a817b0356) (w 0x20844b0886c825b 0x2bc30680751452 0x210437884208357 0x1dd40e188350356))))) (q (q (q (q (w 0x4b4140863f1372 0x1d405e85ef035a 0xc82096c17b020e 0x2c410417b85be) (w 0x2f42f7831302f6 0x41c2b08629025a 0x4b613d8774817b 0x9fc0af828b1485)) (q (w 0x6b4210820b024a 0x16440e5827b02f7 0xac4208835048a 0x1b1205ec107017a) (w 0x1d12083c6b91146 0x6405e41ab8796 0xd0418f83088367 0x6fe05786030692))) (q (q (w 0xf920e1c2c103b9 0x7fc04b41c78516 0x2c1a0e6c27b1102 0x7ae48b81e783fe) (w 0x10b40a780b90551 0xfaa05cc27b039a 0x53e34c896907a2 0xadc1e8826307d5)) (q (w 0x7ac05c848f029e 0x54c015811902d6 0x29140d040b981a6 0x20c20a7c42b1432) (w 0x68634d89df12ba 0x2e40a781cd9446 0x2e6243816702d6 0xce4038842d09a9)))) (q (q (q (w 0x1c3c0aa85750ab2 0xa741ca8235046e 0x684038c0410b66 0x53e05c816b1446) (w 0x10840e781b50091 0x214092805107ca 0x37c0d2816102ba 0x2b8c4ec80dd01c6)) (q (w 0x174c290855b0d92 0x91411e83eb0dc2 0x1b0436986df04c6 0x2e40a789171432) (w 0x126015811902ce 0x82c4ec81090491 0xf9415882308173 0x11044a041098416))) (q (q (w 0x4e410e414f8d92 0x2c3c511832b0dda 0x1240b3802b029e 0x282414e8830829f) (w 0x288c4ef8b0f02be 0x156431441a192ba 0x1440f5c0cd034b 0xa742438a4f0416)) (q (w 0x277c0d08125039a 0x5ac01581191446 0x53e024814f12ba 0x59c024810d0cb9) (w 0x25442a3410d829e 0x2c3c2e5414f82c2 0x5ac024810d122e 0x10ac07c89168093)))))) (q (q (q (q (q (w 0x43603886be81f3 0xec02d808101b1 0x288c0868b0f07f6 0x12407c8227029e) (w 0xec24386be8077 0x6f4357403b8092 0x3e651184a48093 0xfb402a861701b1)) (q (w 0xa742d9815d02be 0x1e941fd8486821b 0x288c09b88330966 0x1e920a7c03b01f2) (w 0x43601d814f021a 0x271c50988cd1065 0x121a0a7c95d04f2 0x1d4c57487a501fe))) (q (q (w 0x1a2c02381fb0076 0xec02486d102ca 0x57c02b814f12ba 0x1a2c03f816101ba) (w 0x12408686d102ca 0x15643d240478076 0x10ec255879d01ff 0xfb40b0808500a2)) (q (w 0x53c3a98ae9008e 0x43436881650d16 0xec024802b0232 0xe1c19b830e808f) (w 0x9942328582821b 0x82c0d781b50a12 0x6bc0da89db02e6 0x78c0c7818b0ec6)))) (q (q (q (w 0x34c2e3865503c2 0x111412282570442 0x2c1c0fb80a1002e 0x1d400c80b1021a) (w 0x992058c01f027e 0x4240da80e301be 0x11443bf41738842 0x474221851d076e)) (q (w 0xaf42d6817301a6 0x5b40b7817f0196 0x288c0568927106e 0x46409280b10282) (w 0x11c01d80490056 0xab2058c95d011a 0xea41ed83f70142 0x2860698443088a))) (q (q (w 0x187c4d481870159 0x424118812f04b6 0x5fc06e80a10416 0x3f4065895d106a) (w 0x464058815d02be 0x11e2050c0470056 0x286050895d138e 0x110c06981090ec5)) (q (w 0x374465835903d2 0x49409e8057148e 0x277c466810d02c2 0x464050801500fe) (w 0x1b22050c0470056 0xe6a058c68502ca 0x374369867d00f2 0x80410b416d82c2))))) (q (q (q (q (w 0x1a3406e81db040e 0x5b40b280d302e7 0x58406e80b10212 0x464092813700b6) (w 0x28401d80490056 0x5ca0b6c047002a 0xac08c80d3025e 0x5b4023815d002a)) (q (w 0x2840a080b102ca 0x4220b9c03b0092 0x5040588173025e 0xec024802b0232) (w 0x5b40ae80dd0142 0x96c04b82a8825f 0x110c1ea876e812f 0x19f404b847f01a6))) (q (q (w 0x25e0ae80dd0d0a 0x7e42b3827b0db1 0xd1c19980b10db6 0x235c222820707aa) (w 0xec02480d30886 0x4bc04b8075002a 0x2840b6815f00aa 0x25e0158119008e)) (q (w 0xf6c36b85530c31 0x98c05c86df0322 0x91411885d304b6 0x4640ed80b10416) (w 0xdac3b740b98056 0xa141be417387aa 0x5cc2218447030f 0x12409780970172)))) (q (q (q (w 0x37400a80a10076 0x57c02a804702ba 0x2a5c50f405582da 0x2840ed801f0116) (w 0x594366405580aa 0x1c43c140978d0e 0x47424380ba80e3 0x29dc1ed807107ee)) (q (w 0x32c15f82bd058e 0x143a038c0471446 0xb2c14c802b04ee 0x76c1ed81e90086) (w 0x34c0f8825c8087 0x10c2218447082a 0x284023805500e2 0x1a6c0b286e08087))) (q (q (w 0xb2c14a829700ab 0x28402181db0a72 0x15205cc03b0092 0x8c41018289052a) (w 0xeac0af80dd00ba 0x2400a813d0e4e 0xac08c826303b6 0x32e50f83fe8177)) (q (w 0x76c065813900a9 0x32c09c80970756 0xec02480b90176 0x11c02180a103b6) (w 0x1b7c0b286988173 0x10a40dc83628177 0x110c46784470ab6 0x1241ce80bb07b6))))))) (q (q (q (q (q (q (w 0x11c02180a10076 0x28d406c40b98172 0x2314154808b00ba 0x2e44d08139052a) (w 0x10e02180a103b6 0xb141ce877f0ca1 0x1c603880968143 0x3c05e81fb04a5)) (q (w 0x1c404bc0150032 0x144005803b0092 0xe5438a40718086 0x288c1ed8b310306) (w 0x61c06940b99582 0x2e605c8443088e 0x2e4069804100a9 0x124021805100e2))) (q (q (w 0x10602384430076 0x12405c813300a9 0x10c02880710076 0x71c2ba40cb808e) (w 0x476228851d090e 0x57424380dd15c5 0x47412281250ba6 0x15408ec263076e)) (q (w 0x2ec06582290662 0x2c402083db03d2 0x12401581190172 0x14400580470076) (w 0x21f201dc0710086 0x2ce452780ad021a 0x14400580710076 0x293a01dc0470086)))) (q (q (q (w 0x1060568b3910fa 0x10e22183ad1161 0x22a023c30f0885 0x206c40c805b001a) (w 0x1c601d888700ab 0xff41a982b30349 0x172c03a85b301de 0x27f400b813f110e)) (q (w 0x206402d80710016 0x2e01d88871036 0x20d4243820b03d5 0x25743718051002e) (w 0x464443800b1586 0x206402d80f50056 0x2e01d881b024a 0x16c038c0171061))) (q (q (w 0x20644ae881b015b 0xaa40a188088163 0x206c05688188177 0x2e01d800b001a) (w 0x46c1f082111241 0x231c1548239023e 0xec13780f51032 0x10fc1da400b8016)) (q (w 0x7dc20c403b8766 0x32e157815c815b 0x16c09f80c70215 0x16e07a881902ba) (w 0x1f32065c0cb0761 0x17e2085c7630706 0x4940e3411f8002 0x282451a82a8825f))))) (q (q (q (q (w 0x277c0af80bd052a 0x271c41181390206 0x121c0e6414393e6 0x189c131847f02cb) (w 0x3ac420808d0342 0x3744ae8a23106a 0x5b64ef887101ea 0x2104046810902c9)) (q (w 0x2574511883501d6 0x5b409289df01ba 0xdb40eb806c82cb 0x6ec0da831500a6) (w 0x48407180df0b32 0x272029c0af037e 0x70a036c3f103fe 0x23bc1a581cf0792))) (q (q (w 0x201c0f08269069e 0x19340fb897f03c6 0x20b412285c70466 0x2c204ec0af0c4a) (w 0x189c04e82ab053a 0x14c113806d134e 0x2340a0800b0736 0x5bc2f180eb1082)) (q (w 0x1444ae8a2313be 0x5840928075010a 0x277c41a816502ba 0x3e4029c95d1446) (w 0xa64573406d8286 0x544203897a811b 0x46c0ff87c7017e 0x28c54383b701aa)))) (q (q (q (w 0x234573826f054a 0x2740788628813b 0x35415280a30236 0x2340378ae704de) (w 0x241c01686f480df 0x1f1c0a68155080e 0xa9457381ff01aa 0x2b9a016c06f011a)) (q (w 0xb6016809d84de 0x1bc01680cf144d 0x25ec3e3402d811a 0x62439183ea80df) (w 0x96c53e82470f96 0x9142e9874301ca 0x16cc3e6408d8056 0xa43de808d0147))) (q (q (w 0x2bc3068b4305ae 0xb435b824f01ca 0xac3a1818d0856 0x274051402d8016) (w 0xb4349816b0d6e 0x2364438ae6805b 0xb436c840d00dd 0x57c0b080570866)) (q (w 0x1adc0b4869300fe 0x1be01686d902ce 0x3b40ae812502b5 0x1c14545806f0c52) (w 0xac3a1818d0f52 0x59c35b840d0016 0xb436c81690d26 0x123c11d827280df)))))) (q (q (q (q (q (w 0xaa43e380b515ce 0x9d41f8863503ee 0xedc21a83c10f96 0x59c34986b700de) (w 0x63401686d902d2 0x2343e6402d8016 0xfc40fb839280df 0xd3c184409d84ea)) (q (w 0x2c60fe85a48147 0x30e01580c3033d 0x206040813701b1 0x1b6420688ef0fb9) (w 0x8cc3108539161e 0x1f32067cae7005a 0x1b6403780cf072a 0xbe423f82ce81ab))) (q (q (w 0x44c0ce85df0362 0x8cc2d386210cc2 0x1d0c131802d0f52 0x33c3e583d10056) (w 0x354110806f0d6e 0x35421e875a81ab 0x1b4238869281ab 0x1b6406a80e50f1a)) (q (w 0xf4401587430856 0x1bc35b80cf0f96 0xf44016838e81ab 0x1adc06a80cf0f96) (w 0x8c16d406f80de 0xa443a040218042 0xf7c26540238296 0x9a43df40cf95aa)))) (q (q (q (w 0x22340d5839681ab 0x124c10940d984d6 0xdcc1b4831104da 0x24f4494834f08ea) (w 0x180c1e282df121e 0x95c31880af0c1a 0x1d4425440eb889a 0x44e0068a0681f3)) (q (w 0x10e2090c7650061 0x1f443e187cb069e 0x114c0dd862c8283 0x5361ab87b48287) (w 0xcfa0a8c07503e9 0x118c47a4155893a 0x9f4124415b88c2 0x59e43687c282cb))) (q (q (w 0x15320b6c1d515cd 0xd944ac416f85fe 0x1420b9c8fd07f2 0xd74059418780ee) (w 0xae40f640b384ea 0x1a9a0cec2bf0586 0x235c1b141a1878e 0xb43ce41a5888a)) (q (w 0x1be037879c805b 0x50a0d5c9a7154d 0x594082414382ee 0x21b43ac41058322) (w 0x1d8204dc09b02cb 0x5de0c886a704a2 0xd63ac80350d09 0x1d820d7c1fd160d))))) (q (q (q (q (w 0x1d643ae86a700ce 0x6c6015806080cf 0x6e607488e10d59 0x1d8a0ddc1b50841) (w 0x6fe15486ed0536 0xa2c0ae8ac70551 0x82c255804d024a 0x13e0278898809b)) (q (w 0x1f120e1ca6f02b9 0x4bc0ae41c78322 0x92412d80dd0552 0xaaa097c20b13b2) (w 0x1d40fb815f0592 0x9142e3888f065e 0xac2cf41cd836e 0x75e0c8812e839f))) (q (q (w 0x5720f0c5ef106a 0xc040f080fd127e 0x12a20f1c2450ba6 0xb9c57141eb9152) (w 0x174c01581eb025e 0x288c41841ed848a 0x2144c641f19422 0xedc29680c303e7)) (q (w 0x2cc40f8822d0612 0x78e0f180508187 0x7b2061c5590186 0xc2a0f6c0dd01ea) (w 0x4bc084819109ae 0x37412285d303da 0x714028892b0ec6 0x30e01585590186)))) (q (q (q (w 0x6ac4d38ab705a5 0x14b418480731422 0x180c097818903e6 0x9142e980af0c4a) (w 0x30c2ac8763031a 0x6ae0e3812e8187 0x7b63b182450ba6 0x15640f680c300a1)) (q (w 0x7943b140c381fe 0x15640fe82ad0556 0x79612285910ba6 0x15640f281ed00a1) (w 0x1b450840c38186 0x79607a83e9079e 0x7c411683b70fd5 0x7940ae892b024a))) (q (q (w 0xc04057861b0c4a 0xf041dc41e58ab2 0x7940c681f98fb2 0x23bc00041e58ab2) (w 0x2bc31281f11062 0x49446686188403 0x374118810904b6 0x624100892b114e)) (q (w 0x91410585d3025e 0x582100c3010ec6 0x112c06e82038996 0x6241b786ad056a) (w 0x82c2e98655025e 0x6343b1824504ae 0x30c2ac81e50402 0x1faa0f2c5590f4a)))))))) (q (q (q (q (q (q (q (w 0x20c407e815d024a 0x186c0f8822d076e 0x96c31a4201815e 0x37407a823107d2) (w 0x189418082011256 0x15643b1820b015e 0x281c381848c8403 0x1ab422582118996)) (q (w 0x4bc0c48201031a 0x95c3b185d30caa 0x30c0f28559048a 0x128c51e84128403) (w 0x84c10087a48427 0x30e06181e50ab2 0x6640f580391441 0x189c05488708073))) (q (q (w 0x70a054c3890bde 0x9a41db80a901fa 0x2a6598811f1662 0x16e406e81250211) (w 0x14405480fd9256 0x2bc3018039009a 0x1bc12285910ba6 0xf0407580d48153)) (q (w 0x63406c845b0282 0x1954037802b0152 0x142054c0c304ae 0xd9429840d5809a) (w 0xb8a075c53902de 0x1964075851d02aa 0x198c0b982ef03b2 0x66447783b7070a)))) (q (q (q (w 0x1d543ae84770952 0x195405786250c06 0x3ae135863d04ae 0x2c2406b82d702d9) (w 0x2b040f840d7871a 0x23bc1db80d71422 0x2bc3128269069e 0x3f42fc40d79662)) (q (w 0x14459880d70002 0x16442e980eb009a 0x30c03780a9048a 0xc5c01081208003) (w 0x23bc1df82f30646 0x66416f892904b2 0x1d543ac875d0952 0xf1405786250c06))) (q (q (w 0xb92010c2570c62 0x57c0fb807500d2 0x42412d8125055a 0xe141df82f315c6) (w 0x9a41a7815b11de 0x174c05786250c06 0x364119864d048a 0x40c683c50042)) (q (w 0x1bc01580a90a72 0x606182570c62 0x27a40db804f14a5 0x1dc3cd862300a2) (w 0xac3cb87530df2 0x18f412b863100de 0x6061800104d6 0x2aea010c03901f1))))) (q (q (q (q (w 0x174c0a4812f0312 0x40108039848a 0x30c03780af0c06 0x288441b85ba8043) (w 0x2bc30185970742 0x13c04e8270809f 0x1d742548199076e 0x13e119864d00de)) (q (w 0xd0c03a89b702bd 0x12340f982d70a5a 0x13409780510312 0x2bc301814900de) (w 0x27612285910ba6 0x40618021009e 0x1d4c03b80d48003 0x9142e985910002))) (q (q (w 0x13f2000c0c300de 0x269c02a40218056 0x1d8c454829d085a 0x13e10c82a70742) (w 0xd1c19e80ad09fd 0x127c44c848f009e 0x6b4261802100a2 0xac18989b9096a)) (q (w 0x18c412285c700de 0x1d64135863d04ae 0x1d44148404f88ee 0x13e3ac804f031a) (w 0x1440c481fd03a5 0x1bc027804d025e 0x13e12285910ba6 0x7f401088c70655)))) (q (q (q (w 0x134094876280ab 0x1644027805500a2 0x13e03782450ba6 0x1a9c03bc8870dd9) (w 0x1d840c68751078e 0x7fc45040a98426 0x1bb416b88c703aa 0xac05483011382)) (q (w 0x52403789cd0222 0x295a027c04f0432 0x174c2c8804f009a 0x4061806f048a) (w 0x13e4438aa68003 0x121a054c00104f5 0x51c0f840ad8002 0xfa440d8819026e))) (q (q (w 0x23bc1db8a4500a6 0x1f4c057862504d2 0x2ea061c1f9031a 0x9d440d80f5001a) (w 0x26ac0f840bb961e 0xc241db80bb0102 0x2c3c029852d054e 0x284447787d28103)) (q (w 0x93205dc0af0c4a 0xedc1cf40d584ea 0xd3c34440d7854e 0x2040c680d500e6) (w 0x2bc31280bb161e 0x2b43d280ad0186 0x2060c881cc80e7 0x1bb455380ad80a2)))))) (q (q (q (q (q (w 0x22a05dc88700aa 0x269c00680ef0026 0x14e02983e91032 0x22e40d822f1031) (w 0x100404581e707d1 0x14c508822d076e 0xfa2029c0af0c4a 0x2bc312894f00c2)) (q (w 0x8b2030c2190056 0x14c0308a110066 0x732019c219090e 0x144029c763038e) (w 0x121c019821300aa 0x4054806f00e6 0x632019c1cf0003 0x4944c383290206))) (q (q (w 0x1b1c03a815f02c2 0x186c30983131336 0x1bc39980af0c06 0xac39d8a7f0e8a) (w 0x1a0c1e8847080c3 0xa74292842d0d4a 0xc4c55c86c70b66 0x4a43a480af0c36)) (q (w 0x1bc39d873300c2 0x1d2c01580010066 0x40d4802b0002 0xa7c35f40018056) (w 0x18601080508067 0x4ba039c0170115 0x16442e9804d13fe 0x221c039408b848a)))) (q (q (q (w 0x2b9c55e8ad080e7 0x30e04580348153 0x63406c80a9009d 0x18c4443815900e6) (w 0x612027c02b04ae 0x1f2a054c133050a 0x4740c481f50a76 0xcc4033812f02f6)) (q (w 0x180c22181a5076e 0x9142c885d3015e 0x434215804f0092 0x1ef206ac133068e) (w 0x352075c30b131e 0x124424f40a98152 0x22c3ae87590ec2 0x35612b86310056))) (q (q (w 0xc4c2038b250541 0x1d3c3ba8097034a 0x1b6204bc2c3058a 0x16c420382f10506) (w 0x64c1db8a5d0886 0x25c054818d06de 0x183402780d500a2 0x13e01580af0c36)) (q (w 0x171c0e6859507e5 0x297403340a9848a 0x1f2c36286b681df 0x1564027848681f3) (w 0x121a07ec001009f 0xf6c086844304ba 0x110a079c0f30b1a 0x88a088c3ef008a))))) (q (q (q (q (w 0x486257811d824a 0x4ce35380e502c9 0x5ec0c481511359 0x30c0288133025e) (w 0x3cc1a3818d01b2 0xac17b82670222 0x174c057860d0c06 0x156424382450b22)) (q (w 0x82c0d3818c8187 0x1d3c3b980a10eea 0x95c32a84870186 0x407e85390ab2) (w 0x1d6440b87608143 0x1b1433d40f38eba 0xb7c0838491060a 0xecc17d836281fb))) (q (q (w 0x3d41ee88cf088e 0x86c51f83ea820f 0x8cc326849104c6 0x7dc3ec87c5026f) (w 0x41c02480b9160e 0x714598811f0082 0x1d820a0c42b0056 0x51e097824704c6)) (q (w 0x37407a8049038e 0x50402881e31256 0x3d612285d30856 0xb7c07380e90095) (w 0x183430181650522 0x322025c0af0c36 0x5ec34d81f500ea 0x12c3b040c983e6)))) (q (q (q (w 0x9142c880c90dd6 0x95c32a845b031a 0xac4fe819f023e 0xc6c525404b8f8a) (w 0x3bc468817b09b2 0x164401581c50096 0x75c079404b848a 0x6343e2804b00a2)) (q (w 0x18c412285d301ea 0x284025c27b04ae 0x136426040c98002 0x6415d82c5017a) (w 0x3d615f800f002a 0x2a2064c0a10192 0x3f43ec40a98322 0x5060fd805081fb))) (q (q (w 0x11c01f82af0bed 0xfe08383dd1036 0x45409f8057014d 0x21417681fb01da) (w 0x15e5618b3915ea 0x113455e86ad0ec1 0x63401580d90f9a 0x2ab41a981d4814f)) (q (w 0x1f34083c7d30d36 0x15e01f818d00ae 0x6440e680c10c75 0x18c402b805101e6) (w 0x1f1401f818d04ae 0xc1db81a280af 0x2e452387d904c6 0xe21580490082))))))) (q (q (q (q (q (q (w 0x14400180a70f89 0x95c32a863101aa 0x4dc3ec400380ae 0x2e458381f70fa6) (w 0x29e21580570092 0x11c05380a900a1 0x34c22183b700ce 0xe3e280570006)) (q (w 0xac59c8a33149d 0x2b040e58a1c808f 0x285c07e8a4703ee 0x15c119864d008e) (w 0x2bc3068003031a 0xb7c07c80ad0056 0x63407780af0c1a 0xe3e280570006))) (q (q (w 0x28400080c90f06 0x854042801e808f 0x163412e8442803f 0x21e402f405787b6) (w 0xcd419684c080bf 0x7d402f841f088a 0x4cc097817b0312 0x7c0888057031a)) (q (w 0x2bc306802b038a 0x89412285910ba6 0x9d40a2855480bf 0xf6c021406787de) (w 0x24bc0338133031a 0x2bc3068215148e 0x15c01a818c8087 0x644097875d0086)))) (q (q (q (w 0x9142e9805f00a2 0x10e1ed80c4806b 0x3d43e2803504f5 0x2b0c02089e4806b) (w 0x2b9a00fc02b003e 0x64404581cd086e 0x19c3b1801f00a2 0xd410a8a47125e)) (q (w 0xb541a3816c803f 0x69c3e64041961e 0x195402b820b031a 0xd400f876304ae) (w 0x10616f804080bf 0x19e0af8a970409 0x19c03a81df0fa5 0x10c0c680410d36))) (q (q (w 0x180c00f811100be 0x7e3e28035015e 0x405080470f06 0x2ec07286a68083) (w 0x1ada023c75b0052 0x23402fc7cb026a 0x9142e980470102 0x121a023c9cd00a2)) (q (w 0x14402387590116 0xeac1db818d139a 0x10400085590732 0x8405687748143) (w 0x1d3c3b980bd0ab2 0x28400780150032 0xd6c45840a18082 0x81c1bc83d703d2))))) (q (q (q (q (w 0x2a6097827a814f 0x144056c19102ee 0x2a45a486848173 0x10741bc8425068e) (w 0x180c2e9818d0172 0x1ac0578245014e 0x1f1402a80510322 0x2840208001014f)) (q (w 0x263c37984588153 0x7343e640b98eb6 0x64402d818d0172 0xebc203805500a2) (w 0x306057861b083a 0x81c1b5882906f9 0x22c5758418818b 0x2c1c0f3805103ee))) (q (q (w 0x81c06980c5035e 0x22e01582450b8e 0x6440bb81cd00bd 0x14202fc2450ba6) (w 0x63402f80c980aa 0x17e3e280c10116 0x28402080010152 0x784040812c8117)) (q (w 0x8412280510ba6 0x643a78773017a 0x22c010c00f002a 0x4840c6408b8082) (w 0x101c022842904aa 0xd8420d806b04f6 0x1d62022c12900aa 0x2043e640a18172)))) (q (q (q (w 0x1440c680a101d6 0x2bc02a82550c36 0xd8420d84070852 0x84022c129008a) (w 0x8600080410116 0x63452e81a10ec1 0x1562ac87628083 0x2302045c17f02f1)) (q (w 0x8ac1f583210932 0xed43dc83b705ae 0x22c08f80c70762 0x5840ae892b00ea) (w 0x2b8c06e80e301be 0x4bc0b887d904c6 0xfc180804900aa 0x9142e985590856))) (q (q (w 0x12613d82330cc2 0xc0c41880f10405 0x9142e9812f0312 0x19540c686ad0896) (w 0xe42050c27b04ae 0x62410840a982f6 0x1d8c356812f0896 0x174c32a8049031a)) (q (w 0x156413d824504ae 0x2e60ed819a8093 0x14205ec19700a1 0x7bc02840898112) (w 0x31e0ed81c88183 0x142043c08700a1 0x26fc0284085810a 0x38e0ed89c081bf)))))) (q (q (q (q (q (w 0x142075c9fd00a1 0x76c57740ef9586 0x3d60ed872681e7 0x14207cc5b900a1) (w 0x287402840fd949e 0x47e57a8050822b 0x90a090c2d300a1 0x25e4028412d83b6)) (q (w 0x4d61bd80508267 0x14209bc1c100a1 0x2b0402841459652 0x5560ed82ca82a3) (w 0x48a0acc1db095d 0x225c028412383b6 0x5960e2805082b7 0x1420b6c5f300a1))) (q (q (w 0x44028416f936e 0x2c605880508023 0x6ca028c09700a1 0x63204bc00f002a) (w 0x3c453241738016 0x37405f80df0052 0x1a403a815f02c2 0xa64090402982e6)) (q (w 0x4d404280fd027e 0x2fe0158165023e 0x3a403e81050735 0x1154107845f0286) (w 0x64424b82570c62 0x174c0d582450ba6 0x25c0a2407d848a 0x1a40148075001e)))) (q (q (q (w 0x1f40b280bf0a5a 0x180c258802b0ec6 0x40b98559015e 0x20c2014c5590f8a) (w 0x1a63368a45159a 0x1c206fc1690dbd 0x91c54580dd1256 0x96c12285d3015a)) (q (w 0x2fc15688c70322 0xa4000817303fe 0x1f43f640718ab2 0x2b60b980af0c06) (w 0x324056807d0ea5 0x12c4000817300e2 0x15643e285590052 0x1c61b782b48053))) (q (q (w 0x194c092815d01ba 0x164413a82a90516 0x1d8c4cf820b048a 0x11cc05a407d82e6) (w 0x1e6c0b981df011e 0x1e7c345812f0d5a 0x1954301807d0ea6 0x91412b80af0ba6)) (q (w 0x2c405f827b0a5a 0x1564014800102e6 0xa40f6827a8053 0x2144d840298ab2) (w 0x42404d407d8282 0x57c0b0812501ba 0x3641a789ad00ea 0x61c0058a57090e))))) (q (q (q (q (w 0x40b980af0c06 0x1f2042c0290056 0x1f60a088c70656 0x3240b9806f020e) (w 0x2160008029010a 0x174c1c5804d0eb1 0x23e24382450b22 0x13406a80bb0081)) (q (w 0x121c12285910ba6 0x21404780528137 0x40b9802900de 0x2b340a888348053) (w 0x1d4c211809901d6 0x1afc0758a0680a7 0x1a6c356816b0896 0x95c32a800b0ab2))) (q (q (w 0x9142e9812f0312 0x1f4029827b02e6 0x21607f80010052 0xe62438a570071) (w 0x5b404580d1002d 0x22e0ce807d0396 0x1a6c09b806901bd 0x5cc274808b122e)) (q (w 0x61c03e80530072 0x295c0148001010a 0x1a400880f880d3 0x21403e80530072) (w 0x121a008c0010052 0x1f40298085013a 0x401480110426 0x2c3c06781208073)))) (q (q (q (w 0x1a6c0b486e080a7 0x1f4008803900a6 0x40058085030e 0x10344c740118052) (w 0x1a604980908073 0x6ea042c3c30295 0x39c0ae8157024a 0xb44084408f81ba)) (q (w 0x63c227862b011e 0x1d8c09786ad02e2 0x95c2e986550ab2 0x442378173048a) (w 0xa413d84b10002 0x5740928668811f 0x2460b980e101ba 0x164442d804d0ea2))) (q (q (w 0x2c122826b0ba6 0x4008808f00de 0x2663b18093890e 0x2c0ae86e902bd) (w 0x18f453584ba813b 0x2aea056c1b704d6 0x62401480ad0896 0x1bc0498099039a)) (q (w 0x44a056c011011e 0x7fc4cf40b195aa 0x86405888c7134e 0x624014800b015a) (w 0x1bc0498099039a 0x2d60008011011e 0x19b403481e70d35 0x1f6452280ad0432))))))))) (q (q (q (q (q (q (q (w 0x9142e38099016a 0x23c03781730126 0xcea034c0010022 0x16cc026809104ea) (w 0x174c037800b090e 0x9ac42d82450b22 0x4008808f00d2 0x201c37983828123)) (q (w 0xfc415481f70516 0x24e12285c704ea 0x1d8c0e681890161 0x1bc0058b0f0122) (w 0x4404780690052 0x9d417e40918002 0x1d7403281bf12f6 0xa4109800b0ea6))) (q (q (w 0x196048800100d2 0x1e94522897112f5 0x1340498487081e 0x174c2c8809100ca) (w 0x84c11982450c42 0x44047806f00d2 0x4601480010016 0xa622586ad0255)) (q (w 0xac00881190001 0x46147810e8003 0x42032c3c70d6d 0x100c066810b0632) (w 0x186c3dc8a710dc2 0x12c0004011815e 0x1564053404b8ab2 0x2352025c0010096)))) (q (q (q (w 0xa405081890996 0x16c0038763025e 0x9142e9802b075e 0x1242ac82570caa) (w 0x16e025800104f6 0xf8a034c8bb0181 0x3740848ae304c6 0x3140de830101ea)) (q (w 0x2584084408f8002 0x56401481250996 0x624034808f000e 0x16c02a80a9025e) (w 0x95c2e985910caa 0x12413d806b048a 0x126000802b0096 0x402280c30069))) (q (q (w 0x12e13a8972806b 0x15c58983750dd9 0x15ca02ac00107b6 0xef4106844312aa) (w 0xe8c038809505c2 0x1c1b780e50062 0x1bac3aa86a700aa 0x186c30680010056)) (q (w 0x2b1c1514055815e 0x16e1ed84430196 0x1c0b68029140d 0xa4265408f8056) (w 0xd4025821500ce 0xa601580070002 0x108407381b50371 0x56412d812515c6))))) (q (q (q (q (w 0x1c04780290a1e 0x4bc0c4817100b6 0x195402580550152 0x91412b85d30b22) (w 0x11bc2ac827b0426 0x40158049006a 0x2014c2090962 0x26c3de4035809e)) (q (w 0xe641db804714ae 0x2c0008029006a 0x142010c02102e6 0x1dd43b9808100c2) (w 0x186c01080970e9e 0x860008029015e 0x4014805f0005 0xe01087830042))) (q (q (w 0x20dc00380730d4d 0x62405e8329028e 0x5840b7812501ba 0xd4c510807502be) (w 0x186c301807d0d0a 0xac12285d3015e 0xa43ad83130006 0xf6408680408043)) (q (w 0x180c010852f0d0a 0xa43ad8001015e 0xa010c75d090e 0xd601481491576) (w 0x9142e9812f0312 0x862438021008f 0xeac24380770081 0x192020c0210002)))) (q (q (q (w 0x10402687cb011a 0xeac1cc8007076e 0x174c0108a57090e 0xac01482450b22) (w 0x295c01a40218002 0x121c097804d0312 0x174c010874f0eea 0x8601482450b22)) (q (w 0x10602380358ec6 0x1f32023c1510115 0xdc2024c0290042 0x101416c82e1098a) (w 0x29ac538833f096a 0xd4c22580a50f72 0x23643e985c90e26 0x18f4301803f000e))) (q (q (w 0x2bc30d869b148e 0x4015826b00fa 0x8841938180807f 0x126424d81d1131e) (w 0x1f643708a710e2a 0x1c4c182814d03ba 0x11143e983b7068e 0x285c0fb80d30886)) (q (w 0x12434d803f0496 0x193403e8047148e 0x2bc30d82330cc2 0xa401082450b22) (w 0xc02080350002 0x2aec22589a2807f 0x1240e68189036e 0x18f40018035007e)))))) (q (q (q (q (q (w 0x34c103403f84d6 0x1340c480688083 0x16442e980a9025e 0x62c0084047848a) (w 0x1f3452b81cd031e 0xfc1d7841d080e 0xd401480210002 0x1d438182ea8023)) (q (w 0x7dc27a88070916 0x4941c1828b0556 0x295c0e681590312 0x1240238041124a) (w 0x224c01a801100d6 0xa412285c7007e 0x4601080030002 0xae40ce80e314ad))) (q (q (w 0xc00882bf001e 0x44402a40038056 0x400182f7090e 0x1adc07280708023) (w 0xd60b68a068043 0x2a40c48021009a 0x1644008820b025e 0x15c12280070ba6)) (q (w 0x30c08884870292 0x4015802905ee 0x863b180118006 0x13405481890069) (w 0x9142e98591025e 0xc014814900ae 0xa43e640358002 0x1644026403f8022)))) (q (q (q (w 0x201a020c2450ba6 0x1d412285c700f6 0x104059804300ce 0x4400f821500fa) (w 0xfc01080010006 0x1f4c1a98a20808f 0x14c033869b00ea 0x405786030222)) (q (w 0xdb41458a5e8093 0x1240db8159024a 0x11c08880350086 0x4400f8021007e) (w 0x104a008c0030002 0x106a00fc4a3086e 0x4a4449801f024e 0x40148011008a))) (q (q (w 0x10402840118006 0x186c3ba874f090e 0x40148011015e 0x18200fc0110f06) (w 0x7c28987730102 0x4404b874f0eea 0x73c001c0290006 0x110c2038a7a8023)) (q (w 0x1d0c18386c7079a 0x2bc30d84870056 0x4001802b0e66 0xc015874b0022) (w 0xe203811c8003 0x24f2008c36f0505 0x23fc16f81670f16 0x860438160803f))))) (q (q (q (q (w 0x23fc49e82df0f15 0xd643686b48053 0x201fc55b0001 0x158400040418526) (w 0x11609e80008087 0x2023c1390001 0x4ec0004049850e 0x13614a80008097)) (q (w 0x2027c2890001 0x2144000405182a6 0x1564e3800080a7 0x202bc3f50001) (w 0xf4000405b8882 0x17e0ad8000807b 0x2030c34d0001 0x4040004037806e))) (q (q (w 0x60a7800080cb 0x1c01f8a5703f1 0xdbc120406780c2 0x1e74034c2df034e) (w 0x1954033873b0f36 0x10c00382570c12 0x11c567406780c2 0x3ac029802102ba)) (q (w 0x38435f80dd01de 0x1840038119010a 0x8421780108043 0x19c0168007007e) (w 0x1e6a008c0610086 0x182432a801100d2 0x19c016811904ae 0x14403080070086)))) (q (q (q (w 0x1e3401c86ce8023 0x4603180108043 0x17ba011c3c30045 0x514043802d90da) (w 0x37401a80ed00be 0x1834003802302ba 0xe60288061015e 0x37402880230069)) (q (w 0x1834044813302c6 0x18400380af0072 0xd652282228047 0x11c0928007007e) (w 0x8e02880610046 0x39c17a81170775 0x180c30d80e901ca 0x188c01881d50506))) (q (q (w 0xdbc148879d015e 0x1be43cb873b0086 0x8c028879b05be 0x18400380110a72) (w 0x1044d240118056 0x15c4d382cc8047 0x37401e8a470052 0x18408f815d06c6)) (q (w 0xc22388cf007e 0x2ab44a240038886 0x1c01f8003076e 0xe03080af0c1a) (w 0x111c0af83470155 0x10c057860300c2 0xe00180108053 0xc602488bb0229))))))) (q (q (q (q (q (w 0xa41db894d01c1 0x1c00880030062 0x1c52001c05100c2 0xac001803f00b6) (w 0xc03080368007 0x104501400380a2 0x10428a804e8023 0x574017898a8053)) (q (w 0xba401d403182be 0xe605c8a06806f 0xc4c5837702c5 0x1834019874a807b) (w 0xe2c3ce4033800e 0x126041815e8083 0x1e6a02bc0f30005 0x3da020c73b0082))) (q (q (w 0xda02fc00714ce 0x8201bc1030096 0x2bc30d821f0446 0x1fc05185f88043) (w 0x1b4000815f148a 0x18602d80128003 0x4609880110025 0x1894031c3e90f49)) (q (w 0x401e8011015e 0x4640d8003007e 0x1a2c18980790689 0x180c31281b107d2) (w 0x15c01f82d7015e 0x524015801101c6 0x206c021806f0006 0x601f80008023)))) (q (q (q (w 0xc240e3812d0f3d 0x2bc3128a4500b2 0x15e29682450b8e 0x15c026806102a9) (w 0xc01f8001007a 0x601580111036 0x27c03f89cb048d 0x5740af825b01ba)) (q (w 0xf601581ff055a 0x20cc23e89f90035 0x2bc301806f00c2 0x9142e98001007a) (w 0x18c00180110086 0x174c000803f007a 0x4405782450c4a 0x602a881b0006))) (q (q (w 0x4601f88cd1061 0x19401980d703f1 0x2bc01f80110a5a 0xf200dc02b000e) (w 0x9142e981490072 0xa01ec0030056 0x1560a4802b0072 0x210423e84590bdd)) (q (w 0x104030837e80af 0x6c01e805500ae 0x1c1198621007e 0x1bc001802b0002) (w 0xe4020401b8086 0xc01580070292 0x2bc00d80530066 0xac0218001007e))))) (q (q (q (q (w 0x2402480308003 0x1c52000c0030002 0x12c0228183007e 0xd441d340098002) (w 0x87c184803b05ae 0x2574021803f148a 0xac00180370206 0x40258047024a)) (q (w 0x10c01040098012 0x11c004803f148a 0x5a000c001024a 0xac04e805f00b6) (w 0x48a004c00b007e 0x5e0ae815f005e 0x38403083c102cd 0x5c2658041005a))) (q (q (w 0x2bc306800901da 0xac00180430292 0xbc06e81730016 0x26000815d02be) (w 0x2409280470069 0x60008173007e 0x28c4221835f0329 0x7c07083b7088e)) (q (w 0x183452382eb01c6 0x1341bb8007015e 0x5f401f80c7009e 0x3740158003119a) (w 0x40ae815f005e 0x4a004c0430292 0xbc4c5805d0052 0x24001815f02ba)))) (q (q (q (w 0xbc02980108013 0x2e004815f02ba 0x2c01180131315 0x5740af802f0012) (w 0x11441840038006 0x16c00640098096 0x2e001803f0012 0x9407084e71289)) (q (w 0x5d42038443076e 0x116c1b783290446 0x95c306861b0caa 0xe040158007015e) (w 0x291c09288d101f6 0x7400580470002 0xc04001803f0012 0x1e001803f0012))) (q (q (w 0xf9c06d80050235 0x3c40b08027016e 0x1c011803f0012 0xc02580470002) (w 0xe007800180a2 0x2002c0150001 0xfc41840018032 0x8003000a)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h31 h39 h45 h55 h59 h61 h62 h79 h80 h84 h86 h95 h96 h109 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have good : Claims4 f s2575207 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1231 u84 84) u86 86),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3684⟩,⟨Z329,(R (R Z1470 u31 31) u61 61),Z2630,Z3900⟩,⟨(R u79 Z555 79),(R u98 Z1829 98),Z2912,Z4005⟩,⟨(R u18 (R Z900 u2 2) 18),Z2117,Z3318,(R Z4101 u62 62)⟩⟩,⟨⟨(R u1 Z100 1),Z1288,(R Z2376 u109 109),Z3758⟩,⟨Z389,(R Z1551 u86 86),Z2673,Z3921⟩,⟨(R Z616 u80 80),(R u34 Z1911 34),Z2969,Z4025⟩,⟨(R u18 Z971 18),(R (R Z2191 u47 47) u59 59),Z3415,Z4138⟩⟩,⟨⟨(R Z164 u2 2),Z1355,(R (R Z2482 u111 111) u128 128),Z3809⟩,⟨(R u65 Z446 65),(R u34 (R Z1729 u2 2) 34),(R Z2749 u119 119),Z3941⟩,⟨Z671,(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z3094 u59 59),Z4044⟩,⟨Z1063,Z2229,Z3539,Z4155⟩⟩,⟨⟨(R u65 Z237 65),Z1403,(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨Z516,(R u39 Z1764 39),Z2872,(R Z3960 u62 62)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R Z2059 u103 103),(R u127 (R u125 Z3165 125) 127),Z4063⟩,⟨(R (R Z1153 u31 31) u55 55),Z2258,Z3602,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1247,(R u45 Z2330 45),Z3719⟩,⟨(R u79 Z343 79),(R Z1494 u95 95),(R Z2644 u123 123),Z3907⟩,⟨Z571,(R u98 Z1839 98),(R (R Z2934 u59 59) u61 61),Z4009⟩,⟨Z917,(R u98 Z2145 98),Z3328,Z4117⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1306 18),(R Z2380 u109 109),Z3765⟩,⟨(R Z401 u80 80),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2690,Z3926⟩,⟨(R u45 Z625 45),Z1929,Z2994,Z4029⟩,⟨(R u18 Z983 18),Z2200,Z3437,Z4143⟩⟩,⟨⟨Z194,(R (R Z1367 u31 31) u59 59),(R (R Z2487 u80 80) u128 128),Z3817⟩,⟨Z460,(R u98 Z1735 98),Z2769,Z3945⟩,⟨Z716,(R u39 Z2013 39),Z3113,Z4048⟩,⟨(R Z1072 u86 86),Z2235,Z3560,Z4159⟩⟩,⟨⟨Z261,Z1424,(R u98 (R u82 Z2583 82) 98),Z3868⟩,⟨Z532,Z1792,(R Z2881 u55 55),Z3984⟩,⟨Z792,Z2067,(R u125 Z3210 125),Z4085⟩,⟨Z1161,Z2265,Z3633,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1262,(R u45 Z2338 45),Z3725⟩,⟨Z362,(R (R Z1526 u32 32) u62 62),Z2652,Z3912⟩,⟨Z589,(R u39 Z1855 39),(R u125 Z2944 125),Z4014⟩,⟨Z935,(R u98 Z2157 98),Z3339,Z4121⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1323 82),Z2450,Z3787⟩,⟨Z406,(R u34 (R u1 Z1663 1) 34),Z2700,Z3932⟩,⟨(R u45 Z637 45),(R u98 Z1943 98),Z3007,(R Z4033 u62 62)⟩,⟨Z1027,(R (R Z2219 u111 111) u123 123),Z3488,Z4147⟩⟩,⟨⟨(R u1 Z211 1),(R Z1388 u95 95),Z2512,Z3830⟩,⟨Z491,(R u98 Z1740 98),Z2782,Z3952⟩,⟨(R Z720 u80 80),(R u39 Z2020 39),(R (R Z3120 u123 123) u128 128),Z4054⟩,⟨(R u18 Z1083 18),Z2242,Z3578,Z4163⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u96 Z1433 96),Z2597,Z3882⟩,⟨(R u79 Z543 79),(R u34 Z1801 34),Z2898,Z3991⟩,⟨(R u18 (R u1 Z833 1) 18),(R u45 Z2077 45),Z3222,Z4090⟩,⟨(R (R Z1179 u95 95) u119 119),Z2269,Z3641,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1282,Z2370,Z3738⟩,⟨Z382,(R u96 Z1538 96),Z2664,Z3916⟩,⟨Z607,(R u45 Z1872 45),(R u125 Z2957 125),Z4018⟩,⟨Z963,(R u98 Z2163 98),Z3380,Z4134⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1331 82),(R Z2458 u47 47),Z3799⟩,⟨(R u1 Z426 1),(R u98 (R u65 Z1689 65) 98),(R (R Z2724 u55 55) u61 61),Z3936⟩,⟨(R u79 Z647 79),(R u98 Z1950 98),Z3071,Z4039⟩,⟨Z1039,Z2224,Z3496,(R Z4151 u62 62)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1393 u95 95) u123 123),Z2538,Z3847⟩,⟨(R Z509 u66 66),(R u39 Z1751 39),(R Z2805 u86 86),Z3956⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2052,(R u127 (R u125 Z3152 125) 127),Z4059⟩,⟨(R u18 Z1094 18),Z2254,Z3593,(R Z4167 u62 62)⟩⟩,⟨⟨(R u39 Z310 39),Z1447,(R (R Z2619 u55 55) u59 59),Z3886⟩,⟨Z548,(R u34 Z1815 34),(R (R Z2907 u119 119) u128 128),Z3999⟩,⟨(R u82 (R u65 Z859 65) 82),Z2094,(R u63 Z3269 63),Z4097⟩,⟨Z1192,Z2275,Z3671,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1235,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3686⟩,⟨(R u79 Z331 79),(R (R Z1471 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3901⟩,⟨(R u79 Z556 79),(R u98 Z1836 98),Z2920,Z4006⟩,⟨(R u82 Z903 82),(R u34 Z2125 34),Z3323,(R Z4102 u62 62)⟩⟩,⟨⟨(R u1 Z101 1),(R u18 Z1297 18),(R Z2377 u109 109),Z3760⟩,⟨Z391,(R u96 Z1643 96),Z2678,Z3922⟩,⟨(R Z617 u80 80),(R u34 Z1916 34),(R Z2990 u62 62),Z4026⟩,⟨(R u18 Z972 18),(R (R Z2193 u47 47) u59 59),Z3427,Z4139⟩⟩,⟨⟨Z172,(R (R Z1363 u31 31) u59 59),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3810⟩,⟨(R u65 Z447 65),(R u98 Z1730 98),Z2753,Z3942⟩,⟨Z703,(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3096 u59 59),Z4045⟩,⟨Z1064,Z2230,Z3540,Z4156⟩⟩,⟨⟨(R u65 Z238 65),Z1404,(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨Z520,(R u39 Z1765 39),Z2873,Z3981⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z2060 u103 103),(R u125 (R Z3175 u109 109) 125),(R Z4064 u62 62)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2259,Z3613,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1248,(R u45 Z2331 45),Z3721⟩,⟨(R Z349 u103 103),Z1500,(R (R Z2645 u119 119) u123 123),Z3909⟩,⟨Z572,(R u98 Z1840 98),(R (R Z2935 u59 59) u61 61),Z4010⟩,⟨Z922,(R u98 Z2148 98),Z3333,Z4118⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1316 82),Z2435,Z3773⟩,⟨(R Z403 u80 80),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R Z2696 u84 84),Z3927⟩,⟨Z626,(R u98 Z1932 98),Z2995,Z4030⟩,⟨(R u18 Z985 18),Z2205,Z3439,Z4144⟩⟩,⟨⟨(R u1 Z205 1),Z1370,Z2488,Z3823⟩,⟨Z472,(R u98 Z1736 98),(R Z2778 u62 62),Z3947⟩,⟨Z717,(R u39 Z2015 39),Z3117,(R Z4049 u62 62)⟩,⟨(R Z1074 u86 86),Z2236,Z3574,Z4160⟩⟩,⟨⟨Z262,(R u96 Z1426 96),(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨(R Z534 u15 15),(R Z1794 u103 103),(R Z2883 u55 55),Z3985⟩,⟨Z795,(R u45 Z2070 45),(R u125 Z3211 125),Z4086⟩,⟨Z1167,Z2266,Z3635,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1264,Z2367,Z3733⟩,⟨Z373,(R u96 Z1527 96),Z2653,Z3913⟩,⟨Z590,(R u45 (R u39 Z1866 39) 45),(R u125 Z2945 125),(R Z4015 u62 62)⟩,⟨Z960,(R u98 Z2158 98),Z3341,Z4122⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1325 82),Z2451,Z3789⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1666 1) 34),Z2719,Z3933⟩,⟨(R u45 Z638 45),(R u98 Z1944 98),Z3015,Z4034⟩,⟨Z1032,(R (R Z2221 u111 111) u123 123),Z3491,Z4148⟩⟩,⟨⟨Z218,(R (R Z1389 u95 95) u123 123),Z2513,Z3835⟩,⟨Z492,(R u98 Z1742 98),Z2793,Z3953⟩,⟨(R Z721 u80 80),(R u39 Z2021 39),(R (R Z3122 u123 123) u128 128),Z4056⟩,⟨(R u18 Z1087 18),Z2249,Z3579,(R Z4164 u62 62)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1436,Z2598,Z3883⟩,⟨(R u79 Z544 79),(R u34 Z1802 34),Z2901,Z3992⟩,⟨(R u18 (R u1 Z836 1) 18),Z2080,Z3223,Z4092⟩,⟨(R (R Z1180 u95 95) u119 119),Z2270,Z3642,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1283,Z2371,Z3739⟩,⟨Z383,(R u96 Z1539 96),Z2665,(R Z3917 u62 62)⟩,⟨(R Z612 u80 80),(R (R Z1900 u103 103) u109 109),(R Z2962 u123 123),Z4020⟩,⟨(R Z964 u84 84),Z2166,Z3392,Z4135⟩⟩,⟨⟨Z146,(R u82 Z1332 82),(R Z2459 u47 47),Z3800⟩,⟨(R u65 Z434 65),(R u98 (R u65 Z1692 65) 98),(R (R Z2726 u55 55) u61 61),Z3937⟩,⟨(R u79 Z656 79),(R u39 Z1959 39),Z3085,Z4041⟩,⟨Z1043,Z2226,Z3521,(R Z4152 u62 62)⟩⟩,⟨⟨(R u65 Z231 65),Z1394,Z2539,Z3848⟩,⟨(R Z510 u66 66),(R u39 Z1752 39),Z2859,Z3957⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2054,(R u127 (R u125 Z3154 125) 127),Z4060⟩,⟨Z1129,Z2255,Z3594,Z1129⟩⟩,⟨⟨(R u39 Z316 39),Z1453,(R (R Z2620 u55 55) u59 59),Z3895⟩,⟨(R u79 Z550 79),(R u98 Z1826 98),(R (R Z2909 u119 119) u128 128),Z4000⟩,⟨(R u82 (R u65 Z862 65) 82),Z2106,(R u63 Z3270 63),Z4098⟩,⟨(R u96 Z1216 96),(R u45 Z2281 45),Z3680,(R u96 Z1216 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1236,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3688⟩,⟨(R u79 Z334 79),(R (R Z1473 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3902⟩,⟨(R u79 Z557 79),(R u98 Z1837 98),Z2922,Z4007⟩,⟨(R u82 Z914 82),(R u34 Z2128 34),Z3325,Z4115⟩⟩,⟨⟨(R u1 Z103 1),(R u18 Z1299 18),(R Z2378 u109 109),Z3762⟩,⟨Z398,(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2679,Z3923⟩,⟨Z618,(R u34 Z1917 34),(R Z2991 u62 62),Z4027⟩,⟨(R u18 Z974 18),(R (R Z2195 u47 47) u59 59),Z3428,(R Z4140 u62 62)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1364 u31 31) u59 59),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3813⟩,⟨(R u65 Z449 65),(R u98 Z1731 98),Z2756,Z3943⟩,⟨Z704,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3111,Z4046⟩,⟨Z1065,Z2231,Z3542,(R Z4157 u62 62)⟩⟩,⟨⟨Z249,(R Z1420 u32 32),(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨Z522,Z1770,Z2877,Z3982⟩,⟨Z788,Z2064,(R u125 Z3208 125),Z4081⟩,⟨(R (R Z1155 u31 31) u55 55),Z2261,Z3620,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1251,(R u45 Z2333 45),Z3722⟩,⟨Z353,Z1506,(R (R Z2646 u119 119) u123 123),Z3910⟩,⟨Z584,Z1852,(R (R Z2938 u59 59) u61 61),Z4011⟩,⟨Z926,(R u98 Z2152 98),Z3335,Z4119⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1319 82),Z2446,Z3774⟩,⟨(R Z404 u80 80),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R Z2697 u84 84),Z3929⟩,⟨(R u45 Z627 45),(R u98 Z1936 98),Z3003,Z4031⟩,⟨Z1023,(R (R Z2217 u111 111) u123 123),Z3469,Z4145⟩⟩,⟨⟨(R u1 Z206 1),Z1375,Z2499,Z3826⟩,⟨(R Z484 u2 2),(R u98 Z1737 98),(R Z2779 u62 62),Z3948⟩,⟨(R Z718 u80 80),(R u39 Z2016 39),(R (R Z3118 u123 123) u128 128),Z4051⟩,⟨Z1075,Z2240,Z3575,(R Z4161 u62 62)⟩⟩,⟨⟨(R Z273 u2 2),(R u96 Z1427 96),(R u98 (R u82 Z2587 82) 98),Z3880⟩,⟨(R u79 Z539 79),(R Z1795 u103 103),(R Z2884 u55 55),Z3986⟩,⟨(R (R Z801 u15 15) u32 32),Z2074,(R u125 Z3212 125),Z4088⟩,⟨(R Z1176 u95 95),Z2267,Z3637,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1265,Z2368,Z3735⟩,⟨Z377,(R u96 Z1529 96),Z2654,Z3914⟩,⟨Z599,(R u45 (R u39 Z1867 39) 45),(R u125 Z2955 125),(R Z4016 u62 62)⟩,⟨Z961,(R u98 Z2160 98),Z3353,(R Z4123 u62 62)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1328 82),Z2453,Z3794⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61),Z3934⟩,⟨(R u79 Z645 79),(R u98 Z1948 98),Z3016,Z4036⟩,⟨Z1037,(R (R Z2222 u111 111) u123 123),Z3493,Z4149⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1390 u95 95) u123 123),Z2525,Z3837⟩,⟨Z497,(R u98 (R Z1745 u66 66) 98),(R Z2802 u86 86),Z3954⟩,⟨(R Z723 u80 80),Z2031,(R Z3123 u128 128),Z4057⟩,⟨(R u18 Z1089 18),Z2250,Z3585,Z4165⟩⟩,⟨⟨Z300,(R u96 Z1439 96),(R (R Z2615 u55 55) u59 59),Z3884⟩,⟨(R u79 Z545 79),(R u34 Z1810 34),Z2904,Z3995⟩,⟨(R u18 (R u1 Z838 1) 18),(R u45 Z2083 45),(R Z3229 u128 128),Z4094⟩,⟨(R (R Z1181 u95 95) u119 119),Z2271,Z3644,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,Z1285,Z2374,Z3741⟩,⟨Z385,(R u96 Z1542 96),Z2670,Z3918⟩,⟨(R Z613 u80 80),Z1905,Z2965,Z4021⟩,⟨(R Z966 u84 84),Z2170,Z3395,Z4136⟩⟩,⟨⟨Z158,(R u82 Z1334 82),(R Z2460 u47 47),Z3803⟩,⟨(R u65 Z437 65),(R u98 (R u65 Z1694 65) 98),(R u125 Z2731 125),Z3938⟩,⟨(R u79 Z658 79),(R u39 Z1965 39),Z3086,Z4042⟩,⟨Z1044,Z2227,Z3536,Z4153⟩⟩,⟨⟨(R u65 Z232 65),Z1398,Z2541,Z3849⟩,⟨Z512,Z1755,Z2870,Z3958⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2055,(R u127 (R u125 Z3161 125) 127),Z4061⟩,⟨Z1141,Z2256,Z3595,Z1141⟩⟩,⟨⟨(R u39 Z319 39),Z1464,Z2623,Z3896⟩,⟨(R u79 Z551 79),(R u98 Z1827 98),(R (R Z2910 u119 119) u128 128),Z4003⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2112 u109 109),(R u63 Z3272 63),Z4099⟩,⟨(R u96 Z1217 96),(R u45 Z2294 45),Z3682,(R u96 Z1217 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1245,Z2329,Z3718⟩,⟨(R u79 Z340 79),(R u125 Z1493 125),(R Z2643 u119 119),Z3905⟩,⟨Z562,(R u98 Z1838 98),(R (R Z2933 u59 59) u61 61),Z4008⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86),(R u34 Z2134 34),Z3327,Z4116⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1303 18),(R Z2379 u109 109),Z3763⟩,⟨(R Z400 u80 80),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2681,Z3924⟩,⟨Z624,(R u34 Z1922 34),Z2992,Z4028⟩,⟨(R u18 Z981 18),(R (R Z2196 u47 47) u59 59),Z3432,Z4142⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1366 u31 31) u59 59),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3816⟩,⟨(R u65 Z450 65),(R u98 Z1732 98),Z2757,Z3944⟩,⟨Z707,Z2011,Z3112,Z4047⟩,⟨(R Z1070 u86 86),Z2233,Z3543,Z4158⟩⟩,⟨⟨Z255,(R u96 Z1421 96),(R u98 (R u82 Z2577 82) 98),Z3866⟩,⟨Z528,Z1780,(R Z2880 u55 55),Z3983⟩,⟨Z790,(R u45 Z2065 45),(R u125 Z3209 125),Z4082⟩,⟨Z1158,Z2262,Z3632,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1260,(R u45 Z2336 45),Z3724⟩,⟨Z361,Z1508,Z2647,Z3911⟩,⟨Z588,(R u45 (R u39 Z1854 39) 45),(R u125 Z2943 125),Z4012⟩,⟨Z934,(R u98 Z2154 98),Z3337,Z4120⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1322 82),Z2448,Z3786⟩,⟨(R Z405 u80 80),Z1659,(R Z2699 u84 84),Z3931⟩,⟨(R u45 Z628 45),(R u98 Z1942 98),Z3004,Z4032⟩,⟨Z1025,(R Z2218 u111 111),Z3471,Z4146⟩⟩,⟨⟨(R u1 Z207 1),Z1381,Z2511,Z3829⟩,⟨Z486,(R u98 Z1739 98),Z2781,Z3950⟩,⟨(R Z719 u80 80),(R u39 Z2019 39),(R (R Z3119 u123 123) u128 128),Z4052⟩,⟨(R u18 Z1081 18),Z2241,Z3577,Z4162⟩⟩,⟨⟨Z275,(R u96 Z1432 96),Z2594,Z3881⟩,⟨Z542,Z1799,Z2897,Z3990⟩,⟨Z830,(R u45 Z2076 45),(R u125 Z3213 125),Z4089⟩,⟨(R (R Z1177 u95 95) u119 119),Z2268,Z3639,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1277,Z2369,Z3737⟩,⟨Z378,(R u96 Z1530 96),Z2656,Z3915⟩,⟨Z601,(R u39 Z1868 39),(R u125 Z2956 125),Z4017⟩,⟨Z962,(R u98 Z2161 98),Z3368,Z4133⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1329 82),(R Z2456 u47 47),Z3795⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61),Z3935⟩,⟨(R u79 Z646 79),(R u98 Z1949 98),Z3017,Z4037⟩,⟨Z1038,Z2223,Z3495,Z4150⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1392 u95 95) u123 123),Z2537,Z3842⟩,⟨Z504,Z1746,(R Z2804 u86 86),Z3955⟩,⟨(R u79 Z761 79),Z2051,(R u127 (R u125 Z3151 125) 127),Z4058⟩,⟨(R u18 Z1093 18),Z2252,Z3591,(R Z4166 u62 62)⟩⟩,⟨⟨(R u39 Z307 39),(R Z1444 u84 84),(R (R Z2616 u55 55) u59 59),Z3885⟩,⟨Z547,(R u34 Z1811 34),(R (R Z2906 u119 119) u128 128),Z3996⟩,⟨(R u18 (R u1 Z840 1) 18),Z2093,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4096⟩,⟨Z1182,Z2273,Z3651,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1286,Z2375,Z3756⟩,⟨Z386,Z1545,Z2671,Z3920⟩,⟨(R Z614 u80 80),(R u34 Z1910 34),Z2968,Z4023⟩,⟨(R Z967 u84 84),Z2179,Z3399,Z4137⟩⟩,⟨⟨Z159,Z1341,Z2472,Z3806⟩,⟨(R u65 Z443 65),(R u98 (R u65 Z1695 65) 98),(R u125 Z2744 125),(R Z3939 u62 62)⟩,⟨(R Z669 u109 109),(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z3092 u59 59),Z4043⟩,⟨Z1046,Z2228,Z3538,Z4154⟩⟩,⟨⟨(R u65 Z233 65),Z1402,(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨Z515,(R u39 Z1763 39),Z2871,Z3959⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2057,(R u127 (R u125 Z3163 125) 127),Z4062⟩,⟨(R (R Z1151 u31 31) u55 55),Z2257,Z3596,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z1469 u31 31) u61 61),Z2624,Z3899⟩,⟨Z554,(R u98 Z1828 98),(R Z2911 u128 128),Z4004⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2115 u109 109),Z3317,Z4100⟩,⟨(R u96 Z1228 96),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3683,(R u96 Z1228 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
