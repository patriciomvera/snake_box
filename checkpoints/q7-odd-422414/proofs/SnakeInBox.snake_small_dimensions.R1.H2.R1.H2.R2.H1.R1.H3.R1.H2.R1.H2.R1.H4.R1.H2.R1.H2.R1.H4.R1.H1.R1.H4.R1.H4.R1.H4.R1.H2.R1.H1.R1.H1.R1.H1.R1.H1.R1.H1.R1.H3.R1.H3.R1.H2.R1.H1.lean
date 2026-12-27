import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2573744 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 25841409253391) (lf 999917878962176150) (lf 3424531)) (node (lf 96216999387275) (lf 133603213598867) (lf 1013431976714764448) (lf 3318163)) (node (lf 1253401) (lf 16980123829) (lf 68726792478765) (lf 133050571571216)) (node (lf 56628003266567) (lf 15906611405) (lf 13724918087124272185396) (lf 136352327729216))) (node (node (lf 13355835527) (lf 35737416622121) (lf 123709622509781) (lf 3309861)) (node (lf 792721505079361672) (lf 31339772796967) (lf 128108608643239) (lf 3178861)) (node (lf 1946378251) (lf 178126521466952) (lf 1135037413930401964) (lf 138548666662936)) (node (lf 3825606697) (lf 7584096329) (lf 66528305946681) (lf 2064508))) (node (node (lf 1006739467) (lf 132504104607919) (lf 9150593986187843240136) (lf 3506487)) (node (lf 14161240211) (lf 66524279136309) (lf 66528037642281) (lf 3375481)) (node (lf 1812127759) (lf 14430036103) (lf 7584161841) (lf 123156980039726)) (node (lf 58827026554891) (lf 133055135768722) (lf 16980549853) (lf 136355548954736))) (node (node (lf 24740957921293) (lf 63225610018867) (lf 139103322218653) (lf 3178821)) (node (lf 3691175955) (lf 172627285393450) (lf 59930565173291) (lf 3441023)) (node (lf 864779649611399312) (lf 1663051) (lf 134706483716275) (lf 138550679928886)) (node (lf 1417261) (lf 16443416725) (lf 8657838145) (lf 1417261)))) (node (node (node (lf 9799024774) (lf 1360112928808026126) (lf 53332287348821) (lf 3391773)) (node (lf 11745239183) (lf 1089973376486105234) (lf 63229100089443) (lf 3514795)) (node (lf 88520954929301) (lf 16980025501) (lf 139104396091627) (lf 95667712540696)) (node (lf 127005338443943) (lf 14966939791) (lf 136905641320661) (lf 126458199326806))) (node (node (lf 7305658333200028598407) (lf 62125695688721) (lf 136904298930391) (lf 3408175)) (node (lf 5570224147) (lf 1396146674501828630) (lf 1071984270166999238) (lf 3375473)) (node (lf 10404224881745549475850) (lf 14228750536) (lf 1974511) (lf 117658213859356)) (node (lf 11342766217) (lf 1513262256455483408) (lf 13872528070709319761976) (lf 133055940280416))) (node (node (lf 2885902347) (lf 132503030833297) (lf 1810525) (lf 3391803)) (node (lf 86321931657363) (lf 66524279136297) (lf 132506789404841) (lf 3473785)) (node (lf 157236471185422) (lf 1646665) (lf 1085498367919587504) (lf 133052584837166)) (node (lf 102816082665643) (lf 7852433491) (lf 25636634718) (lf 138555109113976))) (node (node (lf 112711552835723) (lf 63225878470707) (lf 1135028616360984732) (lf 3342661)) (node (lf 5838921751) (lf 12550824107) (lf 1630361895557480490) (lf 83572547584016)) (node (lf 1008911880453030032) (lf 15772246155) (lf 134156727894194) (lf 126456320278586)) (node (lf 1417387) (lf 12617996333166656897094) (lf 3227907) (lf 1417387)))) (node (node (node (lf 4764917767) (lf 1071953480082866342) (lf 53332287348761) (lf 3440927)) (node (lf 1187857) (lf 7852204085) (lf 16242262243) (lf 3424615)) (node (lf 119307280507017) (lf 1135012671294636188) (lf 139104127639725) (lf 117657945423896)) (node (lf 127005875364007) (lf 122059348295822) (lf 139104933028053) (lf 136353804124246))) (node (node (lf 92919001325703) (lf 91880723694654925561987088) (lf 136903762043033) (lf 3522863)) (node (lf 10134659219) (lf 100617260679318) (lf 1071983720075411622) (lf 3482023)) (node (lf 102264984453258) (lf 1468220762355195910) (lf 16040943791) (lf 128653330300956)) (node (lf 15637749897) (lf 63227757748243) (lf 16712106200) (lf 131956831289446))) (node (node (lf 13624254603) (lf 132504104607889) (lf 53332555702301) (lf 3522875)) (node (lf 954862087519248530) (lf 66524279119897) (lf 136905372803241) (lf 3375485)) (node (lf 123705863938201) (lf 729161) (lf 1990771) (lf 105565330604086)) (node (lf 129205167038635) (lf 14832804051) (lf 8658067569) (lf 129205167038635))) (node (node (lf 918828892453707914) (lf 11289920815357093109778) (lf 15101321431) (lf 3162451)) (node (lf 118209782161559) (lf 12953542813) (lf 1071986469458690218) (lf 102264245534736)) (node (lf 1482925) (lf 7315497035) (lf 2007157) (lf 136351925076026)) (node (lf 15906250925) (lf 122610110882003) (lf 3416479) (lf 15906250925)))) (node (node (node (lf 11208302727) (lf 1450033) (lf 66526426865689) (lf 3178789)) (node (lf 720655664502898824) (lf 1482901) (lf 1612345848116068390) (lf 3342697)) (node (lf 972865490711134344) (lf 175930450911280) (lf 132507057627309) (lf 128653061865496)) (node (lf 1035923583082487942) (lf 1071978770662473870) (lf 1135041812513849524) (lf 1917034))) (node (node (lf 900803498022609030) (lf 106114751783081) (lf 136904298930377) (lf 3359031)) (node (lf 10403111059) (lf 12282282134) (lf 62129454243881) (lf 3277173)) (node (lf 86322065875085) (lf 13490512007) (lf 1974385) (lf 138548935098396)) (node (lf 58827026571307) (lf 118211795902611) (lf 1711438235534524524) (lf 131957099724906))) (node (node (lf 11476885643) (lf 8855301943827497287824) (lf 139103322218709) (lf 3473729)) (node (lf 1677910023) (lf 94300641405253634983526424) (lf 1080992019110232232) (lf 3539325)) (node (lf 106113677861009) (lf 15638012103) (lf 1666395641519816754) (lf 126456051843126)) (node (lf 129205167022219) (lf 16443449557) (lf 8658034785) (lf 129205167022219))) (node (node (lf 1140973575) (lf 133603213615283) (lf 6510321753) (lf 3490135)) (node (lf 963853893275631750) (lf 12550774941) (lf 1941613) (lf 123154966773776)) (node (lf 56628003282983) (lf 7315628109) (lf 68727329415253) (lf 126456722931776)) (node (lf 1433647) (lf 119311441649815) (lf 3547567) (lf 1433647))))) (node (node (node (node (lf 1138823) (lf 1360113478899417126) (lf 999917878962077846) (lf 3424537)) (node (lf 9731956875) (lf 837769598330101906) (lf 123709958095008) (lf 3375457)) (node (lf 31337759301641) (lf 12953428125) (lf 68727060930637) (lf 136349106503696)) (node (lf 56628540137479) (lf 14832738445) (lf 13724936101522781667380) (lf 138551351017536))) (node (node (lf 11208417415) (lf 62125695688745) (lf 136903762043093) (lf 3326245)) (node (lf 1204243) (lf 31339772698647) (lf 131407277777063) (lf 3244397)) (node (lf 3959660571) (lf 1679561) (lf 1135039063399170220) (lf 100066027552796)) (node (lf 7046832169) (lf 6510157841) (lf 13872528070710125199448) (lf 126458870415456))) (node (node (lf 1812062219) (lf 132503030849681) (lf 8265118743802991411352) (lf 3522871)) (node (lf 14161436819) (lf 35737953558569) (lf 13282160193960348811304) (lf 3408249)) (node (lf 1288081172219478030) (lf 15503777927) (lf 13577380161132188991536) (lf 126455514972206)) (node (lf 58827831861259) (lf 133055269986450) (lf 16980484317) (lf 138554572243056))) (node (node (lf 86321394720907) (lf 63225878454323) (lf 139103053717661) (lf 3195205)) (node (lf 5838659603) (lf 172627285393434) (lf 1630362445917470794) (lf 3473791)) (node (lf 1008894837687255184) (lf 15772262603) (lf 134706483585203) (lf 117660227125306)) (node (lf 3288703019) (lf 1761367) (lf 3162371) (lf 3288703019)))) (node (node (node (lf 1105927) (lf 97318524510351) (lf 66526426882133) (lf 3490077)) (node (lf 11745222795) (lf 1482805) (lf 133606435250403) (lf 3539297)) (node (lf 84122774184073) (lf 16979959965) (lf 132507057873101) (lf 100065759117336)) (node (lf 100616656707719) (lf 14966907023) (lf 136905641320629) (lf 128657222615126))) (node (node (lf 13745036271623) (lf 62126769446957) (lf 123709622509721) (lf 3440943)) (node (lf 3422773267) (lf 1396146674501730326) (lf 1071984270166999206) (lf 3408241)) (node (lf 102814874558611) (lf 1630279) (lf 16175194287) (lf 1277980)) (node (lf 15637749927) (lf 1728595) (lf 136905641238745) (lf 136354475212896))) (node (node (lf 5033385995) (lf 106114751733905) (lf 68725987057749) (lf 3440955)) (node (lf 99516071190675) (lf 66524279136281) (lf 136904835915977) (lf 3539321)) (node (lf 1288081172219478030) (lf 598087) (lf 132507124990128) (lf 136351119769646)) (node (lf 96218878664843) (lf 7852499029) (lf 1958111) (lf 96218878664843))) (node (node (lf 95118293082253) (lf 63225610002451) (lf 1826911) (lf 3211591)) (node (lf 100615582834835) (lf 102816283967642) (lf 131407411962027) (lf 85771570872336)) (node (lf 160532187676712) (lf 128656552321162) (lf 134156727763122) (lf 128655343566906)) (node (lf 15906218155) (lf 12617996333166656897046) (lf 3293443) (lf 15906218155)))) (node (node (node (lf 4765048839) (lf 1071953480082866318) (lf 66526426882121) (lf 3473695)) (node (lf 3288473615) (lf 1482931) (lf 57731273482279) (lf 3457383)) (node (lf 720660063086346376) (lf 1581121) (lf 130307900154029) (lf 1245208)) (node (lf 127005338427527) (lf 130855441318030) (lf 139104933028021) (lf 138552827412566))) (node (node (lf 92919001391241) (lf 106114751783085) (lf 136904298930389) (lf 3244337)) (node (lf 10403094675) (lf 12282380454) (lf 1908841) (lf 3359091)) (node (lf 1286173) (lf 1468229558448218118) (lf 1958119) (lf 131951865233436)) (node (lf 1044931881915957384) (lf 1522263958689046546) (lf 16712007896) (lf 133056342933606))) (node (node (lf 10403045515) (lf 8855301943827497320616) (lf 68725987057693) (lf 3350935)) (node (lf 1237015) (lf 66524816023593) (lf 132506789159081) (lf 3391869)) (node (lf 106113677893777) (lf 860233) (lf 64329148424243) (lf 117659958689846)) (node (lf 102816082649227) (lf 16443416787) (lf 8658067553) (lf 102816082649227))) (node (node (lf 1171471) (lf 102816619602099) (lf 1843423) (lf 3342675)) (node (lf 118209782145171) (lf 16980123835) (lf 1071986469458493610) (lf 105562780467216)) (node (lf 12081004712) (lf 761933) (lf 68727597867123) (lf 138550948364346)) (node (lf 1417357) (lf 119311441748167) (lf 3449251) (lf 1417357)))) (node (node (node (lf 13355786375) (lf 35737416622125) (lf 53332287234073) (lf 3195173)) (node (lf 792713258540826760) (lf 2007221) (lf 1612345298024710182) (lf 3359083)) (node (lf 972865490711117960) (lf 1441222253865271344) (lf 139104127393965) (lf 131951596797976)) (node (lf 1035927981128999046) (lf 7584096333) (lf 1135043461982617780) (lf 1966192))) (node (node (lf 900812294115631238) (lf 97318524493969) (lf 123709622395033) (lf 3408183)) (node (lf 12013723795) (lf 100617260679318) (lf 66527500755017) (lf 3309941)) (node (lf 14832378013) (lf 127008023060679) (lf 70926084186217) (lf 100067235512366)) (node (lf 58827831877675) (lf 133604958691475) (lf 1711438235534524508) (lf 136355146301546))) (node (node (lf 13624369291) (lf 8855301943827363070096) (lf 123709890928797) (lf 3506497)) (node (lf 3691192343) (lf 1531963) (lf 1117020816129196200) (lf 3359103)) (node (lf 123705863905425) (lf 13490512009) (lf 1666395641519685682) (lf 128655075131446)) (node (lf 1053944579064430763) (lf 14564368533) (lf 8658034753) (lf 1053944579064430763))) (node (node (lf 3154255887) (lf 102816619585683) (lf 12987084341976450695256) (lf 3539287)) (node (lf 963870386017198226) (lf 16980074669) (lf 68727060930667) (lf 126453501706256)) (node (lf 56628540153895) (lf 14832738507) (lf 68727329415221) (lf 128655746220096)) (node (lf 26941189349415) (lf 122609976631447) (lf 3383707) (lf 26941189349415))))) (node (node (node (node (lf 1204359) (lf 1360113478899417102) (lf 999917328870719638) (lf 3244315)) (node (lf 96216999387271) (lf 1089973376620331187) (lf 123709958062240) (lf 3408225)) (node (lf 10330573028832560988180) (lf 16980123821) (lf 68727060930605) (lf 138548129792016)) (node (lf 100617059377319) (lf 15906480269) (lf 13724936103172250435636) (lf 1753174))) (node (node (lf 13355901063) (lf 35737416622097) (lf 119311441764505) (lf 3244331)) (node (lf 1543675923) (lf 30239992635415) (lf 128108608413863) (lf 3342701)) (node (lf 3959644179) (lf 1745097) (lf 16175194347) (lf 102265050841116)) (node (lf 7046897705) (lf 7583899665) (lf 13872528070710125199416) (lf 128657893703776))) (node (node (lf 2885804043) (lf 106114751766673) (lf 9150562459341049888920) (lf 3211577)) (node (lf 15944596496403) (lf 35737953558553) (lf 13282196226605859799080) (lf 3424633)) (node (lf 157236471218198) (lf 127008023044231) (lf 132507057856689) (lf 128654538260526)) (node (lf 10994736874783114616842) (lf 5973385299) (lf 139104597410012) (lf 136355683172466))) (node (node (lf 112709673787531) (lf 63225475784723) (lf 139103053652125) (lf 3227973)) (node (lf 3691175943) (lf 172627285327898) (lf 1630362445917470762) (lf 3506559)) (node (lf 1008911880453062808) (lf 13758980235) (lf 133605898215603) (lf 1523770)) (node (lf 7315267629) (lf 48934106587207) (lf 3187075) (lf 7315267629)))) (node (node (node (lf 1543626759) (lf 97318524477583) (lf 53332287348809) (lf 3359007)) (node (lf 11745222791) (lf 3825639475) (lf 15705358563) (lf 3359079)) (node (lf 119307280507029) (lf 1135012671697354924) (lf 132507057873069) (lf 102264782405656)) (node (lf 127005875314855) (lf 16040648847) (lf 139104664576213) (lf 131955757547606))) (node (node (lf 40133852274697) (lf 62126769446953) (lf 136903762043081) (lf 3457327)) (node (lf 5570256915) (lf 1396146124410372118) (lf 1044962122311188646) (lf 3441009)) (node (lf 102814874558603) (lf 56630687899719) (lf 16040943847) (lf 123155772080156)) (node (lf 11879653513) (lf 63227757764691) (lf 136905574121688) (lf 138553498501216))) (node (node (lf 9597722763) (lf 132504104607913) (lf 53332555767837) (lf 3473723)) (node (lf 99516339658901) (lf 35737953542169) (lf 136904835915945) (lf 3187075)) (node (lf 88521223381137) (lf 5973286983) (lf 132507124957360) (lf 138550143057966)) (node (lf 129204361732267) (lf 7852433429) (lf 1949918) (lf 129204361732267))) (node (node (lf 112710479126669) (lf 11289668611578937106450) (lf 794719) (lf 3342663)) (node (lf 118207768879251) (lf 12953542837) (lf 129207851638955) (lf 95667175669776)) (node (lf 1417385) (lf 1679437) (lf 1099011914909499570) (lf 131953878499386)) (node (lf 1450157) (lf 12617996333166656798742) (lf 3326211) (lf 1450157)))) (node (node (node (lf 9597689991) (lf 1071953480082833550) (lf 66526426882073) (lf 3490079)) (node (lf 10035244958226898321416) (lf 12148170901) (lf 1612345848116297798) (lf 3178857)) (node (lf 972865490711134356) (lf 1441222253865271344) (lf 139104396091597) (lf 123155503644696)) (node (lf 127005875298439) (lf 130856783528078) (lf 136905641074869) (lf 1835104))) (node (node (lf 110511187435657) (lf 97318524526737) (lf 123709622493337) (lf 3162419)) (node (lf 12013707411) (lf 12282380438) (lf 66528037642343) (lf 3391859)) (node (lf 1279072873654468628) (lf 14430052551) (lf 16040911023) (lf 133051376877596)) (node (lf 1400875) (lf 1522279351851835410) (lf 2072701) (lf 136354877866086))) (node (node (lf 11476787339) (lf 8855234388183685070992) (lf 68725718491165) (lf 3375425)) (node (lf 1677910035) (lf 66524816023577) (lf 136904835670185) (lf 3416479)) (node (lf 123705863938193) (lf 7047159881) (lf 63228563054643) (lf 1490998)) (node (lf 129205167055019) (lf 14295916693) (lf 8658067521) (lf 129205167055019))) (node (node (lf 1140973579) (lf 100617462112403) (lf 1827031) (lf 3359063)) (node (lf 118209782145159) (lf 12550840477) (lf 1062978719843958954) (lf 117657408552976)) (node (lf 1368103) (lf 893005) (lf 66528306159701) (lf 1572928)) (node (lf 1941677) (lf 119311441748119) (lf 3482023) (lf 1941677)))) (node (node (node (lf 10134610055) (lf 26941189365777) (lf 66526963769369) (lf 3227941)) (node (lf 792721505079378060) (lf 16443154581) (lf 131407277777123) (lf 3391851)) (node (lf 1269787) (lf 12953460897) (lf 1135039063399415980) (lf 133051108442136)) (node (lf 1384489) (lf 6510190609) (lf 2039929) (lf 1982578))) (node (node (lf 900812294652502150) (lf 132503030849705) (lf 136904298930329) (lf 3424567)) (node (lf 14161207443) (lf 35737953558581) (lf 66527500754985) (lf 3342709)) (node (lf 14832345237) (lf 118210990497927) (lf 62129722695729) (lf 105564793733166)) (node (lf 32438747488267) (lf 133605092909203) (lf 1711438235534458972) (lf 138554169589866))) (node (node (lf 13624500363) (lf 1466419) (lf 139103322218701) (lf 3522881)) (node (lf 5838675991) (lf 32439015923739) (lf 1117024664621220008) (lf 3383707)) (node (lf 123708011454617) (lf 15638143177) (lf 1666395090623021106) (lf 131953610063926)) (node (lf 1053937981860438154) (lf 16443482325) (lf 8657969249) (lf 1053937981860438154))) (node (node (lf 3154239499) (lf 133603213631667) (lf 123709890961569) (lf 3244381)) (node (lf 963870386017198214) (lf 16980074653) (lf 62129722712109) (lf 128652524994576)) (node (lf 30239724199943) (lf 15906480331) (lf 68727597867093) (lf 131954281152576)) (node (lf 26941189349391) (lf 118211661586583) (lf 3375377) (lf 26941189349391))))) (node (node (node (node (lf 1204363) (lf 1360113478899384334) (lf 1777753) (lf 3326235)) (node (lf 9731956871) (lf 1089971177462849682) (lf 1859683) (lf 3490145)) (node (lf 10330573028832560988168) (lf 16980123805) (lf 13429788193594314162220) (lf 85772107743256)) (node (lf 96218610196615) (lf 1062970472097464460) (lf 139104933028083) (lf 123159664394326))) (node (node (lf 13356032135) (lf 62126769446959) (lf 123709622509769) (lf 3309867)) (node (lf 3422740499) (lf 1396146674501828646) (lf 131407143526567) (lf 3285391)) (node (lf 3959644171) (lf 1745101) (lf 16175194343) (lf 105563585773596)) (node (lf 11879653543) (lf 7584096273) (lf 13872528070710125068344) (lf 131956428636256))) (node (node (lf 5033287691) (lf 132504104607917) (lf 9150593986187708924056) (lf 3359035)) (node (lf 46731190542357) (lf 66524816023607) (lf 136905372803303) (lf 3449251)) (node (lf 157236471218190) (lf 1035945575462789254) (lf 132507124990184) (lf 131953073193006)) (node (lf 10994736881380184383498) (lf 6241820755) (lf 1056863) (lf 138554706460786))) (node (node (lf 112710479093899) (lf 32439284424723) (lf 1008927826794610844) (lf 3293509)) (node (lf 5838659591) (lf 1414162721943142426) (lf 1630362445917274154) (lf 3539327)) (node (lf 1008911880453062800) (lf 129206375243915) (lf 134156727894226) (lf 123157785346106)) (node (lf 11879686315) (lf 48934106587159) (lf 3195139) (lf 11879686315)))) (node (node (node (lf 4764852231) (lf 792729753094504590) (lf 66526963769431) (lf 3408159)) (node (lf 783705509597364358) (lf 7852171315) (lf 16242229475) (lf 3408231)) (node (lf 119307817394327) (lf 1135009372759752860) (lf 139104127639757) (lf 105563317338136)) (node (lf 100617059360903) (lf 130856783528134) (lf 139104664576181) (lf 133055269191766))) (node (node (lf 84122371432583) (lf 62126769446929) (lf 119311441666201) (lf 3506479)) (node (lf 82814444134824463330082835) (lf 100617327796375) (lf 1071984270166769830) (lf 3457393)) (node (lf 85772310036618) (lf 56630687883271) (lf 1958123) (lf 126454307012636)) (node (lf 15637815465) (lf 63227623530515) (lf 16712106216) (lf 128658296356966))) (node (node (lf 10403029131) (lf 132503030800529) (lf 68725987057741) (lf 3506491)) (node (lf 954862087250813074) (lf 66524816023605) (lf 136905372803273) (lf 3219847)) (node (lf 106113677893785) (lf 7047028807) (lf 132506990739632) (lf 102266795671606)) (node (lf 102815948431499) (lf 14564368595) (lf 8658067577) (lf 102815948431499))) (node (node (lf 774704907479523466) (lf 11289920813158069854226) (lf 778327) (lf 3244369)) (node (lf 100615582834823) (lf 12953542829) (lf 1071986469458690250) (lf 100065222246416)) (node (lf 1482921) (lf 6241755211) (lf 133605831098546) (lf 133053390143546)) (node (lf 11879686285) (lf 12617996332616565440534) (lf 3350935) (lf 11879686285)))) (node (node (node (lf 10134560903) (lf 1071952929991475342) (lf 53332287332377) (lf 3522847)) (node (lf 6493974569610265067656) (lf 16443154611) (lf 1612345848116297766) (lf 3309929)) (node (lf 972861642219094152) (lf 175930450911288) (lf 139104396091565) (lf 126454038577176)) (node (lf 819750800968704134) (lf 130856783495310) (lf 1117027414004367540) (lf 1884262))) (node (node (lf 110512261177481) (lf 132503030849709) (lf 136903762026649) (lf 3309875)) (node (lf 14161191059) (lf 100617260679318) (lf 62129454243913) (lf 3424627)) (node (lf 1279072873654468620) (lf 15503794375) (lf 1958063) (lf 136349911810076)) (node (lf 32438747504683) (lf 133605092925651) (lf 14020102025498824900700) (lf 138553901154406))) (node (node (lf 13624270987) (lf 8855301943827497320592) (lf 12839492372788570325020) (lf 3440961)) (node (lf 30238247673875) (lf 66524279021593) (lf 1117024664621465800) (lf 3441021)) (node (lf 123708011454621) (lf 14564270279) (lf 1666395641519816786) (lf 123157516910646)) (node (lf 129204361715851) (lf 14832836821) (lf 8658034801) (lf 129204361715851))) (node (node (lf 25839664226315) (lf 133602945179827) (lf 1843297) (lf 3424599)) (node (lf 819738705199775878) (lf 16980074677) (lf 1071985919098699946) (lf 1179664)) (node (lf 30239724216359) (lf 630797) (lf 66528306159669) (lf 123158187999296)) (node (lf 15906218125) (lf 122610110881943) (lf 3514795) (lf 15906218125)))) (node (node (node (lf 11208351879) (lf 62125695688749) (lf 66526426767385) (lf 3260709)) (node (lf 792721505079378056) (lf 1499191) (lf 128108608643271) (lf 3457387)) (node (lf 1946378259) (lf 12953452704) (lf 1080994218401956012) (lf 136349643374616)) (node (lf 3825541159) (lf 7583932433) (lf 66528306077753) (lf 2031736))) (node (node (lf 1138699) (lf 106114751783057) (lf 136903761928345) (lf 3473719)) (node (lf 12013756563) (lf 31339772813337) (lf 66528037642313) (lf 3252619)) (node (lf 8117288054694580748428) (lf 15503909063) (lf 70926084186161) (lf 1425454)) (node (lf 58827831894059) (lf 117661972979858) (lf 16980549869) (lf 133057014022256))) (node (node (lf 15944059559947) (lf 32439284441139) (lf 123709890863261) (lf 3547567)) (node (lf 47832447000599) (lf 1414162721943142426) (lf 1925227) (lf 3408255)) (node (lf 123708011454609) (lf 14564270217) (lf 134706483716307) (lf 136351656640566)) (node (lf 1053944578930204810) (lf 14832803989) (lf 8657969217) (lf 1053944578930204810))) (node (node (lf 3154239495) (lf 133602945163411) (lf 123709958095064) (lf 3293533)) (node (lf 963870385950048390) (lf 12953493661) (lf 68726792478797) (lf 131951059927056)) (node (lf 56628540203047) (lf 13758980237) (lf 68727597867061) (lf 133053792796736)) (node (lf 26941189316623) (lf 999917878962176198) (lf 3490065) (lf 26941189316623))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d0637c82290e81 0x1cf6114822f0e79 0x1cf437682270de5 0x1a3636e868c8ddb) (w 0x1954306c6dd0c19 0x1f2e363862a8e7b 0x1541ca47cd8d22 0x1f4620e87168f9f)) (q (w 0x19723e9c6dd0ca9 0x1f443d1465d8bf2 0x17dc32d47d18f6a 0x1b123eac6150636) (w 0x1f6632b87d78d8e 0x1ab636286c70d59 0xca2362c01d072d 0x12d42d1442f885e))) (q (q (w 0x1f7630686828fb7 0x1f7e2fd86db0b91 0x1a0c3f0c6dd0db5 0x1a3436047e38b92) (w 0x1f9625a87db092a 0x18823f3c6dd0c8d 0xc840b586670d02 0x1fae2fa86928fd3)) (q (w 0x1f8436047ed8936 0x1fbe3ed85c90fc3 0xe3a3f8c32b071d 0x6ac26e47f3867e) (w 0x1fd61d386fc89bb 0x1fde36d86dd0d51 0xca23fcc057072d 0x17e430b47fb86ca)))) (q (q (q (w 0x1ff604383968c2f 0x85a2ffc6890bfd 0x5fc10147ff83aa 0x200e13e82b49003) (w 0x2016077818f0571 0x1722403c2270635 0x18542fb86e58dca 0x18b435886129013)) (q (w 0x1cc19583969017 0x203e07582b4901b 0x1d72408c0d30569 0x1e52409c7b1031a) (w 0x6fc102481588da 0x20661408008902f 0x206e3c2833f0f2d 0x9bc30c86cd0c69))) (q (q (w 0xb1c153426f82d6 0x173c2bf85b88c6b 0x88c2608542903b 0x207e40581468983) (w 0x81a410c7e70ca9 0x5443bb48238c56 0x14242a34825829e 0x20a635f8664904f)) (q (w 0x522415c4310b65 0x1a12416c3190e7a 0x1a1a417c6d30daa 0x20c632d86878d12) (w 0x18f2419c24d063d 0x1b5432448358be6 0x1eb241cc60f106f 0x17843ba483b8baa))))) (q (q (q (q (w 0x4b4004483d8f2a 0x7b4187412b8256 0x1b842e4483f863e 0xca422e84828dc3) (w 0x11cc242843b086a 0x117422c83289083 0x1096212842e88b3 0x18e2217c5f50c59)) (q (w 0x211632a88438dba 0x184433bc6c70ced 0x1b7433a484787da 0x212641a86108ceb) (w 0x1b8a425c0b901fd 0x21362e4862d0d62 0x17e4318484f840e 0x21460c882ba8c63))) (q (q (w 0x1d5c3a9840f0ebd 0x215636a86d290a7 0x16c22fbc5f70c29 0x6ac0b946158862) (w 0x1914367861a90af 0x8e40b9464582d6 0x8cc0b9485985da 0x2176330832090b7)) (q (w 0x17be0b585ef0c45 0x216a311c5870b61 0x162c42b485b8472 0xc6242fc5b10b66) (w 0x75427948619062 0x219629b85cc90c7 0xb8c433c8370c75 0x161c2b44869855a)))) (q (q (q (w 0x21b624584f090d7 0x11fa437c4730b99 0x131c3e1487188b2 0xcfc1cb48738f6e) (w 0x1d3412087c290eb 0x174c2e787aa90ef 0x175c2ee87aa90f3 0x1ddc2ec878090f7)) (q (w 0x17842ed87aa90fb 0x1324257487d90fa 0x17643af487f8312 0x1f2c31e48818eae) (w 0xa6c0d781728f97 0x220e0f685b10b66 0x220a442c37b0905 0x220e0ae831f087a))) (q (q (w 0xa641ef813d01a1 0xe3c1bd8328827b 0x184c0a443df8906 0xaca316c62d0bea) (w 0x211c0a448878526 0x2c6058813c9113 0x4f60c8888710b5 0x85a445c46f0f09)) (q (w 0xd1c02e888d8322 0x22c29b8397072a 0xc643e986da911f 0x7ac10847d38b92) (w 0x1262448c2370a96 0x1f540a44893896a 0xb6632282d88fab 0x342322c4890f49)))))) (q (q (q (q (q (w 0x17643da4295852a 0x74c10948958f46 0x18b410348978116 0x226e40481489133) (w 0x21ec3d385d90f81 0x227613d82b490f7 0xd742a6489f81d6 0x228e2fa86ae9143)) (q (w 0x22960f481f509e5 0x1b0434dc6dd0d35 0x22a61a18396914f 0xb92455c4b30a99) (w 0x1b1c35b48ad837e 0x22be2ac864b0d6f 0x152a359c6dd0d65 0xd041cb48b189f2))) (q (q (w 0x22d61d386f69167 0x1b042d448b78f36 0x22ee1d3878c9173 0x1b0a45ec025072d) (w 0x22fe2d285b710aa 0xb8a460c655062d 0x1f2c10448c39042 0x231636685e28f97)) (q (w 0x231e0b580010c32 0x1ad2464c1b90382 0x1b5434748cb8daa 0xf6c06848cd8d6a) (w 0x23461af803a919f 0x178e2f285e30001 0xab22f2c8550d55 0x219e13482e110ce)))) (q (q (q (w 0x18a2469c1e703bd 0x235e32488d58daa 0x236616282c70e3d 0xc3a410c82105c9) (w 0x1d2a46dc16d02de 0x194246ec771037e 0x15cc2dd45f98bf2 0x237e0bf849a8ca3)) (q (w 0xc6a470c7e70da1 0x12d445c48e3858e 0x239625a85a89173 0x1962473c50909e1) (w 0x196618d86af0bea 0x1c6a357c5090b89 0x22ec37a48e9874e 0x23ae19a838e9177))) (q (q (w 0x211618b88450551 0x1be235ac8d50d69 0x1ac434f48ed80f6 0x1712477c64d0d63) (w 0x7b410948f18536 0x69c10948f383d2 0x23de13482e291eb 0x23be27388ef05c9)) (q (w 0x18ec47cc6d50d39 0x23f62fc82e091f7 0x19c234ec8d50d39 0xd7c05046718d9a) (w 0x1d1c11286fe8d9b 0x23fe0fc822711ab 0x239246ac6ed11a9 0x13ec2de48e58b8e))))) (q (q (q (q (w 0x240e12e82b49203 0xca2482c2cb0f01 0x101420083350842 0x242619a8402920f) (w 0x1b1c348490b884e 0x1fce29987f28d23 0x243601180270809 0xe42487c3d70651)) (q (w 0x96a488c01f004e 0x13842a1425b82e2 0x136a270c203092e 0x244e2a3854b035e) (w 0x24561ec835f0651 0x245e21084270651 0x101248cc5290b99 0x10e4194491b8682))) (q (q (w 0x247e1e88328923b 0x150c101849309c9 0x17d435486290d3e 0x192432685fb0be2) (w 0x171c27d82e50c8e 0x5b412b4493837e 0x1a44411425784b2 0x1de4244877a84b3)) (q (w 0x191e235847e8be3 0x16b2324c8430d51 0x138234fc4b30ae2 0x17d4354862b0d26) (w 0x18f431f85fb0be6 0xb2c25a82ab0c72 0x16ca270c17f0b8e 0x14a41c745f3835e)))) (q (q (q (w 0x17ee21782048beb 0xc8400088c50cc1 0x314016802b0c73 0xae0828107018e) (w 0xb629a85310919 0x31e12f8267118d 0x4162e0829b0b35 0xca41ec851f0b89)) (q (w 0x14bc442836a820f 0x99e25985ae84bf 0xc7a31ec27d05d5 0xf642e2466183da) (w 0xde01b83288d27 0x208e2e985e10f05 0x159a430c86108f5 0x230c18c488587ba))) (q (q (w 0x231603d86ee9187 0xe0c04d473b8e76 0x21b6296886c9243 0x248e23780dd0289) (w 0xad2492c27d0add 0x57c241427584ea 0x17243f085a6924f 0x11ea494c5730fc3)) (q (w 0x20e4172492b8fc6 0x24be0918923125b 0x522498c4290801 0xc5a424c2a91092) (w 0xe0429049338baa 0x24de1268548926b 0x17d249cc4fb09c5 0xd6c01e493b88e6))))))) (q (q (q (q (q (q (w 0x131c2a6401b8036 0x19ba49ec5cb06b7 0xea61d483211052 0x10d621d84350651) (w 0x24d2337c4331239 0x20a62a6854703e2 0xf248ec1230289 0x56050809d002a)) (q (w 0x28623a833f0809 0x23d629b88f5042d 0x24fe1b1850f09dd 0x5124a0c36909ed) (w 0xd1c1c948099012 0x211c0a2494388ea 0x76431e484781d2 0x63426484aa928b))) (q (q (w 0x252620e847a928f 0x6624a5c24b063d 0x172c1c9494d834e 0x1b7e36f85c88727) (w 0x16e24a7c6d30daa 0x172436d86dd0da2 0x254e039889a92a3 0x1b4c36a868508f5)) (q (w 0x2556229892a8da7 0xae24a7c94f0b6d 0x19a419049578316 0x256629785cc8cd3) (w 0x19e24adc15d1081 0x56c24246798d12 0x257e2fc86e692bb 0x24ca4b0c5c905ce)))) (q (q (q (w 0x190a4b1c68b0cba 0xaa437386438cbe 0x37c165865f8b92 0xffc012840081bf) (w 0xe54010838e92cb 0x11fa4b3c52f0043 0x101c1ff4969880e 0xe3c010834692d7)) (q (w 0x16c4203847a92db 0x172436d86dd0d06 0x1b762e589428db7 0x11fa4a1c4290b61) (w 0x8c0cc496f8852 0x25ce15982b512e3 0x25c2371c6e30b91 0x25c615982b502de))) (q (q (w 0x5124bac47312b1 0x1fdc2e4497781d2 0x25e623a89588fef 0x12524bdc5710b61) (w 0x1044495497d896a 0x260605e82b492ff 0x16ca4c1c52d0b99 0x9dc2b44985899a)) (q (w 0x199419049878b16 0x26261a184b08ccb 0x137625484dd0961 0x25b24c5c5870b89) (w 0xca44c6c52f06c6 0x26460d584d8931f 0x16ea4c9c0ef0569 0x9dc2b549958ae2))))) (q (q (q (q (w 0x199c19049978b16 0x15bc14b859a8ccf 0x14942e649998ace 0x267620385b09337) (w 0x17224cfc4370b61 0xf5c2d8495f92be 0x268e33785b09343 0xb8a4b1c96308f5)) (q (w 0xf5c242495f92be 0x11642e249a58906 0x26a6239847e934f 0xffa4d5c3630651) (w 0x131c2a349ad867e 0x26c60ba8496935f 0x26ce15a80230565 0x1fca14ac0b50529))) (q (q (w 0xc4c46a47f388ea 0x4161ee810491ab 0x1f6a4b7c47112dd 0x14dc44b47db8bae) (w 0x246e23a891a912f 0x82485c4711215 0x3bc4ab49b588e6 0x13062eb84c092af)) (q (w 0x12123f2c5d70fc9 0x14a444849b788e6 0x97e2e5825e9123 0xf7a430c5e110c1) (w 0xc8c1ef49b988e6 0x26ee2ea87d287bf 0x22f5c5eb0001 0x179c00045ed8bda)))) (q (q (q (w 0x62f480008bcf 0x5aa057c601015d 0x186c0b545e98c32 0x186630e816a8c03) (w 0x5aa30dc61f02d5 0x198c190416b8c42 0x172637385c88643 0x180a304c6d50c11)) (q (w 0x1b1c05746038d8e 0x182e344860a815f 0x18022f3c6cf0bcd 0x1b3c19046018d9e) (w 0x635f80008643 0x199230cc6bf0c31 0x1a9c30d461d8d7e 0x187e340867e8c37))) (q (q (w 0x199a2f5c6810bd5 0x194c30346218d02 0x17b632985ec8c0f 0x25da329c5291369) (w 0xc447466388de 0x199e23889068ccb 0xb8a33fc37b08fd 0x136c2a64681906e)) (q (w 0x136e29081f102da 0x12342b346899226 0x1afe47085b88d4f 0x120a15dc01f0575) (w 0x112424146c788be 0xefc06185688d9f 0x1b9e29489128dab 0x12f43f4488f8a2a)))))) (q (q (q (q (q (w 0x7a40ee49078976 0x3044dac2eb12ef 0x1f7c32a49bd800e 0x1f7c36885ba937f) (w 0x270e2f586369383 0x183a4e2c12305c5 0x145448946818d02 0x22161e88884938f)) (q (w 0x27262b483d30add 0xdaa4e5c5270b99 0xe5c1c789cd80ae 0x274629985cc939f) (w 0x151c2a681f10a41 0x147e0fa851e8a43 0x52407380e30bd9 0x274e1b0839481c7))) (q (q (w 0x120a4eac0bd077d 0x16e24ebc45f02aa 0x26fc18d45e58bca 0xc6c3ec85a893b3) (w 0x276e0d382b28fb3 0x10124bbc9770c79 0x11cc4e849dd868a 0x2786238891893bf)) (q (w 0x16f24dfc9bf062d 0x11ac48c49e39162 0xc1a3839693cb 0x156a4f3c36b00ae) (w 0x97440849e984ba 0x27b6310869693d7 0x27be33d865d062d 0x12243ed88a71271)))) (q (q (q (w 0x20341f648a78ae6 0x141428187e8901b 0xc7c0f682548a07 0x24e62c885b08a0b) (w 0xcca4f8c0dd1135 0x512199c5ed0cda 0x147c2e249f3823a 0x260606189808a3f)) (q (w 0x10122cbc29b0b2d 0x165c2e249f58656 0x118c23283288b2f 0x1a962f786a488c7) (w 0x165c349c3d70d25 0x27e627d85b693ef 0x100c1ff80bd0781 0x16a4148858293f7))) (q (q (w 0x16341db85668b07 0x160e2c185a28b1b 0xed24fec58f0ad1 0xfa61f483ed0152) (w 0x19f630e867d08ad 0x2624ffc251063d 0x14944134a0186fe 0x277607a89dc904f)) (q (w 0xdbe1bc836f09c5 0x27e2369c6d30b75 0x25c42cd49f98ae6 0x280e229847a92e3) (w 0xa1a1a2c3450805 0xca2502c2eb0526 0xd74413433d867a 0x282632a831a940f))))) (q (q (q (q (w 0x26f22d0c5a10b75 0x15cc4e049bd8186 0x464058811a9383 0xc9419d89fa8163) (w 0x282e23884848677 0x712506c27d0565 0x65a0e2c6190c4a 0x189625584a9004e)) (q (w 0xca2507c50b09dd 0x108c1944a11899e 0x132c2544423885a 0xd1607a83449427) (w 0x285621f84370651 0x16ba50bc5990b61 0x14b42474a198b26 0x1b8435b85569437))) (q (q (w 0x287e2598498943b 0xa6c2cc45ad8b5a 0x288e26885b29443 0x11fa512c0330231) (w 0xdec4b74a278892 0x13640b785989453 0x28b62c585b09457 0x15aa517c0db0289)) (q (w 0x159a518c58b04f2 0x9f44b946d58daa 0x28d61b1838e9467 0x100a3f8c3610fe1) (w 0x16ca362c3410d8a 0x131c0cc4a378966 0xa3c2c24a3989a2 0x152a147c5570aba)))) (q (q (q (w 0x16ca51dc50d0492 0x4840714a3d86b2 0x143c2cb40e3828e 0xcd44fd45978652) (w 0x1f3c27b4a3f864a 0x283a3e7c52f06d2 0x19aa507c52f06c6 0xc040b943218642)) (q (w 0x17ba521c3051483 0x125a115c22b045a 0x5220bdc4bd02f6 0xcac24a422d81d2) (w 0x243e1bd890e948b 0xe52523c4b3095d 0x3cc2004a4986d2 0x16242b34a4b877a))) (q (q (w 0x151a527c3b7149b 0xc8c4c64a5186fa 0x294e26385b2931b 0x142450386930651) (w 0x1fcc4e683968d27 0xc9c22049cd867e 0xcd44e74a558646 0x136e1be84da94af)) (q (w 0x148252cc2930505 0x136c4894a5194a2 0x24de264893689b7 0x247a52dc28105d5) (w 0x188435d491f86f6 0x6541a184ae94bb 0x29861e783c094bf 0x11d420180bd1359)))))))) (q (q (q (q (q (q (q (w 0xd7426e4a63867e 0x28640b94a658952 0x14cc19b8a1294cf 0x65e0d38196866f) (w 0x19542d485410635 0x150637087df0fae 0xffa509c339072d 0x22e2534c335077a)) (q (w 0x4ec23448b98fbe 0x165e22c859694d7 0x273a536c25d0565 0x14a41918357140e) (w 0x29be2c985b0940f 0x290a538c4d11485 0x9345334a73849a 0x16fc2d74a67848e))) (q (q (w 0x299e5388a670a9e 0x1214241843908b1 0x212606d884894e3 0x166253ac5f905c9) (w 0x29e62d78a7787b2 0x1b4a53dc29b0b5d 0xe6c33446d388a6 0x8c05e800894fb)) (q (w 0x2a061a0840294ff 0x258a541c42b0805 0x114c430496388a6 0x2a1e16a875e950b) (w 0x17b2544c1d505d5 0xc5a545c125024e 0xa442dd4a8d859e 0x8842f44a8f862e)))) (q (q (q (w 0x208418c4a918436 0x117c22d83289043 0xc5a549c47f08b7 0x8840b542cd859a) (w 0xa4c1754a958436 0x7c1068196952f 0xf641e78566832f 0x2160428214841b)) (q (w 0xefa54cc08b0731 0x66c10b4a9b879e 0x11d42e64a9d91ea 0x8544698216953f) (w 0x222606e888891a7 0x2752550c1890955 0x29742c149d5879e 0x29762f086e48b07))) (q (q (w 0x26404e81ad0035 0x2a8e17f81728037 0x12d43ec4aa58606 0x6ac0cd47d9844e) (w 0x2aa60418008954f 0x162c2b44aab810e 0x6241084aad84f2 0x2ac61768172955f)) (q (w 0x7b42a54ab385de 0x2ade29b8396956b 0x238645688e11201 0x2ae61a080870721) (w 0x17323fec3410ff9 0x5d41034abb88d6 0x16cc51585b0957b 0x233646685569457))))) (q (q (q (q (w 0x100a55ec6311579 0x152a53fc3ff14fe 0x7ec2724abf846e 0x1fac3588543092e) (w 0x16ca560c5c71146 0xa4c1884ac38846 0x2ec0044ac583da 0x2b260c882b8958f)) (q (w 0xe5419f805d1539 0xb92565c537072e 0x6fc3d24acd91ae 0x2b464ac87a4959f) (w 0xd0448d83cf0805 0x2b3e567876695a7 0x27a454c5331151 0x235c1704ad5849e))) (q (q (w 0x2b5e19f84b091af 0x5e60c08179118d 0x1bc256cc4890aad 0x14bc5244adb8452) (w 0x17962f285429493 0x16cc2d884b30ae2 0xc86190833095bb 0x80a56fc8cb0ab5)) (q (w 0x9a41534ae18c62 0x2b961f9839695c7 0x148a510c5c11441 0x235c1044ae783ea) (w 0xb840ba8a6c91af 0x29b631885f90406 0x284a574c17f0f45 0xd641cb4aeb8a52)))) (q (q (q (w 0x12aa1acc5290a42 0x12243cc4521898e 0x2bbe27d85b895db 0x231a578c357068d) (w 0x156202fc05f00c2 0x133c2a340618912 0x13d4174828295e7 0x143c2e2837b0526)) (q (w 0xca41ae85ae95eb 0x15a42b380c315ea 0x161c2d8820d0b0e 0x13c41be84f695eb) (w 0x18b6316820895ef 0x8342e683f10da9 0x21341044af98ace 0x2be62978af8909b))) (q (q (w 0x1d5a427c17f109d 0x3a41f54ae995d2 0x2bf6235895895f7 0x2bfe3b681230e65) (w 0x2c06292850d09e1 0x13c257ccaf90b61 0x1722573caf715ce 0xe9c3bb48fd91fa)) (q (w 0x2c162958abe9607 0xbaa583c52b0421 0xd0c0144b0983d2 0x2c0e58186f28687) (w 0x234a585c3d1077d 0x2c12586c217039a 0x14442784b0f8a2e 0x1c1a288c531039a)))))) (q (q (q (q (q (w 0x1c4a588c737083a 0x1532589c79f083a 0xee41944b158a52 0x14b629684ae8773) (w 0x2c5e39584530f41 0x2c6638285730e01 0x1d6258dc5730f39 0x233c0894b1d8912)) (q (w 0x8cc42c48cf8232 0x1ffe29887fe90b3 0x11a258fc1d509ed 0x1e52590c323064a) (w 0x2c842414b23962e 0x2160c38084964b 0x2c9e00e80230429 0xae41598ac70b96))) (q (q (w 0x2cae0e68b009653 0x16bc2d8835d1321 0xc944c885b2965b 0xf66596859907b2) (w 0x172c0f581f10421 0x85402a81de965f 0x2cce25a85429663 0x15842474b35844e)) (q (w 0x2a0e2388a82966f 0x152626385270a91 0x246259cc4d10a99 0x233424a4b3b88e6) (w 0x2cf60df84e4919b 0x4c259fc4cd0955 0xe4c1c84b4180b6 0xe4e0fa8ab48723)))) (q (q (q (w 0x21e43d685d90f91 0x208c41d877690f3 0x14a429984d89047 0x12243f686e29077) (w 0x1dc420a870c8fdb 0x2d0e0fa854a956b 0x2d1620784150e29 0x2d1438f84110f55)) (q (w 0x1e1c20e8710968b 0x2d2611c831e968f 0xa5c2b180c30511 0x2d145a387909697) (w 0x2d3614b82b2968f 0x16c42008b4b0569 0x223629a888c969f 0x8425a8c48d0add))) (q (q (w 0x2ec1444b5380aa 0x17325aac2b90566 0x22c5654b578a62 0x2d4e5a982149597) (w 0x8525acc4350909 0xd625adc1af0356 0x28f41ff43598646 0x23a647486e8947b)) (q (w 0x1c25aec24702e5 0x48c3914b5f80a2 0x16562ca832896c3 0x46a5acc45f16b1) (w 0x222a5b1ca15019a 0xfd44ea4b6587c6 0x28861ee8a2093ab 0x26ba431c53110c5))))) (q (q (q (q (w 0x5644a549af8a4e 0x24de293893696cf 0xc624d6c4751359 0x149c43f4b698baa) (w 0x28d62978a3490ff 0x1ff2475c47511d5 0x11d455c47fd88ea 0x2b4e23a8ad29573)) (q (w 0x2402328c5cf0ca1 0x11bc57d49018ba2 0x2abe29a8aae95f7 0x1b1256bc53315ad) (w 0x11d451f46c588ea 0x2a362e78a8c947f 0x2972116c46f0459 0x175c59a4a5d88da))) (q (q (w 0x28f62168a3c966b 0x27321efc32707bd 0x14dc54e49cd88ea 0x2b2e0018aca953b) (w 0x21d2470c5d111c1 0x175c3f7487588ea 0x24a62e789288fdf 0x2a3a4c7c473131d)) (q (w 0x174c3694a8f8baa 0x222623788888da7 0x25425b5c52b0b99 0x174456e49518b9e) (w 0x3ec00280fc95bb 0x3f629488ea81f7 0xf7a475c47514d1 0x175c4fc43df88e6)))) (q (q (q (w 0x273629989cc93f3 0x2b2a410c5d51041 0x14cc43a4a6988ea 0xfc61f88ae490eb) (w 0x1f62459c4751165 0x166c2b447d98bbe 0x2d6c0b9459b9392 0x2b9624484969597)) (q (w 0x8525b6c1f502e5 0xad25b7c07302ea 0x140cc4b718526 0x7415c4b738512) (w 0x2dde0c88b2c96eb 0xae25bcc05d0729 0x243c2414b7796ee 0x1edc25a87c896f7))) (q (q (w 0x2dfe44286d496fb 0x21925c0c47310c9 0x129c2b44b8388ea 0x2e1e0d38b54970b) (w 0x2e2629b808d1179 0x2e2e2d782970569 0x148a5c6c2770565 0x1e4a291c4f115ee)) (q (w 0x152a5c7c78f0ae6 0x2e40974b918a2e 0xe161c280709727 0x152a5cac0890135) (w 0x6342464b978a4a 0x9f45068b998b36 0x2e7636785ba9737 0x28325cfc3a50a05))))))) (q (q (q (q (q (q (w 0x18825d0ca33034e 0x9cc0b94ba3874a 0x2e9e1e98598974b 0x2ea63e185730f7d) (w 0x28aa5d5c5730ebd 0x2ebe4b78bad87ba 0x17b25d8c0c10add 0x2e925d9c121023e)) (q (w 0x2ede1758bb585f2 0x13d62798a1b09e9 0xad450dc0b905d5 0x2eee01282b89773) (w 0x9f450680230569 0x2efe5d282b4977b 0x26825e0c0230316 0x7c5ba49a18b22))) (q (q (w 0x2f0e19c839096eb 0x10a45e2c43d01f1 0x9f41398598978f 0xbac02988f28b33) (w 0x2f2e0c782169793 0x13da5dcc27b1771 0x2d6c5d24bcd8a62 0x2f3e0c78b750566)) (q (w 0x2e925e8c1910565 0x2f4e15a82b9031a 0x27025eac3f51249 0x20bc32849c18b9e) (w 0x29e42d9482f88f6 0xae25ebc4d114f3 0x13242a64bd981ea 0x103c4954bdb849a)))) (q (q (q (w 0x12040d680b097bb 0xc7a058c15d063e 0x9a41544bdf82ba 0x2f8e0c282b897c3) (w 0x51c5f2c1230e55 0x156435a820297cf 0x2fa618281728d6b 0xb8c0df81230e61)) (q (w 0x16ba5f5c83705c2 0x6fc4774bed8b0e 0x2cf447d82a691df 0x23ee134848902fe) (w 0x27b2312c5270c49 0x68c26283710792 0x13a42ae8559069e 0x23ec10184970936))) (q (q (w 0x1fac2178489037e 0x18ec465863f0d62 0x18ee0bf8269054e 0x189231fc52511cd) (w 0x36c3884625898e 0x6fc3ad48e781d2 0x77c10948fb8e9e 0x1d8a4f6c003003e)) (q (w 0x1d4a5f7c70d01ba 0x1d4e473870b01ba 0x6fc473c07b0df9 0x2b8657085c897e3) (w 0x2fce3af817f0f69 0x1b8a5fac5270955 0x3a41554bf78ba2 0x28be0918a2e97f3))))) (q (q (q (q (w 0x196611386591669 0x195459ac2270631 0x67c148816a97f7 0x2ff603e85ea833f) (w 0x11ec4cec5711339 0x1bb43be4bff8b76 0x5fc3d746ed91fe 0x23fe10388170eb6)) (q (w 0x27404c81ad04a5 0x276616389d8835b 0xb601684eb03b9 0x51a0c3c1870429) (w 0x112c3104c0180f6 0x1af611586bc9807 0x301611a823b02e5 0x301e227844b0cd1))) (q (q (w 0x160614886bd0b01 0x2d5235ec44f1805 0x74c5e44c038aa2 0x150c2cf85b89793) (w 0x302617b81728b3f 0x1cc4e94c0b85f6 0x8ae1158a7c93a7 0x84a53ec6b109c9)) (q (w 0x17b46034c0d8116 0x1b442d0892a981f 0x16863ef88c10fbe 0x178a608c14d013d) (w 0x131c2d74c13824e 0x305e285854a982b 0x2cfa60cc43d0b61 0x14c42458b3f8312)))) (q (q (q (w 0x3076069889a9837 0x5ca53aca750b91 0x308611e8c1f846e 0x2daa611c46d137d) (w 0x241c24b4c2588e6 0x30a61b184f2984f 0x143455f4c2b8a16 0x7c553854c8a1b)) (q (w 0x26a2616cb070426 0x27241df4c2f8892 0x53c18f4c318ade 0x30d603982149867) (w 0x30ce61982ff10b5 0x52a61bc6cf1201 0x24aa61cc2e51072 0x3942f14c3b968e))) (q (q (w 0x341a88638987b 0xddc02083cd014a 0x51c0a2847b0b76 0x1a1c3688137026a) (w 0x193c3f3860b0bee 0x11b4091845305c6 0x54c18f40418ba6 0x8541c584b0814b)) (q (w 0x44c00c88d0826f 0x1f4a14cc299022a 0x7c55343518bc2 0xf261e4858486ef) (w 0x13441e6ca150b65 0x1616267854c8963 0x1312305c83711ed 0x30fe24b849b069e)))))) (q (q (q (q (q (w 0xab2620c2511629 0x304a621c2090282 0x38461e4c13824a 0x5f40bb80c6987b) (w 0xc7a0dec1b7037a 0x6fc47e4c4582be 0x117c337848491fb 0x14245cb4c478906)) (q (w 0x31262f08c22972f 0xf262ac83c90ab9 0x16ba57ac48b15e9 0x1fc5fe4c4b899a) (w 0xa0e061828297fb 0x1e2a626ca73172d 0x123436a478b91fa 0x31460af8a70989f))) (q (q (w 0x12b629684910959 0x5ca296c80b0409 0x7c4279480b89a2 0x14645084c5383ce) (w 0xb82508c54b0a9a 0x21544f14c55837e 0x93c124817293c7 0x17844ca86da98af)) (q (w 0x3166035809c932b 0xacc5a98b27158d 0x2652593c1911592 0xf624cac7df0da2) (w 0xb8a62dcb2d052e 0x2d4c5944c5d93d6 0x317e10c87d29653 0x23ca630c0eb0011)))) (q (q (q (w 0xd742d84c638712 0x286650c859309b2 0x209a632c1ed02e5 0x9dc4fe4827835e) (w 0x319e0ba849893fb 0x141a5fdc7df17f5 0xd841c846a58d4a 0x31ae10c8b9698d3)) (q (w 0x272a636c699187d 0x5546234c6f88d6 0x289e513890098e3 0x139a639c18516a9) (w 0x197418c49d393a6 0x31de0ad86ce98eb 0xae263cc66f0901 0x31ee0a4817501a6))) (q (q (w 0x205e0df8acd102d 0x6b2566c0cd0619 0xa641584c7d83da 0x2a9214cc29302de) (w 0x320618f8c7f8496 0x320e263824112e5 0xc6a138c9c304e1 0x17dc32a822d0126)) (q (w 0xb1c5fc86411086 0x5d43cf87750eaa 0x2302320c823042a 0xb1c11689c38c1a) (w 0x1cc41187750eaa 0x103c3cf4c858f3e 0x19066428640990f 0x321632a860d0459))))) (q (q (q (q (w 0x32143ba822511c5 0x1e7c03d88230eaa 0x4a2320c6410e7e 0x198c57d8607015a) (w 0x113c1d1866900ea 0x1a1c2d3847b0796 0x321430686750fae 0xc6c32a86570cb6)) (q (w 0xb6c3aa8775058e 0x1e7c3d082190266 0x59c4118641190e 0x63c5978bce80eb) (w 0x1e6c004854b0a9a 0x190644f8897074e 0x1cfc44bc2250fa5 0x2ca2320c7750c82))) (q (q (w 0x208c32048e3831e 0x19063ba882318be 0x1d25e7c12d176d 0x210c46040758c82) (w 0x8b45b78bf88c83 0x1d603a86f69183 0x2c52642c08d042d 0x25543914c898992)) (q (w 0x323620782c71917 0x270c6458c5f1181 0x208c646840f0c82 0x1d40a6879f0f42) (w 0x1c9c20789549183 0x1d72393c7830f02 0x864113868513c6 0x1c8c2298a8508f6)))) (q (q (q (w 0x181409449e3881e 0x1f405580018002 0xaa40a4814502fa 0x270c320896317f2) (w 0x103c4f182c701d2 0x1cfc3cf82db0f42 0x53441187271182 0x34c4f9460580ea)) (q (w 0x195415a82eb0c1a 0x86411a8319174a 0x20410b8213030a 0x208c402800903a6) (w 0x208c4954081913e 0xb62460c40f1646 0x1b44110821b151e 0x1f7c4dd8c230caa))) (q (q (w 0x1cfc14f88230202 0x1f2439b84530102 0x1814393814d1182 0x1d603a814d1046) (w 0x1e52040c0e91089 0x181c339407580ea 0x4a605683b50252 0x1a0c307885517fd)) (q (w 0x17dc52e42d98c1a 0x8b404986f68c0b 0x1f7c32a83190eaa 0x85439f40938c0a) (w 0x864039817503fe 0x9c605582708c0f 0x24a393c07b0ded 0x226a049c823029a))))))))) (q (q (q (q (q (q (q (q (w 0xcac1c8484581d2 0x11ec1d18c069183 0x270e04588f492c7 0x43c15c81ab1769) (w 0x20b24f1c5b10b5e 0x84439f88d50e4e 0x6bc26882b901a6 0xbe41748ba50356)) (q (w 0x9cc4f18a770b66 0x16ca4f1c14d04fa 0xbd417c810f10ae 0x208c4f182b50566) (w 0x20b2049c09300ea 0x144c279485780f6 0x144e15e8a9489e7 0x1f0a4f1c24f1671))) (q (q (w 0x208c4ca49f3844e 0x1d603a80931646 0x16cc2b884070da5 0x7b42a440938b5e) (w 0x1d43d0454983ea 0x1b4e03d889a80eb 0x215a03ac0750ee9 0x1d43ca4823844a)) (q (w 0x215e077800880eb 0x1e82542c0e90ea9 0x1ec3754a8f8ba6 0x2f765ee879e976b) (w 0x24aa5ffcb2310f2 0x1c9c44d485390a6 0x1d5439f80e918bf 0x2acc5ad80929917)))) (q (q (q (w 0x1cac16c822d00e6 0x13445594093829e 0xe9c3e18877162a 0x7e40ac80930e0a) (w 0x5646458b230eaa 0x93459c4093829e 0x24e547809290ef 0x19442dd857d0769)) (q (w 0x1e408f8bb30ce6 0x2154116866307d6 0x1a0c34286170cea 0x1bdc207847b0d16) (w 0x214c074879f0e56 0x1e84591887907c6 0x1e60ac814f0126 0x16cc17784d11749))) (q (q (w 0x11ec1d384070f36 0x2e92049c6f70fc6 0x56404943b585de 0xa6c0b940938ba6) (w 0x16cc2d881ab0ca3 0xad415982ef021e 0x19cc04987a08ce7 0x1d403c814f1646)) (q (w 0x24e643847a80f3 0x1d40a7807917fd 0x1e6266817280eb 0x8b203ac0750f29) (w 0xf742cc46738c0e 0x1f8e51085b08ceb 0x110a429c5d10f4d 0x16c42d783d706ba))))) (q (q (q (q (w 0x288611a821287af 0x2a1c3854c8d8392 0x24143874a8791b2 0x74458048d991b2) (w 0x8ec0c2821483a3 0x323e5fd879a920b 0x2ec08b4c918e7e 0x188c2c88287052a)) (q (w 0x324e53780330b62 0x324c64ac2fb02e5 0x1d453782fd02ce 0x19f2649c4070b96) (w 0x161c36a4c97878e 0x326e5d986689933 0x195430683a10cc6 0xc64226845100fe))) (q (q (w 0x1e6c1138861105a 0xbec17b817313c6 0x172c3aa872b01d2 0x143c614444d8e7e) (w 0x1b54266848d142a 0x11d42e5858717da 0x11340b34451886e 0x324c2e5807505fa)) (q (w 0x1d72614c7950eea 0x1f4c404822701d2 0x172c08e817313c6 0x324e17d8a6f0e7e) (w 0x45a277c9ab09dd 0xc00380ff01a2 0x123c26a84ef03ba 0x26142d985910b7e)))) (q (q (q (w 0xbac0b980330b62 0x172c17d86231926 0x1dd42038a6f08ea 0x1e5422687749357) (w 0x30a417e81671356 0x1bfa226c5cb00ea 0x1ec10349ab80f6 0x172c17e80749853)) (q (w 0x1e6c1248b909927 0x327639f85cb17f6 0x32745d289e3191d 0x323e39f85cb0eea) (w 0x59a4a0c1d91281 0x324c2e58075191e 0x6ac64a4c93889a 0xacc0878a6f0b66))) (q (q (w 0x1d42268c93056a 0x11d43c2883d0b96 0x324e23a8784889b 0x1d543ba82c70101) (w 0x974226887d0f3e 0x225e44b86f68103 0x251c26980510db9 0x93c2488b150136)) (q (w 0x20c2e58c910a12 0x2e9401989570012 0x251e13e827b05f6 0x172c648824f0a95) (w 0x1d44a382fb174a 0xbf40b387750b96 0x21f42e580750102 0x19cc18d4081889a)))))) (q (q (q (q (q (w 0x19ce2e5865d0c2e 0xfb42d4832b148d 0x1e5c339867b0d96 0x19045fc817502fe) (w 0x1dd4074840f058e 0x19062e5879f0eaa 0x19ce226887d0e7e 0x86458a81ab0565)) (q (w 0x324417b87d302e6 0x113443e877505f6 0x19cc04085cb00ea 0x20623a87850f2a) (w 0xa52226c605028d 0x172c5c8460587c2 0x21f655e82b88ce7 0x1e824a3c22518e9))) (q (q (w 0x322c3c24a478b42 0x1e8264ec83d157b 0x48c4044c9f932a 0x1d5439580e91943) (w 0x1e143ca85e10eca 0x20464e814d1947 0x5fc12c8498993b 0x327664e877484b3)) (q (w 0x172443ec0d310f9 0x329e03d8ca59136 0x3292040c0810ec9 0x1cfc39386f7044a) (w 0x204448e4ca9993a 0x10416c881184ba 0x32ae591872b0f42 0x18343f38c5d1239)))) (q (q (q (w 0x1f9e09183190caa 0x278c4b9825d12bd 0x864113879b127a 0x48c3f3873f0b96) (w 0x32a40a687e78e56 0x258a62ec081193a 0x1bdc3d08a8b081e 0x183434381470f3e)) (q (w 0xc6407386550cb6 0x1bdc3938225105a 0x196e523879e81cf 0x39e073814d162e) (w 0x29d21f4c34b07d1 0x152c2848799037e 0x172c395879b0246 0x1f4c343c2270432))) (q (q (w 0x2040738897029a 0x1e5462e87850e7e 0x39e14989728103 0x2063ba883d0101) (w 0x202416c1750571 0x2a143c2408188ea 0x8942f08ca4912f 0x225c411496380f6)) (q (w 0x17844224a478bc2 0x1bdc523873e908b 0x1bdc4b1873e948f 0x3242523ca4712c7) (w 0x310a62ec5390bc2 0x190c00080ab03fa 0x172440483510c62 0x1f403f82db0bc2))))) (q (q (q (q (w 0x226c3aa817f0266 0xbd40b94c9d8bc2 0x278c49e82491953 0x32743cb8c5d0f36) (w 0x327639f85cb112e 0x1f4a62cc24918b1 0xa6c60a46078c0e 0xd442898bf8995b)) (q (w 0x181c2f085c90c86 0x172c404811f17fa 0x1cfc39580e90bc2 0x291c64e88450eaa) (w 0x1902289c7850eaa 0x144c3c2873f0bc2 0xd44113879a8a27 0x278c62c8ca88c0f))) (q (q (w 0x1cfc03985cb0c0e 0x113608e844c8c83 0x6d45db89e30c0d 0x34c15c81750412) (w 0x172c2e4889b0c62 0x1cfc320844d0bc2 0x2c5c2f08c9e889b 0x2045238513089a)) (q (w 0x24f46478972889b 0xd443cd821913c6 0x5ca303c5e10b96 0x3174303464193c6) (w 0x11362898a47089a 0x3bc04381950685 0x2e944b94343805e 0xae417c8bc08c0f)))) (q (q (q (w 0x20c04c484581de 0xcc004893d80c6 0x227c42282f902e6 0x14097484585ea) (w 0x178432d4bb78006 0xf6c14a465b962e 0x3bc4d981190226 0x211432d4295805e)) (q (w 0x2045238513089a 0x178456a8c90889b 0x20c17d8c090066 0x211444f82950012) (w 0x144c5238081089a 0x11360d78a78852b 0x144e00180050261 0x27232dc5e11915))) (q (q (w 0x211662c806b18fa 0x11ec22481f5070d 0x1a0c08a8407142a 0x51c098860d0192) (w 0x211403980830712 0x212c08e85e100d6 0x20c0d648458a26 0x44c06481390262)) (q (w 0x21140b989e30066 0x4e6289884b0b96 0x178408e88971011 0xd42ca85b0908b) (w 0x272425cb63142a 0x2aac035809d83da 0x1f4c4ca89f2913f 0x227c064813f0892))))))) (q (q (q (q (q (q (w 0x2d0a44fc06b0bc2 0x172c44f89958492 0x20432d830d113f 0x27ce39f82950f0a) (w 0x112409f806d1095 0xa6c06685e10db6 0x1e14040865b13e6 0xc2409c465b908a)) (q (w 0x5ca09cc5e1157a 0x16c42c8832909aa 0x27ce50a88458b66 0x27cc0368aab0359) (w 0x118c036813e93e7 0xcc08d843f142a 0x19044f980c902e6 0x4e418583090b96))) (q (q (w 0x20432d85e1157a 0x2b3409f4139852a 0x190605f880e88c7 0x5cc01a8cad0db9) (w 0x2740d689e30132 0x2d04027805312c6 0x172c28986410262 0x13e09c82950102)) (q (w 0xc3204ec89f0e7d 0x2aa40d6465b9096 0xad4149830c901f 0x2dd4407484b81d6) (w 0xa4c0b941ad835a 0x6b44f189af12e6 0x1b423183811096 0x13c4b1809d0cb6)))) (q (q (q (w 0x4e414a80810b96 0x28545378844809f 0x188c0d58b5480db 0x63436e409d8b66) (w 0x5cc04e845116aa 0x14c02c8b410a26 0x5ca02cc6410262 0x6ac5f6409d813a)) (q (w 0x43415a82b90512 0x255c0048067027e 0x19e232809d02e6 0x5cc15c81a90225) (w 0x16403380c901d6 0xc2c03683230612 0x4e414a8081009e 0x16614a8ca3009f))) (q (q (w 0x1d92033ccab0ec9 0x1642f089630fce 0x1af2027c295009e 0x5ac2b9867107d2) (w 0x19e436085a30bd2 0x1f7c259844b059e 0x2c542d08c2314ba 0x103c2f087a10f36)) (q (w 0x864113821b0442 0x1eea02cc79f06a2 0x187c22b406d91ba 0x16a414883cb152a) (w 0x1f7c36083730b46 0x4cc58a84b31256 0x86411386870f36 0x1cfc2f085b506a2))))) (q (q (q (q (w 0x1643b2879f081e 0xa5402787850e7e 0x1344415404f88ea 0x206066811480b3) (w 0x3222027c04f0f29 0x172c51d409d849e 0x4363e582ac8193 0x4c615a80eb1861)) (q (w 0x52a09cc5df17f5 0x1b942fb895f13d6 0xa562cc85b0835b 0x1262019c0330225) (w 0x7b45c843519156 0x159c141856887d3 0x285403280968507 0x7d427841118222))) (q (q (w 0xca428784ee88a3 0x13e027877488af 0x16ba0f3c1e702e5 0x6bc0f344638b16) (w 0x11960bf8ae483cf 0x1ef43dc8a670f75 0xa4c14d856889df 0x17742e987c28a1f)) (q (w 0x1db40df87b88b43 0x19060918a748c3f 0x9560b7817104a9 0x235a32dc15913fd) (w 0x2b6c3b64687837e 0x1f2e2e588768d7b 0x8a437881230dd5 0x1ec61c47e795fe)))) (q (q (q (w 0x203e0df80e90246 0x11d439388971135 0x290c32d873f151e 0x13a422c795009e) (w 0x2a94027484b9486 0x1cac44b891c913f 0x22ae37285f70eca 0x227c42284750b42)) (q (w 0x1e12422c7951096 0x2acc422489f80ea 0x1d445d4845809e 0xbbc0b948bb82b2) (w 0x2376632831e91af 0x172c45d496385da 0x11d418388aa9177 0x27ae2ee879a935f))) (q (q (w 0x26be0278a67135e 0x1c0a455c4751155 0x1dc439b87bb101e 0x2e5c45585d91102) (w 0xc1c5b3873f049a 0x11d43c2804f108a 0x21ec455480f935e 0x13c18389af101e)) (q (w 0x2e5a407c04f05e6 0x203c3ca48ab849a 0x53c44f830e901f 0x5bc2e5824d063e) (w 0x2d9c45b489f82da 0x11d444f88b6935f 0x203c027884516ce 0x53c03a830e913f)))))) (q (q (q (q (q (w 0x226a03ac5cb063e 0x1d412687a70ba2 0x1eb437c80e900f6 0x203c44f87570f0e) (w 0x21140b7816d16ce 0x1d623a804f0e7e 0x1cac39381230359 0x6b617983070eca)) (q (w 0x1cfc0d685d90f3d 0x212c5b3807514ce 0x1f745f341ad809e 0x13c4d7884a8fbb) (w 0x2f9a0d6c795035a 0x1d943d0872705b2 0xb665528ab30cb6 0x1e1439387dd0125))) (q (q (w 0x196c16c8ab30eca 0x13c23a8aa51646 0x2a940334093835a 0xb660d6804f00ea) (w 0x6b416c88bb12c5 0x24e049804f08ea 0x2a945918bdd0f09 0x24c0d6804f08ea)) (q (w 0xae40698c5e8127 0x53c18f81a705b3 0x283418747dd96ce 0x69c2d985af14ee) (w 0x203e0b6816f035e 0xc7c18787cb1175 0x2ffc0b6816f101e 0x24c3ee878508ea)))) (q (q (q (w 0x6b4027807508ea 0x1cfc3ca81ad151e 0x1d636986f4809f 0x1d92049c9e90569) (w 0x1c4a0d6c72b1942 0x1e140d6c1ad01ba 0x13c23a830705e6 0x1f2e3ba847703f2)) (q (w 0x81a3eec41d0ee1 0x1ec378480f98f6 0x1c8420e87c8908b 0x227e591892a9097) (w 0x1cda3eec7dd0e19 0x1ec0a448bb88a6 0x1e1439389f092c7 0xdac5e149af8e26))) (q (q (w 0x22ee45d87c893d3 0x1ba24f9c0dd12c5 0x51c4ffc92300f6 0x291e60086f49477) (w 0x1b6a033c47700cd 0x2c8c61d84771646 0x7e402782ff0536 0x19a36dc47508ee)) (q (w 0x19e36d81730606 0x11dc0b98303113d 0x11d436d8067168e 0x2acc23b81f9009e) (w 0x1b6e12580a480cf 0x11dc0fc804f135d 0x19e03386db08ea 0x69c0d78a0d14f1))))) (q (q (q (q (w 0x25fc3c2489f82de 0x2c8c0fc804f0e26 0x19e033847508ee 0x16ea4bfc88716a9) (w 0x26be3c98791171e 0x19e3e580670ee9 0x1f403f8125181d 0x1f2e44d88090742)) (q (w 0x1b8444d86771019 0x54c330480d8a52 0x2aa606e880c94bb 0x1d9455487cb0f35) (w 0xd7441d47cb81ba 0x25da554cbed0c46 0x2e452d892509d6 0xad407c80071302))) (q (q (w 0x13ae13e8bbd0b9a 0x19c49587cb0f41 0x160a3e5c4110626 0xdcc3eb85838796) (w 0x1b8425a87ef0742 0x19c40649779256 0x203606e84110626 0xdcc1d08c9707d5)) (q (w 0x1b843cd81330cee 0x16d440681ad1256 0x37420881010f96 0x1f2e1788b22835b) (w 0x1044406c4771256 0x6b60d682f3035a 0x2aae15984a70add 0x16c42d7842d09b1)))) (q (q (q (w 0x9140f9809a957b 0x2b341818162959b 0xae400c81730cc2 0x16ca330c0f516ea) (w 0xad415989d50946 0x1a0c4a4879e959b 0x252623b8b230c1a 0x2b565a589d50b61)) (q (w 0x29612580a511b5 0x1e8256dc7270291 0x11ec34288550b76 0x101c45b8a5d1646) (w 0x15c451e883b0b66 0x2af413b817315aa 0x24644e885cd12e6 0xc4c033847703f2))) (q (q (w 0x1f7448e8b108d0b 0x297459189491256 0x25cc13b88b702e6 0x11dc0fc891913a2) (w 0x252618980670202 0x252251eca5d1545 0x34c0d687850d0a 0x274433081988d0b)) (q (w 0x198615a82770572 0x19824a4ca650805 0x11dc0fc87850d0a 0x6b4080831300ce) (w 0xc4c03389d08cc3 0xc4c03389188d0b 0x198405288b7157b 0x5bc5cc82b28cc3)))))))) (q (q (q (q (q (q (q (w 0x25cc5668aaa95ab 0x1232555c5cd04fa 0xbb4555859b13a2 0x22555c27d12b2) (w 0x2492566c0f301ea 0xad424685b313aa 0xacc0c681ab1736 0x9f44ac82ed1556)) (q (w 0xc4c03381f90cc2 0x2aae1b487f28cc3 0x2c460fc868512e5 0x2386229812311c1) (w 0x2ec5a0c2930511 0x25ca588c6611622 0x19c4ac4b639306 0x2e2c53c4b998626))) (q (q (w 0x2f0e0028b409737 0xe1a51cc1f91472 0x128c2e6451d8a3a 0xae45cd8a3918b6) (w 0x28e61898067056a 0x260a5cdcb110571 0x1fba5eec31300ce 0x2d1c3c68789171e)) (q (w 0x298420147898f22 0x140138789121a 0x7e45cd8bdd0332 0x28e4189806708ee) (w 0x4040d686611622 0xcfc4a44789957a 0x124418980670a66 0x28e455e87890f0a)))) (q (q (q (w 0x1e260d686611622 0x24363b981bf0f79 0xad415c8bc30331 0x1984588878903f2) (w 0x299419d84dc8f13 0x1240a3433b867e 0x17242fb86310412 0x2c5226ec07d0dca)) (q (w 0x19840b78b550356 0x22da4a4c789049a 0x1e263c48949014a 0x181a4a4c9810801) (w 0xd7450b460785de 0x9cc53c84d9064a 0x5bc5eb4a1792e6 0x299640687889473))) (q (q (w 0x2aae56b8aab0921 0xc82588c33f0805 0x1394100849b0736 0x148a5c7c48909f6) (w 0x1eec29782ef03b2 0x226c004807f171e 0x1f0406980f501e6 0x1b8434886df11f2)) (q (w 0x2e3c1da82b4971f 0x212c5a387d10f8a 0x2af4342848f142e 0x1984080847703f2) (w 0x107420d84170f12 0x22c25cdc1ad14ca 0x22ec2de88b18a52 0x212c3ef82f10da2))))) (q (q (q (q (w 0x19840808a39049a 0x2e6c532841d0f12 0x3d45558ac69787 0x26145e982b3168e) (w 0x5b42038477031a 0x1edc03087bc9557 0x1b4446585bb0f8e 0x2c8c4ac87df0dbe)) (q (w 0x15c415982f104ba 0x19c23b85b107b2 0x2f760b784070626 0x1fb43dd852f1281) (w 0xcac1a081750012 0x100420182b91302 0x2d1c3e887c5171e 0x2aac2478bdd1096))) (q (q (w 0x106c20e8b9b1786 0x1e245328407082e 0xc4c03384770cc2 0x1d8a330c1ad0202) (w 0x27542b347898f16 0x160a3c5c5870c46 0xe6c1d087ef096a 0x24ac3ef879b0d82)) (q (w 0x12343c5879f0f2e 0x19c2a885b512b2 0x1a143308abd0626 0x10141ab84468b07) (w 0x25643c449418802 0x2aae2c38b2c94cb 0x111c191836b1221 0x111e001834114fe)))) (q (q (q (w 0x14419483350721 0x196041809b00ca 0xc7c032830702c5 0x240cc81a9034e) (w 0x29942c68aab088e 0x97413f8959091a 0x11dc0fc82b50572 0x19c55e81ad0202)) (q (w 0x160c34286610626 0x101c3118b1280cb 0x196330810100ca 0x6a606183010511) (w 0xa22223c2970511 0x6ac0cc8973000a 0x16cc2d8859316aa 0xe441b284228b07))) (q (q (w 0xfe444d800900e6 0x160c06980f501e6 0x36403f889a8b1b 0x156c1e386690bda) (w 0x232c3cd83a10f3a 0x28c36f892b09ba 0x15c42c9836d0512 0x9740ba8b2d0846)) (q (w 0x1e142c682b50572 0x1c9226ec1f90b06 0xf2c3348a8b1766 0x1e6c3cb83a10fde) (w 0x226c183807f0f3e 0x163649583731012 0xcd4193816d020d 0x100420289410332)))))) (q (q (q (q (q (w 0xad415c81a91236 0x24ac224858d01a6 0x19c23b89590f0a 0x40426e81f90626) (w 0x226c03f8a8a820f 0xeac20080d31012 0x188433486bb051e 0x232c59e84e906e2)) (q (w 0x1eec36f848911f2 0x1f743e887c500da 0x10742c18959168e 0x41c20384170836) (w 0x404189806708ee 0x19434281f90b6a 0xbcc55e8661035a 0x28e430340658cc2))) (q (q (w 0x1bc447086ea820f 0x8a440b4199874e 0x1c1409181a980f6 0x6660cc87730e72) (w 0x1f0c3b680410e65 0x3ae0758274835b 0x9d630788371159 0x102147c3d916a9)) (q (w 0x2a8a020c7071022 0x2d52052ca5d014a 0xa4c20bc97316e6 0x23a220dc8db12e6) (w 0x19418980671232 0x48c13a40a5814a 0x1c6405287070082 0x2e64032870d0e42)))) (q (q (q (w 0x1bfc27d8b328083 0x1bf2052c7050dfa 0x258c20ec6f111fa 0x34c12e86e50bee) (w 0xc7c0d382b90566 0x320226ecaa5029e 0x9dc0b94583829e 0x19860fc89730b1b)) (q (w 0x1aee3b488fd0f5d 0x1f463b888fd0f75 0x1045cc858309b9 0x6b40cc87f489bb) (w 0x25cc12e8b99157a 0x66634284dd03f2 0x7d40d6c5290a95 0x236c0cc4583848e))) (q (q (w 0x7b4330419989ba 0x66446d8159063e 0x106020868509ba 0x1efc3dc8ba900c1) (w 0x1f762b98aee8333 0x1ec43db87b30f5e 0x1a140fc841a8f67 0x25ca020c4dd0082)) (q (w 0xc1c020441b89a2 0x137612581728083 0xb9a3fac91d0e55 0x6fc0a080d31206) (w 0x1e643b28be70fea 0x17242fc86e50bee 0xbc4020cb990082 0x24ac4ce894e9023))))) (q (q (q (q (w 0x13ec408870708a6 0x260c38c89cb0e36 0x194390831300ce 0x12345ea885e91b7) (w 0x256417782b509d6 0x1c62470c27d141a 0x1c1c22989591202 0x1c6c3ef86d105e2)) (q (w 0x1c7c46d88e1020e 0xc4c03381f90e42 0x1b4a46dc04100ca 0x256456a48e181a6) (w 0x6ac18f810f0b66 0x28345198ba1056a 0xc4c03381f904fa 0x10446d88e98d0a))) (q (q (w 0x1b442dd87049207 0x2c8c3cd87df074e 0x56408785b10ae2 0x227c1ec831f0572) (w 0x7e40838a1702de 0x16ee02082f108ee 0x1f044ac89010f75 0xbc445d87c91232)) (q (w 0x240c2dd87df0da2 0x236c020831300ce 0x2b540b945bb8d0a 0x22ee13e82ed05de) (w 0x22ea000c3b10001 0x270438e48bb92b2 0x204438384531176 0x1674020831300ce)))) (q (q (q (w 0x1962dd80650e42 0x166a229c9590919 0x28342e682ed094e 0x23a403244a784fa) (w 0x7e430348118082 0x1d245dc6850082 0x34c078880d081e 0x203603285bb0082)) (q (w 0x12d437e8ae50e01 0x5d43d98199074e 0x203415a82b904ba 0x232c3ef86d1157a) (w 0x2e6437086910dbe 0x2d9c2dd86851022 0x812032c0651176 0xbbc26e45bb903e))) (q (q (w 0x10226ec31f05da 0x1e6a020c06505e6 0x29ec53c40659202 0x20364e581068d0b) (w 0x13a0fbc1f70709 0x7e4376404f88d6 0x1bb62398926870b 0x3212408c52f1855)) (q (w 0x14a44f1481f8a6e 0x236e2e588e29177 0x201a236c46d1239 0x14cc1ad48078bbe) (w 0x238e29a8b2686b7 0x2cca474c4d11905 0x172c59449038bae 0x253e5338a389283))))))) (q (q (q (q (q (q (w 0x1372423c46f108d 0x177c32c496382b2 0x38e23780e28cb3 0x276219dc4750675) (w 0x924508446f8bb6 0x44608781108493 0x6663e081990f61 0x176e2a184fb0df9)) (q (w 0x1e920f5c1eb02e5 0xb5c5cf499d89f6 0x16a42a1857f0afa 0x1ec40749d98b46) (w 0x203e0fc86f90e82 0xec419949e382b2 0xfac1f6807f00fa 0x168c06e84bf0292))) (q (q (w 0x1eac5a287150fde 0x172430b87df0d82 0x185c4f186e10cee 0x15cc37185c9085e) (w 0x522199c0410f56 0x9b4069863717fa 0xec412e828d056a 0x185c14f8a1d0ab2)) (q (w 0x9b637086b70b92 0x9b424489cb0f45 0x1043d4878705b6 0xeb413189068763) (w 0x28742ac84ff0a02 0x1ac42b98489167a 0x12fe37086b70dc6 0x5d42a6821915c1)))) (q (q (q (w 0x12fc3d1852717ea 0x12cc1d88767037e 0x1f7c3f086c10b46 0x15cc3c387a50922) (w 0x266c02087ad0f52 0x34c1f380928763 0x1ec370889b0d6e 0xec45a381590df2)) (q (w 0xccc3d387ab0ae6 0x1043c387ad0f52 0x1c54412872c8127 0x1c82199c0dd0246) (w 0x2c642b9807b13e2 0x1c6c4f986fe8763 0x18de03d89f0897f 0x1c62412c6eb0e0e))) (q (q (w 0x1eca483c6fd0c6e 0xec425f87ef13be 0x1f7c2e486d10c2e 0x1bec31b871693c7) (w 0x12fc3f7898313e3 0x278c2e483b10c2e 0x1c0431b871c897f 0x25225fc4bf1307)) (q (w 0x35416882d700be 0x24a42fe810301b2 0x1ec11487df00ea 0x1ca43c786f50f1a) (w 0x12fe25f87110f26 0x1c0c38f86370f21 0x2ad225fc4bf0bfb 0x474091825d05d6))))) (q (q (q (q (w 0x81451d855b036a 0x10bc30b86b707ce 0x1b8c2e486e11136 0x1ba42b9807b0452) (w 0x1c1c38e87210e36 0x326c52343e7882a 0x1d430b80d9073e 0x1e3420c841f0b92)) (q (w 0xf9c38887290dea 0x81a03ac5fd097e 0x15341f682190282 0x2fd425481750656) (w 0x241c24489f10a4e 0x19dc371842f0922 0x172430b8a3b0dc2 0x28ec091826d1336))) (q (q (w 0x1f842d184b3104a 0x17241d886c10c2e 0x9b64c180750fbe 0x38c33484551381) (w 0x104c20586e50bee 0x1c8420a86e900f6 0x9b420a87070e3a 0x87409088c681c7)) (q (w 0x17dc02f8095148e 0x36406a81030bfe 0x226c37282d105ae 0x17e37a807b1252) (w 0x2ecc3348455135d 0x1b4420c841f148e 0x1f7c02f80d90bee 0x1bd403d889b0dca)))) (q (q (q (w 0x1c443c987290f1e 0x5742fe805f81c6 0x24e049815702be 0x2fba04ac0410f29) (w 0x48c62f80d31006 0x1b9441285f71476 0x2540ab815f02ba 0x1d9a049c7850126)) (q (w 0x356396812305e6 0x2fbc06cc6d30de1 0x28ec41280e38246 0x40e37285f70f0a) (w 0x17dc44d8333028d 0x38c51d426d8dca 0x38e37288250bee 0x57c0ae82f30205))) (q (q (w 0x24e049809502ae 0x1e9c136880d0ecd 0x7e437c880f00f6 0x17dc371842f0626) (w 0x139204ac0410dca 0x1224259854303fa 0x1e9c3d18a7909f6 0x1d9c40689d105da)) (q (w 0x1cb406e889b123a 0x2540ac81530e2a 0x1b9445186b10bee 0x24c0fc87a50dc6) (w 0x1043d487ad0f0e 0x17dc407409592b2 0x1e9c37186e5085e 0x104049809514ce)))))) (q (q (q (q (q (w 0x37406a880885a3 0xb440ac81530e2a 0x2560208787012a 0xbbc42f810f09d5) (w 0x35613e8a0d056a 0xc4c37c807b04d9 0x25406a87670f0e 0x9b602081f90126)) (q (w 0x1c5439680dd1239 0x17dc136815902a6 0x7e406a87670dca 0x10404980950f0e) (w 0x285c0d582d8812b 0x57c0fc81070d0a 0x55c07180950126 0x254049888302be))) (q (q (w 0x40c179878513a2 0x57c049888302ae 0x55c08140d5812a 0x220c06a84eb02be) (w 0x24e0fc8093012a 0x187c04ac2290df9 0x1fdc48140d5837e 0x20cc55940e389f6)) (q (w 0x12144d284448207 0x1b3c4e04107964a 0x1eb459189c084db 0x1e82168c7ab0f52) (w 0xb443ce879f04da 0xb5e020809305e2 0x7e418f8b870a09 0x1e5416b807505fe)))) (q (q (q (w 0x41a03ac0930082 0x91418f4107954a 0x1d44a5810685b3 0x1d602087950126) (w 0x7e42828255170d 0x41e16b8093063e 0x1e7c3d08c771381 0x10403a8795020e)) (q (w 0x2a8c39640758f3a 0x17dc18f891d03da 0x1c543b380dd0dca 0x41e41987870206) (w 0x24c4198aa500bd 0x9442fe807504a2 0x24c03a8041020e 0x247202fc093063e))) (q (q (w 0x1b9439680d30bee 0x5cc3b382ff0532 0x7b432d88330206 0x247439a4107863e) (w 0x34c3d0826d0ede 0x17dc32d830f0532 0xc7c0f68ab10dca 0x17c02081071066)) (q (w 0x7b4551809300ea 0x24c03a8833063e 0x1c0c4708298820f 0xc7c0f6810702e6) (w 0x24c419805f0cb6 0x227c0b9405f80ea 0x2d8a03ac1ed05da 0x41e187816f0526))))) (q (q (q (q (w 0xbfc53c8079051d 0x29b40df87a5020e 0x7e403a87670b92 0xc7c0f682190082) (w 0x113203cc09300be 0x28f4187410782de 0x12941ef89a284ab 0x221c4b985af0946)) (q (w 0x141412a82930536 0x1d40f681f900f2 0x17c049831f020e 0xa6c47485ae80f3) (w 0x131c20b42558526 0x41c03c825514f2 0x7e402f831f00ea 0x2e1c0b9405f8126))) (q (q (w 0xc041798305063e 0x2e8202fc09300be 0x23f43b34079894e 0x215461b41078f4a) (w 0x13ec48186ab04ab 0x2762136c7730ed6 0x1c6435486c1082a 0x9b447e87df0f7a)) (q (w 0x8643c486bb096a 0x24c4a5841d0fa2 0x69c159825d020e 0x1040fc805f00f2) (w 0x23f43dc426d93a2 0xf1c094428f8eda 0x1d8c3b583eb1202 0xa6647e87988253)))) (q (q (q (w 0x52c48680490252 0x19dc21785f7040a 0x1b8c372807b0da2 0x2c420387df0dc2) (w 0x1074083828f04da 0xae4099825d01a6 0x252c0d3830f0566 0x1544049804102de)) (q (w 0x17c03c81ed0432 0x2e142e6407983f2 0x9dc14d888712e6 0x17c094c1ed02e6) (w 0x1e64ac807903f2 0xb9440e80ab04dd 0x2ae27d88fd037e 0x1e60498079063d))) (q (q (w 0x5624286cd0029 0x24c4198129063d 0x1e60fc805f00f2 0x83424181050da9) (w 0x41c4e8848d136e 0xacc12e804105e6 0x1e4049831f034e 0x1e41808be900be)) (q (w 0x1ab43ed405f92b2 0x9ec00440799206 0x1d8c20787668127 0x4a62b98720820f) (w 0x1e3438d8aff1245 0x9b658d85b88297 0xc7a137c53109e1 0x954361428f8482)))))))))) (q (q (q (q (q (w 0x1cfa12ac4b50b52 0x17e02f82d790ca 0x1eac3d680e30f49 0x3292071c7a70f46) (w 0x1aa42a184fb11ce 0x329c38143338fbe 0xf7e65386fa8763 0xf7c052cca70149)) (q (w 0x57c3ef86a90762 0xaca071c04101c6 0x38c39f43df9362 0x252c05243e78432) (w 0x1f7c354821902e6 0x1b4417782ed0f66 0x252c1d840a58fbe 0x8641f380a51566))) (q (q (w 0x13ec2b985e4814b 0x1d0c3a48745096a 0x2943a3874b0e9a 0x1f743d240a58432) (w 0xec63d487a70f5a 0x1c1458c8aef0df9 0x307415a43e78452 0x66437f825d00f6)) (q (w 0x1041d8815f07ce 0x232c3ef86d101c6 0x8a438143b18dbe 0xec43d587c102be) (w 0xc82071c04101c6 0xc7a1d8c4970026 0x256439f80a501c6 0x1234176859a814b)))) (q (q (q (w 0x296052895904fa 0x83a136c4fb04d9 0xae417480d312a6 0x6140b943e78566) (w 0x216417683e70817 0x1cfa052c0a505de 0x105a071c31f01c6 0x39a1f3cb55034e)) (q (w 0x38e07183e702de 0xabc06189f50931 0xa4c5aa828902ea 0x2474181873081cf) (w 0xc82144c76b02e6 0x16e41b9834b0afa 0xc8600784fb1202 0xa2448e82ff0e61))) (q (q (w 0x126444d83210ed6 0xacc0698175030a 0xf8c25a80e7056a 0x1f7c36885c90c2e) (w 0x309a144c6e10d22 0x287415983c702ea 0x1404244825d04c6 0x1db44e085b909fe)) (q (w 0x1efc5d487b90332 0x232c34887b30512 0x1f7c36f86e10da2 0x1a4407383de8513) (w 0x1edc5be84890dc2 0x39e3e387c30f7a 0x125c25c84b70fd1 0xdbc0dd897f02ea))))) (q (q (w 0x16f4272857b0af2 0x1b443f586b10b72 0x1f7c5fb84fb0912 0x1f043da87710f76) (w 0x38c07382890f8a 0x1d92071c05f014a 0x240c260821f0156 0x1c12055c55109f6)) (q (w 0x864114831f02be 0x24343d68a6d01cf 0x57c19942898ee6 0xc3a190c0410f4a) (w 0x120c0f6891708be 0x1e9410c8321090a 0x3338082 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,284752506234634821820496297990),(10,557140119555420342278094463116),(13,7342524800849396482188),(16,130856783528071),(21,5679292589441038684265956960772106),(22,1076485117055426698),(25,6235720156976914792593),(27,954875282531164297),(32,7121267441558950232111),(39,123160269013145),(44,1121528812796190873),(47,74961592134352171284037726),(48,13651113095330943262770),(50,1711499808185606236),(51,67404366528360639111888943),(54,9150639005139001606187),(58,9298280515572252205233),(60,36574286196933771584536624),(64,7969808679346547925142),(66,8781442908838773792903),(73,842273747645841542),(74,8633724806971932418095),(78,132506654679185),(80,127008023134358),(82,41875712499087295893569100718017609822),(85,284383376598306864069929951162172123400219863793713199),(87,127242468005662085500534803),(88,8302034751046783672473),(99,17833685210871661313736710),(100,1085496717779247249),(106,594281947880267333963476230187),(108,56220363850885918217330710),(111,38690090763120168722120729),(113,343045836833112709596349797072222983028830),(115,76170628539817712691847215),(117,100617461899411),(125,117659959230615),(126,132505581207753),(129,132504104689824),(130,16645005533),(131,8265105217604838694970),(134,16624574905800796888285198),(136,616559730283776518244101374091),(148,9297843626821280489496),(149,102814874558598),(152,8966135550998654369945),(155,71939609680768612852687014),(156,62128715735087),(158,1040437629077037231),(165,86447051503473951885164656),(181,222104838832168),(188,31131758528153741401669642),(189,13208413748962376736809),(195,8781442908838773768327),(203,100067437764751),(204,7505115550093248009750285254524978),(207,1819518574713471015),(212,4169446078257234657297),(214,16175169712),(222,2176963526717933445159),(226,32038452888361113923944458),(232,1085496717980688557),(243,128105185681579),(245,130304208887976),(251,130302598029450),(262,133605831155925),(277,34155733450805529318686769),(278,157236001693710),(292,9187564047073665196177),(298,306291019551230135550231036505036650381368),(299,1080969475564880016),(300,31435871654541756417302542),(301,8855301946026721869968),(303,1076484019624083594),(307,16712106089),(310,114856881664050926921326699),(311,1062978719843737770),(312,34456525915544701768908806),(314,1292591920887226394),(321,9003105606937009897652),(324,71949577018492967761232788684534448175),(327,132504104591520),(330,76171514087164425658622131),(332,8633652738929379917871),(349,824256598411174023),(358,1441222253865246745),(360,76171477310776463539830878),(363,1818670),(364,106114483224721),(400,2609449916624702060530044433071544568287461423),(409,12656071680505562077970870341607049978147036731768444866510895),(411,136904701657289),(413,74962330121233452211388631),(414,968390481809039495),(417,1040432129505370247),(418,8523395679932774801543),(424,108207753258106314390290470),(428,9298244509317570568334),(429,136905372786864),(443,1049465169229701263),(450,1080969473349263407),(456,13557612686),(457,16175186093),(468,432391748816797712),(472,7261360160768925175141195842125895),(474,869297544702091432),(476,968389932053233811),(484,921139219441970303187357696050),(486,136904768585881),(491,9187577550176570228888),(492,76171514204273412018700455),(500,139104396099757),(504,1071976022755926158),(517,824257699600760999),(523,73148498426729119549341864),(525,75264524651119363426238638),(529,136903762043084),(530,119311441690777),(535,3481903),(538,123709622419609),(547,1103514962096447634),(552,1071985919098462378),(553,15436898526),(555,9335124487216131899592),(556,139103322218696),(557,123709890822301),(561,136905507012789),(562,108203104088588605979025455),(566,1288082823701569558),(567,544987236320862256),(585,2535581007247903430780451618676762),(598,1089998668676251814),(600,1121528812057993369),(621,623996742093050394455605600456),(622,106115422748817),(624,20106865613482366968483541731550371862),(631,8633945489401927565418),(633,8781708637711677890730),(634,1090000867967975594),(641,37783101318056363772248104),(642,8855306445777454497936),(646,1085498367852011693),(647,16309305525),(648,1139539913509036205),(649,12483518599),(654,623994323983075667427231891596),(655,9335151511563212128460),(656,9187564047074940698790),(657,76171182144862937689718954),(662,1292559484488859662),(672,38690090848692412147572792),(676,136905372786861),(704,297140974715081595626671513649),(705,16174817453),(706,1121528814339956912),(710,1094475326778867880),(714,1121531011081502901),(715,76473708765686172778922184),(716,9298262511619103187123),(717,9298276039463032750258),(719,7708226811946787259666526789640240),(720,138554572284001),(726,108208048433055081739894822),(733,3468204084480851525646),(740,28992077918),(749,7464506133608252709602844006023184),(753,213856219643910),(755,216055242899462),(756,213308745809960),(757,222652312666118),(758,224851335921670),(759,224853617901608),(760,8634112159971199967296),(761,136903694622889),(762,132506050969798),(763,3514655),(764,3547451),(765,1914056233065988110),(768,216057524879400),(769,3449113),(770,134702188167317),(771,8486371571451095793832),(772,3416349),(773,1878064270491967514),(774,3383583),(778,136905573982361),(779,3547423),(780,218256548134952),(781,220455571390504),(782,218258695880776),(783,8855491099955487432747),(784,222656742391880),(785,139104933011672),(786,75264524642109965081100456),(790,3468199578132176617486),(792,3547439),(794,11437526296992653131814),(796,3099395317538511470598),(797,2434173912501107104681488659439663),(798,1094477526070542490),(799,1139543212648317098),(800,576512433309696029),(801,3547447),(802,8634085096041432768608),(803,123709823844447),(804,3023159),(808,16443080872),(809,132506252296327),(812,36574175493948579860906031),(813,132504104411281),(814,3547457),(815,4722789852024635015190),(816,8966153548353995341871),(817,157236001693722),(818,8191318249010743337099),(819,1013428127752880278),(820,224306009833544),(823,136904298930380),(824,3187027),(825,1139543211842601133),(826,9298262516566905512115),(827,3449175),(828,3514711),(830,4575211411229903487004),(831,1013431976446238923),(832,157783878418458),(835,3947868971642804027406),(836,623996742093050394455605608648),(838,3383655),(840,3449191),(841,1139543212648243404),(845,3383659),(846,2973999),(847,136903694131305),(850,37480832969660159670714408),(851,1099011915446534354),(855,1139544862318485724),(856,3481963),(857,3383667),(858,287236849347309189185243791398),(859,3449203),(862,8855274904080005603375),(863,1418704259755442284),(866,130856380981383),(867,1013431975707672733),(874,1099011914909532372),(877,106114214764689),(878,8486506687687394705542),(879,27918336094),(880,28186771550),(881,28455207006),(882,28723642462),(883,1117025214578606280),(886,123709823656081),(915,9664061455),(925,819750799357165583),(926,2629919),(928,8264925050529462878257),(937,117659959230487),(965,1139547611231699095),(997,1135030264353218653),(998,2941231),(999,129207784685707),(1001,70375052943408),(1002,38689094508318756312367118),(1003,3449209),(1004,36574175471422335386845231),(1005,13872496542763753201752),(1007,27717009502),(1009,136905439813848),(1010,36574286196931022469922886),(1011,72542412068313880431288347),(1012,3099395317540793450536),(1013,3481959),(1014,38689869460746878073749542),(1015,4464634545523806421080),(1016,130856782487623),(1017,15503909066),(1018,1288115261643644950),(1020,1071978770729582731),(1021,116561857282187),(1022,130856313299079),(1023,1058448728514674830),(1024,11142297321521979711530),(1025,133603213631638),(1026,100617059246215),(1027,1441214007528063023),(1028,70375052623894),(1029,1121528814004240556),(1032,132506923409578),(1033,8855198355534348337206),(1034,1835103),(1035,3947868970543292301326),(1036,1094477525801844870),(1037,13355499606),(1039,96218677297287),(1040,4611978784841981575194),(1041,4722789856971900239889),(1043,1139543212647915689),(1044,9298244511517399384285),(1045,136904768675993),(1046,12282150951),(1047,316950433453550340663367401560),(1048,2892097),(1050,3449143),(1051,3416379),(1052,2580767),(1053,131407277523112),(1054,15033958529),(1055,9298028310144358809756),(1056,139103321718937),(1057,3383607),(1058,837748699420811279),(1059,396364600662482970),(1060,3468240117676453863438),(1061,9298275989428407902297),(1062,4722789847075960176654),(1063,38689426680315922522431502),(1064,1040432131183337622),(1065,1080987064529297504),(1066,3416445),(1067,824242854582960266),(1069,106114953126063),(1070,213310893555784),(1071,1121529912374952103),(1072,3579091739248066830384),(1073,1062978718233223343),(1074,1818799),(1075,4243016879570600378390),(1076,2176963526167573512214),(1077,1139547611231699122),(1078,1094504467595583658),(1079,1949921),(1080,1139534415682797768),(1081,9298280537558256320614),(1082,15503909006),(1083,1121528814339891369),(1084,138555109933185),(1085,136355549806721),(1086,15975704552955713871886),(1087,1085494517078286505),(1088,1117015865105063990),(1089,136904298733721),(1090,133605831188693),(1091,12282405030),(1092,396364600662237198),(1093,1753183),(1094,1040432130981970062),(1095,9335169526511208865992),(1096,132502896615590),(1097,13208413754460270542886),(1098,1117019166458519654),(1099,14362787863),(1100,3468204084480583057422),(1101,70375052591118),(1102,102816619348115),(1104,1085498366644265136),(1106,130857655943341),(1107,309521584070648513799190675530),(1108,127008492339335),(1109,1139543212648046761),(1110,1414189110826229786),(1111,1418697662014439474),(1112,16174678125),(1113,130856313274503),(1114,9664602209),(1115,16107307105),(1116,38690090848697360352739384),(1117,136905372278929),(1118,1071978767239463047),(1119,316950433453554850310979813432),(1120,13557153863),(1121,4722659249284373151770),(1122,819734300642893839),(1123,1918659564040838266886),(1124,32340684347767820887670790),(1125,3416435),(1126,35063091988392191936053318),(1127,54407565543407564495143048),(1128,977373487780929670),(1129,71939720181062681064751242),(1130,1080959577744744497),(1131,106115422912680),(1132,1116998270905163831),(1133,1004403334030155911),(1134,106114953052320),(1135,13208332681418425950255),(1137,127005875372207),(1138,113643491664804369251631160),(1141,1094493471136882835),(1142,1008885487811026959),(1143,3984978645767281827866),(1144,139104060407989),(1145,130853629173902),(1146,96218677321870),(1147,1414193508872806426),(1148,3416427),(1149,8633913996085943459883),(1150,4722848419710780194863),(1151,747786514375139103323181146126),(1152,1711436585461702748),(1153,13577348635934797389872),(1154,8781474434036165386382),(1156,999917878962102422),(1157,123709488177302),(1158,9298212957725321977899),(1159,121510599155912),(1160,122059348041863),(1161,9150670558927857172680),(1162,134704738697353),(1163,123709622509772),(1164,1974494),(1165,118211594076295),(1166,1288081174434127894),(1167,121510196502728),(1168,8154384215269987958920),(1169,157236001456153),(1170,1094498968359362743),(1171,1013431976714576017),(1172,4612231017210527285304),(1173,576514084926357592),(1174,157783878352922),(1175,391845605993062425),(1176,9187491980683735875734),(1177,175930249584696),(1178,1135037413930541228),(1179,1085497268072095913),(1180,139104932790485),(1181,132506252296390),(1182,720662261773983880),(1183,1139541563380875469),(1184,1004403334030155942),(1185,136905574064343),(1186,8966176068551893532811),(1187,1950129011758063633),(1188,8191327264456335081619),(1189,106114214789265),(1190,1035925232752582790),(1191,1121529364297031849),(1192,563016481660305502),(1194,4722929486155689426973),(1195,100616656593031),(1196,1925342),(1197,139103321989273),(1198,1013431976445812881),(1199,576512433309761562),(1200,4722789853673566847002),(1201,106115422691473),(1202,999917878962176135),(1203,129207516086407),(1204,123709958094937),(1205,999917328870719577),(1206,8781686129060195418312),(1207,136904298954967),(1208,623996742240588306150480822446),(1209,1035928531555958952),(1210,1925345),(1211,2596455474971368998528150712074328),(1212,1925335),(1213,16711876725),(1214,13208413754460270772294),(1215,133053390708902),(1216,14161469587),(1218,136904701575337),(1219,1121529913046130869),(1220,1071983720075149447),(1221,1139547611231781084),(1222,1058472371169181901),(1223,8671005666267205632200),(1224,1080992019110232231),(1225,100617260572807),(1226,132507124474001),(1227,1121529911972389045),(1228,9298276039463033012434),(1229,16175161566),(1230,8634085101539662078048),(1231,136905573965977),(1232,139104932831445),(1234,123709958037664),(1235,1139544861982859464),(1236,15101296856),(1237,1080943082922696719),(1238,127008090284242),(1241,12282380423),(1242,8633918497494601515146),(1243,15101264032),(1244,8781663605563560870048),(1245,68725785501744),(1246,1053958323832209555),(1247,70375052943416),(1248,563016481593081948),(1249,96218677321867),(1250,172627285393437),(1251,76473708761184222754480328),(1252,133605831123122),(1253,16175128798),(1254,128658364358860),(1255,1071985369074467014),(1256,1892574),(1257,109416568325161524142620687),(1258,14564352151),(1259,1013431975707648145),(1261,100617260769449),(1262,8523395679382683443335),(1263,1892577),(1264,16175079639),(1266,1974367),(1267,589330189346790657343809478856),(1268,8633995071330502918279),(1269,16107184225),(1270,589330187723269991831885373575),(1271,188574834630712),(1275,9335169527061367455961),(1276,114852565094406983399596124),(1277,8929224049554385174726),(1278,1139544311555612853),(1279,86443804561210571946672143),(1280,7564079388915934544008),(1281,106390195055573523063570461),(1282,8929066404872709161106),(1283,1139543211775828169),(1284,1855553419583356976),(1285,123709555400864),(1286,133603213631654),(1287,132506923581645),(1289,1071978770594906247),(1290,136903761952921),(1292,9335174029561080225960),(1293,842270998262898835),(1294,4722888963654916227154),(1295,1612416766616059942),(1296,8781438404139701903502),(1297,136905372663977),(1298,7969754636150751019153),(1299,114856254898140813816897643),(1300,1121520016703463627),(1301,623997044361407791259610415304),(1302,136905506881717),(1303,10551960980966120595481),(1304,1121529911972421813),(1306,129207516111046),(1307,16711876713),(1311,133055404237001),(1312,139101174333608),(1313,16980123816),(1314,1612398074985767010),(1316,129207515594891),(1317,8966117537701804040339),(1318,1121529913046376658),(1319,1121529913046393045),(1320,9298244511517399384267),(1321,136905372786904),(1322,1117015867454570701),(1323,8781704143458772025545),(1324,102266796662930),(1325,1094477525197996179),(1327,1071984270166646919),(1328,133055471313042),(1329,127008090284179),(1331,139104932995265),(1332,118209715232907),(1333,1135028616360984737),(1334,15975704559003095130154),(1335,139104932790453),(1336,1139547610023706784),(1337,139104395731121),(1338,576512433309696026),(1339,1135041812513890484),(1340,1135044011537268916),(1341,16712007861),(1342,1914089222441812010),(1344,999917878961684615),(1345,1013428126947156118),(1346,12214525975),(1347,1116992773347090489),(1348,1058448728716075162),(1350,1441220608355999797),(1351,16912490593),(1352,1747432393037717551),(1353,1013431976446197917),(1354,1819489987075645487),(1355,102816485294234),(1356,8781650089266986213515),(1357,119311374639250),(1358,8486322025257252274310),(1359,1949911),(1360,8781695141208057569449),(1363,1049465169229701254),(1364,1139547611231805608),(1365,9335174031211019157671),(1366,1121529913046163637),(1367,1040428282691272873),(1368,106115422847144),(1369,12953542824),(1371,122059079671950),(1372,118211057164423),(1373,1949791),(1375,1085498367919120557),(1376,8620303888645783627377463232553007),(1377,136904768676044),(1378,1135012671227568284),(1379,98416425255046),(1380,127005875363990),(1381,8781699616766715854990),(1382,118209782145162),(1383,8634085135073625366571),(1384,123160201347168),(1385,118211795402887),(1387,127008761372838),(1388,13651113095330943262802),(1389,1288108664573779990),(1390,9187451394953929654320),(1391,1878064824006098994),(1392,4722789847626051567654),(1393,11437499272096421175334),(1394,13208386729564038815782),(1395,9298240007917839073450),(1396,8486511180284925698087),(1397,1085489569477017735),(1398,128650578813027),(1400,1035947225669755014),(1401,1121528814340243657),(1402,9335174031210683621558),(1403,1071985919098724522),(1404,1121530463943221474),(1405,1540279456911474743),(1406,1925215),(1407,1080966175620202523),(1408,1085496717980573866),(1409,1008911879311859776),(1410,132506990272685),(1411,1085464278964977830),(1412,102816283992218),(1413,121510397894802),(1414,71937949244090909535092874),(1415,139104395583661),(1416,1040453574210543766),(1417,136349643186265),(1418,16175136944),(1419,138548934877277),(1422,8486321992267675230262),(1423,8781708649256550097071),(1424,138553297805468),(1425,138553498763357),(1429,1085496717980590253),(1430,1121530463741853863),(1431,1067475718978773158),(1432,589330187723269991831885406374),(1434,1441222257086570543),(1435,134705611301043),(1436,1121528814339752105),(1437,1974497),(1439,9187550532427431927977),(1440,133053390676114),(1441,132507124498605),(1443,1117015867252736089),(1444,106114617516192),(1445,134704335896755),(1446,134702456807590),(1447,75263823598275122662138006),(1448,1094503367748239538),(1449,1071953480082833547),(1450,1089973376687440038),(1451,15772401839),(1452,8302034753793348051097),(1453,1071984816164249742),(1454,1085473625149415592),(1455,918845935957803149),(1456,819740898048262171),(1458,778327),(1459,106114214731921),(1460,175930249584688),(1461,16175055023),(1462,15906275496),(1463,1071953480081793039),(1464,12282405014),(1466,12282093703),(1467,9187577558970112794774),(1468,1071978768581640331),(1469,8302034751597210828960),(1470,9298276032309361516649),(1471,1099011914909589718),(1472,1843375),(1473,1761455),(1476,122057535971463),(1477,1121523862846480534),(1478,133602945179814),(1480,1139543212849234093),(1481,85772310077578),(1482,792729751416569992),(1483,139104396075184),(1486,114856254898110027692744820),(1489,1824019977129787409),(1490,842273747646120104),(1491,1135041812513841332),(1493,9150404784419448447030),(1494,5111783788315420822729688700616904),(1495,41875732793879927379801612034477056200),(1496,1094498966211616915),(1498,702640709861343247),(1499,10470252679),(1500,102816619511955),(1501,109413689245831),(1502,133603213631623),(1503,842273747176325270),(1504,842273747176317063),(1506,75263934283242612441890950),(1507,9187491977930661314694),(1508,8781492450084345192587),(1509,8781474434036232470663),(1510,1058470170803429546),(1511,6899906535768945041547),(1512,127005875388591),(1513,1040434330542112918),(1515,9298280542513910939817),(1516,118209782268039),(1517,1085498367583723689),(1519,123708011577497),(1520,11437499272096421175318),(1521,100617059377302),(1522,10469466139),(1523,1288115261643644942),(1524,139101174399144),(1525,15385638485552437542959),(1526,139104933011688),(1527,963872585039691799),(1528,8633724777281158995983),(1529,9150620988537844391975),(1530,1085495069049110694),(1532,1396163716999208998),(1534,222654258888719),(1537,837770148085809267),(1538,98967926202513),(1539,1837537373954220104),(1541,16980074664),(1542,1071953480082866315),(1544,6493961063209630810248),(1545,213858971246598),(1546,136905574195431),(1547,1085498367852257456),(1548,136905574064281),(1549,9187573052624927580329),(1551,1085466478122492072),(1552,132503232192687),(1554,16175079599),(1556,1360113478899384337),(1558,72846562317888475188551850),(1559,15101263965),(1560,1094498968627724434),(1561,106114617417881),(1562,1071953480082833423),(1564,3468253621326899757070),(1566,213858702778378),(1567,891425031574052344718489354278),(1568,132506721984657),(1569,767614100285683728870908674075),(1570,123708011577489),(1571,1121520017172856989),(1572,6510092344),(1573,136905574113449),(1574,139104396075201),(1575,9003105611338009460948),(1576,9335174021314206245009),(1577,1071985917487882413),(1578,1414189110826254383),(1579,132503232192657),(1581,76171514204273412018692263),(1584,824242854582894726),(1585,1071979320485208237),(1586,12081045672),(1587,1612380482799722566),(1588,13288718411),(1589,139104396075057),(1590,1010267275345448851108805279782),(1591,16175128671),(1592,1121520017172832401),(1593,8929061901823508865193),(1594,238052857880624),(1596,9187491980684071370912),(1599,106114751635601),(1603,136345952133207),(1604,132506654736553),(1606,8781492448434943303822),(1609,1826902),(1610,139100771745960),(1612,9335174031210079502548),(1619,6752084843410267430929),(1620,102815881298077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573744,get4 s2573744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e940af80950641 0x5bc33040958082 0x25418f81ed0666 0xa7c02082890156) (w 0x1aa42e485f9096a 0x8c204ac7df0da2 0x5ac3198621074a 0x101c45c81a10c32)) (q (w 0xc3c59181e1144e 0x15fc48083cb06e6 0x1e52055c4fb0b72 0x2ac0a98157116a) (w 0x275451340ab8626 0xbfc15a856d1646 0x16e42b880ab04ee 0x240c10c831f1202))) (q (q (w 0x2543d0879909f6 0x17c3ef86a90da2 0x17e07180a5091a 0x1e5a04ac1bf14d9) (w 0x2e8a02fc79b00be 0x17c3cf40a5873e 0x1cfc35e8ca680bf 0x256402f40ab8de2)) (q (w 0x38e0b78c7280bf 0x17a118c5330675 0xbcc02fc91913a2 0x6fc3f38a748513) (w 0x276c4b94095812a 0x1a603483868643 0x1e9439681bf0c81 0x2543cc43338ece)))) (q (q (q (w 0x57c39f80ab0b92 0x256439f80410666 0x17e02f8289060e 0xc8412e82990ec9) (w 0x17c144873f063e 0x2cc4108405f92b2 0x2ae0838770812b 0x274448c886500bd)) (q (w 0x41e0c28b5280bf 0x592144c2d50fb1 0xa6604f809b00c6 0x30c2199c0cb022d) (w 0x20c524433b88a6 0x1cfc09c877486df 0xe7e3cd886500be 0xe421d2c48d1861))) (q (q (w 0x234408943df87fa 0xd404c4115822a 0xe7e48c839e87cf 0x1de43bf87ed0ef5) (w 0xe6629483988827 0x41a20ac9c70651 0xdf44894107847a 0x10764e7838f0646)) (q (w 0x8f420fc1850421 0x2fc5d844458a56 0x113623589d0817f 0xaa22ac5c71185) (w 0x191c40a402b86da 0x3d42148a808947 0x129e40a846b1116 0x12e60ca85331311))))) (q (q (q (q (w 0x63c046853711a5 0x11ac0ab86c6897f 0x11ac4b344c1902a 0x13c62928aba89d7) (w 0x259420183b70679 0xcf640a846b122e 0x1bdc1148be50925 0x1e6c3cc87650f42)) (q (w 0x14065ec888a8927 0x57c24989fd17d1 0x244426083f104be 0xc280818b003e) (w 0x100c48d8797091a 0x205439f846b0682 0x97e44580f5067a 0x1dd43cd82890e25))) (q (q (w 0x129c3cf873f04be 0x101c40a8a830f2e 0x11ac07a83410806 0x2341f8425f9116) (w 0x246c201825f0a6e 0x222c07a846b0682 0x1448d83c1177a 0x97e44580f515a6)) (q (w 0x1456983c11235 0xcf41b184ea8983 0x130412f888b01ea 0x107212fc88b01ea) (w 0x129c23583410a52 0x97c278825f1116 0x2b5c2b282b684bf 0xf040ca80f5067b)))) (q (q (q (w 0x1440a83450842 0x222c235825f13ba 0x21ac082847e84bf 0x2642082c81508d6) (w 0x55c2d982b31642 0x129e5148a6a868b 0xe44041813b02c1 0x25bc2428345094e)) (q (w 0x27541fe810512e2 0x11ac2b4856f1392 0x3cc00480f1102a 0x416246825f1116) (w 0x1e40b982190365 0xe1c01c84f90a36 0xe442b8804d0106 0x275426b83650ace))) (q (q (w 0x101c21383f9122e 0x1e2c40a846b08fe 0x1bdc5f281a88073 0x1e63cc873f0eca) (w 0x25d43cd813b82be 0x20544db88151702 0x10641ba83a88353 0xb5404887d90cb2)) (q (w 0x26dc0d4877502c2 0x1c4c22c89170692 0x1e7c01c846108ba 0x27f413e82af0f16) (w 0x2e0424681050e7e 0x1e5c078847712ea 0x1e6c12f80f30012 0x266201cc8151116)))))) (q (q (q (q (q (w 0x6a6214842113aa 0x11521a2c96f1331 0xd26113876517ca 0x4ea1bacafd0919) (w 0x1e6209dc81502ae 0x1dd416a865909f6 0x158c2d8879f0276 0x121439f810504fa)) (q (w 0x1c4c3cd87971702 0xe40d487a101e2 0x2423588150f9e 0x41612f888b01e6) (w 0x4ec1d4c3490ee9 0x2a4c5c084850e7e 0x24941ff825d066a 0x6a43e781050ade))) (q (q (w 0x3cc004881508d6 0x222c01c879b04be 0x1f943cf403986ea 0x10a42b884870656) (w 0x15ac2b78405080e 0x11ac13f83bd1496 0x1e43cd4105902a 0x106614487748353)) (q (w 0x1cfc3cd81a9060e 0x120c22f84928353 0x1e6c40a846b0276 0x6a420c84558e7e) (w 0x14dc04188030e7e 0x1e7c389838f0722 0x101c214842b07e6 0x11ac1db832906ca)))) (q (q (q (w 0x41400488151216 0x222c01c87970f36 0x11ac438441984be 0x200c09d4487902a) (w 0xd22249c8151702 0x200c15a873f04ba 0x124c3ba85cd0a6e 0x10643cd84851526)) (q (w 0x11ac01c88151216 0x20b444943499116 0x101c3ed86c10d1a 0x1e7c202832b0ae2) (w 0x205423584010852 0x11ac3e783490ace 0x1e5c3cd81050012 0xdd412f888b0072))) (q (q (w 0x41627d86588073 0x1e21a4c77505aa 0x1bb45c0889d060e 0x222c079890b08b2) (w 0x196203cc79b102a 0x27dc38984f905aa 0x1cfc4c084010856 0x11643cb846b1702)) (q (w 0x1e7c40a80f31216 0x242c1dc866686eb 0x1e41ba87748773 0x25bc445879b0072) (w 0x24079890b08b2 0x1e6445825f102a 0x168c19583ab12d5 0x1acc3eb897d15b2))))) (q (q (q (q (w 0x11ac36886d70d1a 0xdd625a84890b8e 0x1e6c3cb88a70f39 0x3cc06182b48833) (w 0x227409d83488927 0x1c4c5c087970e7e 0x11ac241847f0856 0x222c3d0881501e6)) (q (w 0x11541d443498f36 0xad444e801b04ba 0x17345c0838d0e7e 0xe0c22f879b0f2e) (w 0x124c202847d0856 0x20541dc87990692 0x252444580f308d6 0x24079807908d6))) (q (q (w 0x28aa00dc88b04be 0xc9c00d879f0852 0x24079890b0772 0xe412f881500f2) (w 0x6e40a89751116 0x1e62b9837513f1 0x1e7c0b082f30351 0x1bb40ab8713080e)) (q (w 0x1c4c24182890eea 0x1e5c23584070856 0x222c5c0873f0f36 0x11ac23f879f102a) (w 0x109c51f41a9902a 0x97c22c81a884bf 0x6a640a80391116 0x13602682ef0a39)))) (q (q (q (w 0x9b21a4c2290ded 0x5d4449868f10aa 0xe4419583f90572 0xa243ba813b009a) (w 0xd945c084830e7e 0x101c21589170e26 0xe440a85c708d6 0x1e6c3cb801b1116)) (q (w 0x6a43d0879f0f32 0x112403c404d8946 0x1e7c0d4804d0f42 0x1e743cd87971116) (w 0x2eba026c7990072 0x1342148943090e 0xe440a888b04be 0x123c235801b0f9e))) (q (q (w 0xd243cd401b8072 0x6e4f2801a8073 0x10a421084270829 0xe04344404d8a52) (w 0x14a420e83351226 0x6e226801a8277 0x1dd20d4ca630011 0x36c155426d82be)) (q (w 0x5743ba428982fe 0xdd624488cc8693 0x27341be81970a95 0x65e3f98ad710ea) (w 0x65a1c6c01b0ea9 0x13e42dc41978a52 0x1b0c42a81971226 0x109c38982cb0b4e))))))) (q (q (q (q (q (q (w 0x14a44d484070856 0x222c00d88150b8e 0x1e743cf8573071a 0x14dc39f43a98922) (w 0x1b241958ac1071e 0x10643ed87e506c2 0x12d427d857308d6 0x1e743cb84890f36)) (q (w 0x11ac1d4823112d2 0x1e643cf888b102a 0xea63d08afd0922 0xb2c16383490e25) (w 0xea21a4c38d102a 0xea6445881512de 0x65e24881970461 0x18021dcc04d1029))) (q (q (w 0x8e433581730516 0xd2c3ba83310466 0x6d410882190636 0xd8427184e909fa) (w 0xcac39f8537071e 0x5ec0ba817f0306 0x1a3434d849712fa 0x12d436586c10cba)) (q (w 0x12241dc879b11ca 0x101c1a481970f2e 0x171c235847f0906 0x1e744458b650036) (w 0x1e6440a83a9071a 0x222c40a896f0f3e 0x108421385968307 0x2054235896f08fe)))) (q (q (q (w 0x60e44583a90306 0xee420e83f30689 0x25bc2948c6f091a 0x65e40a846b0842) (w 0x2aec29b82890e7d 0x1e5c47286cb0c86 0x60c0cb879b089a 0x10ac38982cb080e)) (q (w 0x222c40a896f0f3e 0xd940d44183871a 0x11fa0cbc7f3139a 0x25d440a846b0306) (w 0x89c1364183902a 0x1fcc1bd89cc84db 0x222c0c1846b0276 0x8c403c87968277))) (q (q (w 0x1e64248813b0f36 0x1e843ce879f0892 0x60c445825f08b2 0x295a03ccafd102a) (w 0x14a409d845908ba 0x222c0c1881508d6 0x8c62e388be8277 0x9742a18649054d)) (q (w 0x15c40af85690072 0xd2408282310eea 0x60c22488150b8e 0x5fc3cf84b500f2) (w 0x1e63cd84fb071a 0x10ac38982cb04a9 0x11ac03c8485080e 0xe3444588150b8e))))) (q (q (q (q (w 0x138203cc79f0f36 0x256c0af87130072 0x210c32a88070eea 0x26dc06983490556) (w 0x1e8422c84271216 0x123439f817f00f2 0x2aec29985370f2e 0x60c40a813b0f36)) (q (w 0x1e64445879f071a 0x10a43f1407995fa 0x20540c1888b00f2 0x5840768332820b) (w 0x5cc12182410076 0x29a449a80090a96 0x1164242801b1122 0x1b142358a930306))) (q (q (w 0x222c40a80790852 0x2eb42d8413b8e7e 0x86412c813a82c3 0xe542a5832b00e6) (w 0xe341bd83811276 0x2a9c25984d10f2e 0x65c0c184591052 0x1e440a84290d8a)) (q (w 0x4ee00d846b1116 0xe2118c8850305 0x20540bf820704da 0x15ba01cc79b071a) (w 0x241de8401158e 0x18c401c873f0116 0x13ec2b885b70db2 0xe543cd85b100e6)))) (q (q (q (w 0x8c4194837b0276 0x65c3cb848d020a 0x121422485c70d8a 0x11ac44580790852) (w 0x20540c184590f42 0x28dc24c41058f32 0xe403983910656 0x1b441bd86310d1a)) (q (w 0x5fc2db83290db2 0x1cfc27d857107ba 0x14dc3cd85b10f2e 0x1e6408285290a66) (w 0x12141c684490b8e 0x11ac03c888b0852 0x20540c184590f42 0x2c8201cc46b12b2))) (q (q (w 0xdaa082c1510c46 0x741c886c50a5e 0x242c08280f70006 0xc8c19a8a3f11d6) (w 0x6c23584850072 0x205403c84290306 0x7bc038401b9116 0x2ce201cc099013e)) (q (w 0x18942638bf5034e 0x4160e98a9c80f3 0x1d4209dc01b0fbd 0x173c3e1418391b2) (w 0x1943cc41978bae 0x173c2e887c080cb 0x95600d86e48463 0x2da212cc01b1375)))))) (q (q (q (q (q (w 0x6c495425f8cba 0x6c0bf884c84db 0xcce581877c8513 0xc7a1a2c157188d) (w 0x65c3e443498be6 0xe064ce87a6832f 0xb9a1c6cb4902e5 0x175c3dc42e79072)) (q (w 0x175c3cd43a98f76 0x17643d243b98f3e 0xb6c39f81bf00da 0x1056213845887bb) (w 0x1f4a20cc01b08f5 0x10ac242441d8036 0x4e600d8138889b 0x1bba0cbc231032d))) (q (q (w 0x2cfa118c6fb02fe 0xe043d644558a6a 0x117e17c81728703 0x11ae3d8817f0eb9) (w 0x11ee2d088530f59 0x11ba23ec01b0dc1 0x6c0a2446f8036 0x52600d8148828b)) (q (w 0x50a0a3c01b028d 0x6c1f641438036 0xfbe00d83ee87db 0x226a1f5c01b07d5) (w 0x6c44c44878036 0x128e00d87d48927 0x24a2253c01b10c1 0x6c48e44d78036)))) (q (q (q (w 0x138e00d865e89c3 0x254206fc01b01bd 0x6c2e444eb8036 0x13f600d86de89e3) (w 0x2582280c01b0dc5 0x6c404451b8036 0x156e00d87ec8a3b 0x1fba2b2c01b1439)) (q (w 0x6c5f3456d8036 0x15ee00d89c08af3 0x28ba2bfc01b12bd 0x6c47e45978036) (w 0x16a600d8c388b43 0x213a2e3c01b15c1 0x6c53a45c98036 0x17ce00d88228bcb))) (q (q (w 0x19a2fec01b1091 0x6c4bb40678036 0x16ee00d85ba8bff 0x22e2020c01b0081) (w 0x6c16846018036 0x186600d862c85a3 0x2b6a312c01b0fe9 0x6c501462d8036)) (q (w 0x18de00d89548c67 0x20ba02fc01b00bd 0x6c1cf46418036 0x104e00d8412873f) (w 0x3622a0c01b0a81 0x6c4df40d98036 0x191e5f18bbe8037 0x279a324c01d1795))))) (q (q (q (q (w 0x19662a5896d06fa 0xfb232fc17f0925 0x9c5dd46618cf2 0x1a160bf810c8ccf) (w 0x66a344c1bf125d 0xddc109468d803e 0x1f8c23f4377960e 0xbbc4a78ab08d1f)) (q (w 0x1aae2e8879a8d37 0x4fa356c07b0291 0x2d342d846b380c6 0x1b0e17980748d77) (w 0x592226c4710899 0x2a02035c09b00d6 0x1a2363c47501ea 0x11d41cb40698a32))) (q (q (w 0x1b2e23a84008d93 0x51a14bc2971659 0x14b40a446cd8246 0x3e2367c07b0a5b) (w 0x18e2369c003000e 0x27a31cc3c7015a 0x11d4588406b80d6 0x1b6630b84f08daf)) (q (w 0x1b4236fc1bd040d 0x1b8e2de86e18276 0xf2372cb590905 0x86420e435f86be) (w 0x146e0df851a8e0f 0x24a388c27b1435 0x1c7615c82b5031e 0x1ca62a381af0a95)))) (q (q (q (w 0x20f239ac4890f75 0x1d0e29485cd08e6 0xe5404d805103ed 0x1d261f481728e8b) (w 0x76c0ef808b16f1 0x1dd42ef879a83b7 0x1d364bd85568e97 0x1a3a3a4c8f10e91)) (q (w 0x1d0c3a547638c46 0x5fc13486b48e87 0x60e54381828d6b 0x5ca24ec49d0919) (w 0x4ec504474b8a92 0x1df640585b28edf 0x1d3a3c4c07b028d 0x1e3e47f87690b92))) (q (q (w 0xfa629483e90ef9 0xfa23bec073090d 0x1d0c24343e994de 0x1ece31287648f27) (w 0x1f062ac86b708f9 0x12523e2c1851281 0x734510432d865a 0xfbe33c83ee8f8f)) (q (w 0x9523e4c6e10b71 0x2b7c27e47cf8e86 0xa6c149856a8fa3 0x172c0e684508fa7) (w 0xc4077811288a3 0xbe617c8ca88227 0x5123eac3e70651 0x13c22147d9823a)))))))) (q (q (q (q (q (q (q (w 0x1f7e35885008fbb 0x1f22228c4510a45 0x61a3e4c4fb0ba2 0x2aac1084187811a) (w 0x84c34682108fc3 0x1f8e50a86228d1b 0x207a26ec15f09b9 0x54437241938326)) (q (w 0x1f961508c3e8dcb 0x1fb660a8a7714a5 0x1fbe2a6821904b1 0x1af23fac7430035) (w 0x1fde103820901aa 0x19a6204840d0cd1 0x2172330c66104a9 0x243a1cec39d0746))) (q (q (w 0xd5e1ca839706ae 0x1bfc03d85370e8d 0x311c0cb43a382be 0x178a230c48308c2) (w 0xdc4352432f865e 0x201e17981968e8f 0x202642d82e9041d 0x26da405c74309f9)) (q (w 0x14dc044835786ae 0x2036239848308e6 0xfb23efc7df09d1 0x10ec5bd480f912e) (w 0x1dd221dc9b708e6 0x8643a18815883a 0x14cc0178af0903b 0x208e1ca80990722)))) (q (q (q (w 0x13c43188ab10f1d 0x1cfc21a842b131a 0x10f4239819700be 0xe0c411807313be) (w 0x9444db842b086a 0x2074376824b048a 0x11cc10c880d0876 0x170c49a42459082)) (q (w 0x1d418f438383ea 0x10d641c89c480eb 0xfa221dc5d104a9 0x8a42e445c38d26) (w 0xdc04d478f80f6 0xda40eb8bcc806f 0x208e4138b96901b 0x128e16280db0945))) (q (q (w 0x1ffa412c07b0b75 0x7542988213034e 0x20a603d8492904f 0x115a416c473009d) (w 0x306407c44578a5e 0x25bc07c482f8852 0x121a419c01d02ba 0x34c419883d88f6)) (q (w 0x1354179816100e6 0x9f44a789850692 0x9cc46b85b304f6 0x29dc417883c9067) (w 0x1cc069827305e6 0x7441983b5129e 0x121a1dac27d04f6 0xed43a1807301a6))))) (q (q (q (q (w 0xc941ae82949067 0x9cc13e8a7909b2 0x111460f8b06852b 0x14c458f444584e6) (w 0x1f0624487c0907b 0x21061fb8bc50fb9 0x2126027847501f1 0x1922303c94f0c0d)) (q (w 0x19262e5809305d2 0x213612b85bf15e5 0x213e02088ed090d 0x299c429c9eb0f29) (w 0x172c426873f109e 0x1e5418c8066909b 0x1d0c09d873f0caa 0x6cc10c884d0496))) (q (q (w 0x29e464a835d0b5e 0xabc069827d06ba 0x9cc0498649002e 0x166426a8c94909b) (w 0xc9442685b10b66 0x1e6a426c47304e6 0x16c42cc83e9166a 0xe441b583270886)) (q (w 0x945ba879500ce 0x197423980ef109a 0x19e04980f509e2 0x11ea2ccc6450f45) (w 0x1d0c34d864585e6 0x19e033827d08e6 0xfaa427c36b0721 0x147433b807d0002)))) (q (q (q (w 0x174c31b847d090e 0x1e6c09c87748003 0x164435782f310b3 0x21343d084571342) (w 0x115e13e8067091e 0x1abe26881d102e5 0x1e143ca84110001 0xba429140018e26)) (q (w 0x29e4357829502da 0x9cc03384570b6a 0x1cfc13e848f0b96 0x43d040678c92) (w 0x34c13e82db0f3a 0x3bc39f80f50016 0x12b4266817305f6 0x9f4324847300ce))) (q (q (w 0x24c01282af04e6 0xe1418c87748003 0x16cc41d81af0136 0xc8c193837f0886) (w 0x1974294839106d6 0x5c4ac874309e2 0x9400080ef0b9a 0xb5c0498b7501ea)) (q (w 0x1043ca40678002 0xbcc256c47b08af 0x202413e869b0e7e 0xabc0498b7500ce) (w 0x1c9c243406784e6 0x1e82324c73f0a47 0x57c32486ab8d56 0x1a6c06982f3063e)))))) (q (q (q (q (q (w 0x19c1398b751012 0x1b0c13e82af0126 0x275c0aa8c788c93 0x10743bd445b88b6) (w 0x1aa234dc74309f6 0x150a357c7430276 0x1cfa34dc7430d36 0x213611386c39702)) (q (w 0x7f43bd8c6909cd 0x121c5c0873f044e 0x216e3a1880b11f2 0x216c27d884d0ef5) (w 0x2d7a34dc6af0d36 0x4e439f46af86fe 0x1a6c3c18b81109b 0x945ba80d30f36))) (q (q (w 0x29e425980930c92 0x1a6e139806704fa 0x205222ec45d06d5 0x16ac0b981b30432) (w 0x19bc1be85c505f6 0x1d0c1c8845d08fe 0x2dd415782730d36 0x19c0008025002e)) (q (w 0x44ac80930c92 0x302a000c0011232 0x1f0437d406782da 0x1e4c03d86fd0e02) (w 0x24e5338743049e 0x6cc48a85150a9d 0x8f4049873e8367 0x288c2d785710366)))) (q (q (q (w 0x974033817309a2 0xabc069827304fa 0x24e0e9844480cf 0x124403385270a41) (w 0x294a033c2af04fa 0x13d424783670d26 0x19c0ec863f0a12 0x3e2033c00104fa)) (q (w 0x24620d9c423142a 0x133c0d983271082 0x400182af0126 0x9f40338a7904f6) (w 0x13c48c41d984e6 0x1bea1b3c0f9049f 0x25c37e870100c2 0x232c039807b03e6))) (q (q (w 0x5943a1880b090e 0x26a41b380f1007a 0x1cfc26884cf01a6 0x15c42478b010c0e) (w 0x19d45e78ac50b62 0x9ec12e81d90b62 0x13440b981cf0006 0x19c3f6860714f2)) (q (w 0x4049827d04e6 0x1843cc403d855e 0x19e46587970f3a 0xf4c1e040939016) (w 0x83c0d78294812f 0x9f453c8833111a 0x74c01e82af04e6 0x29dc41741658002))))) (q (q (q (q (w 0x298404b85b0839f 0x74e2398a70812f 0x7662398bc70d1d 0x11ec107c4570e7d) (w 0x202401e800303b2 0x9ec1578001076a 0xd9e179827304fa 0xd1a0ecc00303b1)) (q (w 0xc8c1b2839107f2 0x24a1a3c0030366 0xd1c049c5b10ae2 0x270c424895913a2) (w 0xc12e82e91816 0x9ec000836703b2 0x1d0c069877d04fa 0x6cc0b041d986ce))) (q (q (w 0x73c14c41619242 0x11fc14c41b38006 0x24a0d9c0f10366 0x5840d980f90222) (w 0x176c37f40938006 0xe14243807b0e0a 0x6c409d86a90126 0x97414a81af09aa)) (q (w 0x1d0c00080d304f6 0x1cfc1398a790966 0x5944ac827d06ce 0x2744419803d03b2) (w 0xf42398848807b 0x400181d902ca 0x2f4c62d400184f6 0x9f40b98bd70572)))) (q (q (q (w 0xb4201ec00104e6 0x8e420f40938082 0x44613985cb02e6 0xbc408880930e7d) (w 0x21e4177827d05d2 0x754137409385e6 0xbcc01e80928223 0xbb4205409385de)) (q (w 0xdc039861882c3 0xc8c5dc8071036a 0x110c07c86d302c6 0x16bc1fb858905e2) (w 0x6ac0d38a790b66 0x1d439f8ab102de 0xad406981751366 0xacc1778161009e))) (q (q (w 0x83a01bc2f30126 0xdc0b082f310f2 0xde04982b305de 0x1f1203ac5cb153d) (w 0xc04049c1730472 0x9dc15a4165860a 0x1e6c2fb843a8367 0x23cc2a580730af2)) (q (w 0x1e843b2830303ea 0xdc0b282330b96 0x1dcc366873882cb 0x1c4c06e8148839f) (w 0x21e20ecc4750f0a 0x22dc3ca420f8ce6 0x1caa119c23f0482 0x189430686830c66))))))) (q (q (q (q (q (q (w 0x9be3c287a1081e 0x1dcc05586370e49 0xdc3cf887904de 0x34c18082ff0f2a) (w 0x1c45ca40ab96e2 0x110c0b186d3064e 0x16c4267810f06be 0x5940558a7b165a)) (q (w 0xbfc46d8b7102de 0x1c618e829b110e 0x1e843ce8b130c81 0x1f4c2d8879f10f2) (w 0xfec1fb80f1162e 0xc0417f829b00e2 0x238a038cb710f2a 0xc7a038c071027a))) (q (q (w 0x24a038c0710466 0x12b2038c07102ca 0x5cc39f85cb10ee 0x16843d2409380e2) (w 0x4f64f580408157 0x299c0b2c73f0f2a 0x160c049c09300e2 0x8cc182847a8467)) (q (w 0x1c439f87950082 0x2ac3b340938126 0x9742bf40ab8082 0x115a119c0d3056a) (w 0x1c439f809310f6 0x83e123820e84df 0x83c0b988ab10f1 0x1c439f87950082)))) (q (q (q (w 0x1e42123c26f0126 0x91c1ee892f08ea 0x1dc438f83070e6e 0x1e5402085d910f2) (w 0x13c01b873f0126 0x2a3c020409380e2 0x1c439f83010f2a 0x17643b340938126)) (q (w 0x311a123c06d07ba 0xc7a0aac15508e6 0x263a11fc15f047e 0x1732137c52f1426) (w 0x1c629b8b8100e2 0xad417781851749 0x48c28e427b8572 0x54c14ac7670e5a))) (q (q (w 0x57c14a429982be 0x18b214ac31f0db6 0xa5429142d18bee 0x104299894d12e6) (w 0xabc01180d30e7e 0xc8e4a588dc852b 0x163214ac2950b99 0x252c18f897f03da)) (q (w 0x3154568435f8566 0xa641af43678ece 0x1b3a14cc0d30082 0x10d4270435f837e) (w 0x1bac1af8730876b 0x97406980d9076a 0xb9c0a240d982ae 0x36435e87e701aa))))) (q (q (q (q (w 0x25640ab825d01a6 0xacc12e89590156 0x36639f82950532 0xd9c3d683810d7d) (w 0x2564159825d0082 0xb9e3708b9c8083 0xb9c3b985a10f79 0x16bc5f685710082)) (q (w 0x14144bf81af12b2 0x97414c80d9063e 0x1cfc02f82950566 0x10bc07382028083) (w 0x1dcc3e182e10c9a 0x1c9c10440d9921a 0x354170864d085e 0x2fc43fb40e78d7a))) (q (q (w 0x2fac31442958406 0x10a45f74299852a 0x13ec03d8add0926 0xa643b6876b0de2) (w 0x39e0af815701ce 0x39c18f81a718c9 0x36612e817501b2 0x39e02f8429169d)) (q (w 0xb9e3788bef1051 0xae439f829301b1 0x10402f8883056a 0x1bd4114829881b3) (w 0x27fc104435f8f1a 0x1934327842f0bee 0xa6406a87e705be 0x5d439f829986be)))) (q (q (q (w 0x39c44182b504ba 0x36418380410572 0x252c52142df80be 0x14121b3c15f06bf) (w 0xb9a1c0c31f034e 0xd9c16f82e78d7a 0xae40ba873f01b2 0x104073805f1106)) (q (w 0x26944dc40d992b2 0xa4c63240e782be 0x2aa16fc31f1296 0x10415a825d12b2) (w 0x106038873f01b2 0x29ec29984a501cd 0x26dc19183210872 0xacc11f815f063e))) (q (q (w 0x24041834680e3 0x1c5434487868157 0x4f43b387a50e5a 0x1cfc2d980ab01e6) (w 0x5cc0c2818d0356 0xd7c0ac8301060a 0x1c423d8959060e 0x10415982b50046)) (q (w 0x21ec1b3819680e3 0x2ac14980708157 0x11ec18281730082 0x2ac03882df02be) (w 0x1843df40d98082 0x204c5968aab0ae2 0x1cc06982b910ea 0x1adc0a5814709c2)))))) (q (q (q (q (q (w 0x1ee4327864b0bee 0x1ccc57f895905c6 0x56412e829f0eda 0xb7c0af847b02a6) (w 0x10405580d900e2 0x1ea42cc855880c3 0x21d45968aab0ae2 0x1cc3c380d30572)) (q (w 0x1adc0a3892309c2 0xb8c327864b0bee 0x1cb438a89590246 0x11ec03085dd0ece) (w 0xb7c0ac815f02a6 0x104055807104ba 0x10a414c82e680c3 0x5743ca407182c6))) (q (q (w 0x9740ba873f00e2 0x14bc15c8381056a 0x6ac2d983070b9a 0x177403082b9030a) (w 0xb4431740718082 0x14fc47786fc8157 0x2ac14a87e70452 0x1bc337838706c2)) (q (w 0x5b421486d305ce 0x25640b1810f01a6 0xc1c2e085bf021e 0x1cfc1c08b2d0b66) (w 0x5d40c2818d0356 0x1be038804100c2 0x13344ac848d0f15 0x1bc055cb5517da)))) (q (q (q (w 0xae2037c16f00e2 0x58a038c16f0156 0x1e32055c10f178e 0x1c6c05580f3125e) (w 0x2ae399876d021e 0xad412e88af18a9 0x15c43df84890156 0x2aac2d9861f060e)) (q (w 0x204c39f8381165a 0x6140c5818d0356 0x1db44ac87b900e2 0x1be030829f00de) (w 0x5bc0b68157061d 0x1c6037804108f6 0x11ec0388461107d 0x1be0b7804100de))) (q (q (w 0x27444ac8c4f16a9 0x26dc24184150b82 0x5bc18f81a7134a 0x2092038c19710f6) (w 0x219439f806d0452 0x55c39b812312b2 0x175c3b8870300e2 0x2bfc2dd406d90f6)) (q (w 0x1c618f8219060e 0x1ccc57f892d0d99 0x6fc03d807102ae 0x256443283a90e7e) (w 0x65c036876d0dfe 0x184020806f10f6 0x104521819680db 0x9d40a3406f80da))))) (q (q (q (q (w 0x11ec0ab83a315fe 0x14143dc8a430eda 0x173429b852f0e7e 0x1c603680610082) (w 0x17342998aa9082d 0x2194037806d0602 0x2ae5c0847a80df 0x1ec2dd89591219)) (q (w 0x8a40ab87390246 0x1c14055873f0a0a 0x1744037847b0ee6 0x104030806d00e2) (w 0x1a042bc40419232 0x21e402f406197ca 0x1be42ec870280db 0x1c6091882480df))) (q (q (w 0x26dc2418a0708b1 0x39e119851c81b3 0x104049c4730125 0xaca087c2f30083) (w 0xbbc01e813d82c2 0xdc087806d02ca 0x409e40378082 0x17a01ec2ef04f6)) (q (w 0x10401e805f900e 0x10201ec03708e6 0x17e01b847300be 0xae2036c86f006d) (w 0xf62000c2b30002 0x1b429982ed05e6 0x1b6020805f0002 0x1b4c05c89591369)))) (q (q (q (w 0xad442f8429178e 0x1b413e8bbd05de 0xf402f88830002 0xde020803708e6) (w 0xde01b80931231 0xcfc1de80f30809 0x1060f48710807b 0x2f4020802d1249)) (q (w 0x1e40180070e22 0xb613e85cd0676 0x14c22983df1249 0x24401802d00b6) (w 0x3e2016c5cd000e 0x3c4618404187be 0x251424689250082 0x18f4004805500ba))) (q (q (w 0x17344018007005a 0xb62e6853304fa 0x9f429785330749 0x173401680f5000e) (w 0x1f043bf40079006 0xb63a1877b0ef2 0x1f6a020c4d512e5 0x103c20c4053881e)) (q (w 0x17e0c5800080ab 0x159a036c52b020d 0x1d45bf40938b0e 0x2e62e9863280eb) (w 0x2a62078c52717b5 0x177c59a40f38a6e 0x43e29a8aa0820f 0x91206ac2db01a9))))))))) (q (q (q (q (q (q (q (q (w 0x7d4088413d82b6 0x36623980d88297 0x1020a9c52b06ed 0xf8c40740418996) (w 0x5962f0854082c3 0x1962050c33d0141 0x1d0c18c418d8a52 0x2acc3a142338626)) (q (w 0x9162eb8600847f 0x1b8a13ac7430825 0x83c3a1427b8baa 0x1e62938078841f) (w 0x632137c47304dd 0xce4194418d88e6 0x61e29b8186852b 0x30d214cc4cd0919))) (q (q (w 0x1a74104429f8432 0x48c3b842d189ce 0xb7e57f85d70e6e 0xb9e38185d70dfd) (w 0xc6639b85d70e65 0xc863b685d70ee1 0xc8e39c85d10e65 0xe4a19ccb4b1659)) (q (w 0x14dc606433b8a52 0x152c0f38546867b 0x1d520f3caf70a16 0x138a1a3c71301b6) (w 0x1c543d582cb01b6 0x26412b435f8eae 0xd9e0e6868c84af 0x85a1bbc5790ec9)))) (q (q (q (w 0xe062e588d30396 0xaac138c28d04e1 0x7d44c5428d855a 0xe1e163893283eb) (w 0x21611d85cb0109 0x1ca20c2c1851419 0x59c46743938b96 0x3ac40280088747)) (q (w 0xed62c58af8874b 0xe421e9c4b318cd 0x235420e43dd803a 0x1240f181c487bf) (w 0x3f20e2c2e305c2 0x3f629483350ff2 0x9fc1de803d16a1 0x2f943b2403d88ea))) (q (q (w 0xfe62fb87b287ef 0x17921bbc5f706ed 0x182c30743fb837e 0x145db8a048827) (w 0x7be0f78256882b 0x6a212bcab70e7d 0x1b143f9839700ae 0xec61d884948353)) (q (w 0x2d7220ccb7102e5 0x12243b4441f81e2 0x2c743ad44358ed6 0x172c346804e8877) (w 0x114e0df8800888b 0x131222bc34b12f9 0x189c0e344598d32 0x117640c8a88838f))))) (q (q (q (q (w 0x1f8c311866f07ad 0x14cc52f43d78b0e 0x120e01b877488c3 0x12960008b410565) (w 0xae2256c4b31489 0x136c1ca44c59222 0xe4401284c48997 0x244c62b874489ab)) (q (w 0x13d629b89ce89b7 0x842a5851906d5 0x13f2284c5290006 0x199c55b406780ce) (w 0x742624519811a 0x1d0c63a44d589aa 0x1464278848311aa 0x22f228cc0370e86))) (q (q (w 0x246428c4521803a 0x12e45de84908a33 0x1ec43e86ac8973 0x13c437b85f7044a) (w 0xdc3a1873f04aa 0x30843cd42258906 0x1e5413986f7074e 0x172c0c782151366)) (q (w 0x14642398225011a 0x146609c871a844b 0xdc3a182d50035 0xb563cf87130906) (w 0x9cc26d8c571821 0x2bac01780ef0562 0x14a40438397004e 0x9e16a804f044a)))) (q (q (q (w 0x194c3728a010071 0xc013847302b6 0x89416a802f010e 0x56c09e809e804f) (w 0x29541ed82948073 0x69c0898a250052 0x3bc04f81ef04a6 0xdc043802f0072)) (q (w 0x1d0c38384828053 0x1abc26a409f806e 0x21c0178039009e 0x53404f809b03e6) (w 0x21c01780270052 0xaca013c2d5044a 0x2740648029974a 0x22a425c81390f36))) (q (q (w 0x120c39f8027032a 0xa2013c225010e 0x63c29b8905191a 0x9e1128087004e) (w 0x45c0a686050b61 0x1f741cb40298232 0xa421e843f086e 0x1c74112802f010e)) (q (w 0x199c07782b50006 0xbec62d4029804e 0xa401cc529005f 0x415a827302e6) (w 0x8941a180ef177a 0xe2014c02700be 0x25cc0008bc1177a 0xba01cc02700be)))))) (q (q (q (q (q (w 0x1644596402f8492 0x11cc035409f98b6 0x27c0e88c570a12 0x642478087005e) (w 0x25cc5e082730072 0x89401b8bbd0002 0xa6014802700be 0x9c01481950001)) (q (w 0xa40c780008053 0x2c340b94027804e 0x2340c78003004e 0x2fb418640298a6e) (w 0xa40d780e3005f 0xc0138b0d006e 0x14dc046818f042a 0xa40c788868053))) (q (q (w 0xe612c87a08053 0x147202fc94709e1 0x304c491406b97de 0x1e6a043c2cd1522) (w 0xa4241873f0272 0x1074043871a813f 0x21e278865d0272 0x1302064c4c708c1)) (q (w 0x6540018acd0142 0x120c014884c8143 0xa6064879b0142 0x11fc0a8837b08d1) (w 0x24c52684c5090a 0x264c59b8b4b088e 0x140778c19087a 0xf7a050c4730052)))) (q (q (q (w 0x11a426781550e86 0x16cc23f837b0652 0xcec1ef40c988e6 0xdc3a1845b061a) (w 0xfdc2bf806a81df 0x2e04064843901de 0x120c01b874304ba 0x1ae23984d50142)) (q (w 0x326014826f16a1 0x1ac064801d0575 0x16241df858b0b0e 0x263c353406b800a) (w 0xefc03580290872 0x32603585b1000a 0x1ac06484330b61 0xfdc638862c80d7))) (q (q (w 0x1d0c3e7851d0bee 0x5bc50c80388193 0x14a43cd8b55044e 0xe639f80290906) (w 0x13e42198c2f04f5 0x16140c6854b131e 0x2c5b480870432 0x13c432e87cf0bee)) (q (w 0x2d0420d40ef8e86 0xfa433785150a8e 0x1ac5c080050052 0x17dc07787a1010e) (w 0xdc3a1800b0f9e 0x28424187850052 0x105a043cb810e7e 0xe40c58973052e))))) (q (q (q (q (w 0x2e0401480870a52 0x2fbc064403980d6 0x28423980370072 0x1b1a01ccb810e7e) (w 0x9c01c806b8852 0xcec0b9403980d6 0x2d04035c9b304ee 0x26cc01380050316)) (q (w 0x28600284a4810f 0x1ac0b684d1005d 0xdc04380a1171a 0x1843b2402f804e) (w 0x33c15b813f04ba 0x123400389870a26 0x5a451a837f14c2 0x10b448f8073003e))) (q (q (w 0x1ff401084230862 0xd0448d8ad31166 0xbc23a86c701ea 0xe40148037000a) (w 0xce415a401f8a52 0xa407a891b0572 0x1302010c09f003e 0x840138bbd01ea)) (q (w 0xc25f401f803e 0x30c405e88028043 0x13ba013c27d124a 0xa63a185d90ba6) (w 0xbe001808b0209 0x15340018aa716a5 0x2ce434681e903be 0x96a01cc52b0482)))) (q (q (q (w 0x9dc618406182de 0x7542988ae680d7 0x27e06d86ce810f 0x1c2050c43d0161) (w 0x1b34309842f0dbe 0x121c35889d28163 0x89c20e40c98a02 0x743ff40cf8e86)) (q (w 0x20e436640ef8046 0x416239835681eb 0x44e0b681ab0129 0x13da08cc47316ad) (w 0x4f62e582130712 0x556253844b0739 0x54a0b4c3130fe9 0x9dc61041538a8a))) (q (q (w 0x15720c5cbd111c6 0x178c30e8265075e 0x141c35286a10d46 0x3c0f281a30a7a) (w 0x8242e3834f008e 0x1fac278863115ca 0xdc427e88cb0a02 0x1c32023c4890fbe)) (q (w 0x89c62a870f05e6 0x150c1c785370e7e 0xfcc27c837d04ba 0x17e42b389a70ad2) (w 0x4ec27885710d52 0x245c20384710ada 0x175c2138719091a 0x1c7c026871b096a))))))) (q (q (q (q (q (q (w 0x22026c7170852 0x1c01e873f0042 0x249c449818303f6 0x29431086e90696) (w 0x15f40d081e302d6 0x9142a184e70522 0x11c425a84fb0ada 0x4ec354836d080e)) (q (w 0x173c28086b10fd6 0xd84214871f0e32 0xf648b837b06ca 0xdf401e86e70e35) (w 0x1c5c48b84270852 0x266201ec04d0e42 0x108449d818d87e6 0xf4214804d091a))) (q (q (w 0x10a4210818c831f 0x1c3c62286e8831b 0x14dc39f82270452 0x150c10c818d071e) (w 0x63c38d84b509f6 0x173c09d86a9007a 0x1234238804d0e42 0x10a438f87170e32)) (q (w 0x1fac22b83b0807b 0x12d42b685010aea 0xdb420383e30bae 0x1e74214871f122e) (w 0x13e42b984ea809b 0x14a444789130e42 0x13438d418d8e3e 0xf43ce8489031a)))) (q (q (q (w 0x245c21484270e2e 0xf64ba89df0e32 0x1532026c5730f91 0xcfc0d441138226) (w 0x63e1178258831b 0x6e3a181830035 0x278438d80cf0e1d 0x64400040cf8d86)) (q (w 0x65617980ce8307 0x14cc384878f0e2d 0x57c37485cd1706 0x33c01b870b08e2) (w 0x1c6c0ca87210ba2 0xf4238848513c2 0x636299818c819f 0x177438f8a670e35))) (q (q (w 0x6562e987210bb2 0x69e3ae85dd0ead 0x1c20efc1950e29 0x1bbc3ad874f037e) (w 0x21120f7c73f0e46 0x2ed428e84870246 0x17745674213890e 0x1cfc1238a670c3e)) (q (w 0x29c406c83a8844b 0x11cc03d86fd02be 0x8043408142845f 0x6dc0bb85e91826) (w 0xb6c47d81bd02fa 0x50e3a180370e7e 0x1e92014c5dd0051 0x6de3dc80291676))))) (q (q (q (q (w 0x124c2fe82bf0285 0x35411780db0162 0x57c38c87310dfa 0x1d6c0fc815d02ae) (w 0x1ef4179876b006e 0x1e940db85390ba2 0x11cc53887430052 0x14e42e883a90f7a)) (q (w 0x2c601487a5036e 0x8943b385d31219 0x2c40df81f90e86 0x6fc06c832081ab) (w 0xbcc2398a710162 0x2cec35540d98e86 0x172c24240d981b2 0x6de50587848287))) (q (q (w 0x6f638285d10dfd 0x89613582611191 0xaac154817702fa 0x1d842e8875c845f) (w 0x1d0a123c743006e 0x35432281038206 0x1d0a06cc74301b2 0xbcc3a142538c8a)) (q (w 0x1d4c06d80ce84b3 0x1edc114865e819f 0x17444ef807b0f86 0x91c0de80cf0f36) (w 0x57c0ae803704b2 0x94e06c874304a6 0xdc3ae85d70ebd 0xf1c052425b8e86)))) (q (q (q (w 0x31408f80af026a 0x17f415f816b1192 0x5f40bb86110372 0x52430786090926) (w 0x19ba052c07b01b6 0x1e7431184070056 0x20d405282a1045e 0x52424986110c06)) (q (w 0x1af448680db00f6 0x174438687250de2 0xc840ae815702be 0x94c47d80d50c3e) (w 0x7040df8743006e 0x352015c0d90162 0x58a052c02b1676 0x29401582f11676))) (q (q (w 0x40406c80910e86 0x1e8c2e987b68123 0x2cec0fc824e815f 0xac59d87150056) (w 0x2c412781948163 0x1d0c01581f91676 0x157c51840918122 0x305403c81730922)) (q (w 0xbbc43c803701e2 0x174c37c40b18e86 0x22ec55840c58e0a 0x1d0c43c82ef018a) (w 0xac052809104b2 0x1e72015c02b1676 0xeac1958aad06ea 0x15c4246809182e6)))))) (q (q (q (q (q (w 0x134443984010806 0x185417780b10966 0x1c84027882b0862 0x29643c85390e86) (w 0x15c42468091015d 0x12cc26884010806 0x10c430a82ef0162 0x174c38a804f1056)) (q (w 0x2463a18879014a 0x1e92052c1df0e85 0x1f3423240298052 0x174c3b040b19002) (w 0x3563a180370eae 0x1c4a058c2670161 0x1c417340d981b6 0x121421e8014823f))) (q (q (w 0x1edc2e887b0802b 0x58e03d81bc826b 0x2f7c0af80cf021a 0x91c3a18037063e) (w 0x6f40af801482fb 0xc3c03d816d03e6 0x1e140748345021a 0x296405d80c31262)) (q (w 0x277c09a817f02fa 0x1d0c01b8197048e 0x56149825d0056 0x1bac378812310d1) (w 0xdc30c807b0e76 0x24a086c1f90e86 0x1e220becbed0532 0xb7c17382e11072)))) (q (q (q (w 0xac0af817d0642 0xa4c142830704ba 0xdc1798a590186 0xc140b9831f0e86) (w 0x561498743002a 0x5f418c811f0641 0xa1406181730496 0xdc179830714b2)) (q (w 0x1d0c10c82930056 0x14b208fc01503da 0x1d0c01b807b0ea6 0x1d0c1a48429087a) (w 0x5cc12581bd032e 0x86418e81ed023e 0xa4c0158743002a 0x5ca00acb3b08e6))) (q (q (w 0xa0a08fc743049a 0x1234294854b0b7e 0xa140b9811f1912 0x1d0c01b82f3060a) (w 0x2db40d6411f8526 0x1ec06282511176 0x47c0bec74310f2 0x2ba0cac0150526)) (q (w 0x1a1c187817f0a92 0x77e06a887905b6 0x7ce3b385d30ee5 0x36c07480910f09) (w 0x3c4057868501a6 0xac0fc8743047e 0x5406a802904ba 0x2bc0788172845f))))) (q (q (q (q (w 0x1a1c0ef817f0606 0x47c06a822f03e6 0xa4c12e8743032a 0x5ca08fc0150052) (w 0x24c0cac48d1896 0x296414280c30b0e 0x21ec23d82f3060a 0x30e1498743006e)) (q (w 0x124200ac015023e 0xdc263807908c6 0x47e20f854c80f3 0x77e39c85d30e59) (w 0x149c2638079023d 0x5f430c40798e86 0x21e403c80af02fe 0x29406d81f90056))) (q (q (w 0x24b42cb411f81aa 0xbfc0f981df0246 0x47c06a874305da 0x77a08fc02b014a) (w 0x3140f982ff00e2 0x934128810302e6 0x1d0c10c831d03da 0x1ec32d80c48207)) (q (w 0x1e1409180e90b52 0xbfc0f9861503be 0x1d0c08f82ed0536 0x8be015887901aa) (w 0x1e14091809103e5 0x8b43c481df01a6 0x196c0a780c50c32 0x82431785f7063e)))) (q (q (q (w 0x404081822f02fa 0x1e4057817f023e 0x1d0c014887901aa 0x1e659d802b03f2) (w 0x2902048c56f0f39 0x1d24057c7430a2e 0x316294874301e2 0xb42078ca730e85)) (q (w 0x12cc27c84990fe2 0x1a44078854d0a96 0x22540bf82090c56 0x2204014802b018a) (w 0x1d0c01b807914ce 0x5ca062cb3b0a52 0x3c63a1893711e2 0x299c037807b0189))) (q (q (w 0x31659d874300f2 0x132410780af01e1 0x5fc1958895095e 0x2d1c30c888902ea) (w 0x11d405287850ea6 0x1bc03d80c5009e 0xdc440802b03f2 0x1d0c03c8a670a52)) (q (w 0xc0403c406f9676 0x104c0a240af8e86 0x1abc00186dc818b 0x1cc04d874503ee) (w 0xc1c05280db0c32 0x22540bf874316ce 0x5cc04e84d30362 0x31040d68517015e)))))))) (q (q (q (q (q (q (w 0x2204015806f04a2 0x1d0c01b807914ce 0x1d0a037cb3b0a52 0x1e603c809d9486) (w 0x93429483830a95 0x1be03780790e86 0x7ba03cc3770c5d 0x1d74377822905e6)) (q (w 0x1bc0fc8743006e 0x1db42ee8766815f 0x1ccc2ee872c81e3 0x1b342e8876c8203) (w 0x1d0c0ab8323039e 0x17443dc410388f6 0x17dc081411f8f7a 0x82430c862f019e))) (q (q (w 0x91c0158743006e 0x1e6a067c06f08f6 0x277c09a410380de 0x11ec123813582fe) (w 0x13743a1417d80de 0x1d4c0a441b188f6 0x65c2e584850852 0x17dc3a1803708f6)) (q (w 0x33c01582090c5e 0x50a0bec06f02fa 0x11ec0be815d087a 0x50e0378743032e) (w 0x306421e85c10901 0xee20bec5cb02ba 0x12745f641cf80de 0x9a43ce81ef90d6)))) (q (q (q (w 0x3c408080f505c2 0xdc0e7817d034e 0xbcc03780150056 0x3d63a18143060e) (w 0xb8432785f70b2d 0x2940f7879d04d2 0xdc0d380f10202 0xbcc03780150056)) (q (w 0x3d43a18143060e 0xb841348b6081eb 0x1e743a1803705ca 0x7de4ef80f482fb) (w 0x814118822908d5 0xac3a180370412 0x14ec232420580de 0x1d3c21a876909ca))) (q (q (w 0x1a440be876d0ed6 0x18a4315883711f2 0x16bc2e086ed040a 0x7dc246886b0f3a) (w 0x1bc00a802b006e 0x1d0c0a1830705e6 0x1e4102417d81ea 0x5cc0d7831f02be)) (q (w 0xc04182830705e6 0x5f407a87430286 0x1bc1dc80f513be 0x1ec0e981bc80f3) (w 0x1e4037831d0496 0x43207ac1cf0e86 0x1bbc37880db04d2 0x1e7403d82310dd2))))) (q (q (q (q (w 0x14cc0b181ef05e6 0xc7c5ef815f02ae 0xac3a1803701ea 0x73c03c806f002a) (w 0x16c421c883a81eb 0x73c0b9829b14f6 0x57c16c40f581ea 0x3d4182874302c6)) (q (w 0x3d603c806f0e86 0x1ec37c85dd1355 0x29406d8868821b 0x2d9c091814384d2) (w 0xc1c0b980f10202 0x21ac3ce830505e6 0x54299848d15d2 0x1e40868037034e))) (q (q (w 0x1d0c0e7847b0602 0x50a0abc06f01ea 0x5cc0788aff16ce 0x69c18282f3060e) (w 0x1e7423d8743006e 0x14cc246846b10d6 0x5408681570bba 0x11ec180803700f2)) (q (w 0x1d0c03781cf01ea 0x1ad42b880b080f3 0x17743d840b18912 0x1e42e640f58f46) (w 0x11cc628414388e6 0x55c09980ae82af 0x1bc01b81a70e46 0x652057c743060e)))) (q (q (q (w 0x231a0bec86b0b0e 0xafc00680d700ee 0x2b8c1568209043a 0x133425581750406) (w 0x67413480790056 0x87415f8746801b 0x2c431d84e909ca 0x1bfc00680f50912)) (q (w 0xa42ce806f0056 0x3407a4077833a 0x17743a086f90162 0x1bc01581f900ee) (w 0x434102400d8052 0xcac0b0407780de 0x101c21884a90f0a 0x29403b8985099a))) (q (q (w 0x1ac433c8835001a 0x1934327864b085e 0x3c40b9826905c2 0x5f43ce84910286) (w 0x1bc00a802b006e 0xc0418285b500f2 0x36057874305e6 0x17dc2cb8b670149)) (q (w 0x1e7413482e10c9e 0x3c40b9810102fa 0xc1403780150056 0x1d0c18382f30602) (w 0x1d0a00ac00d015e 0x73c00a800d02ae 0x5608286ec801b 0x57c0b18135019d)))))) (q (q (q (q (q (w 0x91c3a1847b02ba 0x1d0a03bc06f001a 0x52057c077063e 0x1c40de881700e6) (w 0x1e401587430246 0x1bc006811f08f6 0x56057821900ee 0x1c6074843d036d)) (q (w 0x58c04f852d0e42 0x543b981b1037a 0x11ec12381970056 0x86403b806f001a) (w 0x1c438d4079815e 0x6f40b1809f0a5a 0x174400a876d0362 0x91c0cb802b00f2))) (q (q (w 0x1dc037800d08f6 0x141200ac0af0432 0x1d0a038c43d0692 0x1c4390407998fe) (w 0x174403c81bd013e 0x86400a83230206 0xac0fc8743015e 0x3423d8247032e)) (q (w 0x25d4006c07700de 0xae13182e2802b 0x543d085d30f29 0x54429874314ce) (w 0x34626887880df 0x1d0c00a806f10f6 0x34612873e801b 0x1be00686c2802b)))) (q (q (q (w 0x1cfc08c8b9710f5 0x2d6c2d94071801a 0x1e14039843100ef 0x165c3318147014a) (w 0x69c2fb800d0e7e 0xc1c0808123006e 0x299c23982f301e2 0x2bd43f040798e86)) (q (w 0x23dc172879d036a 0x40409180790c9e 0x2d5c23981a701e2 0xdc0b9807114ce) (w 0xbcc1808307060a 0x3439f85310e86 0x1e611c809c80e3 0x1d0c006873f00e2))) (q (q (w 0x3403c873e80e3 0x27b400440798e86 0x14dc0ed82111386 0xbcc182800d0e7e) (w 0x44a04fc0710e86 0x44c04e40af8a56 0x1cfc03c887b0a56 0x1bc1798071001a)) (q (w 0x185405240798e86 0x15c433185970f0a 0x192c2fb86b70ab2 0xc1c08088f70c9e) (w 0x115407a848904d2 0xa4006873f0922 0xc140b9817d0f3a 0x1e40378a670186))))) (q (q (q (w 0x48c3a180710602 0x1bc03c8a670202 0x69a014c743060e 0x1d0c01b888114ce) (w 0x1d8a00ac01500f3 0x96c23987850852 0x2760148079002a 0x5d42f4832f0935)) (q (w 0x844051843b0056 0x5f429b809f0f3a 0x1a443ac82e304ba 0x183c3088aaf106e) (w 0x248c0da81c30376 0x48c04e870b125e 0x11cc5ef801504b6 0x1c8c0ce823900f2))) (w 0xdc014875b02e6 0xc1c182800d0e7e 0x5603887430602 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136901748514982),(3,133605562474679),(6,1056815),(10,16979599419),(13,1116998272919208001),(15,16711606407),(16,1053944579668435079),(19,1094498968627798199),(22,73148646198845036336513074),(23,1035930730847658123),(25,6235720156976914792593),(27,1581239),(28,616566985978863318833261101231),(30,1013429227599626264),(32,9187527997933735002286),(35,21270163236108662985882585866734747686),(38,563016481593237611),(39,123160269013145),(41,113643491678320666228826199),(42,12987084355170791555159),(44,1121528812796190873),(47,70373106638865),(48,1080969475833340048),(50,1711499815500619868),(51,8929278100440655757362),(52,8892321548159524642955),(53,8966135550998654394514),(54,1085468127255666827),(55,1843329),(56,16980467841),(58,1099011914909606109),(59,9187550524177672118414),(64,7969808679346547925142),(66,1004398935513636999),(67,9298240006267967332527),(72,124258908258418),(73,1139547611231699154),(74,71939720181063231424790694),(75,136905439731858),(80,9187491980682259144857),(85,138554572660865),(87,8892384588107202551977),(92,1585335794821431325),(95,133605830647955),(98,517946396431826966),(99,17833685210871661313736710),(100,71939277197959296048250902),(106,138553498542134),(108,10200997911),(111,4722911466257004249113),(113,1089973376687399081),(115,100613904359450),(117,100617461899411),(119,1058448728514551943),(120,1080987068354535482),(121,999910181239644299),(125,117659959230615),(126,1085489570417025163),(131,175929444278319),(135,1044962122311000233),(136,1062978719843836079),(138,50780788071051228687237254),(148,9297843626821280489496),(149,102814874558598),(152,8966135550998654369945),(155,71939609680768612852687014),(156,7583834159),(157,3383424),(158,8670987650766634082474),(162,19193348118),(163,19193348110),(164,19193315342),(165,1058470169796796589),(169,72846525437937515333279914),(170,117270416625535004063432721),(178,4464621025927824416824),(180,532536),(181,222104838832168),(188,31131758528153741401669642),(189,13208413748962376736809),(193,1121523313359118511),(194,1094477526070583465),(195,96768768680071),(197,1094507216105824431),(198,127008492945623),(199,68727060570129),(201,127005338452103),(204,7505115550093248009750285254524978),(207,1819518574713471015),(212,8781690632659957113030),(214,16175169712),(217,133602945179798),(226,777458383382388615679209488424),(227,14905446625006609326090),(232,1085496717980688557),(236,157245129293838),(239,1135030261869715484),(243,8892402629447102603444),(245,130304208887976),(249,1135030263882981434),(250,1139547611231649965),(262,133605831155925),(265,6862891436135250518038),(274,284758549830683712087677796358),(277,34155733450805529318686769),(278,157236001693710),(280,8486322008206566809616),(281,21475369008),(287,12550733953),(290,544997684231733304),(292,9187564047073665196177),(298,3506304),(299,122059079401518),(303,238052656554032),(310,70375254491224),(312,34456525938062699905761286),(314,73148646198845033249505318),(324,4722830383870988599310),(326,6287829244992428595538186706436102),(327,132504104591520),(335,1071952929722081295),(363,1818670),(380,12550733981),(400,1117024661466521658),(406,13208337187768711700553),(409,1080987068757311552),(411,136904701657289),(414,96768768688267),(419,12215058455),(424,108207753258106314390290470),(428,9298244509317570568334),(429,136905372786864),(431,74961665777190734366769202),(435,589330491578065396123341004968),(439,129207515619467),(448,70730388533078430749868174),(450,1080969473349263407),(451,1441220608355999799),(454,869293695874465952),(456,13557612686),(457,132506990665897),(460,1085489569544585358),(463,136354341511296),(465,4543735174600477716932271952494728),(466,824258249356419210),(474,1121529913650462901),(484,921139219441970303187357696050),(486,136904768585881),(489,1612416770911297606),(491,9335174031209743958220),(492,76171514204273412018700455),(494,111063963197575),(495,1080959577745260609),(499,7416311777693990502540),(501,1540279456911474710),(502,1540279456911376406),(503,1932092074401251350),(504,1071976022755926158),(507,12483526683),(508,235857727684630),(509,576519580135317530),(517,824257699600760999),(522,8929066404872709177479),(524,100616858042518),(526,8590467120),(529,136903762043084),(530,119311441690777),(535,3481903),(541,8634112154473641828406),(546,569520126145240954462455267481),(550,123709487841433),(552,623994324130717185557600264362),(553,91277847448039477437923375),(556,15053083657681976754216),(558,73450914353572713774268550),(559,102816418168989),(562,108203104088588605979025455),(565,8855473083357954695207),(566,1288082823701569558),(567,66524816007216),(573,138554573062273),(574,3440768),(577,1499200),(579,8590114830),(593,4722659247085215490062),(595,436899747295928368),(598,1612416773058781282),(600,1121528812057993369),(613,5111781311226268831380322354004110),(619,563016481593032760),(624,157234122432534),(625,576491542320398358),(632,3539072),(633,8781708637711677890730),(634,1053964372287209647),(638,3408000),(640,3473536),(641,37783101318056363772248104),(646,1085498367852011693),(647,16309305525),(648,1139539913509036205),(652,1080947477815091224),(653,4722848400468722704410),(654,8590147606),(655,9335151511563212128460),(656,130856783110279),(685,4722884455657577693222),(690,576524531696156754),(694,544999334170386520),(701,68727597850716),(704,297140974715081595626671513649),(714,1121531011081502901),(717,9298276039463032750258),(719,7708226811946787259666526789640240),(726,108208048433055081739894822),(737,1139547611097555148),(739,576487143736950822),(740,4722830383871055749134),(753,213856219643910),(755,216055242899462),(756,213308745809960),(757,222652312666118),(758,224851335921670),(759,224853617901608),(760,8634112159971199967296),(761,576496489585623057),(762,132506050969798),(763,3514655),(764,3547451),(765,1914056233065988110),(767,316950131222090942203143397464),(770,134702188167317),(779,3547423),(781,220455571390504),(784,222656742391880),(785,139104933011672),(790,157239826833430),(792,3547439),(794,11437526296992653131814),(796,28110587807869520008265734),(801,3547447),(803,842273747377684630),(808,16443080872),(814,3547457),(816,576509136654090262),(817,157236001693722),(818,8191318249010743337099),(820,1837521980254511180),(824,3187027),(827,3449175),(828,3514711),(830,4575211411229903487004),(831,1013431976446238923),(838,71939572589096243238879400),(840,3449191),(847,136903694131305),(850,37480832969660159670714408),(853,16913399937),(854,157233317068817),(856,3481963),(857,66496823744058005491163275),(859,3449203),(861,1121515066753458342),(866,130856380981383),(867,118761685704839),(868,130856313733262),(869,118761685926038),(873,117657945956491),(874,1099011914909532372),(875,127008090284182),(876,2351232),(877,106114214764689),(878,8486506687687394705542),(922,9150638968851158327395),(925,819750799357165583),(926,2629919),(929,1572993),(933,1121528813870022824),(934,13651712129607257571410),(937,117659959230487),(951,70373106712624),(958,9597616150),(964,157233317101585),(985,157242646298646),(994,1004403334030155945),(995,8781708621217057087630),(996,68727262290027),(997,1135030264353218653),(1000,576524531696025650),(1001,16309174453),(1002,64080595431817482507239564),(1003,3449209),(1004,19194404886),(1007,576519582752784426),(1010,59822521210098784730594229708680224808),(1012,3099395317540793450536),(1013,3481959),(1015,1085498367650275393),(1021,116561857282187),(1022,130856313299079),(1023,1058448728514674830),(1024,11142297321521979711530),(1026,100617059246215),(1029,3408064),(1030,129207784300683),(1032,132506923409578),(1036,1094477525801844870),(1037,13355499606),(1038,1573041),(1039,96218677297287),(1040,4611978784841981575194),(1041,139104396075177),(1043,1058448728514699406),(1046,14966702233),(1048,2892097),(1050,3449143),(1051,3416379),(1054,1058470170803527855),(1057,3383607),(1059,396364600662482970),(1061,9298275989428407902297),(1062,11677868097),(1063,1053954476279447690),(1064,1040432131183337622),(1066,3416445),(1067,824242854582960266),(1068,16107700271),(1071,1121529912374952103),(1073,1062978718233223343),(1074,1818799),(1075,4243016879570600378390),(1077,1139547611231699122),(1078,1094504467595583658),(1079,1949921),(1082,15503909006),(1083,1121528814339891369),(1084,138555109933185),(1087,1085494517078286505),(1094,1040432130981970062),(1099,14362787863),(1104,1085498366644265136),(1106,130857655943341),(1110,1414189110826229786),(1112,16174678125),(1114,9664602209),(1115,16107307105),(1117,136905372278929),(1120,13557153863),(1122,819734300642893839),(1123,1918659564040838266886),(1124,32340684347767820887670790),(1125,3416435),(1129,71939720181062681064751242),(1135,13208332681418425950255),(1137,127005875372207),(1145,130853629173902),(1146,96218677321870),(1152,1711436585461702748),(1154,8781474434036165386382),(1156,999917878962102422),(1159,121510599155912),(1164,1974494),(1167,121510196502728),(1169,157236001456153),(1174,157783878352922),(1176,9187491980683735875734),(1180,139104932790485),(1182,720662261773983880),(1183,1139541563380875469),(1184,1004403334030155942),(1187,1950129011758063633),(1189,106114214789265),(1195,100616656593031),(1196,1925342),(1198,1013431976445812881),(1201,106115422691473),(1212,1925335),(1215,133053390708902),(1216,14161469587),(1218,136904701575337),(1226,132507124474001),(1227,1121529911972389045),(1229,16175161566),(1231,136905573965977),(1236,15101296856),(1237,1080943082922696719),(1238,127008090284242),(1242,8633918497494601515146),(1246,1053958323832209555),(1252,133605831123122),(1253,16175128798),(1256,1892574),(1263,1892577),(1268,8633995071330502918279),(1271,188574834630712),(1277,8929224049554385174726),(1282,8929066404872709161106),(1286,133603213631654),(1287,132506923581645),(1290,136903761952921),(1295,1612416766616059942),(1297,136905372663977),(1302,136905506881717),(1304,1121529911972421813),(1319,1121529913046393045),(1320,9298244511517399384267),(1322,1117015867454570701),(1324,102266796662930),(1325,1094477525197996179),(1331,139104932995265),(1342,1914089222441812010),(1346,12214525975),(1348,1058448728716075162),(1350,1441220608355999797),(1352,1747432393037717551),(1354,1819489987075645487),(1355,102816485294234),(1357,119311374639250),(1366,1121529913046163637),(1371,122059079671950),(1372,118211057164423),(1375,1085498367919120557),(1377,136904768676044),(1378,1135012671227568284),(1380,127005875363990),(1381,8781699616766715854990),(1394,13208386729564038815782),(1395,9298240007917839073450),(1396,8486511180284925698087),(1398,128650578813027),(1405,1540279456911474743),(1410,132506990272685),(1412,102816283992218),(1413,121510397894802),(1415,139104395583661),(1418,16175136944),(1425,138553498763357),(1429,1085496717980590253),(1431,1067475718978773158),(1436,1121528814339752105),(1437,1974497),(1441,132507124498605),(1443,1117015867252736089),(1453,1071984816164249742),(1459,106114214731921),(1460,175930249584688),(1461,16175055023),(1463,1071953480081793039),(1467,9187577558970112794774),(1470,9298276032309361516649),(1472,1843375),(1476,122057535971463),(1477,1121523862846480534),(1480,1139543212849234093),(1481,85772310077578),(1491,1135041812513841332),(1493,9150404784419448447030),(1503,842273747176325270),(1508,8781492450084345192587),(1520,11437499272096421175318),(1521,100617059377302),(1526,139104933011688),(1529,9150620988537844391975),(1532,1396163716999208998),(1534,222654258888719),(1537,837770148085809267),(1538,98967926202513),(1539,1837537373954220104),(1541,16980074664),(1546,136905574195431),(1547,1085498367852257456),(1549,9187573052624927580329),(1556,1360113478899384337),(1558,72846562317888475188551850),(1560,1094498968627724434),(1561,106114617417881),(1566,213858702778378),(1567,891425031574052344718489354278),(1568,132506721984657),(1569,767614100285683728870908674075),(1572,6510092344),(1577,1071985917487882413),(1584,824242854582894726),(1585,1071979320485208237),(1589,139104396075057),(1590,1010267275345448851108805279782),(1594,238052857880624),(1603,136345952133207),(1606,8781492448434943303822),(1609,1826902),(1610,139100771745960),(1612,9335174031210079502548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54533806f01e1 0xc82014c74305e6 0x5cc11c8029015e 0xc041798071002a) (w 0x1d0c006873f060a 0xa62cd879c802b 0x1cfc00a8b8110f1 0x15a43ce402b801a)) (q (w 0x14ac01b8c2c80df 0x1d0c006873f0482 0x1cfc120802b06b6 0x543558743001a) (w 0x1e600a86aa80e3 0x3439f828f0e85 0x27e0f48070813b 0xac2d88a230ca1))) (q (q (w 0x2dbc43340a380f2 0xb8432785f7045a 0x90403881b504d2 0x3439f852b0e86) (w 0x5459d80d501d2 0x2be59c823e814b 0x2ba051c09f0145 0x1cfc29587430482)) (q (w 0x5ca057c02b001a 0x27c2a684d10fa6 0x228459d8443079e 0x138204fc02b0146) (w 0x2bc0f98123125a 0x3540a780e903be 0x1e404e8b3b013e 0x1e1403881b5002a)))) (q (q (q (w 0x90405540718e86 0x1d0c006873f013b 0x14dc038409f802a 0x1c6006873f013e) (w 0x10a423a8b6b08f5 0x54006873f00e2 0xe2038c0a30056 0xdc211835b182e)) (q (w 0x1cfc29580af0146 0xae0158743001a 0x7cc01580a50f09 0x1e7400a8b3b015e) (w 0x5404e807900e2 0x363a1800d0e7e 0x343be40158db2 0xe652d879c8057))) (q (q (w 0x167a038c00d090d 0xc5416782d30a06 0x2240274079801a 0x9a415e81c4813b) (w 0x21b43ce409f8342 0x29624583b48147 0x1e72055c2770f39 0x162c3ce40af84f2)) (q (w 0x30e2c7879c8163 0x1e72067c5670f39 0x122c3ce40d58ad6 0x3c640c879c81af) (w 0xc6a07ac5610f39 0x15441434101801a 0x4162a883c08207 0x169a086c5870f39))))) (q (q (q (q (w 0x342d14113801a 0x47e00685a48233 0x1e72091c3b70f39 0x15441e141358776) (w 0x55e1de879c8287 0x16da0b0c5630f39 0x342de4163801a 0x65600685b882fb)) (q (w 0x1e720cbc5890f39 0x9fc3ce41a18502 0x6c60068316834f 0x123a0dbc85f0f39) (w 0x3413641bb8aa2 0x70e00684e2837b 0x1e7206fc00d01bd 0x15444fd41c5932e))) (q (q (w 0x4ee006813a839f 0x11f20e9c00d09e1 0x3427e41db801a 0x7be006825483bf) (w 0x1e720f9c00d0a01 0x3428e41f79392 0x816527879c8407 0x1e72107c6d50f39)) (q (w 0x8343ce421d945a 0x8be556879c841b 0xf6211cc00d0ab5 0x342b2423f8aa2) (w 0x91e435879c8483 0x1e72125ca0d0f39 0x28c43ce424d97da 0x94e006841c849f)))) (q (q (q (w 0x1e7212ac6230f39 0x306c3ce42599862 0x98e00685c684b7 0x17ca132c00d0b91) (w 0x4c43ce4267801a 0x9a600685fe8263 0x662136c55112fd 0x154407141998aa2)) (q (w 0x9be2a8827481c7 0x1e72139c00d073d 0x3414440bf817e 0x9de0068c7484eb) (w 0x1e7213cc00d0edd 0x24c3ce427b9932 0x9f62a88ba68127 0x128a13fc50f0f39))) (q (q (w 0x343ef4281801a 0x15600680548507 0x1e72142c00d0cc1 0x1d43ce4007800e) (w 0x25e2a8809680eb 0xb2073c00d01cd 0x1544502402d8aa2 0xa2600687d0850f)) (q (w 0x10520fac1f50f39 0x341ef428f8aa2 0xa56006851a8527 0x1e7214bc00d06bd) (w 0x3402f4185830a 0xa661eb879c80bf 0xfea035c06b0f39 0x3403342a1801a)))))) (q (q (q (q (q (w 0x11743ce40678aa2 0xade00689468563 0x1e7215dc00d13dd 0x340644027804e) (w 0x62e0c5879c8193 0x84a023c00d008d 0x6cc3ce400d801a 0x296052879c8367)) (q (w 0x5a2109c3f903dd 0x122453e42bf858a 0x321c3ca42cd83e6 0x34c428889685a3) (w 0xb560ae80d885a7 0x8aa16cc4b515c9 0x11943a8422b8742 0x80a16fc7790ef6))) (q (q (w 0x1fac0f942e1823a 0xb962948b9085c7 0xcf2173c07b04c9 0x1f941e441cb8396) (w 0x186c2f786b90d32 0xb92180c2bd0586 0x912172c305103a 0x2dc0484305881e)) (q (w 0xf8414e860501a2 0xeb41e58240816f 0x9061a9832c81a3 0xa763a888210ec1) (w 0x7ba183c2c70361 0x21540ef430f87de 0x20c402a43139202 0x13ec1664315860e)))) (q (q (q (w 0xb1c2078164862f 0xb9e11482e68633 0x17d218dc143000d 0x3f623a80fd0ff6) (w 0xe4218ec0830721 0x1c2015c0d30056 0x1c218fc07301a6 0x94c01b86f300f6)) (q (w 0x14dc294873f070a 0x34c23a8397006e 0xc8402b80088643 0xac1fa86c7017a) (w 0x15c04186c880af 0x11d404b827280af 0x16cc0b08040812f 0x48c19482730b62))) (q (q (w 0x15c29b8475012e 0xac1fa80bd06ca 0x2f41fa86c70012 0xfac4d48b468057) (w 0x7c3c281db0cee 0x2a6c1d580d301f2 0x215c01580bd1616 0x16c09f4041817a)) (q (w 0x123412c405780a2 0x22c1c84097855e 0x11cc01586d3009e 0x25c10b40f98082) (w 0x3e41b4805d111a 0x172c239804f0116 0xac0a180410da6 0xc943324097817a))))) (q (q (q (q (w 0x2f40158097077e 0x22b43b240f98082 0xfdc30788370f32 0x99c3ba42738f66) (w 0x9cc02b814d0dee 0x34c1b480f90e7e 0xf5458586d3006e 0x10404b831b077e)) (q (w 0x18b202bc0bd0056 0x3cc00ac73f002a 0x18c170813e81e7 0x15c10980f3029a) (w 0xefc1ea80970636 0x10436980d31616 0xc3a015c0bd0056 0x1aca020c32b0756))) (q (q (w 0x1043c24057829a 0xae01583fd01a6 0x26d40ee81710205 0x14bc4274041850e) (w 0x11cc2904097864e 0xc1df801d012e 0xac05e80ff004a 0x13b452c81f681e7)) (q (w 0x1484027881f01de 0x25c1c8836b01e6 0x94011800301f6 0x50c01580ff003a) (w 0x8e05e83bf064e 0xfd40d4402592f2 0x25e23a853307fa 0x1eca079c5330351)))) (q (q (q (w 0x1f6407cc62d00ae 0x13d439f81ef0bee 0x2f4069800301ee 0x73c1e883d5064e) (w 0x8c23a83f507fa 0x2207dc02b004a 0x2f407d836b07ba 0xfd41fe81cf064e)) (q (w 0x3ee012802308ea 0x40e101811d050d 0x2adc101811d0081 0x2f40698009003a) (w 0x11d41fe80fb0056 0x40a020c0250046 0x1c4039839100ba 0x2f406980fb0082))) (q (q (w 0x10601183fd0056 0x1ec03f82310519 0xfc017873f0e76 0x190c079803f85b6) (w 0x11d40e9820300e2 0x34c096805701f7 0x3dc01183fd07ea 0x10405e802b0006)) (q (w 0x1c4321803e80af 0x2b1201fc1d30406 0xbaa081c1610a3e 0x26c0ac810300b6) (w 0x14419480350132 0x20c18e836500ba 0x16e23a80f2806b 0x15c01ac03501f5))))))) (q (q (q (q (q (q (w 0x3f401283f501a6 0x8c1fe80410246 0x2f4015800301ee 0x48c07e803480af) (w 0xbc41498332806b 0x48c07e805b005e 0x42c01a893d00b7 0xfd406980570212)) (q (w 0x8c020802507fa 0x2f4015800301ee 0x5341f3891e806b 0x15e041831d00c6) (w 0x63401f405b80b6 0x16c2338365063a 0xfd423a80d3006a 0x8c1fe80410246))) (q (q (w 0x2f4015800301ee 0x1cc3168256806b 0x15c0f780710bee 0x15e23a820307ee) (w 0x18b4084810b1279 0xe5c29b873f01f2 0x17dc08e83f700e6 0x34c0f7820300e2)) (q (w 0x34c01a805708ea 0xc07b802307fa 0x2ada01ac0bd0056 0x1443ea40578116) (w 0x146041831d06ca 0x34c00e8ab70029 0xd41fe800908ea 0x9c200ac0bd0046)))) (q (q (q (w 0x200415682ab05ba 0x190c021875502fe 0x74c10180710c62 0x26c10c87970016) (w 0x2e241b5873f06fe 0x34c00b801d1572 0x25c01284750056 0x8c0208015006a)) (q (w 0x5601a80bd0012 0xff423a831f156d 0x19fc1b540178046 0x23a012c4750722) (w 0x9400e80f712ba 0x11d401580bd002e 0x5401183fd07ea 0x2f400e8008802f))) (q (q (w 0x11d400b852f072e 0x3200bc02307fa 0x5441e88105007e 0x634242847f02b6) (w 0xc07b873f01a6 0x5405e802b002e 0x15c011847507ea 0x8c23a83fd002e)) (q (w 0x2ba41d3846a8007 0x14940f3400d8462 0x94c1e58580802b 0x5e3e4831302d2) (w 0x764d680030dad 0x8e1638c6b0201 0x83a012c23d0429 0xa7c0a4402b841a))))) (q (q (q (q (w 0xd632e86170202 0x9629a81890049 0xfe0a2873d0361 0x1063ff88270335) (w 0x209c4798a9702e5 0x1ff202bc53103aa 0x6f43ca405b8a52 0x4f40e6817280bb)) (q (w 0x18e12d80d7014a 0x2132041c16d06cd 0xc3412681af0f8a 0x5b40b780370eea) (w 0x25e36d88b4811f 0x1cfc0398b5b0b5d 0xc3409c8071021a 0x11b439580970eea))) (q (q (w 0x23c44b81ef0bee 0x5b40b785cb05b6 0x2245ad824c811f 0xbcc3ba81390e7e) (w 0xe9c37b808f0eca 0x172c437879508ea 0x1cc1168754811f 0x6dc0d78b5b1282)) (q (w 0x1e140b685cb0b66 0xaf4115409788ea 0x24143aa8c490466 0x112c36d80890eea) (w 0x2e40de872b116a 0x1e842e58097080e 0x4ec3418655011e 0xfaa047c1ef0bee)))) (q (q (q (w 0x1fc0de80978c72 0x248c1d0839b00fa 0x1c4c0ec841101ba 0x1e14047873f105a) (w 0x7bc2fb81db0cee 0x11cc3ca408f88ea 0x10c138408f811e 0x198c11682ad17f2)) (q (w 0x1e8204cc6170c86 0x1dd4268824d0fde 0x172c047879b10ee 0x1de0398076811f) (w 0x1be43d6818f0f4d 0x11d4015409b8eee 0x89c11086a48057 0xe2441340b983ca))) (q (q (w 0x20f40a580bd82e6 0x7fc04c40f384fe 0x1c40e9827900fe 0xd3408c40f781d2) (w 0x13ca07cc4bb092a 0xa64246835d121e 0x1d4126825503d2 0x1d62e5810d03ea)) (q (w 0x15c427f844f02c5 0xb0c15e85b10fd2 0x1e640f087a102d2 0x28a07dc1df10aa) (w 0x18e03181cd03e2 0x18e031825501f5 0x3ec246893904f5 0x22da051c77508ea)))))) (q (q (q (q (q (w 0x28c0418235046e 0x1dd4047817300c6 0x103420485cb0eaa 0x11dc027821d0f0a) (w 0x1432031c475080e 0x6ac00040a38b96 0x47402b40fb8b66 0x15e116866300e6)) (q (w 0x24c207ec4890f71 0x14c43e3410188e2 0x41629981368207 0x4c2041c5310105) (w 0x9ac156410988ea 0x43612487048217 0x8740e289811535 0x48e1718ae48233))) (q (q (w 0xb1c08985530551 0x4b661e85e88227 0x852023c0470599 0x142c1944131980a) (w 0x4f62f3866a826f 0xffa09fc19701a9 0xfc420241438006 0x720a5c4750806)) (q (w 0xd2c1f6401d8862 0x5462278c070cd2 0x12e024804b0505 0x324a0adc29b0b61) (w 0x11cc3ca87130822 0x58e1b9867c82c3 0x20d433b811307d5 0x5a630881138fae)))) (q (q (q (w 0x3c0218373012d 0x1c40de86790696 0x1e540f782850406 0x324c06e8473012f) (w 0x112402e40dd82c2 0x17b40a8416183ea 0x10c02e87a10f2a 0x3c10183eb015a)) (q (w 0x1c40f7867907da 0x11d408c400f82c2 0xd40ba82aa815b 0x4662058000806b) (w 0x84205ec0bd1079 0x5460e485cb03da 0x324a06ec0dd0e25 0x2b24027416185a2))) (q (q (w 0x25c0698a8501ba 0x15a0c6c1611926 0x4136405782d2 0x63406e804f0322) (w 0x56c479817282d3 0x56e03880730b96 0x6342038985009e 0x11d40b4889701ba)) (q (w 0x66e44b8096831b 0x11d40b48785031a 0x27e04f8be082d3 0x15e3ba80e900ad) (w 0x44e3ba81130f3d 0xfb43d0825f0cf5 0xe1c01187a0831b 0x44c3cf87750cae))))) (q (q (q (q (w 0x1e6a011c78501d2 0xe2462941138632 0x7342e58211042e 0x6ae28884508353) (w 0x2da20dbcc631149 0x197432185f9013e 0x16c42678594813f 0x12c450a8173079a)) (q (w 0x3ac0b941c581ba 0x201407180dd0012 0x38c0b941cf81ba 0x2cac40681ce83b3) (w 0x37402781690376 0xb440118754839f 0x8e0e78c9308ea 0x20340e783a50179))) (q (q (w 0x13c0b481bb1656 0x71401141cf81ba 0x5a40dd8b2b141e 0x1d52011c0dd009e) (w 0x33408b840700ae 0xa3c07780190f3e 0x54c02087ff079a 0x20f408880bd0712)) (q (w 0x324c0e7802303aa 0x3740278a0f1656 0x6aa00cc1690376 0x762011c5cb039a) (w 0x203406e83a5017a 0x1d5416381648083 0x1dd4168879f0f36 0x6401180411926)))) (q (q (q (w 0x37402781690376 0x1e842c98aca80af 0x27c20385b30b62 0x1c40e9809700e6) (w 0x1dd43b28755112e 0x11d40fc85cb00ae 0x8c0208c9309be 0x13c0b481bb0032)) (q (w 0x21a020c79501ba 0x8c02080bd05ee 0x6ec06e804f0032 0xf4c35d401982d2) (w 0xf943a640418b66 0xb443c24057880e 0x25c0698418810f 0x13c07181610f0a))) (q (q (w 0x15a04fc47501ba 0x1e14203804115da 0x76c34881df1196 0x2b943cc404188ea) (w 0xae45c581750966 0x27c020809701a6 0x1e140ed869102e6 0x13c071879708ea)) (q (w 0x1060b4801901ba 0x1e6202bc1690f2d 0x2c54259809f8246 0x8dc5828b2f02ea) (w 0x10400c80dd009e 0xa6c08c405780ae 0x101c207879f0b62 0x324c32380d3012e)))))))) (q (q (q (q (q (q (q (w 0x2d0a05ec0dd009e 0x13c2e580bd046e 0x15e02b879501ba 0x21c511889702b5) (w 0x101c23a80dd009e 0x11d402b87850336 0x12cc0ba809e80af 0x101c04385b31806)) (q (w 0x5a423a80190f2e 0xb6204fc04102e2 0x1e6c182856d033e 0x122406882410c42) (w 0xdcc0ed86910f32 0x97403340bd837a 0x1e7c5bb82b50ae2 0x25c06980bd817a))) (q (q (w 0x1e5c02081e1013e 0x15c06e804f0f0a 0x10623a81690032 0x103c3cf80fb02b5) (w 0x191c0698097080e 0x8fa04fc0dd009e 0x103c3cf800105f6 0x2f43cb400182e2)) (q (w 0x784000809701a6 0x13c0208c93013e 0x640b4805701ba 0x1dc0ad40018f2a) (w 0x17dc2e580e9045a 0x13c043875503de 0x101c23a878501ba 0x1e140cd80010033)))) (q (q (q (w 0x1bda000c4750002 0x2020c7a1031e 0xfdc062400188e6 0x1d543b28475112e) (w 0x15e6198001006e 0xe3203bc8970405 0x2043c303029e 0x15e06e804f00ae)) (q (w 0xdc3ca80190379 0x15c17987cb0002 0xaca000c4730002 0x6600081910156) (w 0x305202bc3f700ed 0x62a03bc0010162 0x1b4630409f8002 0x1b606e8be312ae))) (q (q (w 0xa405ec1a70011 0x8dc24680210396 0x1b40b980a3161e 0x39c3b2406d8002) (w 0x31623a805707ee 0x2403881a705a5 0xe0401080730116 0x64400084750352)) (q (w 0x22da010c0dd009e 0x840b988e30476 0x3740278019013e 0xb440c640198f2a) (w 0x230423a87850eea 0xcf406a82190186 0x1234045836903ae 0x201400480d30006))))) (q (q (q (q (w 0x3ac0d980ab00d6 0x11d406e804f0002 0xe8411580788043 0x9a412282910796) (w 0xb443cd805300aa 0x1b043ca87970f3e 0x215432a86830d52 0x11d43c2880b0276)) (q (w 0x400c802100da 0x863ba80dd009e 0x12340e580bd0211 0x37402780a3046e) (w 0x2b40478173003e 0x5c3cc401f8002 0x1e8404e810300a7 0x7c3cd80750082))) (q (q (w 0x5cc06e859d009e 0x840568475011e 0x663ba80010032 0x21fa00fc6430069) (w 0x412010c0250716 0x5cc0c4810f035e 0x8e00080d70046 0xaac1a580130c71)) (q (w 0x49c42183ed15f6 0xfc32a82bb089e 0x4e1638387062a 0x1d7a00fc5cb003d) (w 0x58a012c75904d2 0x2bec02a834b078e 0x7c33d868b07da 0x1e7c16882c70026)))) (q (q (q (w 0x1e543aa88970eca 0x1e1406e804f0eea 0x64062813308ea 0x23c03b874a8027) (w 0x144469401f8002 0x254030814d013a 0xac2d7849f0942 0x87405880a5086e)) (q (w 0x400f85cb02e2 0x1e9201ac0dd009e 0x1ddc3d387ad002e 0x1e6c02987a0802f) (w 0x5cc011830b0eea 0x374027801f006a 0x314009808f0b3a 0x211c14e401f8002))) (q (q (w 0x1bdc2f181548047 0x1dd409381250f42 0xcac00580230f2a 0x90c10583910dba) (w 0x142c0da854b0432 0x123426c881106c6 0x285401585af0612 0x8740588407087e)) (q (w 0x1e1406e804f0b96 0x1d94000808f08ea 0x11140f58abe8017 0x37402785cb046e) (w 0x423a80748047 0x26c11a80828057 0x3740278001002e 0x225c031800e802f)))))) (q (q (q (q (q (w 0x5cc011802b002e 0x1674047801f0016 0x37406280190026 0x2e00084750f0a) (w 0xdc23a82ff00ad 0x11d402b400f8016 0x3c043800b006e 0x2e00580dd009e)) (q (w 0x3e00081910495 0x6f2009c0211815 0x2c8c00bc78505a2 0x2c00984750033) (w 0x62009c0dd009e 0x7e005847505ee 0x2a011c1670229 0x274098402b992a))) (q (q (w 0xd606e804f0b96 0x62401a8013116d 0x4e00f80dd009e 0x7c009802b0031) (w 0xbd4005401388ea 0x2c010845f0026 0x4e00980dd009e 0x1e7c3ba81130ea9)) (q (w 0x11d400787850026 0x3e00580dd009e 0x854009c0890045 0x32c25084a70432) (w 0x2a6c2d78b23000a 0x2c417b8003080e 0x172c127827f043a 0x1dd4047800b08ea)))) (q (q (q (w 0x374027800f0002 0x2cc00988f2800b 0x2c245e48b93025e 0x54425085af01ea) (w 0x5cc0e481930b96 0x13c0028001011e 0x4e005800f01ba 0x6600080bf0071)) (q (w 0x6407f803b0745 0x404781730392 0x11d400580dd009e 0x6404e8c8c8033) (w 0x7240c98013066e 0x60c2e5800502e6 0x23c06e800b009e 0x2c17c8001001e))) (q (q (w 0x16000800f011e 0xc0978bbf005d 0xa6c54480d50182 0x5c413f80af091a) (w 0x1232007c00102de 0x11d42e58027036e 0x7b434640138002 0x172c0b981c90026)) (q (w 0x40c24013801e 0x3042df80d48033 0xac407888630622 0x209c04683890012) (w 0x5b40078001091a 0x7e0098019005e 0x1bc1c985bf0051 0x8f40c380090342))))) (q (q (q (q (w 0x860008019005e 0x295410689e90881 0xc06780b70236 0x21401881670746) (w 0x3cc23a8009011a 0x37402780010016 0xeac57d80248007 0x19e423c879b0b6a)) (q (w 0x7bc00b80290122 0x7c01080030342 0x4c00c8785005e 0x3740278001001e) (w 0xe00284750016 0x2c06e8013009d 0x140008003011e 0x3e00582f90007))) (q (q (w 0x209c046812b0561 0xba447a4013891a 0x11d412c8009011a 0x3c00c802f0026) (w 0x400580050006 0xa200fc0dd009e 0x4c00f81a105fa 0x3c0478019005e)) (q (w 0x1400182f50002 0x1e5406e804f0016 0xc176800a8007 0x5cc0478016800b) (w 0x2c8c00082ef000a 0x11d4005800305e6 0x2c00182f10f2a 0xe4e5800188e6)))) (q (q (q (w 0x2742002c00112b1 0x44cd400b8002 0x4e32a8306801f 0x246200bc001072d) (w 0x14a426540198002 0x7e00083590002 0x2a345fe8a9504a5 0xca2010c13b0caa)) (q (w 0x1212011c4251212 0x267a012c00105aa 0x10ac06c4027832e 0xdc3aa4025804a) (w 0x88c10f80c68053 0x5fc13a8c4300fe 0x1e5c093879b08a6 0x18c40ed8835037e))) (q (q (w 0x2c01482a103a6 0x4432873f0f32 0x2dac015c00112b2 0x9d43cb402f8002) (w 0x6fc31680318282 0x1cfc00581ef0bee 0x8641958350806b 0x1cc13185290296)) (q (w 0xa9437d80d30f0a 0x1e241018663028e 0x17dc0df8035052a 0x2c0ed869103de) (w 0x13e406440358e7e 0x6fc0188529035a 0xa8400082510016 0xbc014873f006a))))))) (q (q (q (q (q (q (w 0xac4cd802b0f32 0x133c09b40298002 0xcc2015c54d0a96 0x3a407280e1027a) (w 0xab403f8224805f 0xc60ed883500e2 0xa32014c0290ec9 0xd6021817f00fe)) (q (w 0x1240f185eb038d 0x3940a0827504ca 0x4011403981c2 0xca419a84250286) (w 0xd40a440238002 0xd630b8643028a 0x100a01dc00105ad 0x41ca403f8002))) (q (q (w 0x10e000836e8083 0xe62003c001000d 0x405040498002 0x13e0fc89bc8003) (w 0xa22028c32b002d 0xcac1d584990d3e 0xab4069803f0d96 0x76c34881d30c86)) (q (w 0x149449f85c280a7 0x15e028823880ab 0x2002030c0fd0f61 0x2942031c1b90436) (w 0x5c020832b143e 0x4d409f406b8a52 0x1be09c803a80db 0x1e6a014c0290ee9)))) (q (q (q (w 0xa6014807580de 0x10203bca9b04a9 0x64014407994a2 0x1e629480788053) (w 0x24a041c2cf0171 0xb6c014407780ee 0x21e1798028810b 0xa2044c2ed0051)) (q (w 0x3c4014408b85ee 0x23e1758028811b 0xa2048c2ef0051 0x13c01440938342) (w 0x2561178028809f 0xa204dc2f10051 0x1c014409d92c6 0x27e1438028800f))) (q (q (w 0x262014c1d10051 0x21407b4099810a 0xe604280388143 0x157201ac0850069) (w 0x38405380a90876 0x1d845d58556810b 0x1cd43da40a38876 0x1e42568016814b)) (q (w 0xc5c3cc40798912 0x29e3cd87970f42 0x70a054c89700e1 0x1bea012c0250596) (w 0x1d72055c6fd062e 0x1d7c3ad8761009a 0x6d400280a6815b 0x104438940a7810e))))) (q (q (q (q (w 0x1d4c0af80970f2a 0x25e3c28b671296 0x2aa02ec40700b9 0x2b9a055c9ab00f6) (w 0x2be04381bb0a5e 0x212c0de40b1814e 0x1b443cc82971202 0x56401940b38276)) (q (w 0x2ce59180b28067 0x1b2c05980250079 0x37c09440258f3e 0x1e7c012878500ce) (w 0x2440b9809b0066 0x27c05d80b5009e 0x23c12e8199015a 0x76c35b80a7010e))) (q (q (w 0x1e62012c03b0162 0xb9c3814033809a 0x2df4232403d8f6a 0xf401987b70f7a) (w 0x9740568199004a 0x1fac0538087011e 0x2c40ed86b703e6 0x17436540258076)) (q (w 0x252c0af8b23012e 0x8040554033809e 0x1d4c3aa80a9055a 0x76c41a80010202) (w 0x459180648003 0x97405d80330f42 0x27c0478173009e 0x1b44043809b0122)))) (q (q (q (w 0x29c01280af0276 0xe40a340018076 0x43ba402580e2 0x63cd803b0272) (w 0xce13082bd054d 0x5ca01cc8590075 0x40dd80291046 0x9842bb802c807b)) (q (w 0xc404280e51192 0x5fc25e8239008e 0x1e043a8877b05be 0x1adc0f987eb0ef2) (w 0xc1c5f9402d83b6 0x13601d813b0caa 0x2a5431a826b17f9 0xd84024404f8f76))) (q (q (w 0x122411c82830656 0x9d44008073009e 0x20d401981f3085e 0x884464404983b6) (w 0x994012808501ca 0x1adc0f785f700e2 0x13e0ed88350066 0x12402781fd04a5)) (q (w 0x23245fe82088093 0xaac1358a9501ca 0xb1c31a846f033a 0x1243da87af02e6) (w 0x10bc172804d0066 0xec0ed883503e6 0x94c04181b08067 0x16d4166828306e2)))))) (q (q (q (q (q (w 0x9da026c13b0caa 0x86458a405d83f6 0x74c02e84970966 0x1d640f987eb0876) (w 0x1cc294801680cb 0x134032827680cf 0x1d6421d875f0eb6 0xb401d81d30066)) (q (w 0x404385b5007a 0x30f434a402d8076 0x67401881c1187e 0xb9446f8173008e) (w 0x1d443bd85f102fe 0x1fac2da85390ef2 0x22ec0b9403383e6 0x22c4166403d8dfa))) (q (q (w 0x200403d8219007a 0x18c180404d84ea 0x7f401e82790912 0x5fc026804f00f6) (w 0x1fac217859d0a72 0xf60ed86b703e6 0x13638b80590f09 0xadc027c8bb0df5)) (q (w 0x16d4172803d02e6 0xcc01ec75503a6 0x21c016859d00aa 0xb600081bb0076) (w 0x92019c00f0001 0xa9a012c1ef0bee 0xc202ac2610582 0x11c0e081b9025a)))) (q (q (q (w 0x1ef4244823902f6 0x5fc02a81f30fd6 0x5aa018c1db106a 0x6e424485eb02f6) (w 0x9404280e50382 0x7cc3f5807104ea 0x20d40bf80550d6e 0x1fac035406383b6)) (q (w 0x18c039806583e6 0x31b2035c03b02fe 0x3940d181c10bda 0x1c41328275010a) (w 0x5fc24b81db0d6e 0x1c0a041c1f30fd6 0x12cc041807b1882 0x1ac05287bb092e))) (q (q (w 0x7cc3f5853902fe 0x19c41d9406b8076 0xf141aa84c30d2a 0xa9426b811f0512) (w 0x4ec36081770546 0x68c08f408f8ae6 0x81c10488c90592 0x214072808f00aa)) (q (w 0x7bc2fb8071045a 0x7cc217813b0d82 0x1ebc0ed86b7106a 0x1cc00f40558ae6) (w 0x1ed43db8055003f 0x15629c803b00d6 0x17c413780f9005d 0x4ec36080850042))))) (q (q (q (q (w 0x76c35b81f30fd6 0x18c03e857302fe 0xb1c028826e8043 0x8415540518a52) (w 0xc4031807300a2 0x860bf81db106a 0x237c041832b00cd 0x14e401080a50f76)) (q (w 0x1de2010c1f30fd6 0x15401087b50026 0x18e2009c03b0276 0x862bd819506f2) (w 0x840c080110471 0x17dc03881470096 0x1fac07c86d103de 0x8609d86c103e6))) (q (q (w 0x1d7c5d5875b003e 0x1d6405187610876 0xcc0ed86b70026 0x7e01680010076) (w 0x3a43c2842300a5 0x76c41a817f055a 0x6945fc40318076 0x125c61f834f0662)) (q (w 0x16b2019c17f11be 0x1b2c01f827d0656 0x34c07487850846 0x1e1201fc03b02fe) (w 0x126418784b31586 0x5a028c1f30fd6 0x14419580730a4a 0x1a5c33680330aaa)))) (q (q (q (w 0x167429c8bfd0bda 0x137c012807d00fe 0x1fac01f803104d6 0x5fc0ed883503e6) (w 0x36c02640318076 0x7bc2fb8071045a 0x13603d804e807f 0xec0188173007e)) (q (w 0x7c00a8029005a 0x20a00ac1bb0002 0x192012c0250912 0xec039802982fe) (w 0xec2ce8539004a 0x1b2c13e85b08063 0x36c3c287170862 0x17dc038822d01a6))) (q (q (w 0x265201fc03103de 0x13437d81730a52 0xec018803f00f6 0x400f802d002a) (w 0x68c2f684588003 0x48c1038011069e 0x14a403c40158472 0x1d52016c073003f)) (q (w 0xe404480018002 0xfe1a7802e8063 0x7ca027c17f04c5 0x3c01840518bf6) (w 0x14e070810a801f 0x15604482530ef1 0x10c4397814d0101 0x30f43c287170242))))))))) (q (q (q (q (q (q (w 0x8b40a380d301b6 0x18e0f785f700e2 0x18c0ff805317f9 0x17c54a8a910df6) (w 0x4c02a80890ef2 0x20d401880010516 0x22c007803b03b6 0x8cc3bd40558002)) (q (w 0x1a6401984890112 0x14c03f85ed0cda 0x1142ce817f0a72 0x1954000804f04ca) (w 0x20d40f987eb0276 0x4c01d805503b6 0x1dea019c031001e 0x231a00fc073003e))) (q (q (w 0x1f400f82210436 0xa2c029802500fe 0x20d40f987eb0a72 0xcc044817f03b6) (w 0xc400080130b3a 0x22c01d8055001e 0x2140bc40138002 0x81c03881c10372)) (q (w 0x1adc0f9842f00a2 0x1fac016401f83b6 0x5e2012c75b03e6 0x22400a87510436) (w 0x5629c828b0b3a 0x1d7c0518bab0041 0x7c042804b002a 0x1d840128071028e)))) (q (q (q (w 0x10bc0f785f70516 0x1d640ed86b703e6 0x8e200ac75b0876 0xd8419584e900ba) (w 0x1d442948041002e 0xa2c00f808900e6 0x1d640f986b103a6 0x126a00fc75b0876)) (q (w 0x12c2f581790022 0x17dc0388147010a 0x1adc0f987eb03de 0x11c24d401183b6) (w 0x2a5400881ff03fa 0x7c04487510436 0x10ec3ad80150b6a 0x7cc3f580130eb2))) (q (q (w 0xa2c01d8031001e 0x41c3bc40018002 0xa401d400f8f62 0x8e425b802e8023) (w 0xfc24b401388ca 0x7cc3f5806111be 0x4c3cc401582fe 0x1fac008801502fe)) (q (w 0x1f4039820303e6 0x4740f785f7028e 0xec00080050f2e 0x14a440d80168023) (w 0x3e01d8087001e 0x1dec024808b0079 0x5fc294805702fe 0x4e0bf8012802f))))) (q (q (q (q (w 0x5400981390ef5 0x1f40078087002e 0x198c101814700e6 0x185c09d8655023a) (w 0xec0ed869103a6 0x1d5400280010022 0x6403a84830016 0xaa007c0070003)) (q (w 0x74a008c5250432 0x1de406d8013806a 0x1c01d870f0ea2 0xec09c80158002) (w 0x1c4a00bc00b0f36 0x1d5443a80730502 0x1dd41138001000e 0x28200fc03b0f36))) (q (q (w 0xec0008021858a 0x1d72012c03b0a32 0x1e143ba802500de 0xc0008007003e) (w 0x1c5a00ac0150007 0xec15f80138026 0x400383470002 0x961248172803f)) (q (w 0xd4356804d0df6 0x185c000803b00e2 0x814012402983a6 0x42012c001012a) (w 0x9dc004808d00da 0x22ec012848d0086 0x74c02f86ef00b6 0x4003803b003e)))) (q (q (q (w 0xc00a80170a52 0x4009803a8023 0x43c2803b0042 0x1d5400080070ea6) (w 0x1c00180150022 0x6c00a40038002 0xe00080070006 0xec06c80350f2d)) (q (w 0x1d54005800103a6 0x1b2a001c003006e 0x4001815701da 0x4600e8002800f) (w 0x1fc04c81ff04a5 0x1e1407481d300e2 0x1dd401d80010022 0x1dc21882548023))) (q (q (w 0xc00082470126 0x5cc02f810c8027 0xd9403440158076 0x2622481730012) (w 0x13e42a5821904ed 0x1b1400a800902fa 0x4c04a85290046 0xc02c8431000e)) (q (w 0x12340e98001040a 0xe43ba880b10aa 0xa2003c011000a 0x1e140748529004e) (w 0x123404a8039000e 0x400280030022 0xc1c3cf40058eaa 0x1409d86550eea)))))) (q (q (w 0x274002c00f0eaa 0x3461440078006 0x74c37b86310452 0x2c01d80070f36) (w 0x2600c8005006e 0x3a404c89df0461 0x2a403d88c500fe 0x113401d81d30f0a)) (w 0xc01b815d000e 0x80050012 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h40 h45 h55 h59 h61 h79 h92 h94 h95 h103 h109 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have good : Claims4 f s2573744 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1141,(R Z2219 u123 123),Z3405⟩,⟨Z329,Z1280,(R Z2484 u128 128),Z3756⟩,⟨Z565,(R u94 Z1539 94),Z2762,Z3915⟩,⟨Z936,(R u98 Z1948 98),(R Z2989 u50 50),Z4077⟩⟩,⟨⟨(R u65 Z127 65),Z1187,Z2250,Z3495⟩,⟨(R Z405 u104 104),Z1343,Z2624,Z3810⟩,⟨(R u15 Z620 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2804 u114 114),Z3939⟩,⟨(R u18 Z981 18),(R u40 Z2028 40),Z3087,(R (R Z4132 u45 45) u109 109)⟩⟩,⟨⟨(R u1 Z195 1),Z1217,Z2270,Z3578⟩,⟨(R u65 Z450 65),Z1398,Z2665,Z3858⟩,⟨(R u15 Z735 15),(R u103 Z1790 103),(R u40 Z2878 40),Z4025⟩,⟨Z1039,(R (R Z2115 u97 97) u109 109),(R u94 Z3222 94),Z4163⟩⟩,⟨⟨Z261,Z1239,Z2371,Z3632⟩,⟨(R u15 Z524 15),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2707,Z3883⟩,⟨(R Z824 u79 79),Z1852,Z2947,Z4049⟩,⟨Z1076,(R u98 Z2163 98),(R u63 Z3274 63),Z1076⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1155 u31 31) u55 55),Z2224,Z3452⟩,⟨(R u103 Z336 103),(R Z1286 u81 81),Z2499,Z3763⟩,⟨Z592,(R u94 Z1545 94),Z2781,Z3922⟩,⟨Z950,(R u103 Z1999 103),Z2994,Z4118⟩⟩,⟨⟨Z139,Z1192,Z2255,Z3538⟩,⟨(R u1 Z421 1),(R (R Z1364 u31 31) u59 59),(R Z2641 u123 123),Z3826⟩,⟨(R Z643 u45 45),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 (R u103 Z2840 103) 127),Z3950⟩,⟨(R u82 Z999 82),(R u40 (R Z2033 u39 39) 40),(R Z3096 u59 59),Z4138⟩⟩,⟨⟨(R u1 Z211 1),Z1224,Z2329,Z3591⟩,⟨Z486,Z1403,Z2680,Z3862⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),Z1799,(R Z2907 u128 128),Z4031⟩,⟨Z1051,(R u34 Z2125 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4167⟩⟩,⟨⟨Z283,Z1248,(R Z2380 u109 109),Z3641⟩,⟨(R u15 Z531 15),(R u94 Z1478 94),(R (R Z2726 u55 55) u61 61),Z3895⟩,⟨(R Z828 u79 79),(R u103 Z1894 103),(R (R Z2960 u123 123) u125 125),Z4059⟩,⟨(R u94 (R u82 Z1107 82) 94),(R Z2191 u59 59),Z3321,(R u94 (R u82 Z1107 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1177 u95 95),Z2230,Z3463⟩,⟨Z353,(R u18 Z1303 18),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3787⟩,⟨Z600,(R u94 Z1552 94),Z2788,Z3929⟩,⟨Z961,(R (R u103 Z2006 103) u104 104),Z3003,Z4122⟩⟩,⟨⟨Z175,Z1203,Z2259,Z3543⟩,⟨(R u65 Z434 65),(R (R Z1388 u92 92) u95 95),(R Z2646 u123 123),Z3830⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1768 u33 33) u39 39),(R u127 Z2847 127),Z3956⟩,⟨(R u82 Z1012 82),Z2080,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4154⟩⟩,⟨⟨(R u65 Z227 65),Z1228,Z2344,Z3596⟩,⟨(R Z510 u66 66),Z1410,Z2691,Z3873⟩,⟨Z816,(R u40 (R u34 Z1810 34) 40),Z2912,Z4035⟩,⟨Z1058,(R u98 Z2148 98),(R u63 Z3266 63),Z1058⟩⟩,⟨⟨(R Z298 u66 66),(R Z1260 u17 17),(R u127 Z2414 127),Z3697⟩,⟨Z548,(R u94 Z1529 94),(R Z2748 u125 125),Z3902⟩,⟨(R u82 Z910 82),(R u34 Z1911 34),Z2965,Z4063⟩,⟨(R u82 Z1115 82),Z2197,Z3331,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1182,Z2239,Z3488⟩,⟨(R Z401 u104 104),(R u94 (R u82 Z1331 82) 94),(R (R Z2619 u55 55) u59 59),Z3800⟩,⟨(R Z616 u92 92),(R (R (R Z1630 u16 16) u30 30) u31 31),Z2795,Z3935⟩,⟨(R Z966 u81 81),(R u103 Z2010 103),(R Z3016 u114 114),(R (R Z4128 u45 45) u109 109)⟩⟩,⟨⟨(R Z189 u66 66),Z1213,Z2266,Z3572⟩,⟨(R u65 Z443 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2654,Z3847⟩,⟨Z702,(R u103 Z1779 103),Z2859,Z3960⟩,⟨Z1027,Z2094,(R (R Z3199 u30 30) u61 61),Z4158⟩⟩,⟨⟨(R u65 Z237 65),Z1233,Z2367,Z3617⟩,⟨(R u15 Z517 15),Z1418,(R Z2696 u114 114),Z3879⟩,⟨Z820,(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61),Z4044⟩,⟨Z1069,(R u98 Z2157 98),(R u63 Z3270 63),Z1069⟩⟩,⟨⟨(R u15 Z305 15),Z1268,(R u40 Z2446 40),Z3722⟩,⟨(R Z560 u79 79),(R u94 Z1534 94),Z2753,Z3909⟩,⟨Z924,(R u34 Z1922 34),Z2971,Z4073⟩,⟨Z1129,Z2205,Z3339,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1151 u31 31) u55 55),(R Z2221 u123 123),Z3434⟩,⟨(R u103 Z330 103),(R Z1282 u81 81),(R (R Z2485 u104 104) u128 128),Z3758⟩,⟨Z573,(R u94 Z1540 94),Z2767,Z3916⟩,⟨Z937,(R u98 Z1949 98),(R Z2990 u50 50),Z4078⟩⟩,⟨⟨(R u65 Z128 65),Z1189,Z2252,Z3496⟩,⟨Z406,Z1349,Z2627,Z3813⟩,⟨(R u15 Z621 15),(R u98 Z1735 98),(R Z2805 u114 114),Z3944⟩,⟨(R u18 Z983 18),(R u40 Z2029 40),(R Z3092 u59 59),Z4135⟩⟩,⟨⟨(R u1 Z205 1),Z1218,Z2271,Z3579⟩,⟨(R u65 Z452 65),Z1399,(R Z2670 u50 50),Z3859⟩,⟨(R (R u15 Z746 15) u16 16),(R u103 Z1791 103),(R Z2881 u55 55),Z4028⟩,⟨Z1043,(R (R Z2116 u97 97) u109 109),(R u94 Z3223 94),Z4164⟩⟩,⟨⟨Z275,Z1242,Z2374,Z3633⟩,⟨(R u15 Z525 15),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z3884⟩,⟨(R Z825 u79 79),(R u103 Z1881 103),Z2948,Z4054⟩,⟨(R u18 Z1077 18),Z2170,Z3317,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨Z88,Z1158,Z2226,Z3456⟩,⟨(R u103 Z342 103),Z1288,Z2525,Z3764⟩,⟨Z593,(R u94 Z1546 94),Z2782,Z3923⟩,⟨Z951,(R u103 Z2002 103),Z2995,Z4119⟩⟩,⟨⟨Z146,Z1197,Z2256,Z3539⟩,⟨(R u1 Z423 1),(R (R Z1366 u31 31) u59 59),(R Z2642 u123 123),Z3827⟩,⟨Z650,Z1746,(R u127 Z2841 127),(R (R Z3951 u45 45) u109 109)⟩,⟨(R u82 Z1000 82),Z2064,Z3111,Z4139⟩⟩,⟨⟨(R u1 Z212 1),Z1225,Z2341,Z3593⟩,⟨Z488,Z1404,Z2681,Z3864⟩,⟨(R (R u15 Z750 15) u31 31),(R u40 (R u34 Z1800 34) 40),(R (R Z2909 u104 104) u128 128),Z4032⟩,⟨Z1052,(R u34 Z2134 34),(R u127 Z3260 127),Z1052⟩⟩,⟨⟨Z287,Z1251,Z2382,Z3644⟩,⟨Z541,(R (R Z1499 u95 95) u125 125),Z2739,Z3896⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1903 u97 97) u109 109),(R (R Z2961 u123 123) u125 125),Z4060⟩,⟨(R u82 Z1109 82),(R Z2193 u59 59),Z3325,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1179 u95 95),Z2231,Z3464⟩,⟨(R u40 Z363 40),(R u94 (R u82 Z1319 82) 94),Z2598,Z3789⟩,⟨(R Z612 u92 92),Z1606,Z2789,(R (R Z3930 u45 45) u109 109)⟩,⟨Z962,(R (R u103 Z2007 103) u104 104),Z3004,Z4123⟩⟩,⟨⟨Z184,Z1210,Z2261,Z3547⟩,⟨(R u65 Z437 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2647,Z3833⟩,⟨Z671,(R (R Z1769 u33 33) u39 39),(R u127 (R u103 Z2849 103) 127),Z3957⟩,⟨(R Z1021 u92 92),(R (R Z2086 u33 33) u45 45),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4155⟩⟩,⟨⟨(R u65 Z231 65),Z1230,Z2345,Z3613⟩,⟨Z512,Z1412,Z2692,Z3874⟩,⟨Z817,(R u40 (R u34 Z1811 34) 40),Z2922,Z4039⟩,⟨Z1063,(R u98 Z2151 98),(R u63 Z3267 63),Z1063⟩⟩,⟨⟨Z300,Z1262,(R u127 (R u103 Z2416 103) 127),Z3706⟩,⟨Z554,(R u94 Z1530 94),(R Z2750 u125 125),Z3903⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u40 (R u34 Z1916 34) 40),Z2966,Z4064⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2198,Z3333,(R u94 (R u82 Z1119 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1184,Z2241,Z3489⟩,⟨(R Z402 u104 104),(R u94 (R u82 Z1332 82) 94),(R (R Z2620 u55 55) u59 59),Z3801⟩,⟨(R Z617 u92 92),(R (R Z1631 u16 16) u31 31),Z2799,Z3936⟩,⟨(R Z967 u81 81),(R u40 Z2025 40),(R Z3017 u114 114),(R (R Z4129 u45 45) u109 109)⟩⟩,⟨⟨(R Z190 u66 66),Z1214,Z2267,Z3574⟩,⟨(R u65 Z446 65),(R (R Z1393 u95 95) u123 123),Z2655,Z3848⟩,⟨(R u94 Z713 94),Z1780,Z2870,Z4017⟩,⟨Z1032,Z2100,(R (R Z3200 u30 30) u61 61),Z4160⟩⟩,⟨⟨(R u65 Z238 65),Z1234,Z2368,Z3618⟩,⟨(R u15 Z518 15),Z1447,(R Z2697 u114 114),Z3880⟩,⟨Z821,(R u98 Z1829 98),(R (R Z2935 u59 59) u61 61),Z4045⟩,⟨(R Z1071 u81 81),(R u98 Z2158 98),(R u63 Z3271 63),(R Z1071 u81 81)⟩⟩,⟨⟨(R u15 Z308 15),Z1273,(R Z2458 u16 16),Z3724⟩,⟨(R Z561 u79 79),(R u94 Z1535 94),Z2755,Z3912⟩,⟨Z926,(R u98 Z1936 98),Z2972,Z4074⟩,⟨Z1130,Z2209,Z3341,Z1130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1153 u31 31) u55 55),(R Z2222 u123 123),Z3445⟩,⟨Z332,(R Z1283 u81 81),(R (R Z2486 u104 104) u128 128),Z3759⟩,⟨(R Z588 u16 16),(R u94 Z1541 94),Z2768,Z3917⟩,⟨Z948,(R u98 Z1950 98),(R Z2991 u50 50),(R (R Z4114 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z129 65),Z1190,Z2253,Z3521⟩,⟨(R u1 Z408 1),Z1355,Z2630,Z3817⟩,⟨(R u15 Z630 15),(R u98 Z1736 98),(R u127 Z2834 127),Z3945⟩,⟨(R u18 Z985 18),(R u40 Z2030 40),(R Z3093 u59 59),Z4136⟩⟩,⟨⟨(R u1 Z206 1),Z1222,Z2273,Z3582⟩,⟨Z460,Z1400,(R Z2673 u50 50),Z3860⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z1792,Z2898,Z4029⟩,⟨(R Z1046 u17 17),(R u34 Z2119 34),(R (R Z3224 u125 125) u128 128),Z4165⟩⟩,⟨⟨Z277,Z1245,Z2375,Z3635⟩,⟨(R u15 Z529 15),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z3885⟩,⟨(R Z826 u79 79),(R u103 Z1882 103),Z2958,(R (R Z4055 u45 45) u109 109)⟩,⟨(R u18 Z1089 18),Z2172,Z3318,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1161,Z2228,Z3460⟩,⟨(R u103 Z345 103),(R u18 Z1290 18),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3784⟩,⟨Z595,(R u94 Z1548 94),Z2783,Z3924⟩,⟨Z952,(R u103 Z2003 103),Z2997,Z4120⟩⟩,⟨⟨Z159,Z1200,Z2257,Z3540⟩,⟨(R u1 Z424 1),(R (R Z1367 u31 31) u59 59),(R Z2644 u123 123),Z3828⟩,⟨Z652,Z1754,(R u127 Z2843 127),Z3952⟩,⟨(R u82 Z1008 82),Z2067,(R (R Z3118 u123 123) u128 128),Z4140⟩⟩,⟨⟨(R u65 Z221 65),Z1226,Z2342,Z3594⟩,⟨Z497,Z1406,Z2682,Z3866⟩,⟨Z814,(R u34 Z1801 34),(R (R Z2910 u104 104) u128 128),Z4033⟩,⟨Z1053,(R u34 Z2137 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1053⟩⟩,⟨⟨Z288,(R Z1256 u17 17),(R u63 (R u15 Z2392 15) 63),Z3651⟩,⟨Z542,(R u94 Z1527 94),Z2745,Z3900⟩,⟨(R u82 Z906 82),Z1905,(R Z2962 u123 123),Z4061⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2195 u59 59),Z3327,(R u94 (R u82 Z1113 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1180 u95 95),Z2233,Z3465⟩,⟨(R Z374 u16 16),(R u82 Z1322 82),(R (R Z2615 u55 55) u59 59),Z3793⟩,⟨(R Z614 u92 92),(R (R Z1628 u30 30) u31 31),Z2793,Z3931⟩,⟨Z963,(R (R u103 Z2008 103) u104 104),Z3007,(R (R Z4124 u45 45) u109 109)⟩⟩,⟨⟨Z185,Z1211,Z2262,Z3553⟩,⟨(R u65 Z440 65),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2652,Z3835⟩,⟨(R (R Z694 u16 16) u30 30),(R u103 Z1777 103),(R u127 Z2850 127),Z3958⟩,⟨Z1023,(R (R Z2089 u33 33) u45 45),Z3177,Z4156⟩⟩,⟨⟨(R u65 Z232 65),Z1231,Z2349,Z3614⟩,⟨(R u15 Z513 15),Z1413,Z2693,Z3875⟩,⟨Z818,(R u34 Z1813 34),Z2932,(R (R Z4040 u45 45) u109 109)⟩,⟨Z1064,(R u98 Z2152 98),(R u63 Z3268 63),Z1064⟩⟩,⟨⟨(R u15 Z302 15),Z1264,(R u127 (R u103 Z2425 103) 127),Z3716⟩,⟨Z558,(R u94 Z1532 94),(R Z2751 u125 125),Z3907⟩,⟨Z917,(R u40 (R u34 Z1917 34) 40),Z2968,(R (R Z4069 u45 45) u109 109)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2200,Z3335,(R u94 (R u82 Z1120 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1185,Z2242,Z3491⟩,⟨(R Z403 u104 104),(R u82 Z1334 82),Z2621,Z3803⟩,⟨Z618,(R u94 Z1646 94),(R Z2801 u114 114),Z3937⟩,⟨Z970,(R u40 Z2026 40),Z3071,(R (R Z4130 u45 45) u109 109)⟩⟩,⟨⟨(R Z191 u66 66),Z1215,Z2268,Z3575⟩,⟨(R u65 Z447 65),Z1395,Z2656,Z3849⟩,⟨(R u94 Z716 94),Z1781,Z2872,Z4019⟩,⟨Z1037,Z2106,(R (R Z3201 u30 30) u61 61),Z4161⟩⟩,⟨⟨(R u65 Z239 65),Z1235,Z2369,Z3619⟩,⟨(R u15 Z519 15),Z1464,(R Z2699 u114 114),Z3881⟩,⟨Z822,(R u98 Z1839 98),(R (R Z2938 u59 59) u61 61),Z4046⟩,⟨(R Z1072 u81 81),(R u98 Z2160 98),(R u63 Z3272 63),(R Z1072 u81 81)⟩⟩,⟨⟨(R u15 Z314 15),Z1274,Z2474,Z3745⟩,⟨(R Z563 u79 79),(R u94 Z1536 94),Z2757,Z3913⟩,⟨Z934,(R u98 Z1937 98),Z2977,Z4075⟩,⟨Z1132,Z2211,Z3392,Z1132⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1154 u31 31) u55 55),Z2223,Z3449⟩,⟨(R u103 Z333 103),(R Z1285 u81 81),Z2488,Z3762⟩,⟨(R Z590 u16 16),(R u94 Z1542 94),(R Z2779 u50 50),Z3918⟩,⟨Z949,(R Z1955 u104 104),Z2992,Z4115⟩⟩,⟨⟨(R u65 Z130 65),Z1191,Z2254,Z3524⟩,⟨(R u1 Z420 1),(R (R Z1363 u31 31) u59 59),Z2633,Z3823⟩,⟨(R u15 Z632 15),(R u98 Z1739 98),(R u127 Z2837 127),Z3946⟩,⟨(R u82 Z997 82),(R u40 Z2031 40),(R Z3094 u59 59),Z4137⟩⟩,⟨⟨(R u1 Z207 1),Z1223,Z2275,Z3589⟩,⟨Z472,Z1401,Z2678,Z3861⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R Z1796 u97 97),(R (R Z2906 u104 104) u128 128),Z4030⟩,⟨(R Z1048 u17 17),(R u34 Z2122 34),(R u63 Z3235 63),Z4166⟩⟩,⟨⟨Z282,Z1247,(R Z2377 u109 109),Z3639⟩,⟨(R u15 Z530 15),(R (R Z1473 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),Z3886⟩,⟨(R Z827 u79 79),Z1888,(R (R Z2959 u123 123) u125 125),Z4056⟩,⟨(R u82 Z1103 82),Z2174,Z3319,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1176 u95 95),Z2229,Z3462⟩,⟨(R Z347 u79 79),(R u18 Z1297 18),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3786⟩,⟨Z598,(R u94 Z1551 94),Z2787,Z3925⟩,⟨Z960,(R (R u103 Z2005 103) u104 104),Z2998,Z4121⟩⟩,⟨⟨Z172,Z1202,Z2258,Z3542⟩,⟨Z429,Z1381,(R Z2645 u123 123),Z3829⟩,⟨(R (R Z666 u79 79) u109 109),Z1766,(R u127 (R u103 Z2846 103) 127),Z3955⟩,⟨(R u82 Z1009 82),Z2074,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4153⟩⟩,⟨⟨(R u65 Z225 65),Z1227,Z2343,Z3595⟩,⟨(R Z509 u66 66),Z1407,Z2690,Z3868⟩,⟨Z815,(R u34 Z1802 34),(R (R Z2911 u104 104) u128 128),Z4034⟩,⟨Z1057,(R u98 Z2145 98),(R u63 Z3265 63),Z1057⟩⟩,⟨⟨(R Z294 u66 66),(R Z1259 u17 17),(R u63 (R u15 Z2401 15) 63),Z3691⟩,⟨Z546,(R u94 Z1528 94),(R Z2747 u125 125),Z3901⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125),Z4062⟩,⟨(R u82 Z1114 82),(R Z2196 u59 59),Z3328,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1181 u95 95),Z2236,Z3467⟩,⟨Z400,(R u82 Z1323 82),(R (R Z2616 u55 55) u59 59),Z3799⟩,⟨(R Z615 u92 92),(R (R (R Z1629 u16 16) u30 30) u31 31),Z2794,Z3934⟩,⟨(R Z964 u81 81),(R (R u103 Z2009 103) u104 104),(R Z3015 u114 114),(R (R Z4127 u45 45) u109 109)⟩⟩,⟨⟨Z186,Z1212,Z2265,Z3560⟩,⟨(R u65 Z441 65),(R (R Z1391 u92 92) u123 123),Z2653,Z3837⟩,⟨(R (R Z695 u16 16) u30 30),(R u103 Z1778 103),(R u127 (R u103 Z2852 103) 127),Z3959⟩,⟨Z1025,Z2093,(R Z3198 u61 61),Z4157⟩⟩,⟨⟨(R u65 Z233 65),Z1232,(R Z2354 u45 45),Z3616⟩,⟨Z515,Z1414,(R Z2694 u114 114),Z3876⟩,⟨Z819,(R u98 Z1827 98),(R (R Z2933 u59 59) u61 61),Z4041⟩,⟨Z1065,(R u98 Z2154 98),(R u63 Z3269 63),Z1065⟩⟩,⟨⟨Z303,Z1265,Z2435,Z3719⟩,⟨(R Z559 u79 79),(R u94 Z1533 94),(R Z2752 u125 125),(R (R Z3908 u45 45) u109 109)⟩,⟨Z922,(R u40 (R u34 Z1918 34) 40),Z2969,Z4070⟩,⟨(R u82 Z1121 82),Z2203,Z3337,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1186,Z2243,Z3493⟩,⟨(R Z404 u104 104),Z1341,Z2623,Z3806⟩,⟨(R u15 Z619 15),(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2802 u114 114),Z3938⟩,⟨(R u18 Z972 18),(R u40 Z2027 40),Z3086,(R (R Z4131 u45 45) u109 109)⟩⟩,⟨⟨Z194,Z1216,Z2269,Z3577⟩,⟨(R u65 Z449 65),Z1397,Z2664,Z3854⟩,⟨Z719,(R u103 Z1789 103),Z2874,(R (R Z4024 u45 45) u109 109)⟩,⟨Z1038,(R (R Z2112 u97 97) u109 109),(R u94 Z3221 94),Z4162⟩⟩,⟨⟨Z249,Z1236,Z2370,Z3620⟩,⟨Z522,(R (R Z1468 u30 30) u31 31),Z2700,Z3882⟩,⟨Z823,(R u98 Z1840 98),Z2946,Z4048⟩,⟨(R Z1074 u81 81),(R u98 Z2161 98),(R u63 Z3273 63),(R Z1074 u81 81)⟩⟩,⟨⟨(R u15 Z317 15),Z1277,(R (R Z2482 u104 104) u128 128),Z3747⟩,⟨(R Z564 u79 79),(R u94 Z1538 94),Z2761,Z3914⟩,⟨Z935,(R u98 Z1938 98),Z2978,Z4076⟩,⟨Z1135,(R Z2217 u123 123),Z3397,Z1135⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
